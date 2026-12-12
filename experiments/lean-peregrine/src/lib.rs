//! Experimental host for three Lean decisions extracted through Peregrine.
//! As in crv-parallel, intervals must be well formed and times nondecreasing.
#![forbid(unsafe_code)]

mod bindings;

use bindings::{AnchorAction, QueueAction, next, single, start};
use crv_core::interval::Interval;
use crv_core::num::ExactRat;
use std::collections::VecDeque;

pub struct SingleAnchor {
    interval: Interval,
    latest: Option<ExactRat>,
    control: single::Controller,
}

impl SingleAnchor {
    pub fn new(interval: Interval) -> Option<Self> {
        interval.contains(&ExactRat::zero()).then(|| Self {
            interval,
            latest: None,
            control: single::Controller::new(),
        })
    }

    pub fn latest(&self) -> &Option<ExactRat> {
        &self.latest
    }

    pub fn step(&mut self, t: ExactRat, theta: bool, eta: bool) -> bool {
        let old_alive = !eta
            && theta
            && self
                .latest
                .as_ref()
                .is_some_and(|a| self.interval.upper_ok(&t.sub(a)));
        let new_alive = eta && self.interval.upper_ok(&ExactRat::zero());
        match self
            .control
            .decide(theta, eta, self.latest.is_some(), old_alive, new_alive)
        {
            AnchorAction::Discard => self.latest = None,
            AnchorAction::Retain => {}
            AnchorAction::Replace => self.latest = Some(t),
        }
        self.latest.is_some()
    }
}

pub struct SinceQueue {
    interval: Interval,
    anchors: VecDeque<ExactRat>,
    start: start::Controller,
    next: next::Controller,
    pushes: usize,
    removed: usize,
    scans: usize,
}

impl SinceQueue {
    pub fn new(interval: Interval) -> Self {
        Self {
            interval,
            anchors: VecDeque::new(),
            start: start::Controller::new(),
            next: next::Controller::new(),
            pushes: 0,
            removed: 0,
            scans: 0,
        }
    }

    pub fn anchors_len(&self) -> usize {
        self.anchors.len()
    }

    pub fn anchors_vec(&self) -> Vec<ExactRat> {
        self.anchors.iter().cloned().collect()
    }

    /// Cumulative insertions, removals (including clear), and calls to queueNext.
    pub fn counts(&self) -> (usize, usize, usize) {
        (self.pushes, self.removed, self.scans)
    }

    pub fn step_in_place(&mut self, t: ExactRat, theta: bool, eta: bool) -> bool {
        let mut action = self.start.decide(theta, eta);
        if action == QueueAction::Clear {
            self.removed += self.anchors.len();
            self.anchors.clear();
            action = self.start.decide(true, eta);
        }
        match action {
            QueueAction::Push => {
                self.pushes += 1;
                self.anchors.push_back(t.clone());
            }
            QueueAction::Scan => {}
            _ => panic!("unexpected insertion decision {action:?}"),
        }
        loop {
            let age = self.anchors.front().map(|a| t.sub(a));
            let upper = age.as_ref().is_some_and(|d| self.interval.upper_ok(d));
            let lower = age.as_ref().is_some_and(|d| self.interval.lower_ok(d));
            self.scans += 1;
            match self.next.decide(age.is_some(), upper, lower) {
                QueueAction::Pop => {
                    self.anchors.pop_front().expect("pop on empty queue");
                    self.removed += 1;
                }
                QueueAction::FinishTrue => return true,
                QueueAction::FinishFalse => return false,
                other => panic!("unexpected scan decision {other:?}"),
            }
        }
    }
}
