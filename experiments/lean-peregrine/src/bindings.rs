//! Translate only the input/output representation of Peregrine's private
//! Program API. No generated reference survives a call.

#[derive(Debug, PartialEq, Eq)]
pub(super) enum AnchorAction {
    Discard,
    Retain,
    Replace,
}
#[derive(Debug, PartialEq, Eq)]
pub(super) enum QueueAction {
    Clear,
    Push,
    Scan,
    Pop,
    FinishFalse,
    FinishTrue,
}

// Each entry point gets its own generated Program, Bool and action types.
macro_rules! controller {
    ($module:ident, $entry:literal, $method:ident ($($arg:ident),+),
     $raw:ident => $action:ident { $($from:ident => $to:ident),+ }) => {
        #[allow(dead_code, non_camel_case_types, non_snake_case, unused_imports, unused_variables, clippy::all)]
        pub(super) mod $module {
            use super::$action;
            include!(concat!("../generated/", $entry, ".rs"));

            fn flag(x: bool) -> _Bool<'static> {
                if x { _Bool::BoolՖdottrue(PhantomData) }
                else { _Bool::BoolՖdotfalse(PhantomData) }
            }

            pub(crate) struct Controller(Program);

            impl Controller {
                pub(crate) fn new() -> Self {
                    Self(Program::new())
                }

                #[cfg(test)]
                pub(super) fn scratch_bytes(&self) -> usize {
                    self.0.__alloc.allocated_bytes()
                }

                pub(crate) fn decide(&mut self, $($arg: bool),+) -> $action {
                    self.0.__alloc.reset();
                    match self.0.$method($(&flag($arg)),+) {
                        $($raw::$from(_) => $action::$to),+
                    }
                }
            }
        }
    };
}

controller!(single, "singleAction", _singleAction(theta, eta, present, old_alive, new_alive),
_AnchorAction => AnchorAction {
    AnchorActionՖdotdiscard => Discard,
    AnchorActionՖdotretain => Retain,
    AnchorActionՖdotreplace => Replace
});

macro_rules! queue_controller {
    ($module:ident, $entry:literal, $method:ident ($($arg:ident),+)) => {
        controller!($module, $entry, $method($($arg),+), _QueueAction => QueueAction {
            QueueActionՖdotclear => Clear,
            QueueActionՖdotpush => Push,
            QueueActionՖdotscan => Scan,
            QueueActionՖdotpop => Pop,
            QueueActionՖdotfinishFalse => FinishFalse,
            QueueActionՖdotfinishTrue => FinishTrue
        });
    };
}

queue_controller!(start, "queueStart", _queueStart(theta, eta));
queue_controller!(next, "queueNext", _queueNext(present, upper, lower));

#[test]
fn all_decisions_match_lean_evaluation() {
    let mut single = single::Controller::new();
    let mut start = start::Controller::new();
    let mut next = next::Controller::new();
    let mut actual = Vec::new();
    for i in 0u32..32 {
        let bit = |b| i & (1u32 << b) != 0u32;
        let action = single.decide(bit(0), bit(1), bit(2), bit(3), bit(4));
        actual.push(format!("AnchorAction.{action:?}"));
    }
    for i in 0..4 {
        let action = start.decide(i & 1 != 0, i & 2 != 0);
        actual.push(format!("QueueAction.{action:?}"));
    }
    for i in 0..8 {
        let action = next.decide(i & 1 != 0, i & 2 != 0, i & 4 != 0);
        actual.push(format!("QueueAction.{action:?}"));
    }
    let expected = include_str!("../generated/oracle.txt");
    assert_eq!(actual.len(), expected.lines().count());
    for (index, (got, want)) in actual.iter().zip(expected.lines()).enumerate() {
        assert!(
            got.eq_ignore_ascii_case(want),
            "row {index}: {got} != {want}"
        );
    }
}

#[test]
fn arena_capacity_stabilizes_after_all_branches_have_run() {
    let mut single = single::Controller::new();
    let mut start = start::Controller::new();
    let mut next = next::Controller::new();
    let mut cycle = || {
        for i in 0u32..32 {
            let bit = |b| i & (1u32 << b) != 0u32;
            std::hint::black_box(single.decide(bit(0), bit(1), bit(2), bit(3), bit(4)));
            std::hint::black_box(start.decide(bit(0), bit(1)));
            std::hint::black_box(next.decide(bit(0), bit(1), bit(2)));
        }
        [
            single.scratch_bytes(),
            start.scratch_bytes(),
            next.scratch_bytes(),
        ]
    };
    let warm = cycle();
    for _ in 0..2048 {
        assert_eq!(cycle(), warm);
    }
}
