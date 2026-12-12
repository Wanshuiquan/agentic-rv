use serde::{Deserialize, Serialize};

/// Incremental Z3 baseline channel mode (Doc §3).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Z3Mode {
    /// Mode A (`Z3-Inc-QF`): quantifier-free Skolemized `QF_LRA` / `QF_LIA` solver.
    IncQf,
    /// Mode B (`Z3-Inc-QE`): explicit quantifier elimination `LRA` / `LIA` via `then(qe, smt)`.
    IncQe,
}

impl Z3Mode {
    pub fn label(self) -> &'static str {
        match self {
            Z3Mode::IncQf => "Z3-Inc-QF",
            Z3Mode::IncQe => "Z3-Inc-QE",
        }
    }

    pub fn short_label(self) -> &'static str {
        match self {
            Z3Mode::IncQf => "qf",
            Z3Mode::IncQe => "qe",
        }
    }
}

/// SMT-LIB logic configured on the underlying Z3 solver.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Z3Logic {
    QfLra,
    QfLia,
    Lra,
    Lia,
    QfNra,
    Nra,
}

impl Z3Logic {
    pub fn logic_name(self) -> &'static str {
        match self {
            Z3Logic::QfLra => "QF_LRA",
            Z3Logic::QfLia => "QF_LIA",
            Z3Logic::Lra => "LRA",
            Z3Logic::Lia => "LIA",
            Z3Logic::QfNra => "QF_NRA",
            Z3Logic::Nra => "NRA",
        }
    }
}

/// Configuration for `IncrementalZ3Monitor`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct Z3BaselineConfig {
    pub mode: Z3Mode,
    pub logic: Z3Logic,
    /// Trigger periodic rebuild when `retired_count >= rebuild_factor * active_queue.len().max(min_rebuild_cap)`.
    pub rebuild_factor: usize,
    pub min_rebuild_cap: usize,
    /// Per-event solver timeout in milliseconds (`0` disables timeout).
    pub timeout_ms: u32,
}

impl Default for Z3BaselineConfig {
    fn default() -> Self {
        Self {
            mode: Z3Mode::IncQf,
            logic: Z3Logic::QfLra,
            rebuild_factor: 2,
            min_rebuild_cap: 64,
            timeout_ms: 1000,
        }
    }
}

impl Z3BaselineConfig {
    pub fn qf_lra() -> Self {
        Self {
            mode: Z3Mode::IncQf,
            logic: Z3Logic::QfLra,
            ..Self::default()
        }
    }

    pub fn qf_lia() -> Self {
        Self {
            mode: Z3Mode::IncQf,
            logic: Z3Logic::QfLia,
            ..Self::default()
        }
    }

    pub fn qe_lra() -> Self {
        Self {
            mode: Z3Mode::IncQe,
            logic: Z3Logic::Lra,
            ..Self::default()
        }
    }

    pub fn qe_lia() -> Self {
        Self {
            mode: Z3Mode::IncQe,
            logic: Z3Logic::Lia,
            ..Self::default()
        }
    }

    pub fn qf_nra() -> Self {
        Self {
            mode: Z3Mode::IncQf,
            logic: Z3Logic::QfNra,
            ..Self::default()
        }
    }

    pub fn qe_nra() -> Self {
        Self {
            mode: Z3Mode::IncQe,
            logic: Z3Logic::Nra,
            ..Self::default()
        }
    }

    /// Validates rebuild-threshold arithmetic against `expected_max_events` using overflow-checked
    /// multiplication so huge `rebuild_factor` or `min_rebuild_cap` values are rejected cleanly.
    pub fn validate(&self, expected_max_events: usize) -> Result<(), String> {
        if self.rebuild_factor == 0 {
            return Err("Z3BaselineConfig.rebuild_factor must be > 0".to_string());
        }
        if self.min_rebuild_cap == 0 {
            return Err("Z3BaselineConfig.min_rebuild_cap must be > 0".to_string());
        }
        let eff_cap = self.min_rebuild_cap.max(expected_max_events).max(64);
        self.rebuild_factor.checked_mul(eff_cap).ok_or_else(|| {
            format!(
                "Z3BaselineConfig rebuild threshold overflow: rebuild_factor ({}) * effective_cap ({eff_cap}) overflows usize",
                self.rebuild_factor
            )
        })?;
        Ok(())
    }
}
