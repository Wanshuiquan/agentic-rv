use crv_bench::provenance::{compute_latency_tails, read_proc_status_kib};
use serde::{Deserialize, Serialize};

/// Per-run and per-event telemetry matching Doc §4 (memory reported in MiB = KiB / 1024.0).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MonitorMetrics {
    pub policy_id: String,
    pub window_size: usize,
    pub z3_mode: String,
    pub rebuild_factor: usize,
    pub compile_setup_us: f64,
    pub per_event_p50_us: f64,
    pub per_event_p99_us: f64,
    pub per_event_p999_us: f64,
    pub per_event_max_us: f64,
    pub throughput_events_per_sec: f64,
    pub peak_rss_mib: f64,
    pub timeout_rate: f64,
    pub parity_mismatch: usize,
    pub rebuild_count: usize,
}

impl MonitorMetrics {
    pub fn csv_header() -> [&'static str; 14] {
        [
            "policy_id",
            "window_size",
            "z3_mode",
            "rebuild_factor",
            "compile_setup_us",
            "per_event_p50_us",
            "per_event_p99_us",
            "per_event_p999_us",
            "per_event_max_us",
            "throughput_events_per_sec",
            "peak_rss_mib",
            "timeout_rate",
            "parity_mismatch",
            "rebuild_count",
        ]
    }

    pub fn to_csv_row(&self) -> Vec<String> {
        vec![
            self.policy_id.clone(),
            self.window_size.to_string(),
            self.z3_mode.clone(),
            self.rebuild_factor.to_string(),
            format!("{:.3}", self.compile_setup_us),
            format!("{:.3}", self.per_event_p50_us),
            format!("{:.3}", self.per_event_p99_us),
            format!("{:.3}", self.per_event_p999_us),
            format!("{:.3}", self.per_event_max_us),
            format!("{:.3}", self.throughput_events_per_sec),
            format!("{:.3}", self.peak_rss_mib),
            format!("{:.6}", self.timeout_rate),
            self.parity_mismatch.to_string(),
            self.rebuild_count.to_string(),
        ]
    }
}

/// Accumulates per-event latencies, timeouts, and rebuild counts during a monitor run.
#[derive(Debug, Clone, Default)]
pub struct MetricsRecorder {
    pub compile_setup_ns: u128,
    pub event_latencies_ns: Vec<u128>,
    pub total_events: usize,
    pub timeout_events: usize,
    pub parity_mismatch: usize,
    pub rebuild_count: usize,
}

impl MetricsRecorder {
    pub fn new(compile_setup_ns: u128) -> Self {
        Self {
            compile_setup_ns,
            event_latencies_ns: Vec::new(),
            total_events: 0,
            timeout_events: 0,
            parity_mismatch: 0,
            rebuild_count: 0,
        }
    }

    pub fn record_event(&mut self, elapsed_ns: u128, is_timeout_or_unknown: bool) {
        self.event_latencies_ns.push(elapsed_ns);
        self.total_events += 1;
        if is_timeout_or_unknown {
            self.timeout_events += 1;
        }
    }

    pub fn merge(&mut self, other: &MetricsRecorder) {
        self.compile_setup_ns += other.compile_setup_ns;
        self.event_latencies_ns
            .extend_from_slice(&other.event_latencies_ns);
        self.total_events += other.total_events;
        self.timeout_events += other.timeout_events;
        self.parity_mismatch += other.parity_mismatch;
        self.rebuild_count += other.rebuild_count;
    }

    pub fn finalize(
        &self,
        policy_id: impl Into<String>,
        window_size: usize,
        z3_mode: impl Into<String>,
        rebuild_factor: usize,
    ) -> MonitorMetrics {
        let tails = compute_latency_tails(&self.event_latencies_ns);
        let total_ns: u128 = self.event_latencies_ns.iter().sum();
        let throughput_events_per_sec = if total_ns > 0 {
            (self.total_events as f64) * 1e9 / (total_ns as f64)
        } else {
            0.0
        };
        let timeout_rate = if self.total_events > 0 {
            (self.timeout_events as f64) / (self.total_events as f64)
        } else {
            0.0
        };
        let proc_mem = read_proc_status_kib();
        let peak_kib = proc_mem.vm_hwm_kib.max(proc_mem.vm_rss_kib);

        MonitorMetrics {
            policy_id: policy_id.into(),
            window_size,
            z3_mode: z3_mode.into(),
            rebuild_factor,
            compile_setup_us: (self.compile_setup_ns as f64) / 1000.0,
            per_event_p50_us: tails.p50_ns / 1000.0,
            per_event_p99_us: tails.p99_ns / 1000.0,
            per_event_p999_us: tails.p99_9_ns / 1000.0,
            per_event_max_us: tails.max_ns / 1000.0,
            throughput_events_per_sec,
            peak_rss_mib: (peak_kib as f64) / 1024.0,
            timeout_rate,
            parity_mismatch: self.parity_mismatch,
            rebuild_count: self.rebuild_count,
        }
    }
}
