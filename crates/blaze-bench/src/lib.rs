//! `blaze-bench`: Interleaved A/B Microbenchmark Harness, Deterministic Silicon Cost Model, and
//! `#![no_std]` Non-Parametric Paired Statistics Engine.
//!
//! Designed for zero-flakiness compiler optimization gating on noisy cloud VMs and laptops:
//!
//! 1. **[`harness`] (`InterleavedBench` / `PairSchedule`)**: Counterbalanced randomized `AB`/`BA`
//!    pair scheduling (`blaze_rng::SplitMix64`) executing baseline `A` and candidate `B`
//!    microseconds apart on the same core to cancel shared thermal throttling, turbo boost, and
//!    hypervisor steal spikes. Pairs adaptive warmup with auto-batching (`>= 50x` timer
//!    resolution) and `core::hint::black_box` barriers.
//! 2. **[`clock`] (`ClockSource` / `NativeClock` / `SyntheticClock` / `NoisyVmClock`)**: Pluggable
//!    clock interface with zero-`unsafe` native monotonic clocks via `blaze-sys` across **Linux**
//!    (vDSO / `CLOCK_MONOTONIC_RAW`), **macOS** (Mach monotonic commpage), and **Windows**
//!    (`QueryPerformanceCounter` / `QueryPerformanceFrequency`), plus deterministic virtual &
//!    hostile-VM clocks for zero-sleep DST/unit testing.
//! 3. **[`silicon`] (`SiliconCost` / `SiliconDelta`)**: Zero-noise static microarchitectural cost
//!    model for Apple Silicon M-series AArch64, ARM Neoverse AArch64, and x86_64 tracking uop
//!    counts, critical-path cycles, per-port throughput pressure, and exact emitted code bytes.
//! 4. **[`stats`] (`PairedStats` / `GatePolicy` / `BenchVerdict`)**: Pure `#![no_std]` paired
//!    log-ratios, exact `O(N log(1/eps))` Hodges-Lehmann median estimator, tie-corrected two-sided
//!    Wilcoxon signed-rank test, deterministic seeded paired bootstrap 99% confidence intervals,
//!    MAD/IQR dispersion, and typed gate verdicts (`Faster`, `Equivalent`, `Slower`,
//!    `Inconclusive`).
//! 5. **[`report`] (`format_blaze_tab` / `format_markdown_table`)**: Zero-allocation `blaze-tab`
//!    and GitHub PR / `$GITHUB_STEP_SUMMARY` Markdown formatters.

#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::driver]
#![deny(blaze::std_use, blaze::implicit_allocator, blaze::process_static, blaze::as_cast)]

pub mod clock;
pub mod harness;
pub mod math;
pub mod report;
pub mod silicon;
pub mod stats;

#[cfg(test)]
mod tests;

pub use clock::{ClockError, ClockSource, NativeClock, NoisyVmClock, NoisyVmProfile, SyntheticClock};
pub use harness::{
    BenchConfig, BenchError, BenchRunResult, DEFAULT_SEED, InterleavedBench, PairSchedule,
};
pub use report::{BenchReportRow, ReportBuf, format_blaze_tab, format_markdown_table};
pub use silicon::{
    MicroArch, OpCost, OpKind, PortPressure, SiliconCost, SiliconDelta, SiliconError, op_cost,
};
pub use stats::{
    BenchVerdict, ConfidenceInterval, DEFAULT_BOOTSTRAP_RESAMPLES, GatePolicy,
    MAX_BOOTSTRAP_RESAMPLES, MAX_PAIRS, PairOrder, PairedSample, PairedStats, StatsError,
    UnpairedStats, WilcoxonResult, analyze_paired, analyze_paired_scaled, analyze_unpaired,
    hodges_lehmann_sorted, log_ratio_to_speedup_pct, wilcoxon_signed_rank,
};
