//! `blaze-hw-probe`: Automated Hardware Microbenchmark Prober & Constraint-Driven Schedule
//! Synthesizer.
//!
//! Replaces hardcoded vendor/chip enums with a general N-level probed memory-hierarchy and
//! execution-unit model ([`profile`]), a sans-IO microbenchmark calibration core ([`probe`]),
//! and a constraint-verified schedule & XOR-swizzle synthesizer ([`synth`]).
//!
//! Strictly `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, zero third-party
//! crates, explicit allocators (`blaze_own::{Alloc, cap::Vec}`).

#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::std_use)]

#[cfg(test)]
extern crate std;

/// Round unsigned work counts up without overflowing the numerator.
#[inline]
fn ceil_div<T>(count: T, size: T) -> T
where
    T: Copy
        + PartialEq
        + From<u8>
        + core::ops::Div<Output = T>
        + core::ops::Rem<Output = T>
        + core::ops::Add<Output = T>,
{
    let whole = count / size;
    if count % size == T::from(0u8) { whole } else { whole + T::from(1u8) }
}

pub mod probe;
pub mod profile;
pub mod synth;

#[cfg(test)]
mod tests;

pub use probe::{
    DEFAULT_LATENCY_JUMP_RATIO_PCT, DeviceMeta, MAX_SAMPLES_PER_KIND, ProbeError, ProbeKind,
    ProbeMeasurement, ProbeSpec, STANDARD_PROBE_COUNT, calibrate_profile,
    calibrate_profile_with_threshold, standard_probe_plan, standard_probe_spec,
};
pub use profile::{
    HardwareProfile, MAX_MEM_LEVELS, MatrixUnit, MemKind, MemLevel, NeuralAccelerator,
    ProfileFullError,
};
pub use synth::{
    ProblemSpec, SynthError, SynthGoal, SynthProof, SynthesizedSchedule, synthesize_schedule,
    synthesize_top_k_schedules, verify_tile_swizzle,
};
