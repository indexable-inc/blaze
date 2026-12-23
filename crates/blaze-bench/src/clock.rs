//! Pluggable clock sources for `blaze-bench`:
//! - [`ClockSource`]: sans-IO-friendly trait for deterministic DST/unit tests and native targets.
//! - [`NativeClock`]: zero-`unsafe` cross-OS monotonic clock over `blaze-sys` supporting Linux
//!   (`clock_gettime_vdso` / `CLOCK_MONOTONIC_RAW`), macOS (Mach monotonic commpage via
//!   `blaze_sys::macos_kernel::Public`), and Windows (`QueryPerformanceCounter` /
//!   `QueryPerformanceFrequency`).
//! - [`SyntheticClock`] & [`NoisyVmClock`]: deterministic virtual clocks for reproducible unit and
//!   DST simulations (including sinusoidal thermal drift, throttling ramps, neighbor spikes, and
//!   timer quantization).

#![blaze::driver]

use core::f64::consts::PI;

use blaze_rng::SplitMix64;

use crate::math::{f64_to_i64_round, sin, u64_to_f64};

/// Typed clock failure naming the OS operation and raw status (Rule 3: zero silent fallbacks).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ClockError {
    /// POSIX / Linux / macOS monotonic clock call returned a non-zero errno.
    PosixErrno {
        op: &'static str,
        errno: u16,
    },
    /// Windows `QueryPerformanceCounter` or `QueryPerformanceFrequency` failed.
    WindowsError {
        op: &'static str,
        code: u32,
    },
    /// OS returned a non-positive tick frequency.
    InvalidFrequency {
        raw: i64,
    },
    /// OS returned a negative monotonic tick counter.
    NegativeCounter {
        raw: i64,
    },
    /// Current target has no implemented native monotonic clock in `blaze-sys`.
    UnsupportedTarget {
        target: &'static str,
    },
}

/// Pluggable monotonic clock source.
///
/// Production callers pass [`NativeClock`]; deterministic tests and DST suites pass
/// [`SyntheticClock`] or [`NoisyVmClock`].
pub trait ClockSource {
    /// Current monotonic timestamp in nanoseconds.
    fn now_ns(&mut self) -> Result<u64, ClockError>;

    /// Nominal tick resolution of this clock in nanoseconds (minimum `1`).
    fn resolution_ns(&self) -> u64;

    /// Human-readable static identifier of this clock backend.
    fn name(&self) -> &'static str;
}

/// Cross-OS native monotonic clock over `blaze-sys` (Linux, macOS, and Windows).
///
/// Strictly `#![forbid(unsafe_code)]`: every OS call goes through `blaze-sys`'s safe typed
/// wrappers.
#[derive(Clone, Copy, Debug)]
pub struct NativeClock {
    #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
    vdso: blaze_sys::linux::vdso::Vdso,
    #[cfg(target_os = "windows")]
    qpf_hz: u64,
    resolution_ns: u64,
}

impl NativeClock {
    /// Constructs a native monotonic clock and probes its tick resolution.
    pub fn new() -> Result<Self, ClockError> {
        #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
        {
            Self::with_vdso(blaze_sys::linux::vdso::Vdso::NONE)
        }
        #[cfg(target_os = "macos")]
        {
            let mut clock = Self { resolution_ns: 1 };
            let res = calibrate_resolution(&mut clock)?;
            clock.resolution_ns = res;
            Ok(clock)
        }
        #[cfg(target_os = "windows")]
        {
            let raw_freq = blaze_sys::windows::system::query_performance_frequency().map_err(|e| {
                ClockError::WindowsError { op: "QueryPerformanceFrequency", code: e.0 }
            })?;
            if raw_freq <= 0 {
                return Err(ClockError::InvalidFrequency { raw: raw_freq });
            }
            let qpf_hz = match u64::try_from(raw_freq) {
                Ok(v) => v,
                Err(_) => return Err(ClockError::InvalidFrequency { raw: raw_freq }),
            };
            let nominal_res = 1 + (1_000_000_000u64 - 1) / qpf_hz;
            let mut clock = Self { qpf_hz, resolution_ns: nominal_res };
            // Verify counter works upfront rather than failing mid-benchmark.
            clock.now_ns()?;
            Ok(clock)
        }
        #[cfg(not(any(
            all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")),
            target_os = "macos",
            target_os = "windows"
        )))]
        {
            Err(ClockError::UnsupportedTarget { target: blaze_sys::host::TRIPLE })
        }
    }

    /// Linux constructor accepting a process-resolved `Vdso` for zero-syscall clock reads.
    #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
    pub fn with_vdso(vdso: blaze_sys::linux::vdso::Vdso) -> Result<Self, ClockError> {
        let mut clock = Self { vdso, resolution_ns: 1 };
        let res = calibrate_resolution(&mut clock)?;
        clock.resolution_ns = res;
        Ok(clock)
    }

    /// Converts a Windows `(ticks, freq_hz)` pair to nanoseconds without `u128` overflow.
    #[cfg(any(target_os = "windows", test))]
    pub(crate) fn qpc_ticks_to_ns(ticks: u64, freq_hz: u64) -> u64 {
        if freq_hz == 0 {
            return 0;
        }
        let whole_secs = ticks / freq_hz;
        let rem_ticks = ticks % freq_hz;
        let rem_ns = (u128::from(rem_ticks) * 1_000_000_000u128) / u128::from(freq_hz);
        let rem_ns_u64 = match u64::try_from(rem_ns) {
            Ok(v) => v,
            Err(_) => u64::MAX,
        };
        whole_secs.saturating_mul(1_000_000_000).saturating_add(rem_ns_u64)
    }
}

#[cfg(any(
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")),
    target_os = "macos"
))]
fn calibrate_resolution(clock: &mut NativeClock) -> Result<u64, ClockError> {
    let mut min_step = u64::MAX;
    let mut prev = clock.now_ns()?;
    let mut steps = 0u32;
    let mut attempts = 0u32;
    while steps < 16 && attempts < 4096 {
        let cur = clock.now_ns()?;
        if cur > prev {
            let delta = cur - prev;
            if delta < min_step {
                min_step = delta;
            }
            prev = cur;
            steps = steps.strict_add(1);
        }
        attempts = attempts.strict_add(1);
    }
    if min_step == u64::MAX {
        Ok(1)
    } else {
        Ok(min_step.max(1))
    }
}

impl ClockSource for NativeClock {
    #[inline]
    fn now_ns(&mut self) -> Result<u64, ClockError> {
        #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
        {
            let ts = blaze_sys::linux::clock_gettime_vdso(
                &self.vdso,
                blaze_sys::linux::ClockId::MonotonicRaw,
            )
            .map_err(|e| ClockError::PosixErrno {
                op: "linux::clock_gettime_vdso(MonotonicRaw)",
                errno: e.raw(),
            })?;
            let sec = match u64::try_from(ts.sec) {
                Ok(v) => v,
                Err(_) => return Err(ClockError::NegativeCounter { raw: ts.sec }),
            };
            let nsec = match u64::try_from(ts.nsec) {
                Ok(v) => v,
                Err(_) => return Err(ClockError::NegativeCounter { raw: ts.nsec }),
            };
            Ok(sec.saturating_mul(1_000_000_000).saturating_add(nsec))
        }
        #[cfg(target_os = "macos")]
        {
            blaze_sys::macos_kernel::Calls::now_ns(&blaze_sys::macos_kernel::Public).map_err(|e| {
                ClockError::PosixErrno { op: "macos_kernel::Public::now_ns", errno: e.raw() }
            })
        }
        #[cfg(target_os = "windows")]
        {
            let raw_ticks = blaze_sys::windows::system::query_performance_counter().map_err(|e| {
                ClockError::WindowsError { op: "QueryPerformanceCounter", code: e.0 }
            })?;
            if raw_ticks < 0 {
                return Err(ClockError::NegativeCounter { raw: raw_ticks });
            }
            let ticks = match u64::try_from(raw_ticks) {
                Ok(v) => v,
                Err(_) => return Err(ClockError::NegativeCounter { raw: raw_ticks }),
            };
            Ok(Self::qpc_ticks_to_ns(ticks, self.qpf_hz))
        }
        #[cfg(not(any(
            all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")),
            target_os = "macos",
            target_os = "windows"
        )))]
        {
            Err(ClockError::UnsupportedTarget { target: blaze_sys::host::TRIPLE })
        }
    }

    #[inline]
    fn resolution_ns(&self) -> u64 {
        self.resolution_ns
    }

    #[inline]
    fn name(&self) -> &'static str {
        #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
        {
            if self.vdso.has_clock_gettime() {
                "linux-vdso-monotonic-raw"
            } else {
                "linux-syscall-monotonic-raw"
            }
        }
        #[cfg(target_os = "macos")]
        {
            "macos-mach-monotonic"
        }
        #[cfg(target_os = "windows")]
        {
            "windows-qpc"
        }
        #[cfg(not(any(
            all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")),
            target_os = "macos",
            target_os = "windows"
        )))]
        {
            "unsupported"
        }
    }
}

/// Deterministic virtual clock with configurable quantization resolution.
#[derive(Clone, Copy, Debug)]
pub struct SyntheticClock {
    now_ns: u64,
    resolution_ns: u64,
}

impl SyntheticClock {
    /// Creates a virtual clock starting at `start_ns` with tick quantization `resolution_ns`.
    pub const fn new(start_ns: u64, resolution_ns: u64) -> Self {
        let res = if resolution_ns == 0 { 1 } else { resolution_ns };
        Self { now_ns: start_ns, resolution_ns: res }
    }

    /// Advances the true virtual clock by `delta_ns`.
    #[inline]
    pub fn advance_ns(&mut self, delta_ns: u64) {
        self.now_ns = self.now_ns.saturating_add(delta_ns);
    }

    /// Unquantized exact virtual timestamp in nanoseconds.
    #[inline]
    pub const fn exact_now_ns(&self) -> u64 {
        self.now_ns
    }
}

#[inline]
fn quantize(now: u64, resolution: u64) -> Result<u64, ClockError> {
    let remainder = now.checked_rem(resolution).ok_or(ClockError::InvalidFrequency { raw: 0 })?;
    Ok(now.strict_sub(remainder))
}

impl ClockSource for SyntheticClock {
    #[inline]
    fn now_ns(&mut self) -> Result<u64, ClockError> {
        quantize(self.now_ns, self.resolution_ns)
    }

    #[inline]
    fn resolution_ns(&self) -> u64 {
        self.resolution_ns
    }

    #[inline]
    fn name(&self) -> &'static str {
        "synthetic-clock"
    }
}

/// Parameters for [`NoisyVmClock`], simulating a hostile shared cloud VM or thermally throttling
/// laptop.
#[derive(Clone, Copy, Debug)]
pub struct NoisyVmProfile {
    /// Deterministic RNG seed for micro-jitter and neighbor bursts.
    pub seed: u64,
    /// Timer quantization in nanoseconds (e.g. `42` for Apple Silicon, `100` for Windows QPC,
    /// `1000` for coarse VM clocks).
    pub resolution_ns: u64,
    /// Amplitude of shared low-frequency sinusoidal thermal drift (e.g. `0.30` = ±30% speed swing).
    pub drift_amplitude: f64,
    /// Period of sinusoidal thermal drift in virtual microseconds.
    pub drift_period_us: f64,
    /// Linear thermal-throttling ramp per virtual millisecond (e.g. `0.002` = +0.2%/ms).
    pub throttle_ramp_per_ms: f64,
    /// Symmetric per-iteration micro-jitter amplitude (e.g. `0.01` = ±1%).
    pub jitter_amplitude: f64,
    /// Probability (per 10,000 invocations) that a shared neighbor-VM steal spike starts.
    pub spike_prob_bps: u32,
    /// Duration of a shared steal spike in virtual nanoseconds (affects both A and B while active).
    pub spike_duration_ns: u64,
    /// Multiplicative slowdown during an active shared steal spike (e.g. `0.80` = +80% slower).
    pub spike_slowdown: f64,
}

impl NoisyVmProfile {
    /// Hostile shared-VM profile: ±30% sinusoidal drift, linear thermal throttling, random +80%
    /// neighbor bursts, and ±0.5% micro-jitter.
    pub const fn hostile_shared_vm(seed: u64) -> Self {
        Self {
            seed,
            resolution_ns: 42,
            drift_amplitude: 0.30,
            drift_period_us: 2_500.0,
            throttle_ramp_per_ms: 0.015,
            jitter_amplitude: 0.005,
            spike_prob_bps: 35,
            spike_duration_ns: 150_000,
            spike_slowdown: 0.80,
        }
    }
}

/// Deterministic noisy-VM clock model for testing paired `AB/BA` noise cancellation without sleeps.
#[derive(Clone, Debug)]
pub struct NoisyVmClock {
    now_ns: u64,
    profile: NoisyVmProfile,
    rng: SplitMix64,
    spike_remaining_ns: u64,
}

impl NoisyVmClock {
    /// Creates a new noisy-VM clock from `profile`.
    pub fn new(profile: NoisyVmProfile) -> Self {
        let mut p = profile;
        if p.resolution_ns == 0 {
            p.resolution_ns = 1;
        }
        Self {
            now_ns: 1_000_000,
            profile: p,
            rng: SplitMix64::new(p.seed),
            spike_remaining_ns: 0,
        }
    }

    /// Advances virtual time for one unit of work with nominal cost `base_ns`, modulated by
    /// shared low-frequency thermal drift, linear throttling, active neighbor-VM spikes, and
    /// independent micro-jitter. Nonfinite parameters or nonpositive work leave the clock
    /// and random stream untouched. Positive work saturates at the clock limit.
    pub fn record_work(&mut self, base_ns: f64) {
        if !base_ns.is_finite()
            || base_ns <= 0.0
            || !self.profile.drift_amplitude.is_finite()
            || !self.profile.drift_period_us.is_finite()
            || !self.profile.throttle_ramp_per_ms.is_finite()
            || !self.profile.jitter_amplitude.is_finite()
            || !self.profile.spike_slowdown.is_finite()
        {
            return;
        }
        let elapsed_us = u64_to_f64(self.now_ns) / 1_000.0;
        let period = self.profile.drift_period_us;
        let phase = if period > 0.0 {
            2.0 * PI * ((elapsed_us % period) / period)
        } else {
            0.0
        };
        let sinusoid = self.profile.drift_amplitude * sin(phase);
        let throttle = self.profile.throttle_ramp_per_ms * (elapsed_us / 1_000.0);

        // Occasionally enter a shared steal-time burst affecting subsequent ops regardless of A/B.
        if self.spike_remaining_ns == 0
            && self.profile.spike_prob_bps > 0
            && self.rng.below(10_000) < u64::from(self.profile.spike_prob_bps)
        {
            self.spike_remaining_ns = self.profile.spike_duration_ns;
        }
        let spike_factor = if self.spike_remaining_ns > 0 {
            self.profile.spike_slowdown
        } else {
            0.0
        };

        // Uniform micro-jitter in [-jitter_amplitude, +jitter_amplitude].
        let u = u64_to_f64(self.rng.next_u64() >> 11) / 9_007_199_254_740_992.0;
        let jitter = (2.0 * u - 1.0) * self.profile.jitter_amplitude;

        let mult = (1.0 + sinusoid + throttle + spike_factor + jitter).max(0.10);
        let duration = base_ns * mult;
        // Above 2^63 all representable durations are integral. Remove the
        // high bit before rounding so the signed conversion cannot clip it.
        let high = 1u64 << 63;
        let delta_ns = if duration >= u64_to_f64(high) {
            high.saturating_add(f64_to_i64_round(duration - u64_to_f64(high)).unsigned_abs())
        } else {
            f64_to_i64_round(duration).max(1).unsigned_abs()
        };
        self.now_ns = self.now_ns.saturating_add(delta_ns);
        self.spike_remaining_ns = self.spike_remaining_ns.saturating_sub(delta_ns);
    }

    /// Exact unquantized virtual clock in nanoseconds.
    #[inline]
    pub const fn exact_now_ns(&self) -> u64 {
        self.now_ns
    }
}

impl ClockSource for NoisyVmClock {
    #[inline]
    fn now_ns(&mut self) -> Result<u64, ClockError> {
        let res = self.profile.resolution_ns;
        quantize(self.now_ns, res)
    }

    #[inline]
    fn resolution_ns(&self) -> u64 {
        self.profile.resolution_ns
    }

    #[inline]
    fn name(&self) -> &'static str {
        "noisy-vm-clock"
    }
}
