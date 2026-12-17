//! Syscall Authority Sets & Sound Sans-IO / Sandbox Effect Algebra (`blaze-ty::syscall_ty`).
//!
//! Tracks the 8 kernel authority domains a Blaze function may exercise as an exact 8-bit bitset
//! ([`SyscallSet`]), split cleanly into two tiers:
//!
//! - **Tail-resumptive (`TAIL_RESUMPTIVE`, bits `0..=3`)**: bounded, non-blocking kernel queries
//!   (`CLOCK`, `RNG`, `VM`, `STAT`) that never imply [`EffectSet::SUSPEND`] and lower directly as
//!   [`LoweringMode::PlainFn`].
//! - **Suspending (`SUSPENDING`, bits `4..=7`)**: I/O, process, and synchronization authority
//!   (`FS`, `NET`, `PROC`, `SYNC`) that implies [`EffectSet::SUSPEND`] and lowers through
//!   `blaze-machine` as [`LoweringMode::MachineCoroutine`].
//!
//! Policy checking ([`check_syscall_policy`]) enforces `required ⊆ allowed` at call sites and
//! sandbox boundaries, `#![blaze::sans_io]` checking ([`check_sans_io`]) proves a pure state
//! core exercises zero kernel authority and neither blocks nor suspends, and async-signal-safety
//! checking ([`check_async_signal_safe`]) enforces that signal handlers and post-`fork()`
//! `pre_exec` hooks never allocate, block, suspend, or step outside
//! [`SyscallSet::ASYNC_SIGNAL_SAFE`].

#![blaze::sans_io]

use core::fmt;

use crate::effect_ty::{EffectSet, LoweringMode};

/// 8-bit exact bitset of kernel authority domains exercised by a function or permitted by a policy.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct SyscallSet(u8);

impl SyscallSet {
    /// No kernel authority: pure computation with zero syscalls.
    pub const EMPTY: SyscallSet = SyscallSet(0);

    /// Wall/monotonic clock queries (`clock_gettime`, vDSO). Tail-resumptive.
    pub const CLOCK: SyscallSet = SyscallSet(1 << 0);
    /// Cryptographic entropy queries (`getrandom`). Tail-resumptive.
    pub const RNG: SyscallSet = SyscallSet(1 << 1);
    /// Virtual memory management (`mmap`, `munmap`, `mprotect`, `madvise`). Tail-resumptive.
    pub const VM: SyscallSet = SyscallSet(1 << 2);
    /// Metadata and host/process topology (`fstatat`, `statx`, `getpid`). Tail-resumptive.
    pub const STAT: SyscallSet = SyscallSet(1 << 3);

    /// Filesystem I/O (`openat`, `read`, `write`, `fsync`, `renameat`, `unlinkat`, `getdents64`, `flock`). Suspending.
    pub const FS: SyscallSet = SyscallSet(1 << 4);
    /// Network I/O (`socket`, `bind`, `listen`, `accept4`, `connect`, `sendto`, `recvfrom`). Suspending.
    pub const NET: SyscallSet = SyscallSet(1 << 5);
    /// Process lifecycle (`clone3`, `posix_spawn`, `waitid`, `kill`, `execve`). Suspending.
    pub const PROC: SyscallSet = SyscallSet(1 << 6);
    /// Thread synchronization and timers (`futex`, `ulock`, `sched_yield`, timers). Suspending.
    pub const SYNC: SyscallSet = SyscallSet(1 << 7);

    /// All tail-resumptive domains (bits `0..=3`): no `SUSPEND`, lowers as [`LoweringMode::PlainFn`].
    pub const TAIL_RESUMPTIVE: SyscallSet = SyscallSet(0b0000_1111);
    /// All suspending domains (bits `4..=7`): implies [`EffectSet::SUSPEND`], lowers as
    /// [`LoweringMode::MachineCoroutine`].
    pub const SUSPENDING: SyscallSet = SyscallSet(0b1111_0000);
    /// Every kernel authority domain (bits `0..=7`).
    pub const ALL: SyscallSet = SyscallSet(0b1111_1111);
    /// Kernel authority domains guaranteed async-signal-safe (safe inside POSIX signal handlers
    /// and post-`fork()` / `pre_exec` hooks before `execve`).
    ///
    /// Every bit of [`SyscallSet`] represents a coarse higher-level kernel authority domain
    /// (`CLOCK`, `RNG`, `VM`, `STAT`, `FS`, `NET`, `PROC`, `SYNC`) rather than individual raw
    /// POSIX async-signal-safe primitives (`_exit`, `dup2`, `close`, `write`), and the suspending
    /// domains (`FS`, `NET`, `PROC`, `SYNC`) additionally imply [`EffectSet::SUSPEND`] and cover
    /// non-signal-safe operations (`flock`, `getdents64`, `posix_spawn`, `futex`/`ulock`).
    /// Consequently, no coarse [`SyscallSet`] domain is permitted inside an async-signal-safe
    /// context (`SyscallSet::EMPTY`); only pure computation and audited raw async-signal-safe
    /// primitives carrying `SyscallSet::EMPTY` pass.
    pub const ASYNC_SIGNAL_SAFE: SyscallSet = SyscallSet::EMPTY;

    /// Constructs a [`SyscallSet`] from its raw 8-bit mask.
    #[inline]
    pub const fn from_bits(bits: u8) -> SyscallSet {
        SyscallSet(bits)
    }

    /// Returns the raw 8-bit authority mask.
    #[inline]
    pub const fn bits(self) -> u8 {
        self.0
    }

    /// Returns `true` iff no syscall domains are set.
    #[inline]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// Returns `true` iff every bit of `flag` is present in `self`.
    #[inline]
    pub const fn contains(self, flag: SyscallSet) -> bool {
        (self.0 & flag.0) == flag.0
    }

    /// Set union (`self ∪ other`).
    #[inline]
    pub const fn union(self, other: SyscallSet) -> SyscallSet {
        SyscallSet(self.0 | other.0)
    }

    /// Set intersection (`self ∩ other`).
    #[inline]
    pub const fn intersection(self, other: SyscallSet) -> SyscallSet {
        SyscallSet(self.0 & other.0)
    }

    /// Set difference (`self \ other`): bits in `self` not in `other`.
    #[inline]
    pub const fn difference(self, other: SyscallSet) -> SyscallSet {
        SyscallSet(self.0 & !other.0)
    }

    /// Subtyping check (`self ⊆ allowed`): `self` exercises no authority outside `allowed`.
    #[inline]
    pub const fn is_subset_of(self, allowed: SyscallSet) -> bool {
        (self.0 & !allowed.0) == 0
    }

    /// Parses one syscall domain keyword in either bare (`"fs"`) or prefixed (`"sys::fs"`) form.
    pub fn from_word(word: &str) -> Option<SyscallSet> {
        match word {
            "sys::clock" | "clock" => Some(Self::CLOCK),
            "sys::rng" | "rng" => Some(Self::RNG),
            "sys::vm" | "vm" => Some(Self::VM),
            "sys::stat" | "stat" => Some(Self::STAT),
            "sys::fs" | "fs" => Some(Self::FS),
            "sys::net" | "net" => Some(Self::NET),
            "sys::proc" | "proc" => Some(Self::PROC),
            "sys::sync" | "sync" => Some(Self::SYNC),
            _ => None,
        }
    }

    /// Returns `true` iff any suspending domain (`FS`, `NET`, `PROC`, `SYNC`) is present.
    #[inline]
    pub const fn requires_suspend(self) -> bool {
        (self.0 & Self::SUSPENDING.0) != 0
    }

    /// Returns the effect set implied by `self`: [`EffectSet::SUSPEND`] if
    /// [`Self::requires_suspend`] holds, otherwise [`EffectSet::PURE`].
    #[inline]
    pub const fn implied_effects(self) -> EffectSet {
        if self.requires_suspend() { EffectSet::SUSPEND } else { EffectSet::PURE }
    }

    /// Selects [`LoweringMode::MachineCoroutine`] when `self` requires suspension and
    /// [`LoweringMode::PlainFn`] when all domains in `self` are tail-resumptive (or empty).
    #[inline]
    pub const fn lowering_mode(self) -> LoweringMode {
        LoweringMode::for_effects(self.implied_effects())
    }

    // Imported signatures can carry capability effects without a syscall summary.
    const fn with_effect_authority(mut self, effects: EffectSet) -> Self {
        if effects.contains(EffectSet::FS) {
            self = self.union(Self::FS);
        }
        if effects.contains(EffectSet::NET) {
            self = self.union(Self::NET);
        }
        self
    }

    /// Returns `true` iff a function with `effects` and `syscalls` satisfies `#![blaze::sans_io]`:
    /// zero syscall authority, no blocking, and no suspension.
    #[inline]
    pub const fn is_sans_io_clean(effects: EffectSet, syscalls: SyscallSet) -> bool {
        syscalls.with_effect_authority(effects).is_empty()
            && !effects.contains(EffectSet::BLOCK)
            && !effects.contains(EffectSet::SUSPEND)
    }

    /// Returns `true` iff a function with `effects` and `syscalls` is async-signal-safe:
    /// only pure computation, panic or divergence, and all syscalls within
    /// [`Self::ASYNC_SIGNAL_SAFE`].
    #[inline]
    pub const fn is_async_signal_safe(effects: EffectSet, syscalls: SyscallSet) -> bool {
        matches!(check_async_signal_safe(effects, syscalls), Ok(()))
    }
}

/// Ordered `(domain, canonical_name)` table used by [`fmt::Display`].
const DOMAIN_NAMES: [(SyscallSet, &str); 8] = [
    (SyscallSet::CLOCK, "clock"),
    (SyscallSet::RNG, "rng"),
    (SyscallSet::VM, "vm"),
    (SyscallSet::STAT, "stat"),
    (SyscallSet::FS, "fs"),
    (SyscallSet::NET, "net"),
    (SyscallSet::PROC, "proc"),
    (SyscallSet::SYNC, "sync"),
];

impl fmt::Display for SyscallSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("sys(")?;
        let mut first = true;
        for &(domain, name) in &DOMAIN_NAMES {
            if self.contains(domain) {
                if !first {
                    f.write_str(", ")?;
                }
                f.write_str(name)?;
                first = false;
            }
        }
        f.write_str(")")
    }
}

/// Returns `true` iff `(effects, syscalls)` is clean under `#![blaze::sans_io]`.
#[inline]
pub const fn is_sans_io_clean(effects: EffectSet, syscalls: SyscallSet) -> bool {
    SyscallSet::is_sans_io_clean(effects, syscalls)
}

/// Errors produced by syscall policy checks and `#![blaze::sans_io]` enforcement.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SyscallPolicyError {
    /// Required kernel authority domains exceed what the caller or sandbox policy permits.
    SyscallExceedsPolicy { required: SyscallSet, allowed: SyscallSet },
    /// A `#![blaze::sans_io]` item performs syscalls, blocks, or suspends.
    SansIoViolation { effects: EffectSet, syscalls: SyscallSet },
}

impl fmt::Display for SyscallPolicyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            SyscallPolicyError::SyscallExceedsPolicy { required, allowed } => {
                let excess = required.difference(allowed);
                write!(
                    f,
                    "syscall authority {required} exceeds allowed policy {allowed} (disallowed: {excess})"
                )
            }
            SyscallPolicyError::SansIoViolation { effects, syscalls } => {
                write!(
                    f,
                    "sans-io violation: item requires effects '{effects}' and syscalls '{syscalls}'"
                )
            }
        }
    }
}

impl core::error::Error for SyscallPolicyError {}

/// Checks that every kernel authority domain in `required` is permitted by `allowed`.
#[inline]
pub const fn check_syscall_policy(required: SyscallSet, allowed: SyscallSet) -> Result<(), SyscallPolicyError> {
    if required.is_subset_of(allowed) {
        Ok(())
    } else {
        Err(SyscallPolicyError::SyscallExceedsPolicy { required, allowed })
    }
}

/// Enforces `#![blaze::sans_io]`: rejects any syscall authority, `EffectSet::BLOCK`, or
/// `EffectSet::SUSPEND`.
#[inline]
pub const fn check_sans_io(effects: EffectSet, syscalls: SyscallSet) -> Result<(), SyscallPolicyError> {
    if SyscallSet::is_sans_io_clean(effects, syscalls) {
        Ok(())
    } else {
        Err(SyscallPolicyError::SansIoViolation { effects, syscalls })
    }
}

/// Returns `true` iff `(effects, syscalls)` is async-signal-safe (valid inside POSIX signal
/// handlers and post-`fork()` `pre_exec` hooks).
#[inline]
pub const fn is_async_signal_safe(effects: EffectSet, syscalls: SyscallSet) -> bool {
    SyscallSet::is_async_signal_safe(effects, syscalls)
}

/// Errors produced by async-signal-safety / `pre_exec` effect and syscall checks.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AsyncSignalSafetyError {
    /// Body may allocate (`EffectSet::ALLOC`), which can deadlock on allocator locks inside a
    /// signal handler or post-`fork()` `pre_exec` hook.
    AllocNotSignalSafe,
    /// Body may block (`EffectSet::BLOCK`), which can deadlock on mutex/futex locks held by
    /// another thread across `fork()` or interrupted by a signal.
    BlockNotSignalSafe,
    /// Body may suspend (`EffectSet::SUSPEND`), which requires a runtime coroutine driver
    /// unavailable in a signal handler or post-`fork()` `pre_exec` hook.
    SuspendNotSignalSafe,
    /// Body exercises kernel syscall authority outside [`SyscallSet::ASYNC_SIGNAL_SAFE`].
    DisallowedSyscalls { disallowed: SyscallSet },
    /// Shared state and device execution lack a signal-safe guarantee.
    DisallowedEffects { disallowed: EffectSet },
}

impl fmt::Display for AsyncSignalSafetyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            AsyncSignalSafetyError::AllocNotSignalSafe => f.write_str(
                "async-signal-safety violation: `alloc` may deadlock on allocator locks inside a signal handler or `pre_exec` hook",
            ),
            AsyncSignalSafetyError::BlockNotSignalSafe => f.write_str(
                "async-signal-safety violation: `block` may deadlock on locks held across `fork()` or interrupted by a signal",
            ),
            AsyncSignalSafetyError::SuspendNotSignalSafe => f.write_str(
                "async-signal-safety violation: `suspend` requires a runtime coroutine driver unavailable in a signal handler or `pre_exec` hook",
            ),
            AsyncSignalSafetyError::DisallowedEffects { disallowed } => write!(
                f, "async-signal-safety violation: effects {disallowed} lack a signal-safe guarantee"
            ),
            AsyncSignalSafetyError::DisallowedSyscalls { disallowed } => write!(
                f,
                "async-signal-safety violation: syscall authority {disallowed} is outside async-signal-safe policy {}",
                SyscallSet::ASYNC_SIGNAL_SAFE
            ),
        }
    }
}

impl core::error::Error for AsyncSignalSafetyError {}

/// Enforces async-signal-safety for signal handlers and post-`fork()` `pre_exec` hooks:
///
/// - Rejects [`EffectSet::ALLOC`] (allocator locks deadlock across `fork()` / signal entry).
/// - Rejects [`EffectSet::BLOCK`] and [`EffectSet::SUSPEND`] (blocking/mutex locks and runtime
///   coroutine suspension deadlock across `fork()` / signal entry).
/// - Rejects syscall authority including filesystem and network effects, shared state,
///   and device or convergent operations.
#[inline]
pub const fn check_async_signal_safe(
    effects: EffectSet,
    syscalls: SyscallSet,
) -> Result<(), AsyncSignalSafetyError> {
    if effects.contains(EffectSet::ALLOC) {
        return Err(AsyncSignalSafetyError::AllocNotSignalSafe);
    }
    if effects.contains(EffectSet::BLOCK) {
        return Err(AsyncSignalSafetyError::BlockNotSignalSafe);
    }
    if effects.contains(EffectSet::SUSPEND) {
        return Err(AsyncSignalSafetyError::SuspendNotSignalSafe);
    }
    let disallowed = syscalls.with_effect_authority(effects).difference(SyscallSet::ASYNC_SIGNAL_SAFE);
    if !disallowed.is_empty() {
        return Err(AsyncSignalSafetyError::DisallowedSyscalls { disallowed });
    }
    let disallowed = effects.difference(EffectSet::PANIC.union(EffectSet::DIVERGE));
    if !disallowed.is_pure() {
        return Err(AsyncSignalSafetyError::DisallowedEffects { disallowed });
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{
        AsyncSignalSafetyError, EffectSet, SyscallSet, check_async_signal_safe, check_sans_io, is_async_signal_safe,
    };

    const ALL_DOMAINS: [SyscallSet; 8] = [
        SyscallSet::CLOCK,
        SyscallSet::RNG,
        SyscallSet::VM,
        SyscallSet::STAT,
        SyscallSet::FS,
        SyscallSet::NET,
        SyscallSet::PROC,
        SyscallSet::SYNC,
    ];

    #[test]
    fn async_signal_safe_mask_excludes_all_coarse_domains() {
        assert_eq!(SyscallSet::ASYNC_SIGNAL_SAFE, SyscallSet::EMPTY);
        assert!(SyscallSet::ASYNC_SIGNAL_SAFE.is_subset_of(SyscallSet::TAIL_RESUMPTIVE));
        assert!(!SyscallSet::ASYNC_SIGNAL_SAFE.requires_suspend());
    }

    #[test]
    fn check_async_signal_safe_accepts_pure_panicking_and_diverging_bodies() {
        let allowed_effects = [
            EffectSet::PURE,
            EffectSet::PANIC,
            EffectSet::DIVERGE,
            EffectSet::PANIC.union(EffectSet::DIVERGE),
        ];
        for effects in allowed_effects {
            assert!(is_async_signal_safe(effects, SyscallSet::EMPTY));
            assert!(SyscallSet::is_async_signal_safe(effects, SyscallSet::ASYNC_SIGNAL_SAFE));
            assert_eq!(check_async_signal_safe(effects, SyscallSet::EMPTY), Ok(()));
            assert_eq!(check_async_signal_safe(effects, SyscallSet::ASYNC_SIGNAL_SAFE), Ok(()));
        }
    }

    #[test]
    fn check_async_signal_safe_rejects_alloc_block_suspend_and_disallowed_syscalls() {
        // ALLOC is rejected alone and alongside pure/panicking/diverging effects.
        for effects in [
            EffectSet::ALLOC,
            EffectSet::ALLOC.union(EffectSet::PANIC),
            EffectSet::ALLOC.union(EffectSet::DIVERGE),
            EffectSet::ALLOC.union(EffectSet::BLOCK),
            EffectSet::HOST_ALL,
        ] {
            assert!(!is_async_signal_safe(effects, SyscallSet::EMPTY));
            assert_eq!(
                check_async_signal_safe(effects, SyscallSet::EMPTY),
                Err(AsyncSignalSafetyError::AllocNotSignalSafe)
            );
        }

        // BLOCK is rejected when ALLOC is absent.
        for effects in [
            EffectSet::BLOCK,
            EffectSet::BLOCK.union(EffectSet::PANIC),
            EffectSet::BLOCK.union(EffectSet::DIVERGE),
            EffectSet::BLOCK.union(EffectSet::SUSPEND),
        ] {
            assert!(!is_async_signal_safe(effects, SyscallSet::EMPTY));
            assert_eq!(
                check_async_signal_safe(effects, SyscallSet::EMPTY),
                Err(AsyncSignalSafetyError::BlockNotSignalSafe)
            );
        }

        // SUSPEND is rejected when ALLOC and BLOCK are absent.
        for effects in [
            EffectSet::SUSPEND,
            EffectSet::SUSPEND.union(EffectSet::PANIC),
            EffectSet::SUSPEND.union(EffectSet::DIVERGE),
        ] {
            assert!(!is_async_signal_safe(effects, SyscallSet::EMPTY));
            assert_eq!(
                check_async_signal_safe(effects, SyscallSet::EMPTY),
                Err(AsyncSignalSafetyError::SuspendNotSignalSafe)
            );
        }

        // Every coarse syscall domain and composite mask outside ASYNC_SIGNAL_SAFE is rejected
        // with the exact disallowed bitset.
        for domain in ALL_DOMAINS {
            let expected = domain.difference(SyscallSet::ASYNC_SIGNAL_SAFE);
            assert!(!expected.is_empty());
            assert!(!is_async_signal_safe(EffectSet::PURE, domain));
            assert_eq!(
                check_async_signal_safe(EffectSet::PURE, domain),
                Err(AsyncSignalSafetyError::DisallowedSyscalls { disallowed: expected })
            );
        }
        for mask in [
            SyscallSet::TAIL_RESUMPTIVE,
            SyscallSet::SUSPENDING,
            SyscallSet::FS.union(SyscallSet::PROC),
            SyscallSet::ALL,
        ] {
            let expected = mask.difference(SyscallSet::ASYNC_SIGNAL_SAFE);
            assert_eq!(
                check_async_signal_safe(EffectSet::DIVERGE, mask),
                Err(AsyncSignalSafetyError::DisallowedSyscalls { disallowed: expected })
            );
        }
    }

    #[test]
    fn effect_authority_survives_empty_syscall_summary() {
        for (effects, disallowed) in [
            (EffectSet::FS, SyscallSet::FS),
            (EffectSet::NET, SyscallSet::NET),
            (EffectSet::FS.union(EffectSet::NET), SyscallSet::FS.union(SyscallSet::NET)),
        ] {
            assert!(check_sans_io(effects, SyscallSet::EMPTY).is_err());
            assert_eq!(
                check_async_signal_safe(effects, SyscallSet::EMPTY),
                Err(AsyncSignalSafetyError::DisallowedSyscalls { disallowed })
            );
        }
    }

    #[test]
    fn check_async_signal_safe_exhaustive_oracle_over_all_effects_and_syscalls() {
        for eff_bits in 0u16..=EffectSet::ALL_HOST_AND_DEVICE.bits() {
            let effects = EffectSet::from_bits(eff_bits);
            for sys_bits in 0u8..=u8::MAX {
                let syscalls = SyscallSet::from_bits(sys_bits);
                let expected_ok = effects.is_subset_of(EffectSet::PANIC.union(EffectSet::DIVERGE))
                    && syscalls.is_subset_of(SyscallSet::ASYNC_SIGNAL_SAFE);
                assert_eq!(is_async_signal_safe(effects, syscalls), expected_ok);
                assert_eq!(check_async_signal_safe(effects, syscalls).is_ok(), expected_ok);
            }
        }
    }

    #[test]
    fn async_signal_safety_error_display_names_the_violation() {
        let mut buf = blaze_own::FixedString::<128>::new();

        let cases = [
            (AsyncSignalSafetyError::AllocNotSignalSafe, "alloc"),
            (AsyncSignalSafetyError::BlockNotSignalSafe, "block"),
            (AsyncSignalSafetyError::SuspendNotSignalSafe, "suspend"),
            (
                AsyncSignalSafetyError::DisallowedSyscalls { disallowed: SyscallSet::FS.union(SyscallSet::PROC) },
                "fs, proc",
            ),
        ];
        for (err, needle) in cases {
            buf.clear();
            let write_res = core::fmt::write(&mut buf, format_args!("{err}"));
            assert!(write_res.is_ok());
            assert!(buf.as_str().contains("async-signal-safety"));
            assert!(buf.as_str().contains(needle));
        }
    }
}
