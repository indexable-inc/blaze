//! Proof-Carrying Native Serverless Isolation Gate (`blaze_lir::tenant_cert`).
//!
//! Produces and verifies a content-addressed BLAKE3 [`TenantCert`] proving that a compiled
//! AArch64/native serverless state machine satisfies all 8 isolation & Spectre-hardening
//! invariants before a host `mmap`s a single byte of machine code:
//!
//! 1. `forbid_unsafe`: zero `unsafe` blocks/fns/impls and zero inline `asm!` / raw provenance casts.
//! 2. `sans_io`: `SyscallSet::EMPTY` (`syscall_mask == 0`) and zero `extern` FFI imports.
//! 3. `no_global_alloc`: allocation strictly through explicit `Alloc<'_>`.
//! 4. `fuel_metered`: graph-theoretically proven by [`verify_fuel_coverage`] — entry block `0`
//!    and EVERY cycle in the reachable CFG visit a non-underflowing fuel-decrement guard.
//! 5. `bounded_state`: `state_bytes <= max_state_bytes`, zero `Op::SlotAddr` / raw pointers /
//!    ephemeral `Handle<'io, K>` live across `Op::Suspend`, and unique deterministic
//!    [`crate::coroutine::SuspendPointId`] stamps.
//! 6. `slh_hardened`: compile-time Speculative Load Hardening (`csel + csdb` bounds-clamping
//!    via `Op::Select` with `Flags::UNPREDICTABLE`) on every dynamic non-BCE-proved load,
//!    verified by [`verify_slh_coverage`].
//! 7. `no_raw_timers`: forbids `asm!` / `cntvct_el0` / `rdtsc` / ambient cycle-counter intrinsics
//!    and ambient clocks in tenant code.
//! 8. `no_shared_threads`: forbids raw OS threads, shared-memory atomics (`AtomicLoad`,
//!    `AtomicStore`, `AtomicRmw`, `Cmpxchg`, `Fence`), and `TlsAddr` — eliminating synthetic
//!    `SharedArrayBuffer`-style counter-thread clocks.
//!
//! Every proof type ([`FuelProof`], [`SlhProof`], [`VerifiedTenantCert`]) has private fields
//! (rule 74 `verify-once`) so downstream loaders take the proof by type and never re-verify.

use core::{alloc::Allocator, fmt};

use blaze_ids::{ContentId, Hasher};
use blaze_own::{Alloc, AllocFailure, Erased, cap};
use crate::{GuardedVec, guard_vec};

use crate::{
    Block, Flags, Func, IntCond, Op, Ty, Value, View,
    arith::{iconst_value, wide_value},
    cfg::CfgAnalysis,
    coroutine::{StateLayout, canonical_view_digest},
    coroutine_machine::{DurableViolation, check_durable_frame_for_fn},
    func::{NONE, RefKind},
    simplify::dce::{ValFixup, copy_remapped_with_fixups},
    verify::{self, VerifyError},
};

/// Magic prefix of a canonical encoded [`TenantCert`] (`"BLZTCERT"`).
pub const CERT_MAGIC: [u8; 8] = *b"BLZTCERT";
/// Wire format version of [`TenantCert`].
pub const CERT_VERSION: u32 = 2;
const CERT_DIGEST_DOMAIN: &str = "blaze serverless tenant cert v2";
/// Exact canonical wire size of an encoded [`TenantCert`] in bytes.
///
/// Layout (all integers little-endian):
/// - `0..8`:   magic `"BLZTCERT"`
/// - `8..12`:  version `u32`
/// - `12..44`: `item_id` (`[u8; 32]`)
/// - `44..76`: `code_digest` (`[u8; 32]`)
/// - `76..108`: `schema_digest` (`[u8; 32]`)
/// - `108..140`: `policy_digest` (`[u8; 32]`)
/// - `140..144`: `state_bytes` (`u32`)
/// - `144..148`: `max_state_bytes` (`u32`)
/// - `148..152`: `suspend_points` (`u32`)
/// - `152..156`: `fuel_guard_blocks` (`u32`)
/// - `156..160`: `slh_guarded_loads` (`u32`)
/// - `160..168`: `min_fuel_charge` (`u64`)
/// - `168..170`: `invariant_flags` (`u16`)
/// - `170`:      `spectre_policy` (`u8`: `0 = Off`, `1 = Slh`, `2 = Strict`)
/// - `171`:      reserved (`u8`, must be `0`)
/// - `172..204`: `cert_digest` (`[u8; 32]`, BLAKE3 over bytes `0..172`)
pub const CERT_WIRE_BYTES: usize = 204;

/// Opt-in 3-tier compile-time Spectre hardening policy (`Off` default = 0% overhead on normal builds).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default, Debug)]
#[repr(u8)]
pub enum SpectrePolicy {
    /// Zero Spectre instrumentation — 100% bit-for-bit untouched on normal builds.
    #[default]
    Off = 0,
    /// Spectre v1 + v2: branchless index clamping (`select(idx < len, idx, 0)` -> AArch64
    /// `csel + csdb`) on non-BCE-proved dynamic loads, `BTI c` landing pads on indirect targets,
    /// and `SB` on tenant entry.
    Slh = 1,
    /// Spectre v1 + v2 + v4 + timing defense: everything in [`SpectrePolicy::Slh`], plus
    /// `MSR SSBS, #0/#1` hardware Speculative Store Bypass mitigation on tenant entry/exit,
    /// zero raw timers, and zero shared-memory atomics/threads.
    Strict = 2,
}

impl SpectrePolicy {
    const fn to_byte(self) -> u8 {
        match self {
            Self::Off => 0,
            Self::Slh => 1,
            Self::Strict => 2,
        }
    }

    pub const fn from_byte(b: u8) -> Option<Self> {
        match b {
            0 => Some(Self::Off),
            1 => Some(Self::Slh),
            2 => Some(Self::Strict),
            3..=u8::MAX => None,
        }
    }

    #[inline]
    pub const fn requires_slh(self) -> bool {
        matches!(self, Self::Slh | Self::Strict)
    }

    #[inline]
    pub const fn requires_ssbs(self) -> bool {
        matches!(self, Self::Strict)
    }
}

/// Summary returned by [`harden_spectre`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SpectreReport {
    pub policy: SpectrePolicy,
    pub index_clamps_inserted: u32,
    pub ptr_clamps_inserted: u32,
    pub already_hardened: u32,
    pub static_or_bce_loads: u32,
}

impl SpectreReport {
    pub const OFF: Self = Self {
        policy: SpectrePolicy::Off,
        index_clamps_inserted: 0,
        ptr_clamps_inserted: 0,
        already_hardened: 0,
        static_or_bce_loads: 0,
    };
}

/// Bitmask flags for the 8 certified invariants inside [`TenantCert::invariant_flags`].
pub const CERT_FLAG_FORBID_UNSAFE: u16 = 1 << 0;
pub const CERT_FLAG_SANS_IO: u16 = 1 << 1;
pub const CERT_FLAG_NO_GLOBAL_ALLOC: u16 = 1 << 2;
pub const CERT_FLAG_FUEL_METERED: u16 = 1 << 3;
pub const CERT_FLAG_BOUNDED_STATE: u16 = 1 << 4;
pub const CERT_FLAG_SLH_HARDENED: u16 = 1 << 5;
pub const CERT_FLAG_NO_RAW_TIMERS: u16 = 1 << 6;
pub const CERT_FLAG_NO_SHARED_THREADS: u16 = 1 << 7;
/// Mask of all 8 required Proof-Carrying Native Serverless invariants.
pub const CERT_FLAGS_ALL: u16 = CERT_FLAG_FORBID_UNSAFE
    | CERT_FLAG_SANS_IO
    | CERT_FLAG_NO_GLOBAL_ALLOC
    | CERT_FLAG_FUEL_METERED
    | CERT_FLAG_BOUNDED_STATE
    | CERT_FLAG_SLH_HARDENED
    | CERT_FLAG_NO_RAW_TIMERS
    | CERT_FLAG_NO_SHARED_THREADS;

/// Policy bounds enforced by [`TenantProofCheck::certify`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct TenantPolicy {
    /// Hard ceiling on suspended `.do` state size in bytes.
    pub max_state_bytes: u32,
    /// Minimum fuel cost required at every fuel guard site (`>= 1`).
    pub min_fuel_charge: u64,
    /// Whether cooperative yield-and-refill hooks are permitted in fuel guards (vs trap-only).
    pub allow_yield_hook: bool,
    /// Opt-in 3-tier Spectre hardening level (`Off`, `Slh`, `Strict`).
    pub spectre: SpectrePolicy,
    /// Whether raw timers (`asm!`/cycle counters/ambient clocks) are forbidden.
    pub forbid_raw_timers: bool,
    /// Whether shared threads & shared-memory atomics are forbidden.
    pub forbid_shared_threads: bool,
}

impl TenantPolicy {
    /// Strict production serverless tenant policy: all 8 invariants + [`SpectrePolicy::Strict`].
    pub const fn strict(max_state_bytes: u32) -> Self {
        Self {
            max_state_bytes,
            min_fuel_charge: 1,
            allow_yield_hook: true,
            spectre: SpectrePolicy::Strict,
            forbid_raw_timers: true,
            forbid_shared_threads: true,
        }
    }

    /// SLH serverless tenant policy: all 8 invariants + [`SpectrePolicy::Slh`] (`csel+csdb` + `BTI c` + `SB`).
    pub const fn slh(max_state_bytes: u32) -> Self {
        Self {
            max_state_bytes,
            min_fuel_charge: 1,
            allow_yield_hook: true,
            spectre: SpectrePolicy::Slh,
            forbid_raw_timers: true,
            forbid_shared_threads: true,
        }
    }

    /// Deterministic BLAKE3 digest of this policy.
    pub fn digest(&self) -> ContentId {
        let mut h = Hasher::new("blaze serverless tenant policy v1");
        h.update(&self.max_state_bytes.to_le_bytes());
        h.update(&self.min_fuel_charge.to_le_bytes());
        h.update(&[
            u8::from(self.allow_yield_hook),
            self.spectre.to_byte(),
            u8::from(self.forbid_raw_timers),
            u8::from(self.forbid_shared_threads),
        ]);
        h.finish()
    }
}

/// Compiler front-end attestation facts combined with LIR-level proofs inside [`TenantProofCheck`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct TenantAttestation {
    /// Item-relative canonical function identity (never a machine path or address; rule 21).
    pub item_id: ContentId,
    /// Content-addressed schema digest of the machine's durable state & transcript codec.
    pub schema_digest: ContentId,
    /// `#![forbid(unsafe_code)]` verified across the tenant crate closure (zero `unsafe`).
    pub forbid_unsafe: bool,
    /// `#![blaze::sans_io]` verified across the tenant crate closure.
    pub sans_io: bool,
    /// Bitmask of reachable OS syscalls (`0` == `SyscallSet::EMPTY`).
    pub syscall_mask: u64,
    /// Count of `extern` FFI imports in the tenant closure (must be `0`).
    pub extern_ffi_imports: u32,
    /// `#![deny(blaze::implicit_allocator)]` verified (allocation strictly via explicit `Alloc<'_>`).
    pub no_global_alloc: bool,
    /// Number of ephemeral `Handle<'io, K>` values crossing an `Op::Suspend` (must be `0`).
    pub ephemeral_handles_across_suspend: u32,
    /// Front-end verified zero ambient clocks / timers in tenant code.
    pub no_ambient_clocks: bool,
    /// Front-end verified zero raw OS thread spawns / shared mutable channels in tenant code.
    pub no_raw_threads: bool,
}

/// Rule-74 proof returned by [`verify_fuel_coverage`] demonstrating that entry block `0` and
/// every directed cycle in the reachable CFG pass through a non-underflowing fuel-decrement guard.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FuelProof {
    func_digest: ContentId,
    guard_blocks: u32,
    min_charge: u64,
    uses_yield_hook: bool,
}

impl FuelProof {
    #[inline]
    pub const fn func_digest(self) -> ContentId {
        self.func_digest
    }

    #[inline]
    pub const fn guard_blocks(self) -> u32 {
        self.guard_blocks
    }

    #[inline]
    pub const fn min_charge(self) -> u64 {
        self.min_charge
    }

    #[inline]
    pub const fn uses_yield_hook(self) -> bool {
        self.uses_yield_hook
    }
}

/// Rule-74 proof returned by [`verify_slh_coverage`] demonstrating that every dynamic
/// non-BCE-proved load in the reachable CFG is guarded by an SLH `Op::Select(Flags::UNPREDICTABLE)`
/// speculative pointer clamp (`csel + csdb`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SlhProof {
    func_digest: ContentId,
    guarded_dynamic_loads: u32,
    static_or_bce_loads: u32,
}

impl SlhProof {
    #[inline]
    pub const fn func_digest(self) -> ContentId {
        self.func_digest
    }

    #[inline]
    pub const fn guarded_dynamic_loads(self) -> u32 {
        self.guarded_dynamic_loads
    }

    #[inline]
    pub const fn static_or_bce_loads(self) -> u32 {
        self.static_or_bce_loads
    }
}

/// Summary returned by [`mark_speculative_load_hardening`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SlhMarkReport {
    pub dynamic_loads_hardened: u32,
    pub already_hardened: u32,
    pub static_or_bce_loads: u32,
}

/// Typed refusal returned by [`TenantProofCheck`], [`verify_fuel_coverage`], and
/// [`verify_slh_coverage`] (rule 3 `no-fallback`, rule 19 `errors-name-the-thing`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TenantViolation {
    /// Function failed base LIR verification.
    InvalidLir(VerifyError),
    /// Function has zero blocks.
    EmptyFunction,
    /// Tenant crate closure permits `unsafe` code.
    UnsafeNotForbidden,
    /// LIR contains forbidden raw-memory/provenance or inline-asm instruction.
    ForbiddenUnsafeOp { inst: u32, op: Op },
    /// Tenant is not `#![blaze::sans_io]` or reaches syscalls / extern FFI.
    NotSansIo { sans_io: bool, syscall_mask: u64, extern_ffi_imports: u32 },
    /// Tenant is not verified `#![deny(blaze::implicit_allocator)]`.
    GlobalAllocAllowed,
    /// Entry block `0` does not begin with a verified fuel-decrement guard.
    MissingEntryFuelGuard,
    /// Reachable CFG contains a directed cycle that bypasses all fuel guards.
    UncoveredCycle { block: u32 },
    /// Fuel guards disagree on which fuel counter pointer they debit.
    InconsistentFuelPointer { block: u32 },
    /// Fuel guard charges less than `policy.min_fuel_charge`.
    InsufficientFuelCharge { actual: u64, required: u64 },
    /// Fuel guard uses a cooperative yield hook when the policy requires trap-only.
    YieldHookDisallowed,
    /// Suspended state exceeds `policy.max_state_bytes`.
    StateSizeExceeded { actual: u32, max: u32 },
    /// Suspended state violates durable frame pointer/slot/stamp invariants.
    DurableFrame(DurableViolation),
    /// Dynamic non-BCE-proved load lacks an SLH `Op::Select(Flags::UNPREDICTABLE)` clamp.
    UnprotectedSpeculativeLoad { inst: u32, ptr_val: u32 },
    /// Tenant uses inline `asm!`, cycle-counter intrinsic, or ambient clock (Spectre timer).
    RawTimerForbidden { inst: Option<u32>, why: &'static str },
    /// Tenant uses raw threads, shared-memory atomics, or TLS (Spectre counter-thread).
    SharedThreadForbidden { inst: Option<u32>, op: Option<Op> },
    /// Function exceeds u32 LIR limits during SLH pass.
    TooLarge,
    /// Scratch storage for a tenant proof could not be allocated.
    Allocation(AllocFailure),
}

impl fmt::Display for TenantViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            TenantViolation::InvalidLir(e) => write!(f, "tenant LIR failed verification: {e}"),
            TenantViolation::EmptyFunction => f.write_str("tenant function has zero blocks"),
            TenantViolation::UnsafeNotForbidden => {
                f.write_str("tenant crate closure does not satisfy forbid_unsafe == true")
            }
            TenantViolation::ForbiddenUnsafeOp { inst, op } => {
                write!(f, "v{inst} (`{}`) is forbidden in safe serverless tenants", op.name())
            }
            TenantViolation::NotSansIo { sans_io, syscall_mask, extern_ffi_imports } => write!(
                f,
                "tenant violates sans_io (sans_io={sans_io}, syscall_mask={syscall_mask:#x}, extern_ffi_imports={extern_ffi_imports})"
            ),
            TenantViolation::GlobalAllocAllowed => {
                f.write_str("tenant crate closure does not satisfy no_global_alloc == true")
            }
            TenantViolation::MissingEntryFuelGuard => {
                f.write_str("entry block0 does not execute a verified fuel-decrement guard")
            }
            TenantViolation::UncoveredCycle { block } => write!(
                f,
                "reachable CFG cycle through block{block} executes without visiting any fuel guard"
            ),
            TenantViolation::InconsistentFuelPointer { block } => {
                write!(f, "fuel guard in block{block} debits a different fuel pointer than entry")
            }
            TenantViolation::InsufficientFuelCharge { actual, required } => write!(
                f,
                "minimum fuel charge {actual} is below policy requirement {required}"
            ),
            TenantViolation::YieldHookDisallowed => {
                f.write_str("fuel guard calls a yield hook, disallowed by trap-only TenantPolicy")
            }
            TenantViolation::StateSizeExceeded { actual, max } => write!(
                f,
                "suspended state size {actual} bytes exceeds TenantPolicy max_state_bytes ({max})"
            ),
            TenantViolation::DurableFrame(e) => write!(f, "durable frame check failed: {e}"),
            TenantViolation::UnprotectedSpeculativeLoad { inst, ptr_val } => write!(
                f,
                "v{inst}: dynamic load from v{ptr_val} lacks Speculative Load Hardening (csel+csdb select unpredictable)"
            ),
            TenantViolation::RawTimerForbidden { inst, why } => match inst {
                Some(i) => write!(f, "v{i}: raw timer/clock forbidden in tenant code ({why})"),
                None => write!(f, "raw timer/clock forbidden in tenant code ({why})"),
            },
            TenantViolation::SharedThreadForbidden { inst, op } => match (inst, op) {
                (Some(i), Some(o)) => write!(
                    f,
                    "v{i} (`{}`): shared-memory atomic/TLS forbidden in tenant code",
                    o.name()
                ),
                (None, None) | (Some(_), None) | (None, Some(_)) => {
                    f.write_str("raw OS threads / shared-memory concurrency forbidden in tenant code")
                }
            },
            TenantViolation::TooLarge => f.write_str("tenant LIR exceeds u32 index limits"),
            TenantViolation::Allocation(error) => write!(f, "tenant proof allocation failed: {error}"),
        }
    }
}

impl core::error::Error for TenantViolation {}

/// Error returned when decoding or verifying serialized [`TenantCert`] bytes before `mmap`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CertDecodeError {
    WrongLength { actual: usize, expected: usize },
    BadMagic,
    UnsupportedVersion { version: u32 },
    NonZeroReservedBytes,
    InvalidSpectrePolicy { raw: u8 },
    DigestMismatch,
    IncompleteInvariants { flags: u16 },
    StateExceedsPolicy { state_bytes: u32, max_state_bytes: u32 },
    ZeroFuelCoverage,
}

impl fmt::Display for CertDecodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            CertDecodeError::WrongLength { actual, expected } => {
                write!(f, "TenantCert wire length is {actual} bytes, expected {expected}")
            }
            CertDecodeError::BadMagic => f.write_str("TenantCert magic header mismatch"),
            CertDecodeError::UnsupportedVersion { version } => {
                write!(f, "unsupported TenantCert version {version}")
            }
            CertDecodeError::NonZeroReservedBytes => {
                f.write_str("non-canonical TenantCert has non-zero reserved padding bytes")
            }
            CertDecodeError::InvalidSpectrePolicy { raw } => {
                write!(f, "unknown SpectrePolicy discriminant {raw} in TenantCert")
            }
            CertDecodeError::DigestMismatch => {
                f.write_str("TenantCert BLAKE3 integrity digest mismatch (tampered certificate)")
            }
            CertDecodeError::IncompleteInvariants { flags } => write!(
                f,
                "TenantCert invariant mask {flags:#06x} does not satisfy all required invariants ({CERT_FLAGS_ALL:#06x})"
            ),
            CertDecodeError::StateExceedsPolicy { state_bytes, max_state_bytes } => write!(
                f,
                "TenantCert state_bytes ({state_bytes}) exceeds max_state_bytes ({max_state_bytes})"
            ),
            CertDecodeError::ZeroFuelCoverage => {
                f.write_str("TenantCert reports zero fuel guard blocks or zero minimum fuel charge")
            }
        }
    }
}

impl core::error::Error for CertDecodeError {}

/// Content-addressed BLAKE3 certificate proving a compiled native AArch64 serverless state
/// machine satisfies all 8 Proof-Carrying Native Serverless invariants.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct TenantCert {
    pub version: u32,
    pub item_id: ContentId,
    pub code_digest: ContentId,
    pub schema_digest: ContentId,
    pub policy_digest: ContentId,
    pub state_bytes: u32,
    pub max_state_bytes: u32,
    pub suspend_points: u32,
    pub fuel_guard_blocks: u32,
    pub slh_guarded_loads: u32,
    pub min_fuel_charge: u64,
    pub invariant_flags: u16,
    pub spectre_policy: SpectrePolicy,
    pub cert_digest: ContentId,
}

impl TenantCert {
    #[inline]
    pub const fn forbid_unsafe(&self) -> bool {
        (self.invariant_flags & CERT_FLAG_FORBID_UNSAFE) != 0
    }

    #[inline]
    pub const fn sans_io(&self) -> bool {
        (self.invariant_flags & CERT_FLAG_SANS_IO) != 0
    }

    #[inline]
    pub const fn no_global_alloc(&self) -> bool {
        (self.invariant_flags & CERT_FLAG_NO_GLOBAL_ALLOC) != 0
    }

    #[inline]
    pub const fn fuel_metered(&self) -> bool {
        (self.invariant_flags & CERT_FLAG_FUEL_METERED) != 0
    }

    #[inline]
    pub const fn bounded_state(&self) -> bool {
        (self.invariant_flags & CERT_FLAG_BOUNDED_STATE) != 0
    }

    #[inline]
    pub const fn slh_hardened(&self) -> bool {
        (self.invariant_flags & CERT_FLAG_SLH_HARDENED) != 0
    }

    #[inline]
    pub const fn no_raw_timers(&self) -> bool {
        (self.invariant_flags & CERT_FLAG_NO_RAW_TIMERS) != 0
    }

    #[inline]
    pub const fn no_shared_threads(&self) -> bool {
        (self.invariant_flags & CERT_FLAG_NO_SHARED_THREADS) != 0
    }

    /// Returns `true` iff all 8 required Proof-Carrying Native Serverless invariants are set.
    #[inline]
    pub const fn all_invariants_hold(&self) -> bool {
        (self.invariant_flags & CERT_FLAGS_ALL) == CERT_FLAGS_ALL
    }

    /// Encodes the certificate header + payload (bytes `0..172`) without the trailing digest.
    fn encode_body(&self) -> [u8; 172] {
        let mut buf = [0u8; 172];
        let fields: [&[u8]; 14] = [
            &CERT_MAGIC,
            &self.version.to_le_bytes(),
            &self.item_id.0,
            &self.code_digest.0,
            &self.schema_digest.0,
            &self.policy_digest.0,
            &self.state_bytes.to_le_bytes(),
            &self.max_state_bytes.to_le_bytes(),
            &self.suspend_points.to_le_bytes(),
            &self.fuel_guard_blocks.to_le_bytes(),
            &self.slh_guarded_loads.to_le_bytes(),
            &self.min_fuel_charge.to_le_bytes(),
            &self.invariant_flags.to_le_bytes(),
            &[self.spectre_policy.to_byte(), 0],
        ];
        for (dst, &byte) in buf.iter_mut().zip(fields.into_iter().flatten()) {
            *dst = byte;
        }
        buf
    }

    /// Computes the canonical BLAKE3 digest over the certificate body.
    pub fn compute_digest(&self) -> ContentId {
        let body = self.encode_body();
        ContentId::of(CERT_DIGEST_DOMAIN, &body)
    }

    /// Encodes this certificate into a fixed 204-byte canonical wire buffer (zero allocation).
    pub fn encode_fixed(&self) -> [u8; CERT_WIRE_BYTES] {
        let body = self.encode_body();
        let mut out = [0u8; CERT_WIRE_BYTES];
        for (dst, &byte) in out.iter_mut().zip(body.iter().chain(&self.cert_digest.0)) {
            *dst = byte;
        }
        out
    }

    /// Appends the canonical 204-byte wire representation into `out`.
    pub fn encode_into(&self, out: &mut cap::Vec<u8>) -> Result<(), AllocFailure>
    using alloc: Alloc<'_> {
        out.try_extend_from_slice(&self.encode_fixed())
    }

    /// Decodes canonical wire bytes and verifies magic, version, padding, BLAKE3 integrity digest,
    /// and all 8 Proof-Carrying invariants, returning a Rule-74 [`VerifiedTenantCert`] proof.
    pub fn decode_and_verify(bytes: &[u8]) -> Result<VerifiedTenantCert, CertDecodeError> {
        if bytes.len() != CERT_WIRE_BYTES {
            return Err(CertDecodeError::WrongLength {
                actual: bytes.len(),
                expected: CERT_WIRE_BYTES,
            });
        }
        if !bytes.starts_with(&CERT_MAGIC) {
            return Err(CertDecodeError::BadMagic);
        }
        let version = u32::from_le_bytes(read_field(bytes, 8)?);
        if version != CERT_VERSION {
            return Err(CertDecodeError::UnsupportedVersion { version });
        }
        let [raw, reserved] = read_field::<2>(bytes, 170)?;
        let Some(spectre_policy) = SpectrePolicy::from_byte(raw) else {
            return Err(CertDecodeError::InvalidSpectrePolicy { raw });
        };
        if reserved != 0 {
            return Err(CertDecodeError::NonZeroReservedBytes);
        }
        let stored_digest = ContentId(read_field(bytes, 172)?);
        let body = bytes.get(..172).ok_or(CertDecodeError::WrongLength {
            actual: bytes.len(),
            expected: CERT_WIRE_BYTES,
        })?;
        let expected_digest = ContentId::of(CERT_DIGEST_DOMAIN, body);
        if stored_digest != expected_digest {
            return Err(CertDecodeError::DigestMismatch);
        }
        let cert = TenantCert {
            version,
            item_id: ContentId(read_field(bytes, 12)?),
            code_digest: ContentId(read_field(bytes, 44)?),
            schema_digest: ContentId(read_field(bytes, 76)?),
            policy_digest: ContentId(read_field(bytes, 108)?),
            state_bytes: u32::from_le_bytes(read_field(bytes, 140)?),
            max_state_bytes: u32::from_le_bytes(read_field(bytes, 144)?),
            suspend_points: u32::from_le_bytes(read_field(bytes, 148)?),
            fuel_guard_blocks: u32::from_le_bytes(read_field(bytes, 152)?),
            slh_guarded_loads: u32::from_le_bytes(read_field(bytes, 156)?),
            min_fuel_charge: u64::from_le_bytes(read_field(bytes, 160)?),
            invariant_flags: u16::from_le_bytes(read_field(bytes, 168)?),
            spectre_policy,
            cert_digest: stored_digest,
        };
        if !cert.all_invariants_hold() {
            return Err(CertDecodeError::IncompleteInvariants { flags: cert.invariant_flags });
        }
        if cert.state_bytes > cert.max_state_bytes {
            return Err(CertDecodeError::StateExceedsPolicy {
                state_bytes: cert.state_bytes,
                max_state_bytes: cert.max_state_bytes,
            });
        }
        if cert.fuel_guard_blocks == 0 || cert.min_fuel_charge == 0 {
            return Err(CertDecodeError::ZeroFuelCoverage);
        }
        Ok(VerifiedTenantCert { cert })
    }
}

/// Rule-74 proof token wrapping a verified [`TenantCert`].
///
/// Only constructible via [`TenantProofCheck::certify`] or [`TenantCert::decode_and_verify`],
/// enabling native AArch64 hosts to require `VerifiedTenantCert` before `mmap`ing a single byte.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct VerifiedTenantCert {
    cert: TenantCert,
}

impl VerifiedTenantCert {
    #[inline]
    pub const fn cert(&self) -> &TenantCert {
        &self.cert
    }

    #[inline]
    pub const fn into_cert(self) -> TenantCert {
        self.cert
    }
}

/// Compiler proof gate that verifies all 8 serverless isolation & Spectre invariants and mints
/// a content-addressed [`VerifiedTenantCert`].
pub struct TenantProofCheck;

impl TenantProofCheck {
    /// Runs every static & graph-theoretic check on `view` + `layout` + `attestation` under
    /// `policy` and returns a content-addressed [`VerifiedTenantCert`] if and only if ALL 8
    /// invariants hold.
    pub fn certify<A: Allocator + Copy>(
        view: View<'_>,
        layout: &StateLayout,
        attestation: TenantAttestation,
        policy: TenantPolicy,
        alloc: A,
    ) -> Result<VerifiedTenantCert, TenantViolation> {
        if view.blocks() == 0 {
            return Err(TenantViolation::EmptyFunction);
        }
        verify::verify_in(view, alloc).map_err(TenantViolation::InvalidLir)?;

        // 1. forbid_unsafe (front-end + zero raw asm / provenance exposure in LIR).
        if !attestation.forbid_unsafe {
            return Err(TenantViolation::UnsafeNotForbidden);
        }
        verify_no_unsafe_ops(&view)?;

        // 2. sans_io (`SyscallSet::EMPTY`, zero extern FFI imports).
        if !attestation.sans_io
            || attestation.syscall_mask != 0
            || attestation.extern_ffi_imports != 0
        {
            return Err(TenantViolation::NotSansIo {
                sans_io: attestation.sans_io,
                syscall_mask: attestation.syscall_mask,
                extern_ffi_imports: attestation.extern_ffi_imports,
            });
        }

        // 3. no_global_alloc (strictly explicit `Alloc<'_>`).
        if !attestation.no_global_alloc {
            return Err(TenantViolation::GlobalAllocAllowed);
        }

        // 4. fuel_metered (graph-theoretic entry + all-cycles proof).
        let fuel_proof = verify_fuel_coverage(view, alloc)?;
        if fuel_proof.min_charge() < policy.min_fuel_charge {
            return Err(TenantViolation::InsufficientFuelCharge {
                actual: fuel_proof.min_charge(),
                required: policy.min_fuel_charge,
            });
        }
        if fuel_proof.uses_yield_hook() && !policy.allow_yield_hook {
            return Err(TenantViolation::YieldHookDisallowed);
        }

        // 5. bounded_state (`state_bytes <= max_state_bytes` + durable zero-pointer frame proof).
        let arena = Erased::new(alloc);
        let frame_proof = check_durable_frame_for_fn(
            layout,
            attestation.item_id,
            attestation.ephemeral_handles_across_suspend,
            arena.handle(),
        )
        .map_err(TenantViolation::DurableFrame)?;
        if frame_proof.state_bytes() > policy.max_state_bytes {
            return Err(TenantViolation::StateSizeExceeded {
                actual: frame_proof.state_bytes(),
                max: policy.max_state_bytes,
            });
        }

        // 6. slh_hardened (compile-time Speculative Load Hardening on dynamic loads).
        let slh_proof = verify_slh_coverage(view, alloc)?;

        // 7. no_raw_timers (forbids asm!/cntvct_el0/rdtsc/ambient clocks).
        if !attestation.no_ambient_clocks {
            return Err(TenantViolation::RawTimerForbidden {
                inst: None,
                why: "ambient clock access present in tenant closure",
            });
        }
        check_timer_ops(&view)?;

        // 8. no_shared_threads (forbids raw OS threads, shared-memory atomics, and TLS).
        if !attestation.no_raw_threads {
            return Err(TenantViolation::SharedThreadForbidden { inst: None, op: None });
        }
        check_thread_ops(&view)?;

        let code_digest = fuel_proof.func_digest();
        let policy_digest = policy.digest();

        let mut cert = TenantCert {
            version: CERT_VERSION,
            item_id: attestation.item_id,
            code_digest,
            schema_digest: attestation.schema_digest,
            policy_digest,
            state_bytes: frame_proof.state_bytes(),
            max_state_bytes: policy.max_state_bytes,
            suspend_points: frame_proof.points(),
            fuel_guard_blocks: fuel_proof.guard_blocks(),
            slh_guarded_loads: slh_proof.guarded_dynamic_loads(),
            min_fuel_charge: fuel_proof.min_charge(),
            invariant_flags: CERT_FLAGS_ALL,
            spectre_policy: policy.spectre,
            cert_digest: ContentId([0u8; 32]),
        };
        cert.cert_digest = cert.compute_digest();
        Ok(VerifiedTenantCert { cert })
    }
}

/// Graph-theoretic fuel-coverage verifier (Rule 74 `verify-once`).
///
/// Proves from raw LIR instructions (trusting no metadata flags!) that:
/// 1. Entry block `0` executes a valid non-underflowing fuel-decrement guard (`cur < cost ? trap/yield : *fuel_ptr = cur - cost` with `cost >= 1`),
/// 2. Every fuel guard in the function debits the same consistent fuel counter pointer,
/// 3. Removing all verified fuel-guard vertices `S` from the reachable CFG `G` produces an
///    **acyclic graph** `G \ S` — which holds **if and only if** EVERY directed cycle in `G`
///    (reducible or irreducible) visits at least one fuel-decrement guard!
pub fn verify_fuel_coverage<A: Allocator + Copy>(
    view: View<'_>,
    alloc: A,
) -> Result<FuelProof, TenantViolation> {
    if view.blocks() == 0 {
        return Err(TenantViolation::EmptyFunction);
    }
    verify::verify_in(view, alloc).map_err(TenantViolation::InvalidLir)?;

    let cfg = tenant_cfg(&view, alloc)?;
    let blocks = view.blocks();
    let arena = Erased::new(alloc);
    let scratch = arena.handle();
    let mut is_guard = proof_column(blocks, false, scratch)?;
    let mut guard_count: u32 = 0;
    let mut min_charge = u64::MAX;
    let mut expected_ptr: Option<u32> = None;
    let mut uses_yield_hook = false;
    // A cold handler can be shared by arbitrarily many guard sites.
    let mut handlers = proof_column(blocks, None, scratch)?;

    for &b in cfg.rpo.iter() {
        if let Some(info) = match_fuel_guard_block(&view, b, &cfg, &mut handlers) {
            match expected_ptr {
                None => expected_ptr = Some(info.fuel_ptr),
                Some(prev) if prev == info.fuel_ptr => {}
                Some(_) => return Err(TenantViolation::InconsistentFuelPointer { block: b }),
            }
            *is_guard.get_mut(crate::index(b)).ok_or(TenantViolation::TooLarge)? = true;
            guard_count = guard_count.saturating_add(1);
            min_charge = min_charge.min(info.cost);
            uses_yield_hook |= info.uses_yield_hook;
        }
    }

    if is_guard.first() != Some(&true) {
        return Err(TenantViolation::MissingEntryFuelGuard);
    }

    // Cycle check on `G \ S`: iterative 3-color DFS over all reachable vertices NOT in `is_guard`.
    // An edge to a visiting vertex witnesses a cycle that visits zero fuel guards.
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Color {
        Unvisited,
        Visiting,
        Visited,
    }
    let mut color = proof_column(blocks, Color::Unvisited, scratch)?;
    let mut stack = crate::scratch_vec::<(u32, usize)>(0, scratch);
    stack.try_reserve_exact(blocks).map_err(TenantViolation::Allocation)?;

    for &start in cfg.rpo.iter() {
        let si = crate::index(start);
        let state = color.get_mut(si).ok_or(TenantViolation::TooLarge)?;
        if *is_guard.get(si).ok_or(TenantViolation::TooLarge)? || *state != Color::Unvisited {
            continue;
        }
        *state = Color::Visiting;
        stack.push((start, 0));
        while let Some((u, next_i)) = stack.pop() {
            let succs = cfg.succs(u);
            if let Some(&v) = succs.get(next_i) {
                stack.push((u, next_i.saturating_add(1)));
                let vi = crate::index(v);
                if *is_guard.get(vi).ok_or(TenantViolation::TooLarge)? {
                    continue;
                }
                let state = color.get_mut(vi).ok_or(TenantViolation::TooLarge)?;
                match *state {
                    Color::Unvisited => {
                        *state = Color::Visiting;
                        stack.push((v, 0));
                    }
                    Color::Visiting => {
                        return Err(TenantViolation::UncoveredCycle { block: v });
                    }
                    Color::Visited => {}
                }
            } else {
                *color.get_mut(crate::index(u)).ok_or(TenantViolation::TooLarge)? = Color::Visited;
            }
        }
    }

    Ok(FuelProof {
        func_digest: canonical_view_digest(&view),
        guard_blocks: guard_count,
        min_charge,
        uses_yield_hook,
    })
}

fn proof_column<'a, T: Clone>(
    len: usize,
    initial: T,
    scratch: Alloc<'a>,
) -> Result<GuardedVec<'a, T>, TenantViolation> {
    let column = with alloc = scratch { cap::Vec::try_from_elem(initial, len) };
    Ok(guard_vec(column.map_err(TenantViolation::Allocation)?, scratch))
}

// Both coverage proofs rely on visiting every reachable block. An incomplete
// dominator tree must never be mistaken for an empty set of obligations.
fn tenant_cfg<A: Allocator + Copy>(
    view: &View<'_>,
    alloc: A,
) -> Result<CfgAnalysis<A>, TenantViolation> {
    let cfg = CfgAnalysis::build(view, alloc);
    if !cfg.dom_settled {
        return Err(TenantViolation::InvalidLir(VerifyError {
            at: verify::At::Func,
            rule: "incomplete dominator tree for tenant coverage analysis",
        }));
    }
    Ok(cfg)
}

#[derive(Clone, Copy, Debug)]
struct GuardMatch {
    fuel_ptr: u32,
    cost: u64,
    uses_yield_hook: bool,
}

/// Checks whether block `b` is a valid non-underflowing fuel-decrement guard block.
fn match_fuel_guard_block(
    view: &View<'_>,
    b: u32,
    cfg: &CfgAnalysis<impl Allocator>,
    handlers: &mut [Option<Exhaustion>],
) -> Option<GuardMatch> {
    let term = view.terminator(Block(b));
    if view.op(term) != Op::Br {
        return None;
    }
    let mut o = view.operands(term);
    let cond = o.value();
    let then_blk = o.target().block;
    let else_blk = o.target().block;

    if view.op(cond.index()) != Op::Icmp {
        return None;
    }
    let mut co = view.operands(cond.index());
    let cmp_kind = co.int_cond();
    let lhs = co.value();
    let rhs = co.value();

    // Recognize `cur < cost` (exhausted = then, debit = else) or `cur >= cost` (debit = then, exhausted = else).
    let (v_cur, v_cost, exhausted_blk, debit_blk) = match cmp_kind {
        IntCond::Ult => (lhs, rhs, then_blk, else_blk),
        IntCond::Uge => (lhs, rhs, else_blk, then_blk),
        IntCond::Eq | IntCond::Ne | IntCond::Ugt | IntCond::Ule
        | IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge => return None,
    };

    // `v_cur` must be `load i64 [fuel_ptr + 0]` in block `b`.
    let range = view.block(Block(b));
    if !range.contains(&v_cur.index()) || view.op(v_cur.index()) != Op::Load {
        return None;
    }
    if view.ty(v_cur) != Ty::I64 {
        return None;
    }
    let mut lo = view.operands(v_cur.index());
    let fuel_ptr = lo.value();
    let load_off = lo.offset();
    if load_off != 0 || !is_fuel_ptr_root(view, fuel_ptr) {
        return None;
    }

    // `v_cost` must be a positive compile-time u64 constant (`cost >= 1`).
    let cost = const_u64(view, v_cost)?;
    if cost == 0 {
        return None;
    }

    // A deduplicated predecessor row alone cannot distinguish two identical targets.
    // A private debit block is scanned at most once and cannot replay a stale load.
    if exhausted_blk == debit_blk || debit_blk.0 == 0 || cfg.preds(debit_blk.0).len() != 1 {
        return None;
    }
    if (v_cur.index() + 1..term).any(|i| view.op(i).may_clobber_memory()) {
        return None;
    }
    let cost = fuel_debit(view, debit_blk, fuel_ptr, v_cur, cost)?;
    let handler = handlers.get_mut(exhausted_blk.index())?
        .get_or_insert_with(|| exhaustion_handler(view, exhausted_blk));
    let uses_yield_hook = match *handler {
        Exhaustion::Trap => false,
        Exhaustion::Hook(ptr) if ptr == fuel_ptr => true,
        Exhaustion::Hook(_) | Exhaustion::Invalid => return None,
    };

    Some(GuardMatch { fuel_ptr: fuel_ptr.0, cost, uses_yield_hook })
}

fn is_fuel_ptr_root(view: &View<'_>, ptr: Value) -> bool {
    let idx = ptr.index();
    if view.ty(ptr) != Ty::PTR {
        return false;
    }
    if view.op(idx) == Op::Param && view.block(Block(0)).contains(&idx) {
        return true;
    }
    if view.op(idx) == Op::DataAddr {
        let Some(&ref_id) = view.data.get(idx) else { return false };
        if let Some(rec) = view.refs.get(crate::index(ref_id)) {
            return matches!(RefKind::from_word(rec.kind), Some(RefKind::Static | RefKind::Data));
        }
    }
    false
}

fn const_u64(view: &View<'_>, val: Value) -> Option<u64> {
    let idx = val.index();
    if view.ty(val) != Ty::I64 {
        return None;
    }
    let op = view.op(idx);
    let bits = if op == Op::Iconst {
        iconst_value(*view.data.get(idx)?, 64)
    } else if op == Op::IconstWide {
        let start = crate::index(*view.data.get(idx)?);
        wide_value(view.extra.get(start..)?.get(..2)?, 64)
    } else {
        return None;
    };
    let [a, b, c, d, e, f, g, h, ..] = bits.to_le_bytes();
    Some(u64::from_le_bytes([a, b, c, d, e, f, g, h]))
}

/// Report the actual subtraction, which may be smaller than the guard threshold.
/// Reject competing writes (including possible aliases) in the debit block.
fn fuel_debit(
    view: &View<'_>,
    block: Block,
    fuel_ptr: Value,
    current: Value,
    threshold: u64,
) -> Option<u64> {
    let mut charge = None;
    for inst in view.block(block) {
        let op = view.op(inst);
        if op.may_clobber_memory() {
            if op != Op::Store || charge.is_some() {
                return None;
            }
            let mut store = view.operands(inst);
            let stored = store.value();
            if store.value() != fuel_ptr || store.offset() != 0
                || !matches!(view.op(stored.index()), Op::Sub | Op::UsubSat)
            {
                return None;
            }
            let mut sub = view.operands(stored.index());
            if sub.value() != current {
                return None;
            }
            let amount = const_u64(view, sub.value())?;
            if amount == 0 || amount > threshold {
                return None;
            }
            charge = Some(amount);
        }
    }
    charge
}

#[derive(Clone, Copy)]
enum Exhaustion {
    Trap,
    Hook(Value),
    Invalid,
}

/// Recognize the trap or the zero-store and single-argument hook emitted by fuel.rs.
fn exhaustion_handler(view: &View<'_>, block: Block) -> Exhaustion {
    let term = view.op(view.terminator(block));
    if !matches!(term, Op::Trap | Op::Jump) {
        return Exhaustion::Invalid;
    }
    let mut cleared = None;
    let mut hook = None;
    for inst in view.block(block) {
        let op = view.op(inst);
        if op == Op::Store && cleared.is_none() {
            let mut store = view.operands(inst);
            let value = store.value();
            let ptr = store.value();
            if store.offset() != 0 || const_u64(view, value) != Some(0) {
                return Exhaustion::Invalid;
            }
            cleared = Some(ptr);
        } else if op == Op::Call && hook.is_none() {
            let mut call = view.operands(inst);
            call.reference();
            call.sig();
            let args = call.values();
            if args.len() != 1 || Some(args.get(0)) != cleared {
                return Exhaustion::Invalid;
            }
            hook = cleared;
        } else if op.may_clobber_memory() {
            return Exhaustion::Invalid;
        }
    }
    match hook {
        Some(ptr) => Exhaustion::Hook(ptr),
        None if term == Op::Trap => Exhaustion::Trap,
        None => Exhaustion::Invalid,
    }
}

/// Verifies that no forbidden unsafe-only LIR operations appear in reachable code.
fn verify_no_unsafe_ops(view: &View<'_>) -> Result<(), TenantViolation> {
    for inst in 0..view.len() {
        let op = view.op(inst);
        if matches!(
            op,
            Op::Asm | Op::AsmBr | Op::FromExposed | Op::Expose | Op::FrameAddress | Op::ReturnAddress | Op::StackPointer
        ) {
            return Err(TenantViolation::ForbiddenUnsafeOp {
                inst: u32::try_from(inst).unwrap_or(u32::MAX),
                op,
            });
        }
    }
    Ok(())
}

/// Verifies that tenant LIR contains zero raw timers (`asm!`, `cntvct`, `rdtsc`, `clock`, `time`).
pub fn verify_no_raw_timers(view: &View<'_>) -> Result<(), TenantViolation> {
    verify::structure(*view).map_err(TenantViolation::InvalidLir)?;
    check_timer_ops(view)
}

fn check_timer_ops(view: &View<'_>) -> Result<(), TenantViolation> {
    for inst in 0..view.len() {
        let op = view.op(inst);
        if matches!(op, Op::Asm | Op::AsmBr) {
            return Err(TenantViolation::RawTimerForbidden {
                inst: Some(u32::try_from(inst).unwrap_or(u32::MAX)),
                why: "inline assembly can read hardware cycle counters (cntvct_el0 / rdtsc)",
            });
        } else if op == Op::TargetIntrinsic {
            let mut o = view.operands(inst);
            let id = o.intrinsic();
            let name = view.intrinsic_name(id);
            if is_timer_intrinsic_name(name) {
                return Err(TenantViolation::RawTimerForbidden {
                    inst: Some(u32::try_from(inst).unwrap_or(u32::MAX)),
                    why: "target intrinsic reads a raw hardware timer or cycle counter",
                });
            }
        }
    }
    Ok(())
}

fn is_timer_intrinsic_name(name: &[u8]) -> bool {
    const PATTERNS: [&[u8]; 6] = [
        b"rdtsc",
        b"cntvct",
        b"readcyclecounter",
        b"cycle",
        b"clock",
        b"time",
    ];
    for pat in PATTERNS {
        if contains_ascii_icase(name, pat) {
            return true;
        }
    }
    false
}

fn contains_ascii_icase(haystack: &[u8], needle: &[u8]) -> bool {
    if needle.is_empty() || needle.len() > haystack.len() {
        return false;
    }
    for win in haystack.windows(needle.len()) {
        if win
            .iter()
            .zip(needle.iter())
            .all(|(&a, &b)| a.to_ascii_lowercase() == b)
        {
            return true;
        }
    }
    false
}

/// Verifies that tenant LIR contains zero shared-memory atomics, fences, or TLS accesses
/// (eliminating `SharedArrayBuffer`-style synthetic counter threads).
pub fn verify_no_shared_threads(view: &View<'_>) -> Result<(), TenantViolation> {
    verify::structure(*view).map_err(TenantViolation::InvalidLir)?;
    check_thread_ops(view)
}

fn check_thread_ops(view: &View<'_>) -> Result<(), TenantViolation> {
    for inst in 0..view.len() {
        let op = view.op(inst);
        if matches!(
            op,
            Op::AtomicLoad
                | Op::AtomicStore
                | Op::AtomicRmw
                | Op::Cmpxchg
                | Op::Fence
                | Op::TlsAddr
        ) {
            return Err(TenantViolation::SharedThreadForbidden {
                inst: Some(u32::try_from(inst).unwrap_or(u32::MAX)),
                op: Some(op),
            });
        }
    }
    Ok(())
}

/// Classification of a load's pointer provenance for Spectre v1 SLH verification.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum LoadSafety {
    /// Statically constant offset from a safe root (`Param`, `SlotAddr`, `DataAddr`, or
    /// `PtrAdd(root, const)`), or backed by a dominating BCE `Op::Assume`.
    StaticOrBce,
    /// Dynamic pointer clamped through `Op::Select(Flags::UNPREDICTABLE, ...)` (`csel + csdb`).
    SlhHardened,
    /// `index` is present only if proving this one offset suffices for the entire DAG.
    UnprotectedDynamic { base: u32, index: Option<Value> },
}

impl LoadSafety {
    fn combine(self, other: Self) -> Self {
        use LoadSafety::{SlhHardened, StaticOrBce, UnprotectedDynamic};
        match (self, other) {
            (UnprotectedDynamic { base, index }, UnprotectedDynamic { index: rhs, .. }) => {
                UnprotectedDynamic { base, index: if index == rhs { index } else { None } }
            }
            (UnprotectedDynamic { .. }, StaticOrBce | SlhHardened) => self,
            (StaticOrBce | SlhHardened, UnprotectedDynamic { .. }) => other,
            (SlhHardened, SlhHardened | StaticOrBce) | (StaticOrBce, SlhHardened) => SlhHardened,
            (StaticOrBce, StaticOrBce) => StaticOrBce,
        }
    }
}

#[derive(Clone, Copy)]
enum Bound {
    Unknown,
    Assumed,
    TrueEdge(Value),
}

/// Accept only the unsigned strict upper bound with the index on the left.
fn bounded_index(view: &View<'_>, cond: Value) -> Option<Value> {
    if view.op(cond.index()) != Op::Icmp {
        return None;
    }
    let mut cmp = view.operands(cond.index());
    if cmp.int_cond() != IntCond::Ult {
        return None;
    }
    Some(cmp.value())
}

/// Walk the dominator tree once. Verified SSA puts each pointer definition before
/// its uses in this order, even when blocks are physically out of order. Memoize
/// both arms of every select once, independently of assumptions local to a load.
/// `TrueEdge` permits clamping but does not by itself discharge an SLH obligation.
fn load_safety<'a, A: Allocator + Copy>(
    view: &View<'_>,
    cfg: &CfgAnalysis<A>,
    scratch: Alloc<'a>,
) -> Result<GuardedVec<'a, (LoadSafety, Option<Value>)>, TenantViolation> {
    enum Visit {
        Enter(u32),
        Restore(Value, Bound),
    }

    let mut work = guard_vec(cap::Vec::new(), scratch);
    let mut bounds = proof_column(view.len(), Bound::Unknown, scratch)?;
    let mut pointers = proof_column(view.len(), LoadSafety::StaticOrBce, scratch)?;
    let mut loads = proof_column(view.len(), (LoadSafety::StaticOrBce, None), scratch)?;
    let refused = |event: blaze_own::Refused<Visit>| TenantViolation::Allocation(event.why);
    work.try_push(Visit::Enter(0)).map_err(refused)?;
    while let Some(event) = work.pop() {
        let b = match event {
            Visit::Enter(b) => b,
            Visit::Restore(index, old) => {
                *bounds.get_mut(index.index()).ok_or(TenantViolation::TooLarge)? = old;
                continue;
            }
        };
        // CFG predecessor rows are deduplicated. Require distinct branch targets
        // and a unique incoming predecessor, excluding the implicit entry edge.
        let preds = cfg.preds(b);
        if let (false, &[pred]) = (b == 0, preds) {
            let term = view.terminator(Block(pred));
            if view.op(term) == Op::Br {
                let mut br = view.operands(term);
                let cond = br.value();
                let yes = br.target().block.0;
                let no = br.target().block.0;
                if yes == b && no != b {
                    if let Some(index) = bounded_index(view, cond) {
                        let old = *bounds.get(index.index()).ok_or(TenantViolation::TooLarge)?;
                        if !matches!(old, Bound::Assumed) {
                            work.try_push(Visit::Restore(index, old)).map_err(refused)?;
                            *bounds.get_mut(index.index()).ok_or(TenantViolation::TooLarge)? = Bound::TrueEdge(cond);
                        }
                    }
                }
            }
        }
        for inst in view.block(Block(b)) {
            let op = view.op(inst);
            if op == Op::Assume {
                if let Some(index) = bounded_index(view, view.operands(inst).value()) {
                    let old = *bounds.get(index.index()).ok_or(TenantViolation::TooLarge)?;
                    work.try_push(Visit::Restore(index, old)).map_err(refused)?;
                    *bounds.get_mut(index.index()).ok_or(TenantViolation::TooLarge)? = Bound::Assumed;
                }
            } else if op == Op::Select && Ty(*view.tys.get(inst).ok_or(TenantViolation::TooLarge)?).is_ptr() {
                let mut args = view.operands(inst);
                let _cond = args.value();
                let left = args.value();
                let right = args.value();
                let safety = if view.flags(inst).contains(Flags::UNPREDICTABLE) {
                    LoadSafety::SlhHardened
                } else {
                    let lhs = *pointers.get(left.index()).ok_or(TenantViolation::TooLarge)?;
                    let rhs = *pointers.get(right.index()).ok_or(TenantViolation::TooLarge)?;
                    lhs.combine(rhs)
                };
                *pointers.get_mut(inst).ok_or(TenantViolation::TooLarge)? = safety;
            } else if op == Op::PtrAdd {
                let mut args = view.operands(inst);
                let base = args.value();
                let offset = args.value();
                let delta = if is_const_int(view, offset) {
                    LoadSafety::StaticOrBce
                } else if is_slh_clamped_index(view, offset) {
                    LoadSafety::SlhHardened
                } else {
                    LoadSafety::UnprotectedDynamic { base: base.0, index: Some(offset) }
                };
                let parent = *pointers.get(base.index()).ok_or(TenantViolation::TooLarge)?;
                *pointers.get_mut(inst).ok_or(TenantViolation::TooLarge)? = parent.combine(delta);
            } else if matches!(op, Op::Load | Op::MaskedLoad | Op::Gather) {
                let ptr = view.operands(inst).value();
                let mut safety = *pointers.get(ptr.index()).ok_or(TenantViolation::TooLarge)?;
                let mut clamp = None;
                if let LoadSafety::UnprotectedDynamic { index: Some(index), .. } = safety {
                    match *bounds.get(index.index()).ok_or(TenantViolation::TooLarge)? {
                        Bound::Unknown => {}
                        Bound::Assumed => safety = LoadSafety::StaticOrBce,
                        Bound::TrueEdge(cond) => {
                            // Rebuilding only the outer addition cannot clamp a nested base.
                            if view.op(ptr.index()) == Op::PtrAdd {
                                let mut add = view.operands(ptr.index());
                                let base = add.value();
                                if add.value() == index
                                    && !matches!(*pointers.get(base.index()).ok_or(TenantViolation::TooLarge)?, LoadSafety::UnprotectedDynamic { .. })
                                {
                                    clamp = Some(cond);
                                }
                            }
                        }
                    }
                }
                *loads.get_mut(inst).ok_or(TenantViolation::TooLarge)? = (safety, clamp);
            }
        }
        for &child in cfg.dom_children(b).iter().rev() {
            work.try_push(Visit::Enter(child)).map_err(refused)?;
        }
    }
    Ok(loads)
}

fn is_const_int(view: &View<'_>, val: Value) -> bool {
    matches!(view.op(val.index()), Op::Iconst | Op::IconstWide)
}

/// Returns `true` iff `idx_val` is clamped by an SLH `Op::Select(Flags::UNPREDICTABLE, ...)`
/// (directly or through a constant shift/mul byte-stride scaling like `shl clamped, 3`).
fn is_slh_clamped_index(view: &View<'_>, idx_val: Value) -> bool {
    let mut cur = idx_val.index();
    for _ in 0..4 {
        let op = view.op(cur);
        if op == Op::Select {
            return view.flags(cur).contains(Flags::UNPREDICTABLE);
        } else if matches!(op, Op::Shl | Op::Mul) {
            let mut o = view.operands(cur);
            let a = o.value();
            let b = o.value();
            if is_const_int(view, b) {
                cur = a.index();
            } else if op == Op::Mul && is_const_int(view, a) {
                cur = b.index();
            } else {
                return false;
            }
        } else if matches!(op, Op::Zext | Op::Sext | Op::Trunc) {
            let Some(&next) = view.data.get(cur) else { return false };
            cur = crate::index(next);
        } else {
            return false;
        }
    }
    false
}

/// Opt-in 3-tier Spectre hardening pass (`SpectrePolicy::{Off, Slh, Strict}`).
///
/// - [`SpectrePolicy::Off`]: 100% zero-diff no-op (`SpectreReport::OFF`, zero allocations).
/// - [`SpectrePolicy::Slh`]: clamps every non-BCE-proved dynamic load using either branchless
///   index clamping `select unpredictable (idx < len), idx, 0` (when a dominating bounds check
///   exists) or pointer clamping `select unpredictable (ptr != null), ptr, base` (lowering to
///   AArch64 `csel + csdb`).
/// - [`SpectrePolicy::Strict`]: everything in `Slh` plus enforces `no_raw_timers` and
///   `no_shared_threads` (pairing with `BTI c`, `SB`, and `MSR SSBS, #0/#1` at emit time).
pub fn harden_spectre<A: Allocator + Copy>(
    func: &mut Func<A>,
    policy: SpectrePolicy,
) -> Result<SpectreReport, TenantViolation> {
    if policy == SpectrePolicy::Off {
        return Ok(SpectreReport::OFF);
    }
    let alloc = *func.allocator();
    let view = func.view();
    if view.blocks() == 0 {
        return Err(TenantViolation::EmptyFunction);
    }
    verify::verify_in(view, alloc).map_err(TenantViolation::InvalidLir)?;

    if policy == SpectrePolicy::Strict {
        check_timer_ops(&view)?;
        check_thread_ops(&view)?;
    }

    #[derive(Clone, Copy)]
    enum ClampPlan {
        None,
        /// Branchless index clamp `select unpredictable cond, idx, 0` -> `ptr_add base, clamped_idx`.
        IndexClamp { base: u32, idx: u32, idx_ty: u16, cond: u32 },
        /// Branchless pointer clamp `select unpredictable (ptr != null), ptr, base`.
        PtrClamp { base: u32 },
    }

    let cfg = tenant_cfg(&view, alloc)?;
    let arena = Erased::new(alloc);
    let scratch = arena.handle();
    let loads = load_safety(&view, &cfg, scratch)?;
    let mut plans = proof_column(view.len(), ClampPlan::None, scratch)?;
    let mut index_clamps_inserted: u32 = 0;
    let mut ptr_clamps_inserted: u32 = 0;
    let mut already_hardened: u32 = 0;
    let mut static_or_bce_loads: u32 = 0;

    for &b in cfg.rpo.iter() {
        for inst in view.block(Block(b)) {
            if view.op(inst) != Op::Load {
                continue;
            }
            match loads.get(inst).ok_or(TenantViolation::TooLarge)?.0 {
                LoadSafety::StaticOrBce => {
                    static_or_bce_loads = static_or_bce_loads.saturating_add(1);
                }
                LoadSafety::SlhHardened => {
                    already_hardened = already_hardened.saturating_add(1);
                }
                LoadSafety::UnprotectedDynamic { base, .. } => {
                    if let Some(cond) = loads.get(inst).ok_or(TenantViolation::TooLarge)?.1 {
                        let ptr = view.operands(inst).value();
                        let mut add = view.operands(ptr.index());
                        let p_base = add.value();
                        let p_idx = add.value();
                        *plans.get_mut(inst).ok_or(TenantViolation::TooLarge)? = ClampPlan::IndexClamp {
                            base: p_base.0,
                            idx: p_idx.0,
                            idx_ty: *view.tys.get(p_idx.index()).ok_or(TenantViolation::TooLarge)?,
                            cond: cond.0,
                        };
                        index_clamps_inserted = index_clamps_inserted.saturating_add(1);
                        continue;
                    }
                    *plans.get_mut(inst).ok_or(TenantViolation::TooLarge)? = ClampPlan::PtrClamp { base };
                    ptr_clamps_inserted = ptr_clamps_inserted.saturating_add(1);
                }
            }
        }
    }

    if index_clamps_inserted == 0 && ptr_clamps_inserted == 0 {
        return Ok(SpectreReport {
            policy,
            index_clamps_inserted: 0,
            ptr_clamps_inserted: 0,
            already_hardened,
            static_or_bce_loads,
        });
    }

    let mut out = Func::new_in(view.head, alloc);
    out.compounds.extend_from_slice(view.compounds);
    out.compound_tys.extend_from_slice(view.compound_tys);
    out.sigs.extend_from_slice(view.sigs);
    out.sig_params.extend_from_slice(view.sig_params);
    out.param_facts.extend_from_slice(view.param_facts);
    out.mem_attrs.extend_from_slice(view.mem_attrs);
    out.ranges.extend_from_slice(view.ranges);
    out.refs.extend_from_slice(view.refs);
    out.datas.extend_from_slice(view.datas);
    out.data_bytes.extend_from_slice(view.data_bytes);
    out.data_relocs.extend_from_slice(view.data_relocs);
    out.data_positions.extend_from_slice(view.data_positions);
    out.intrinsics.extend_from_slice(view.intrinsics);
    out.slots.extend_from_slice(view.slots);
    out.asms.extend_from_slice(view.asms);
    out.asm_pieces.extend_from_slice(view.asm_pieces);
    out.asm_operands.extend_from_slice(view.asm_operands);
    out.names.extend_from_slice(view.names);
    out.asm_text.extend_from_slice(view.asm_text);
    out.spans.extend_from_slice(view.spans);
    out.span_scopes.extend_from_slice(view.span_scopes);
    out.span_inlined.extend_from_slice(view.span_inlined);
    out.variables.extend_from_slice(view.variables);
    out.scope_parents.extend_from_slice(view.scope_parents);
    out.inlined.extend_from_slice(view.inlined);
    out.features.extend_from_slice(view.features);

    let mut val_map = proof_column(view.len(), NONE, scratch)?;
    let mut fixups: crate::GuardedVec<'_, ValFixup> = crate::scratch_vec(0, scratch);

    for b in 0..view.blocks() {
        let Ok(b_u32) = u32::try_from(b) else {
            return Err(TenantViolation::TooLarge);
        };
        let Ok(start) = u32::try_from(out.ops.len()) else {
            return Err(TenantViolation::TooLarge);
        };
        out.block_starts.push(start);
        out.block_kinds.push(*view.block_kinds.get(b).ok_or(TenantViolation::TooLarge)?);

        for inst in view.block(Block(b_u32)) {
            match *plans.get(inst).ok_or(TenantViolation::TooLarge)? {
                ClampPlan::None => {
                    let new_v = copy_remapped_with_fixups(&view, inst, &val_map, None, &mut out, &mut fixups);
                    *val_map.get_mut(inst).ok_or(TenantViolation::TooLarge)? = new_v;
                }
                ClampPlan::IndexClamp { base, idx, idx_ty, cond } => {
                    // Emit exact branchless index clamp:
                    //   v_zero        = iconst <idx_ty> 0
                    //   v_clamped_idx = select unpredictable cond, idx, v_zero   (AArch64 csel + csdb)
                    //   v_clamped_ptr = ptr_add base, v_clamped_idx
                    //   load [v_clamped_ptr + off]
                    let off_bits = load_offset(&view, inst)?;
                    let v_zero = push_raw(&mut out, Op::Iconst, Flags::NONE, Ty(idx_ty), 0, 0, 0)?;

                    let Ok(sel_extra) = u32::try_from(out.extra.len()) else {
                        return Err(TenantViolation::TooLarge);
                    };
                    push_mapped_val(&mut out, cond, &val_map, &mut fixups)?;
                    push_mapped_val(&mut out, idx, &val_map, &mut fixups)?;
                    out.extra.push(v_zero);
                    let v_clamped_idx = push_raw(
                        &mut out,
                        Op::Select,
                        Flags::UNPREDICTABLE,
                        Ty(idx_ty),
                        sel_extra,
                        0,
                        0,
                    )?;

                    let Ok(pa_extra) = u32::try_from(out.extra.len()) else {
                        return Err(TenantViolation::TooLarge);
                    };
                    push_mapped_val(&mut out, base, &val_map, &mut fixups)?;
                    out.extra.push(v_clamped_idx);
                    let v_clamped_ptr =
                        push_raw(&mut out, Op::PtrAdd, Flags::NONE, Ty::PTR, pa_extra, 0, 0)?;

                    let Ok(load_extra) = u32::try_from(out.extra.len()) else {
                        return Err(TenantViolation::TooLarge);
                    };
                    out.extra.push(v_clamped_ptr);
                    out.extra.push(off_bits);
                    let new_load = push_raw(
                        &mut out,
                        Op::Load,
                        Flags(*view.flags.get(inst).ok_or(TenantViolation::TooLarge)?),
                        Ty(*view.tys.get(inst).ok_or(TenantViolation::TooLarge)?),
                        load_extra,
                        *view.attrs.get(inst).ok_or(TenantViolation::TooLarge)?,
                        *view.locs.get(inst).ok_or(TenantViolation::TooLarge)?,
                    )?;
                    *val_map.get_mut(inst).ok_or(TenantViolation::TooLarge)? = new_load;
                }
                ClampPlan::PtrClamp { base } => {
                    let mut lo = view.operands(inst);
                    let ptr_old = lo.value().0;
                    let off_bits = load_offset(&view, inst)?;

                    let v_null = push_raw(&mut out, Op::Null, Flags::NONE, Ty::PTR, 0, 0, 0)?;
                    let Ok(icmp_extra) = u32::try_from(out.extra.len()) else {
                        return Err(TenantViolation::TooLarge);
                    };
                    out.extra.push(IntCond::Ne.word());
                    push_mapped_val(&mut out, ptr_old, &val_map, &mut fixups)?;
                    out.extra.push(v_null);
                    let v_ok = push_raw(&mut out, Op::Icmp, Flags::NONE, Ty::I1, icmp_extra, 0, 0)?;

                    let Ok(sel_extra) = u32::try_from(out.extra.len()) else {
                        return Err(TenantViolation::TooLarge);
                    };
                    out.extra.push(v_ok);
                    push_mapped_val(&mut out, ptr_old, &val_map, &mut fixups)?;
                    push_mapped_val(&mut out, base, &val_map, &mut fixups)?;
                    let v_clamped =
                        push_raw(&mut out, Op::Select, Flags::UNPREDICTABLE, Ty::PTR, sel_extra, 0, 0)?;

                    let Ok(load_extra) = u32::try_from(out.extra.len()) else {
                        return Err(TenantViolation::TooLarge);
                    };
                    out.extra.push(v_clamped);
                    out.extra.push(off_bits);
                    let new_load = push_raw(
                        &mut out,
                        Op::Load,
                        Flags(*view.flags.get(inst).ok_or(TenantViolation::TooLarge)?),
                        Ty(*view.tys.get(inst).ok_or(TenantViolation::TooLarge)?),
                        load_extra,
                        *view.attrs.get(inst).ok_or(TenantViolation::TooLarge)?,
                        *view.locs.get(inst).ok_or(TenantViolation::TooLarge)?,
                    )?;
                    *val_map.get_mut(inst).ok_or(TenantViolation::TooLarge)? = new_load;
                }
            }
        }
    }

    resolve_fixups(&mut out, &val_map, &fixups)?;

    verify::verify_in(out.view(), alloc).map_err(TenantViolation::InvalidLir)?;
    *func = out;
    Ok(SpectreReport {
        policy,
        index_clamps_inserted,
        ptr_clamps_inserted,
        already_hardened,
        static_or_bce_loads,
    })
}

/// Verifies compile-time Speculative Load Hardening (`csel + csdb`) coverage over all reachable
/// loads in `view` (Rule 74 `verify-once` returning [`SlhProof`]).
pub fn verify_slh_coverage<A: Allocator + Copy>(
    view: View<'_>,
    alloc: A,
) -> Result<SlhProof, TenantViolation> {
    if view.blocks() == 0 {
        return Err(TenantViolation::EmptyFunction);
    }
    verify::verify_in(view, alloc).map_err(TenantViolation::InvalidLir)?;

    let cfg = tenant_cfg(&view, alloc)?;
    let arena = Erased::new(alloc);
    let scratch = arena.handle();
    let loads = load_safety(&view, &cfg, scratch)?;
    let mut guarded_dynamic_loads: u32 = 0;
    let mut static_or_bce_loads: u32 = 0;

    for &b in cfg.rpo.iter() {
        for inst in view.block(Block(b)) {
            if !matches!(view.op(inst), Op::Load | Op::MaskedLoad | Op::Gather) {
                continue;
            }
            match loads.get(inst).ok_or(TenantViolation::TooLarge)?.0 {
                LoadSafety::StaticOrBce => {
                    static_or_bce_loads = static_or_bce_loads.saturating_add(1);
                }
                LoadSafety::SlhHardened => {
                    guarded_dynamic_loads = guarded_dynamic_loads.saturating_add(1);
                }
                LoadSafety::UnprotectedDynamic { .. } => {
                    return Err(TenantViolation::UnprotectedSpeculativeLoad {
                        inst: u32::try_from(inst).unwrap_or(u32::MAX),
                        ptr_val: view.operands(inst).value().0,
                    });
                }
            }
        }
    }

    Ok(SlhProof {
        func_digest: canonical_view_digest(&view),
        guarded_dynamic_loads,
        static_or_bce_loads,
    })
}

/// Instruments a verified LIR function in place so every dynamic non-BCE-proved `Op::Load`
/// from a dynamic `Op::PtrAdd(base, idx)` is clamped through an explicit
/// `Op::Select(Flags::UNPREDICTABLE, nonnull, ptr, base)` (`csel + csdb` speculative barrier).
///
/// Leaves static loads, BCE-proved loads, and already-hardened loads untouched, and verifies
/// the rewritten function with [`verify::verify_in`] before replacing `*func`.
pub fn mark_speculative_load_hardening<A: Allocator + Copy>(
    func: &mut Func<A>,
) -> Result<SlhMarkReport, TenantViolation> {
    let alloc = *func.allocator();
    let view = func.view();
    if view.blocks() == 0 {
        return Err(TenantViolation::EmptyFunction);
    }
    verify::verify_in(view, alloc).map_err(TenantViolation::InvalidLir)?;

    let cfg = tenant_cfg(&view, alloc)?;
    let arena = Erased::new(alloc);
    let scratch = arena.handle();
    let loads = load_safety(&view, &cfg, scratch)?;
    let mut to_harden = proof_column(view.len(), NONE, scratch)?;
    let mut dynamic_loads_hardened: u32 = 0;
    let mut already_hardened: u32 = 0;
    let mut static_or_bce_loads: u32 = 0;

    for &b in cfg.rpo.iter() {
        for inst in view.block(Block(b)) {
            if view.op(inst) != Op::Load {
                continue;
            }
            match loads.get(inst).ok_or(TenantViolation::TooLarge)?.0 {
                LoadSafety::StaticOrBce => {
                    static_or_bce_loads = static_or_bce_loads.saturating_add(1);
                }
                LoadSafety::SlhHardened => {
                    already_hardened = already_hardened.saturating_add(1);
                }
                LoadSafety::UnprotectedDynamic { base, .. } => {
                    *to_harden.get_mut(inst).ok_or(TenantViolation::TooLarge)? = base;
                    dynamic_loads_hardened = dynamic_loads_hardened.saturating_add(1);
                }
            }
        }
    }

    if dynamic_loads_hardened == 0 {
        return Ok(SlhMarkReport { dynamic_loads_hardened: 0, already_hardened, static_or_bce_loads });
    }

    let mut out = Func::new_in(view.head, alloc);
    out.compounds.extend_from_slice(view.compounds);
    out.compound_tys.extend_from_slice(view.compound_tys);
    out.sigs.extend_from_slice(view.sigs);
    out.sig_params.extend_from_slice(view.sig_params);
    out.param_facts.extend_from_slice(view.param_facts);
    out.mem_attrs.extend_from_slice(view.mem_attrs);
    out.ranges.extend_from_slice(view.ranges);
    out.refs.extend_from_slice(view.refs);
    out.datas.extend_from_slice(view.datas);
    out.data_bytes.extend_from_slice(view.data_bytes);
    out.data_relocs.extend_from_slice(view.data_relocs);
    out.data_positions.extend_from_slice(view.data_positions);
    out.intrinsics.extend_from_slice(view.intrinsics);
    out.slots.extend_from_slice(view.slots);
    out.asms.extend_from_slice(view.asms);
    out.asm_pieces.extend_from_slice(view.asm_pieces);
    out.asm_operands.extend_from_slice(view.asm_operands);
    out.names.extend_from_slice(view.names);
    out.asm_text.extend_from_slice(view.asm_text);
    out.spans.extend_from_slice(view.spans);
    out.span_scopes.extend_from_slice(view.span_scopes);
    out.span_inlined.extend_from_slice(view.span_inlined);
    out.variables.extend_from_slice(view.variables);
    out.scope_parents.extend_from_slice(view.scope_parents);
    out.inlined.extend_from_slice(view.inlined);
    out.features.extend_from_slice(view.features);

    let mut val_map = proof_column(view.len(), NONE, scratch)?;
    let mut fixups: crate::GuardedVec<'_, ValFixup> = crate::scratch_vec(0, scratch);

    for b in 0..view.blocks() {
        let Ok(b_u32) = u32::try_from(b) else {
            return Err(TenantViolation::TooLarge);
        };
        let Ok(start) = u32::try_from(out.ops.len()) else {
            return Err(TenantViolation::TooLarge);
        };
        out.block_starts.push(start);
        out.block_kinds.push(*view.block_kinds.get(b).ok_or(TenantViolation::TooLarge)?);

        for inst in view.block(Block(b_u32)) {
            let base_old = *to_harden.get(inst).ok_or(TenantViolation::TooLarge)?;
            if base_old != NONE {
                // Emit SLH speculative pointer clamp:
                //   v_null = null
                //   v_ok   = icmp ne ptr, v_null
                //   v_clamped = select unpredictable v_ok, ptr, base
                //   load [v_clamped + off]
                let mut lo = view.operands(inst);
                let ptr_old = lo.value().0;
                let off_bits = load_offset(&view, inst)?;

                let v_null = push_raw(&mut out, Op::Null, Flags::NONE, Ty::PTR, 0, 0, 0)?;

                let Ok(icmp_extra) = u32::try_from(out.extra.len()) else {
                    return Err(TenantViolation::TooLarge);
                };
                out.extra.push(IntCond::Ne.word());
                push_mapped_val(&mut out, ptr_old, &val_map, &mut fixups)?;
                out.extra.push(v_null);
                let v_ok = push_raw(&mut out, Op::Icmp, Flags::NONE, Ty::I1, icmp_extra, 0, 0)?;

                let Ok(sel_extra) = u32::try_from(out.extra.len()) else {
                    return Err(TenantViolation::TooLarge);
                };
                out.extra.push(v_ok);
                push_mapped_val(&mut out, ptr_old, &val_map, &mut fixups)?;
                push_mapped_val(&mut out, base_old, &val_map, &mut fixups)?;
                let v_clamped =
                    push_raw(&mut out, Op::Select, Flags::UNPREDICTABLE, Ty::PTR, sel_extra, 0, 0)?;

                let Ok(load_extra) = u32::try_from(out.extra.len()) else {
                    return Err(TenantViolation::TooLarge);
                };
                out.extra.push(v_clamped);
                out.extra.push(off_bits);
                let new_load = push_raw(
                    &mut out,
                    Op::Load,
                    Flags(*view.flags.get(inst).ok_or(TenantViolation::TooLarge)?),
                    Ty(*view.tys.get(inst).ok_or(TenantViolation::TooLarge)?),
                    load_extra,
                    *view.attrs.get(inst).ok_or(TenantViolation::TooLarge)?,
                    *view.locs.get(inst).ok_or(TenantViolation::TooLarge)?,
                )?;
                *val_map.get_mut(inst).ok_or(TenantViolation::TooLarge)? = new_load;
            } else {
                let new_v = copy_remapped_with_fixups(&view, inst, &val_map, None, &mut out, &mut fixups);
                *val_map.get_mut(inst).ok_or(TenantViolation::TooLarge)? = new_v;
            }
        }
    }

    resolve_fixups(&mut out, &val_map, &fixups)?;

    verify::verify_in(out.view(), alloc).map_err(TenantViolation::InvalidLir)?;
    *func = out;
    Ok(SlhMarkReport { dynamic_loads_hardened, already_hardened, static_or_bce_loads })
}

fn resolve_fixups<A: Allocator>(
    out: &mut Func<A>,
    val_map: &[u32],
    fixups: &[ValFixup],
) -> Result<(), TenantViolation> {
    for fx in fixups {
        let (slot, old_val) = match *fx {
            ValFixup::Data { inst, old_val } => (out.data.get_mut(inst), old_val),
            ValFixup::Extra { pos, old_val } => (out.extra.get_mut(pos), old_val),
        };
        *slot.ok_or(TenantViolation::TooLarge)? =
            *val_map.get(crate::index(old_val)).ok_or(TenantViolation::TooLarge)?;
    }
    Ok(())
}

fn load_offset(view: &View<'_>, inst: usize) -> Result<u32, TenantViolation> {
    let start = crate::index(*view.data.get(inst).ok_or(TenantViolation::TooLarge)?);
    view.extra.get(start..).and_then(|words| words.get(1)).copied().ok_or(TenantViolation::TooLarge)
}

fn push_mapped_val<A: Allocator>(
    out: &mut Func<A>,
    old_val: u32,
    val_map: &[u32],
    fixups: &mut crate::GuardedVec<'_, ValFixup>,
) -> Result<(), TenantViolation> {
    let mapped = *val_map.get(crate::index(old_val)).ok_or(TenantViolation::TooLarge)?;
    let pos = out.extra.len();
    if mapped == NONE {
        fixups.try_push(ValFixup::Extra { pos, old_val })
            .map_err(|refused| TenantViolation::Allocation(refused.why))?;
        out.extra.push(0);
    } else {
        out.extra.push(mapped);
    }
    Ok(())
}

fn push_raw<A: Allocator>(
    out: &mut Func<A>,
    op: Op,
    flags: Flags,
    ty: Ty,
    data: u32,
    attr: u32,
    loc: u32,
) -> Result<u32, TenantViolation> {
    let Ok(id) = u32::try_from(out.ops.len()) else {
        return Err(TenantViolation::TooLarge);
    };
    out.ops.push(op.to_byte());
    out.flags.push(flags.0);
    out.tys.push(ty.0);
    out.data.push(data);
    out.attrs.push(attr);
    out.locs.push(loc);
    Ok(id)
}

#[inline]
fn read_field<const N: usize>(bytes: &[u8], off: usize) -> Result<[u8; N], CertDecodeError> {
    let wrong_length = || CertDecodeError::WrongLength {
        actual: bytes.len(),
        expected: CERT_WIRE_BYTES,
    };
    let field = bytes.get(off..).and_then(|tail| tail.get(..N)).ok_or_else(wrong_length)?;
    match field.try_into() {
        Ok(value) => Ok(value),
        Err(_) => Err(wrong_length()),
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::{Alloc, DropWith, LinearGuard, cap, testing::TestHeap};

    use super::{
        ContentId, DurableViolation, Erased, Flags, Func, IntCond, Op, SpectrePolicy,
        SpectreReport, StateLayout, TenantAttestation, TenantCert, TenantPolicy,
        TenantProofCheck, TenantViolation, Ty, Value, harden_spectre,
        mark_speculative_load_hardening, verify_fuel_coverage, verify_slh_coverage,
    };
    use crate::tests::must_ok_msg;
    use crate::{
        Builder, Full,
        builder::{MemAttrs, Param, Variadic},
        coroutine::{Saved, StateField, SuspendPointId},
        flags::Ordering,
        fuel::{FuelConfig, FuelPolicy, instrument_fuel},
        func::{BlockKind, Conv, SlotId},
    };

    fn clean_layout<'a>(
        scratch: Alloc<'a>,
    ) -> LinearGuard<StateLayout, impl FnOnce(StateLayout) + 'a> {
        let layout = StateLayout {
            size: 32,
            align: 3,
            tag_offset: 24,
            tag_ty: Ty::I8,
            points: 2,
            fields: cap::Vec::new(),
            suspend_point_ids: cap::Vec::new(),
        };
        let mut layout = LinearGuard::new(layout, move |layout: StateLayout| layout.drop_with(scratch));
        with alloc = scratch {
            layout.fields.push(StateField {
                what: Saved::Value(Value(2)),
                offset: 16,
                size: 8,
                align: 3,
                ty: Ty::I64,
            });
        }
        must_ok_msg(
            layout.stamp_suspend_point_ids(clean_attestation().item_id, scratch),
            "stamp test layout",
        );
        layout
    }

    fn clean_attestation() -> TenantAttestation {
        TenantAttestation {
            item_id: ContentId::of("test item", b"tenant::wf"),
            schema_digest: ContentId::of("test schema", b"tenant::wf::v1"),
            forbid_unsafe: true,
            sans_io: true,
            syscall_mask: 0,
            extern_ffi_imports: 0,
            no_global_alloc: true,
            ephemeral_handles_across_suspend: 0,
            no_ambient_clocks: true,
            no_raw_threads: true,
        }
    }

    fn build_loop_fn(alloc: TestHeap) -> Func<TestHeap> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let [entry, hdr, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let _fuel = b.param(Ty::PTR);
        let n = b.param(Ty::I64);
        let z = b.iconst(Ty::I64, 0);
        b.jump((hdr, &[z, z]));

        b.begin(hdr);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let cond = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, cond, (body, &[]), (exit, &[]));

        b.begin(body);
        let next_acc = b.binary(Op::Add, Flags::NONE, acc, i);
        let one = b.iconst(Ty::I64, 1);
        let next_i = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((hdr, &[next_i, next_acc]));

        b.begin(exit);
        b.ret(&[acc]);
        must_ok_msg(b.finish_checked(), "valid loop")
    }

    #[test]
    fn certify_passes_all_eight_invariants_and_wire_round_trips_deterministically() {
        let alloc = TestHeap;
        let mut func = build_loop_fn(alloc);
        must_ok_msg(
            instrument_fuel(&mut func, FuelPolicy::Enabled(FuelConfig::trap_on_param(0))),
            "instrument fuel",
        );

        let owner = Erased::new(alloc);
        let layout = clean_layout(owner.handle());
        let att = clean_attestation();
        let policy = TenantPolicy::strict(64);

        let verified =
            must_ok_msg(TenantProofCheck::certify(func.view(), &layout, att, policy, alloc), "certify");
        let cert = verified.cert();
        assert!(cert.all_invariants_hold());
        assert!(cert.forbid_unsafe());
        assert!(cert.sans_io());
        assert!(cert.no_global_alloc());
        assert!(cert.fuel_metered());
        assert!(cert.bounded_state());
        assert!(cert.slh_hardened());
        assert!(cert.no_raw_timers());
        assert!(cert.no_shared_threads());
        assert_eq!(cert.state_bytes, 32);
        assert_eq!(cert.max_state_bytes, 64);
        assert_eq!(cert.suspend_points, 2);
        assert_eq!(cert.fuel_guard_blocks, 2);

        // Deterministic canonical wire encoding round-trips identically.
        let bytes_a = cert.encode_fixed();
        let mut bytes_b = crate::scratch_vec(0, owner.handle());
        let encoded = with alloc = owner.handle() { cert.encode_into(&mut bytes_b) };
        must_ok_msg(encoded, "append certificate");
        assert_eq!(bytes_a.as_slice(), bytes_b.as_slice());
        let decoded = must_ok_msg(TenantCert::decode_and_verify(&bytes_a), "decode_and_verify");
        assert_eq!(decoded.cert(), cert);

        // Tampering with ANY single byte must be rejected by BLAKE3 integrity verification!
        for pos in [0, 8, 20, 60, 140, 168, 170, 190, 203] {
            let mut tampered = bytes_a;
            tampered[pos] ^= 0x01;
            assert!(
                TenantCert::decode_and_verify(&tampered).is_err(),
                "tampering byte {pos} must be rejected"
            );
        }
    }

    #[test]
    fn decode_rejects_v1_even_with_a_valid_v1_or_v2_digest() {
        let alloc = TestHeap;
        let mut func = build_loop_fn(alloc);
        must_ok_msg(
            instrument_fuel(&mut func, FuelPolicy::Enabled(FuelConfig::trap_on_param(0))),
            "instrument fuel",
        );
        let owner = Erased::new(alloc);
        let layout = clean_layout(owner.handle());
        let att = clean_attestation();
        let policy = TenantPolicy::strict(64);
        let mut cert = must_ok_msg(
            TenantProofCheck::certify(func.view(), &layout, att, policy, alloc),
            "certify",
        )
        .into_cert();

        cert.version = 1;
        for domain in ["blaze serverless tenant cert v1", super::CERT_DIGEST_DOMAIN] {
            cert.cert_digest = ContentId::of(domain, &cert.encode_body());
            assert_eq!(
                TenantCert::decode_and_verify(&cert.encode_fixed()),
                Err(super::CertDecodeError::UnsupportedVersion { version: 1 })
            );
        }
    }

    #[test]
    fn certification_rejects_foreign_and_forged_suspend_stamps() {
        let alloc = TestHeap;
        let mut func = build_loop_fn(alloc);
        must_ok_msg(
            instrument_fuel(&mut func, FuelPolicy::Enabled(FuelConfig::trap_on_param(0))),
            "instrument fuel",
        );
        let owner = Erased::new(alloc);
        let mut layout = clean_layout(owner.handle());
        let policy = TenantPolicy::strict(64);
        let mut other = clean_attestation();
        other.item_id = ContentId::of("test item", b"tenant::other");
        assert!(matches!(
            TenantProofCheck::certify(func.view(), &layout, other, policy, alloc),
            Err(TenantViolation::DurableFrame(DurableViolation::MismatchedSuspendPointId {
                point: 0, ..
            }))
        ));

        // Keep the first stamp canonical and forge only the second.
        let att = clean_attestation();
        let expected = SuspendPointId::derive(att.item_id, 1, layout.layout_digest());
        let actual = SuspendPointId(expected.0 ^ 1);
        assert_eq!(layout.suspend_point_ids.pop(), Some(expected));
        with alloc = owner.handle() {
            layout.suspend_point_ids.push(actual);
        }
        assert_eq!(
            TenantProofCheck::certify(func.view(), &layout, att, policy, alloc),
            Err(TenantViolation::DurableFrame(DurableViolation::MismatchedSuspendPointId {
                point: 1, expected, actual,
            }))
        );
    }

    #[test]
    fn verify_fuel_coverage_rejects_uninstrumented_and_partially_instrumented_cycles() {
        let alloc = TestHeap;

        // 1. Uninstrumented loop fails MissingEntryFuelGuard.
        let raw_loop = build_loop_fn(alloc);
        assert_eq!(
            verify_fuel_coverage(raw_loop.view(), alloc),
            Err(TenantViolation::MissingEntryFuelGuard)
        );

        // 2. Planted bug: entry IS fuel-guarded, but the loop backedge has NO fuel guard!
        //    Graph verifier `G \ S` must catch the uncovered cycle directly.
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, exhausted, debit, loop_blk] = [
            b.create_block(BlockKind::Normal),
            b.create_block(BlockKind::Cold),
            b.create_block(BlockKind::Normal),
            b.create_block(BlockKind::Normal),
        ];

        b.begin(entry);
        let fptr = b.param(Ty::PTR);
        let cur = b.load(Ty::I64, Flags::NONE, fptr, 0, MemAttrs::default());
        let one = b.iconst(Ty::I64, 1);
        let low = b.icmp(IntCond::Ult, cur, one);
        b.br(Flags::EXPECT_FALSE, low, (exhausted, &[]), (debit, &[]));

        b.begin(exhausted);
        b.trap(crate::fuel::FUEL_EXHAUSTED_TRAP);

        b.begin(debit);
        let rem = b.binary(Op::Sub, Flags::NONE, cur, one);
        b.store(Flags::NONE, rem, fptr, 0, MemAttrs::default());
        b.jump((loop_blk, &[]));

        b.begin(loop_blk);
        b.jump((loop_blk, &[]));

        let partial = must_ok_msg(b.finish_checked(), "valid partial LIR");
        assert_eq!(
            verify_fuel_coverage(partial.view(), alloc),
            Err(TenantViolation::UncoveredCycle { block: 3 })
        );
    }

    #[test]
    fn fuel_proof_reports_the_debit_not_the_threshold() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
        b.set_signature(sig);
        let [entry, exhausted, debit] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let ptr = b.param(Ty::PTR);
        let current = b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::default());
        let threshold = b.iconst(Ty::I64, 100);
        let low = b.icmp(IntCond::Ult, current, threshold);
        b.br(Flags::NONE, low, (exhausted, &[]), (debit, &[]));
        b.begin(exhausted);
        b.trap(crate::fuel::FUEL_EXHAUSTED_TRAP);
        b.begin(debit);
        let one = b.iconst(Ty::I64, 1);
        let rem = b.binary(Op::Sub, Flags::NONE, current, one);
        b.store(Flags::NONE, rem, ptr, 0, MemAttrs::default());
        b.ret(&[]);
        let func = must_ok_msg(b.finish_checked(), "valid fuel check");
        let proof = must_ok_msg(verify_fuel_coverage(func.view(), TestHeap), "bounded debit");
        assert_eq!(proof.min_charge(), 1);
    }

    #[test]
    fn false_edge_rejoining_true_target_cannot_justify_an_index_clamp() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let params = [Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::I64)];
        let sig = b.sig(Conv::C, Variadic::No, &params, &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, other, join] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let base = b.param(Ty::PTR);
        let idx = b.param(Ty::I64);
        let len = b.param(Ty::I64);
        let check = b.icmp(IntCond::Ult, idx, len);
        b.br(Flags::NONE, check, (join, &[]), (other, &[]));
        b.begin(other);
        b.jump((join, &[]));
        b.begin(join);
        let ptr = b.ptr_add(Flags::NONE, base, idx);
        let val = b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::default());
        b.ret(&[val]);
        let mut func = must_ok_msg(b.finish_checked(), "valid merge");
        let report = must_ok_msg(harden_spectre(&mut func, SpectrePolicy::Slh), "pointer clamp");
        assert_eq!(report.index_clamps_inserted, 0);
        assert_eq!(report.ptr_clamps_inserted, 1);
    }

    #[test]
    fn shared_select_dag_requires_a_prior_upper_bound_on_the_index() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let params = [Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::I64)];
        let sig = b.sig(Conv::C, Variadic::No, &params, &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let base = b.param(Ty::PTR);
        let idx = b.param(Ty::I64);
        let len = b.param(Ty::I64);
        let nonzero = b.icmp(IntCond::Ne, idx, len);
        b.assume(nonzero);
        let upper = b.icmp(IntCond::Ult, idx, len);
        let mut ptr = b.ptr_add(Flags::NONE, base, idx);
        for _ in 0..64 {
            ptr = b.select(Flags::NONE, upper, ptr, ptr);
        }
        let val = b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::default());
        b.assume(upper);
        b.ret(&[val]);
        let func = must_ok_msg(b.finish_checked(), "valid select DAG");
        assert!(matches!(
            verify_slh_coverage(func.view(), TestHeap),
            Err(TenantViolation::UnprotectedSpeculativeLoad { .. })
        ));
    }

    #[test]
    fn slh_pass_hardens_dynamic_load_and_verifier_rejects_unprotected_load() {
        let alloc = TestHeap;
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let _fuel = b.param(Ty::PTR);
        let base = b.param(Ty::PTR);
        let dyn_idx = b.param(Ty::I64);
        let dyn_ptr = b.ptr_add(Flags::NONE, base, dyn_idx);
        let val = b.load(Ty::I64, Flags::NONE, dyn_ptr, 0, MemAttrs::default());
        b.ret(&[val]);
        let mut func = must_ok_msg(b.finish_checked(), "valid dynamic load");

        must_ok_msg(
            instrument_fuel(&mut func, FuelPolicy::Enabled(FuelConfig::trap_on_param(0))),
            "instrument fuel",
        );

        // Before SLH hardening, verify_slh_coverage MUST reject the dynamic load!
        assert!(matches!(
            verify_slh_coverage(func.view(), alloc),
            Err(TenantViolation::UnprotectedSpeculativeLoad { .. })
        ));

        // Run mark_speculative_load_hardening -> inserts `select unpredictable` clamp (`csel+csdb`).
        let report = must_ok_msg(mark_speculative_load_hardening(&mut func), "SLH mark");
        assert_eq!(report.dynamic_loads_hardened, 1);

        // Now verify_slh_coverage AND full TenantProofCheck::certify pass!
        let slh_proof = must_ok_msg(verify_slh_coverage(func.view(), alloc), "SLH verified");
        assert_eq!(slh_proof.guarded_dynamic_loads(), 1);

        let owner = Erased::new(alloc);
        let layout = clean_layout(owner.handle());
        let verified = must_ok_msg(
            TenantProofCheck::certify(
                func.view(),
                &layout,
                clean_attestation(),
                TenantPolicy::strict(64),
                alloc,
            ),
            "certify after SLH",
        );
        assert_eq!(verified.cert().slh_guarded_loads, 1);
    }

    #[test]
    fn tenant_gate_rejects_raw_timers_atomics_and_every_invariant_violation() {
        let alloc = TestHeap;
        let mut func = build_loop_fn(alloc);
        must_ok_msg(
            instrument_fuel(&mut func, FuelPolicy::Enabled(FuelConfig::trap_on_param(0))),
            "instrument fuel",
        );
        let owner = Erased::new(alloc);
        let layout = clean_layout(owner.handle());
        let policy = TenantPolicy::strict(64);

        // 1. forbid_unsafe == false
        let mut bad = clean_attestation();
        bad.forbid_unsafe = false;
        assert_eq!(
            TenantProofCheck::certify(func.view(), &layout, bad, policy, alloc),
            Err(TenantViolation::UnsafeNotForbidden)
        );

        // 2. non-empty syscall_mask
        let mut bad = clean_attestation();
        bad.syscall_mask = 1 << 3;
        assert!(matches!(
            TenantProofCheck::certify(func.view(), &layout, bad, policy, alloc),
            Err(TenantViolation::NotSansIo { syscall_mask: 8, .. })
        ));

        // 3. global alloc allowed
        let mut bad = clean_attestation();
        bad.no_global_alloc = false;
        assert_eq!(
            TenantProofCheck::certify(func.view(), &layout, bad, policy, alloc),
            Err(TenantViolation::GlobalAllocAllowed)
        );

        // 4. state_bytes > max_state_bytes
        assert_eq!(
            TenantProofCheck::certify(
                func.view(),
                &layout,
                clean_attestation(),
                TenantPolicy::strict(16),
                alloc,
            ),
            Err(TenantViolation::StateSizeExceeded { actual: 32, max: 16 })
        );

        // 5. pinned slot in state layout
        let mut pinned = clean_layout(owner.handle());
        with alloc = owner.handle() {
            pinned.fields.push(StateField {
                what: Saved::Slot(SlotId(0)),
                offset: 0,
                size: 8,
                align: 3,
                ty: Ty::NONE,
            });
        }
        assert!(matches!(
            TenantProofCheck::certify(func.view(), &pinned, clean_attestation(), policy, alloc),
            Err(TenantViolation::DurableFrame(DurableViolation::PinnedSlotInState { .. }))
        ));

        // 6. shared-memory atomic in LIR (Spectre counter-thread defense)
        let mut ba = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = ba.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::PTR)],
            &[Param::of(Ty::I64)],
        );
        ba.set_signature(sig);
        let e = ba.create_block(BlockKind::Normal);
        ba.begin(e);
        let _f = ba.param(Ty::PTR);
        let p = ba.param(Ty::PTR);
        let v = ba.atomic_load(Ty::I64, Flags::NONE.with_ordering(Ordering::SeqCst), p, MemAttrs::default());
        ba.ret(&[v]);
        let mut atomic_fn = must_ok_msg(ba.finish_checked(), "valid atomic fn");
        must_ok_msg(
            instrument_fuel(&mut atomic_fn, FuelPolicy::Enabled(FuelConfig::trap_on_param(0))),
            "fuel atomic fn",
        );
        assert!(matches!(
            TenantProofCheck::certify(atomic_fn.view(), &layout, clean_attestation(), policy, alloc),
            Err(TenantViolation::SharedThreadForbidden { op: Some(Op::AtomicLoad), .. })
        ));

        // 7. raw hardware timer intrinsic (`llvm.readcyclecounter` / `cntvct_el0`) in LIR
        let mut bt = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = bt.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
        let intr_sig = bt.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
        let intr = bt.intrinsic("llvm.readcyclecounter", intr_sig);
        bt.set_signature(sig);
        let e = bt.create_block(BlockKind::Normal);
        bt.begin(e);
        let _f = bt.param(Ty::PTR);
        let cyc = bt.target_intrinsic(intr, &[]);
        bt.ret(&[cyc]);
        let mut timer_fn = must_ok_msg(bt.finish_checked(), "valid timer fn");
        must_ok_msg(
            instrument_fuel(&mut timer_fn, FuelPolicy::Enabled(FuelConfig::trap_on_param(0))),
            "fuel timer fn",
        );
        assert!(matches!(
            TenantProofCheck::certify(timer_fn.view(), &layout, clean_attestation(), policy, alloc),
            Err(TenantViolation::RawTimerForbidden { inst: Some(_), .. })
        ));

        // Ensure SuspendPointId is cleanly accessible
        assert_ne!(layout.suspend_point_id(0), Some(SuspendPointId(0)));
    }

    #[test]
    fn harden_spectre_off_is_zero_diff_and_slh_clamps_bounds_checked_index() {
        let alloc = TestHeap;

        // Build `get(fuel: ptr, base: ptr, idx: i64, len: i64) -> i64`:
        //   if idx < len { load(base + idx) } else { 0 }
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let [entry, in_bounds, oob] = [(); 3].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let _fuel = b.param(Ty::PTR);
        let base = b.param(Ty::PTR);
        let idx = b.param(Ty::I64);
        let len = b.param(Ty::I64);
        let cond = b.icmp(IntCond::Ult, idx, len);
        b.br(Flags::NONE, cond, (in_bounds, &[]), (oob, &[]));

        b.begin(in_bounds);
        let p = b.ptr_add(Flags::NONE, base, idx);
        let v = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::default());
        b.ret(&[v]);

        b.begin(oob);
        let z = b.iconst(Ty::I64, 0);
        b.ret(&[z]);

        let mut func = must_ok_msg(b.finish_checked(), "valid bounds-checked load");
        must_ok_msg(
            instrument_fuel(&mut func, FuelPolicy::Enabled(FuelConfig::trap_on_param(0))),
            "instrument fuel",
        );

        // 1. SpectrePolicy::Off is a 100% bit-for-bit zero-diff no-op.
        let before = func.clone();
        let off_rep = must_ok_msg(harden_spectre(&mut func, SpectrePolicy::Off), "Off succeeds");
        assert_eq!(off_rep, SpectreReport::OFF);
        assert_eq!(before.view(), func.view());

        // 2. SpectrePolicy::Slh inserts branchless `select unpredictable (idx < len), idx, 0` clamp!
        let slh_rep = must_ok_msg(harden_spectre(&mut func, SpectrePolicy::Slh), "Slh succeeds");
        assert_eq!(slh_rep.policy, SpectrePolicy::Slh);
        assert_eq!(slh_rep.index_clamps_inserted, 1);
        assert_eq!(slh_rep.ptr_clamps_inserted, 0);
        let slh_proof = must_ok_msg(
            verify_slh_coverage(func.view(), alloc),
            "SLH verified after index clamp",
        );
        assert_eq!(slh_proof.guarded_dynamic_loads(), 1);

        // 3. Certify under SpectrePolicy::Strict and verify SpectrePolicy round-trips in TenantCert.
        let owner = Erased::new(alloc);
        let layout = clean_layout(owner.handle());
        let verified = must_ok_msg(
            TenantProofCheck::certify(
                func.view(),
                &layout,
                clean_attestation(),
                TenantPolicy::strict(64),
                alloc,
            ),
            "certify strict",
        );
        assert_eq!(verified.cert().spectre_policy, SpectrePolicy::Strict);
        let wire = verified.cert().encode_fixed();
        let decoded = must_ok_msg(TenantCert::decode_and_verify(&wire), "decode strict cert");
        assert_eq!(decoded.cert().spectre_policy, SpectrePolicy::Strict);
    }
}
