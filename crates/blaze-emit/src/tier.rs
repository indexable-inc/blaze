//! The Reference and Fast tiers behind piece 0's seam (WAVE-BACKEND.md piece A; backend-next.md
//! D97 point 1):
//!
//! - [`Reference`]: today's cell emitter ([`emit_record`]) with its `bzcode01` record carried into
//!   the one new form by `blaze_tier::record::from_v1` (D100 point 11), so every tier hands the
//!   harness, the placer and the run path the same [`Emitted`]. It is the oracle tier: the tier
//!   equality harness (`tier_tests.rs`) runs it and every other tier against LIR's evaluator.
//! - [`FastTier`]: the zero-midend, RPO-layout, single-pass bitmask linear-scan cold JIT tier
//!   (`TierName::Fast`) delegating directly to [`crate::Optimizer::fast`] (`EmitProfile::Fast`)
//!   with zero runtime overhead.

use blaze_lir::Verified;
use blaze_own::Alloc;
use blaze_tier::{Arch, Emitted, Machine, Names, Tier, TierError, TierName};

use crate::{EmitError, Isa, Os, RecordEmitError, emit_record};

/// The Fast tier: zero-midend, RPO-layout, single-pass bitmask linear-scan cold JIT codegen
/// (`Optimizer::fast()` / `EmitProfile::Fast`) for AArch64 and x86-64.
///
/// Delegates directly to [`crate::Optimizer::fast`] with zero mid-end rounds and zero runtime
/// overhead, retagging any [`TierError`] to [`TierName::Fast`] so every refusal obeys the seam
/// contract ("Every variant names the tier").
pub struct FastTier;

impl Tier for FastTier {
    const NAME: TierName = TierName::Fast;

    #[inline]
    fn emit<'a>(
        &self,
        func: Verified<'_>,
        names: &dyn Names,
        machine: Machine,
        alloc: Alloc<'a>,
    ) -> Result<Emitted<'a>, TierError> {
        if machine.os == blaze_tier::Os::Device {
            return Err(TierError::Machine { tier: Self::NAME, machine });
        }
        crate::Optimizer::fast()
            .emit(func, names, machine, alloc)
            .map_err(|err| retag_tier_error(err, Self::NAME))
    }
}

/// Retags a [`TierError`] raised inside [`crate::Optimizer::fast`] so every refusal emitted by
/// [`FastTier`] names `tier` (`TierName::Fast`).
#[inline]
fn retag_tier_error(err: TierError, tier: TierName) -> TierError {
    match err {
        TierError::Refused { inst, what, .. } => TierError::Refused { tier, inst, what },
        TierError::NoName { of, .. } => TierError::NoName { tier, of },
        TierError::Machine { machine, .. } => TierError::Machine { tier, machine },
        TierError::Table { error, .. } => TierError::Table { tier, error },
        TierError::TooLarge { what, .. } => TierError::TooLarge { tier, what },
        TierError::Record { error, .. } => TierError::Record { tier, error },
        TierError::Pass { pass, error, .. } => TierError::Pass { tier, pass, error },
        TierError::PassBrokeVerify { pass, why, .. } => {
            TierError::PassBrokeVerify { tier, pass, why }
        }
    }
}

/// The Reference tier: every value in its stack cell, arm64 only.
pub struct Reference;

impl Tier for Reference {
    const NAME: TierName = TierName::Reference;

    fn emit<'a>(&self, func: Verified<'_>, names: &dyn Names, machine: Machine, alloc: Alloc<'a>) -> Result<Emitted<'a>, TierError> {
        if machine.arch != Arch::Arm64 {
            return Err(TierError::Machine { tier: Self::NAME, machine });
        }
        let os = match machine.os {
            blaze_tier::Os::MacOs => Os::MacOs,
            blaze_tier::Os::Linux => Os::Linux,
            blaze_tier::Os::Device => return Err(TierError::Machine { tier: Self::NAME, machine }),
        };
        // Feature bits other than LSE permit code this tier never emits: base code runs on any
        // machine that has them.
        let isa = Isa { arch: crate::Arch::Arm64, lse: machine.features & Machine::LSE != 0, os };
        // The routine table is the seam's input (`Names::routines`, D197 root 6 piece (a)): an
        // `f128` operation calls its routine where the caller binds it and is refused naming it
        // where not. Which routines the function calls is in the record's function targets, so
        // the seam's form needs no `Called` of its own.
        // Its source-position slots, part alignments and trap rows go into the form's own
        // columns (`bzcode08`), whole.
        let (record, _called) = emit_record(func, names, &names.routines(), isa, alloc).map_err(refused)?;
        Ok(record)
    }
}

/// The cell emitter's refusal as the seam's: the instruction where the emitter names one, and its
/// static reason. A name the caller lacks stays [`TierError::NoName`].
fn refused(error: RecordEmitError) -> TierError {
    const TIER: TierName = TierName::Reference;
    match error {
        RecordEmitError::Emit(EmitError::Unsupported { inst, op: _, why }) => {
            TierError::Refused { tier: TIER, inst: Some(inst), what: why }
        }
        RecordEmitError::Emit(EmitError::NoVia { place: _ }) => {
            TierError::Refused { tier: TIER, inst: None, what: "a function reference with no call kind" }
        }
        RecordEmitError::Emit(EmitError::TooLarge { what }) => TierError::TooLarge { tier: TIER, what },
        RecordEmitError::Emit(EmitError::Signature { why }) => TierError::Refused { tier: TIER, inst: None, what: why },
        RecordEmitError::Emit(EmitError::Data { row: _, why }) => TierError::Refused { tier: TIER, inst: None, what: why },
        RecordEmitError::Emit(EmitError::Record { why }) => TierError::Refused { tier: TIER, inst: None, what: why },
        RecordEmitError::Emit(EmitError::Legalize(why)) | RecordEmitError::Legalize(why) => legalize_refused(TIER, why),
        // The seam's refusal holds a static reason only: the line and token stay in the
        // emitter's own error (`EmitError::Asm`'s `Display`).
        RecordEmitError::Emit(EmitError::Asm { inst, line: _, why, token: _ }) => {
            TierError::Refused { tier: TIER, inst: Some(inst), what: why }
        }
        // The cell emitter runs no mid-end pass and no selector: these four come only from the
        // opt tier's path (opt/mod.rs), which shares `EmitError`. Each is carried with its
        // identity under the tier that raised it, never as a Reference refusal.
        RecordEmitError::Emit(EmitError::Pass { pass, error }) => {
            TierError::Pass { tier: TierName::Optimizer, pass: pass.as_str(), error }
        }
        RecordEmitError::Emit(EmitError::PassBrokeVerify { pass, why }) => {
            TierError::PassBrokeVerify { tier: TierName::Optimizer, pass: pass.as_str(), why }
        }
        // The selector's own refusal, which names its tier and instruction; the selector and op
        // stay in `EmitError::Selector`, which the seam's error has no field for.
        RecordEmitError::Emit(EmitError::Selector { selector: _, inst: _, op: _, error }) => error,
        RecordEmitError::NoSymbol { of } => TierError::NoName { tier: TIER, of },
        RecordEmitError::CName { of: _ } => {
            TierError::Refused { tier: TIER, inst: None, what: "a C name given for a reference other than a function or a static" }
        }
        RecordEmitError::CAddend { of: _, addend: _ } => {
            TierError::Refused { tier: TIER, inst: None, what: "data holding a C name's address plus an addend" }
        }
        // The seam hands no trap sources (`emit_record`'s are none), so none is past the end.
        RecordEmitError::TrapOrdinal { ordinal: _, unreachables: _ } => {
            TierError::Refused { tier: TIER, inst: None, what: "a trap source past the function's `unreachable` instructions" }
        }
    }
}

/// Legalize's refusal as the seam's, for the tier `TIER` that ran it (Reference always; Fast for
/// a function holding an `f128`).
pub(crate) fn legalize_refused(tier: TierName, why: blaze_lir::legalize::LegalizeError) -> TierError {
    match why {
        blaze_lir::legalize::LegalizeError::Refused { inst, op: _, what } => TierError::Refused { tier, inst: Some(inst as u32), what },
        blaze_lir::legalize::LegalizeError::NoRoutine(_) => {
            TierError::Refused { tier, inst: None, what: "an `f128` operation whose compiler_builtins routine is not bound (INTRINSICS.md P5b)" }
        }
        blaze_lir::legalize::LegalizeError::Scalable => TierError::Refused { tier, inst: None, what: "a scalable vector" },
        blaze_lir::legalize::LegalizeError::Full { table } => TierError::TooLarge { tier, what: table },
        blaze_lir::legalize::LegalizeError::Verify(_) => {
            TierError::Refused { tier, inst: None, what: "legalize's output does not verify (a bug of blaze-lir's legalize)" }
        }
    }
}

#[cfg(test)]
mod tests {
    use blaze_lir::verify;
    use blaze_own::{Alloc, Vec};
    use blaze_tier::record::{encode, read, seal};
    use blaze_tier::{Arch, Machine, Named, Names, Os, Outside, RoutinePlaces, Tier, TierError, TierName, first_tier};

    use super::FastTier;

    struct Nameless;

    impl Names for Nameless {
        fn name(&self, _: Outside) -> Option<Named<'_>> {
            None
        }

        fn routines(&self) -> RoutinePlaces {
            RoutinePlaces::NONE
        }
    }

    #[test]
    fn fast_tier_compiles_real_lir_to_code_record_arm64_and_x86_64() {
        assert_eq!(FastTier::NAME, TierName::Fast);

        let func = crate::tests::sum_func();
        let verified = verify(func.view()).expect("sum_func must be verified LIR");

        let arm64 = Machine {
            arch: Arch::Arm64,
            os: if cfg!(target_os = "macos") { Os::MacOs } else { Os::Linux },
            features: Machine::LSE,
        };
        assert_eq!(first_tier(func.view(), arm64, false), FastTier::NAME);
        let a64_emitted = FastTier
            .emit(verified, &Nameless, arm64, Alloc::global())
            .expect("FastTier must emit verified arm64 LIR");
        assert!(!a64_emitted.code.is_empty(), "FastTier arm64 code must be non-empty");
        assert!(!a64_emitted.is_x86_64, "arm64 record must not set is_x86_64");
        let a64_sealed = seal(a64_emitted).expect("FastTier arm64 Emitted must seal");
        let mut a64_bytes = Vec::new_in(Alloc::global());
        encode(&a64_sealed, &mut a64_bytes);
        let a64_view = read(a64_bytes.as_slice()).expect("sealed FastTier arm64 CodeRecord must read");
        assert!(!a64_view.code().is_empty());
        assert!(!a64_view.is_x86_64());

        let x64 = Machine {
            arch: Arch::X86_64,
            os: Os::Linux,
            features: Machine::X64_LEVEL,
        };
        assert_eq!(first_tier(func.view(), x64, false), FastTier::NAME);
        let x64_emitted = FastTier
            .emit(verified, &Nameless, x64, Alloc::global())
            .expect("FastTier must emit verified x86-64 LIR");
        assert!(!x64_emitted.code.is_empty(), "FastTier x86-64 code must be non-empty");
        assert!(x64_emitted.is_x86_64, "x86-64 record must set is_x86_64");
        let x64_sealed = seal(x64_emitted).expect("FastTier x86-64 Emitted must seal");
        let mut x64_bytes = Vec::new_in(Alloc::global());
        encode(&x64_sealed, &mut x64_bytes);
        let x64_view = read(x64_bytes.as_slice()).expect("sealed FastTier x86-64 CodeRecord must read");
        assert!(!x64_view.code().is_empty());
        assert!(x64_view.is_x86_64());
    }

    #[test]
    fn fast_tier_refuses_gpu_and_device_machines_naming_fast() {
        let func = crate::tests::sum_func();
        let verified = verify(func.view()).expect("sum_func must be verified LIR");

        for machine in [
            Machine { arch: Arch::Nvptx64, os: Os::Device, features: 0 },
            Machine { arch: Arch::Amdgpu, os: Os::Device, features: 0 },
            Machine { arch: Arch::Arm64, os: Os::Device, features: 0 },
        ] {
            let err = FastTier
                .emit(verified, &Nameless, machine, Alloc::global())
                .err()
                .expect("FastTier must refuse GPU and Device machines");
            assert_eq!(
                err,
                TierError::Machine { tier: TierName::Fast, machine },
                "FastTier refusal must name TierName::Fast, never leak Optimizer"
            );
        }
    }
}
