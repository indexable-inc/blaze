//! Compute Contract Checking: `Blaze2027` Closed Effects, GPU Device Eligibility,
//! Lexical `with numeric(...)` Refinement, and Convergent Reduction Uniformity
//! (`blaze-typeck::rules::compute_contracts`).
//!
//! Enforces Blaze's compute contracts in a bounded, fixed-stack, `#![no_std]` sans-IO checker
//! with zero heap allocation (Rule 18, Rule 74, Rule 75):
//!
//! 1. **Edition-gated closed effects**: under [`BlazeEdition::Blaze2027`]
//!    (`closed_effects_by_default() == true`), every effect performed by a body must be declared
//!    in its `expect(..)` signature; under [`BlazeEdition::Blaze2026_11`] or plain Rust editions
//!    (`None`), unmarked host bodies remain open.
//! 2. **GPU/compute device eligibility**: inside a device body (`device_mode: Some(mode)`),
//!    verifies effects via [`check_device_eligible`] and mints a sealed [`DeviceProof`] token
//!    (Rule 74), rejecting host-only effects (`alloc`, `block`, `diverge`, `state`, `suspend`,
//!    and `panic` in [`DeviceMode::StrictNoPanic`]).
//! 3. **Lexical `with numeric(...)` scope stack**: tracks active [`NumericContract`] scopes up
//!    to [`MAX_NUMERIC_SCOPE_DEPTH`] (`32`) starting at [`NumericContract::STRICT`], verifies
//!    callee refinement via [`check_numeric_refinement`] to mint a zero-sized [`NumericProof`],
//!    and gates online/tree reductions (`allows_online_reduction`) and tensor-core lowering
//!    (`allows_tensor_core`).
//! 4. **Convergent reduction uniformity**: rejects workgroup- or subgroup-convergent reductions
//!    invoked under divergent control flow ([`Uniformity`]).

#![blaze::sans_io]
#![forbid(unsafe_code)]

use core::fmt;

use blaze_ty::effect_ty::{
    DeviceIneligibleReason, DeviceMode, DeviceProof, EffectSet, check_device_eligible,
};
use blaze_ty::numeric_contract::{
    NumericContract, NumericContractError, NumericProof, check_numeric_refinement,
};
use edition::BlazeEdition;

use crate::rules::uniformity::Uniformity;

/// Maximum lexical nesting depth for `with numeric(...)` scopes (Rule 18: bounded stack).
///
/// Depth `1` is the implicit root [`NumericContract::STRICT`] frame; up to
/// `MAX_NUMERIC_SCOPE_DEPTH - 1` nested `with numeric(...)` blocks may be active at once.
pub const MAX_NUMERIC_SCOPE_DEPTH: u8 = 32;

const MAX_NUMERIC_STACK: usize = blaze_own::blaze_int::Cast::<u8, usize>::widen(MAX_NUMERIC_SCOPE_DEPTH) - 1;

/// Typed diagnostic emitted by [`ComputeContractChecker`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ComputeContractDiag {
    /// Under [`BlazeEdition::Blaze2027`] (`closed_effects_by_default`), the body performed
    /// effects (`alloc`, `panic`, `block`, `diverge`, `state`, `suspend`, `convergent`) not
    /// listed in its `expect(..)` declaration.
    UndeclaredEffectInBlaze2027 { missing: EffectSet },
    /// A GPU/compute device body performed effects forbidden under its [`DeviceMode`].
    DeviceIneligible(DeviceIneligibleReason),
    /// A callee's [`NumericContract`] failed to refine the active lexical `with numeric(...)`
    /// scope contract.
    NumericRefinementViolation(NumericContractError),
    /// Nesting of `with numeric(...)` scopes exceeded [`MAX_NUMERIC_SCOPE_DEPTH`].
    NumericStackOverflow { max_depth: u8 },
    /// A workgroup- or subgroup-convergent reduction was attempted under insufficiently uniform
    /// control flow (e.g. [`Uniformity::Varying`]).
    DivergentReduction { required: Uniformity, found: Uniformity },
}

blaze_own::enum_from!(ComputeContractDiag {
    DeviceIneligible(DeviceIneligibleReason),
    NumericRefinementViolation(NumericContractError),
});

impl fmt::Display for ComputeContractDiag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            ComputeContractDiag::UndeclaredEffectInBlaze2027 { missing } => {
                write!(
                    f,
                    "undeclared effects '{missing}' in `blaze-2027` closed-effect body: declare them in `expect(..)`"
                )
            }
            ComputeContractDiag::DeviceIneligible(reason) => fmt::Display::fmt(&reason, f),
            ComputeContractDiag::NumericRefinementViolation(err) => fmt::Display::fmt(&err, f),
            ComputeContractDiag::NumericStackOverflow { max_depth } => {
                write!(
                    f,
                    "lexical `with numeric(...)` nesting exceeded maximum depth of {max_depth}"
                )
            }
            ComputeContractDiag::DivergentReduction { required, found } => {
                write!(
                    f,
                    "convergent reduction requires '{}' control flow, but enclosing control flow is '{}'",
                    required.as_str(),
                    found.as_str()
                )
            }
        }
    }
}

impl core::error::Error for ComputeContractDiag {}

/// Bounded, fixed-stack, zero-allocation sans-IO compute contract checker for one function body.
///
/// Combines:
/// - [`BlazeEdition::closed_effects_by_default`] closed-effect enforcement,
/// - GPU [`DeviceMode`] eligibility verification returning [`DeviceProof`],
/// - a bounded lexical stack of [`NumericContract`] scopes (`[NumericContract; 32]`) returning
///   [`NumericProof`] on callee refinement checks, and
/// - current control-flow [`Uniformity`] verification for convergent reductions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ComputeContractChecker {
    edition: Option<BlazeEdition>,
    closed_effects_default: bool,
    declared_effects: EffectSet,
    device_mode: Option<DeviceMode>,
    current_numeric: NumericContract,
    numeric_stack: [NumericContract; MAX_NUMERIC_STACK],
    numeric_depth: u8,
    ctrl_uniformity: Uniformity,
}

impl ComputeContractChecker {
    /// Creates a checker configured for `edition`, `declared_effects` (`expect(..)`), and
    /// optional GPU `device_mode`.
    ///
    /// Starts with a single root [`NumericContract::STRICT`] scope (`numeric_depth == 1`) and
    /// [`Uniformity::Uniform`] control flow.
    #[inline]
    pub const fn for_edition(
        edition: Option<BlazeEdition>,
        declared_effects: EffectSet,
        device_mode: Option<DeviceMode>,
    ) -> Self {
        let closed_effects_default = match edition {
            Some(ed) => ed.closed_effects_by_default(),
            None => false,
        };
        Self {
            edition,
            closed_effects_default,
            declared_effects,
            device_mode,
            current_numeric: NumericContract::STRICT,
            numeric_stack: [NumericContract::STRICT; MAX_NUMERIC_STACK],
            numeric_depth: 1,
            ctrl_uniformity: Uniformity::Uniform,
        }
    }

    /// Blaze edition governing this body (`None` for plain Rust editions).
    #[inline]
    pub const fn edition(&self) -> Option<BlazeEdition> {
        self.edition
    }

    /// Whether undeclared effects are rejected by default for this body (`true` on `Blaze2027`).
    #[inline]
    pub const fn closed_effects_by_default(&self) -> bool {
        self.closed_effects_default
    }

    /// Declared `expect(..)` effects on the function signature.
    #[inline]
    pub const fn declared_effects(&self) -> EffectSet {
        self.declared_effects
    }

    /// Active GPU/compute device mode, if this body executes on a device.
    #[inline]
    pub const fn device_mode(&self) -> Option<DeviceMode> {
        self.device_mode
    }

    /// Current control-flow uniformity level tracked for convergent reductions.
    #[inline]
    pub const fn ctrl_uniformity(&self) -> Uniformity {
        self.ctrl_uniformity
    }

    /// Sets the active control-flow uniformity level (for syncing with `UniformityTracker` or
    /// restoring uniformity after exiting a branch).
    #[inline]
    pub fn set_ctrl_uniformity(&mut self, uniformity: Uniformity) {
        self.ctrl_uniformity = uniformity;
    }

    /// Joins `branch` into the active control-flow uniformity and returns the new joined level.
    #[inline]
    pub fn join_ctrl_uniformity(&mut self, branch: Uniformity) -> Uniformity {
        self.ctrl_uniformity = self.ctrl_uniformity.join(branch);
        self.ctrl_uniformity
    }

    /// Current active depth of the lexical `with numeric(...)` stack (`1..=32`).
    #[inline]
    pub const fn numeric_depth(&self) -> u8 {
        self.numeric_depth
    }

    /// Active [`NumericContract`] at the top of the lexical scope stack.
    #[inline]
    pub const fn current_numeric(&self) -> NumericContract {
        self.current_numeric
    }

    /// Enters a nested lexical `with numeric(inner)` scope.
    ///
    /// Returns [`ComputeContractDiag::NumericStackOverflow`] if nesting would exceed
    /// [`MAX_NUMERIC_SCOPE_DEPTH`].
    #[inline]
    pub fn push_numeric_scope(
        &mut self,
        inner: NumericContract,
    ) -> Result<(), ComputeContractDiag> {
        let slot = self.numeric_depth.checked_sub(1)
            .and_then(|idx| self.numeric_stack.get_mut(usize::from(idx)))
            .ok_or(ComputeContractDiag::NumericStackOverflow {
                max_depth: MAX_NUMERIC_SCOPE_DEPTH,
            })?;
        *slot = core::mem::replace(&mut self.current_numeric, inner);
        self.numeric_depth += 1;
        Ok(())
    }

    /// Exits the innermost lexical `with numeric(...)` scope, returning the popped contract.
    ///
    /// Returns `None` when already at the root [`NumericContract::STRICT`] frame (depth `1`).
    #[inline]
    pub fn pop_numeric_scope(&mut self) -> Option<NumericContract> {
        let idx = usize::from(self.numeric_depth.checked_sub(2)?);
        let slot = self.numeric_stack.get_mut(idx)?;
        let parent = core::mem::replace(slot, NumericContract::STRICT);
        self.numeric_depth -= 1;
        Some(core::mem::replace(&mut self.current_numeric, parent))
    }

    /// Verifies the body's observed `actual` [`EffectSet`] against both GPU device eligibility
    /// (when `device_mode` is `Some`) and [`BlazeEdition::Blaze2027`] closed-effect defaults.
    ///
    /// Returns:
    /// - `Ok(Some(proof))` with a sealed [`DeviceProof`] (Rule 74) for a valid device body,
    /// - `Ok(None)` for a valid host body, or
    /// - `Err(ComputeContractDiag::DeviceIneligible(..))` /
    ///   `Err(ComputeContractDiag::UndeclaredEffectInBlaze2027 { .. })` on contract violation.
    #[inline]
    pub const fn check_body_effects(
        &self,
        actual: EffectSet,
    ) -> Result<Option<DeviceProof>, ComputeContractDiag> {
        let proof = match self.device_mode {
            Some(mode) => match check_device_eligible(actual, mode) {
                Ok(p) => Some(p),
                Err(reason) => return Err(ComputeContractDiag::DeviceIneligible(reason)),
            },
            None => None,
        };

        if self.closed_effects_default {
            let allowed_declared = if self.device_mode.is_some() {
                self.declared_effects.union(EffectSet::DEVICE)
            } else {
                self.declared_effects
            };
            let missing = actual.difference(allowed_declared);
            if !missing.is_pure() {
                return Err(ComputeContractDiag::UndeclaredEffectInBlaze2027 { missing });
            }
        }

        Ok(proof)
    }

    /// Verifies that calling a callee with `callee_contract` refines the active lexical
    /// [`NumericContract`] (`callee_contract ⊑ self.current_numeric()`), minting a zero-sized
    /// [`NumericProof`] witness (Rule 74) on success.
    #[inline]
    pub const fn check_callee_numeric(
        &self,
        callee_contract: NumericContract,
    ) -> Result<NumericProof, ComputeContractDiag> {
        match check_numeric_refinement(callee_contract, self.current_numeric()) {
            Ok(proof) => Ok(proof),
            Err(err) => Err(ComputeContractDiag::NumericRefinementViolation(err)),
        }
    }

    /// Verifies that a workgroup- or subgroup-convergent reduction requiring `required`
    /// uniformity executes under sufficiently uniform control flow (`ctrl_uniformity <= required`).
    #[inline]
    pub const fn check_convergent_reduction(
        &self,
        required: Uniformity,
    ) -> Result<(), ComputeContractDiag> {
        if self.ctrl_uniformity.satisfies(required) {
            Ok(())
        } else {
            Err(ComputeContractDiag::DivergentReduction {
                required,
                found: self.ctrl_uniformity,
            })
        }
    }

    /// Returns `true` iff the active lexical [`NumericContract`] permits non-fixed-order
    /// online/tree reductions (`REASSOCIATE` without `DETERMINISTIC`).
    #[inline]
    pub const fn allows_online_reduction(&self) -> bool {
        self.current_numeric().allows_online_reduction()
    }

    /// Returns `true` iff the active lexical [`NumericContract`] permits hardware tensor-core
    /// matrix-multiply-accumulate lowering (`CONTRACT_FMA` + `REASSOCIATE` + widened accumulator).
    #[inline]
    pub const fn allows_tensor_core(&self) -> bool {
        self.current_numeric().allows_tensor_core()
    }
}

#[cfg(test)]
mod tests {
    use core::fmt::Write as _;

    use blaze_own::FixedString;
    use blaze_ty::effect_ty::{DeviceMode, EffectSet};
    use blaze_ty::numeric_contract::{
        AccumTy, NumericContract, NumericContractError, NumericFlags, NumericProof,
    };
    use edition::BlazeEdition;

    use super::{ComputeContractChecker, ComputeContractDiag, MAX_NUMERIC_SCOPE_DEPTH};
    use crate::rules::uniformity::Uniformity;

    fn fmt_diag(diag: ComputeContractDiag) -> FixedString<256> {
        let mut out = FixedString::new();
        write!(&mut out, "{diag}").expect("diagnostic fits in FixedString<256>");
        out
    }

    #[test]
    fn blaze_2027_enforces_closed_effects_by_default_while_2026_11_stays_open() {
        // Blaze2027 with `declared = PURE` rejects undeclared `ALLOC`, `PANIC`, `BLOCK`, `DIVERGE`.
        let strict_2027 =
            ComputeContractChecker::for_edition(Some(BlazeEdition::Blaze2027), EffectSet::PURE, None);
        assert_eq!(strict_2027.edition(), Some(BlazeEdition::Blaze2027));
        assert!(strict_2027.closed_effects_by_default());
        assert_eq!(strict_2027.check_body_effects(EffectSet::PURE), Ok(None));

        let alloc_err = strict_2027.check_body_effects(EffectSet::ALLOC).unwrap_err();
        assert_eq!(
            alloc_err,
            ComputeContractDiag::UndeclaredEffectInBlaze2027 { missing: EffectSet::ALLOC }
        );
        assert!(fmt_diag(alloc_err).as_str().contains("expect(alloc)"));

        let panic_err = strict_2027.check_body_effects(EffectSet::PANIC).unwrap_err();
        assert_eq!(
            panic_err,
            ComputeContractDiag::UndeclaredEffectInBlaze2027 { missing: EffectSet::PANIC }
        );

        let block_diverge = EffectSet::BLOCK.union(EffectSet::DIVERGE);
        assert_eq!(
            strict_2027.check_body_effects(block_diverge),
            Err(ComputeContractDiag::UndeclaredEffectInBlaze2027 { missing: block_diverge })
        );

        // Declaring `expect(alloc)` in Blaze2027 accepts `ALLOC` and `PURE`, rejects extra `PANIC`.
        let alloc_2027 = ComputeContractChecker::for_edition(
            Some(BlazeEdition::Blaze2027),
            EffectSet::ALLOC,
            None,
        );
        assert_eq!(alloc_2027.check_body_effects(EffectSet::PURE), Ok(None));
        assert_eq!(alloc_2027.check_body_effects(EffectSet::ALLOC), Ok(None));
        assert_eq!(
            alloc_2027.check_body_effects(EffectSet::ALLOC.union(EffectSet::PANIC)),
            Err(ComputeContractDiag::UndeclaredEffectInBlaze2027 { missing: EffectSet::PANIC })
        );

        // Blaze2026_11 and plain Rust editions (`None`) remain open by default.
        for open_edition in [Some(BlazeEdition::Blaze2026_11), None] {
            let open = ComputeContractChecker::for_edition(open_edition, EffectSet::PURE, None);
            assert!(!open.closed_effects_by_default());
            assert_eq!(open.check_body_effects(EffectSet::PURE), Ok(None));
            assert_eq!(open.check_body_effects(EffectSet::ALLOC), Ok(None));
            assert_eq!(open.check_body_effects(EffectSet::PANIC), Ok(None));
            assert_eq!(open.check_body_effects(EffectSet::HOST_ALL), Ok(None));
        }
    }

    #[test]
    fn device_body_returns_device_proof_and_rejects_host_effects() {
        // Pure device body earns a sealed `DeviceProof` in both modes and both editions.
        for ed in [Some(BlazeEdition::Blaze2027), Some(BlazeEdition::Blaze2026_11), None] {
            for mode in [DeviceMode::StrictNoPanic, DeviceMode::TrapOnPanic] {
                let checker =
                    ComputeContractChecker::for_edition(ed, EffectSet::PURE, Some(mode));
                assert_eq!(checker.device_mode(), Some(mode));

                let pure_proof = checker
                    .check_body_effects(EffectSet::PURE)
                    .expect("pure device body must pass")
                    .expect("device body must mint DeviceProof");
                assert_eq!(pure_proof.mode(), mode);

                let dev_proof = checker
                    .check_body_effects(EffectSet::DEVICE)
                    .expect("DEVICE-marked pure body must pass")
                    .expect("device body must mint DeviceProof");
                assert_eq!(dev_proof.mode(), mode);
            }
        }

        // `TrapOnPanic` accepts `PANIC` (when declared in Blaze2027 or open in Blaze2026_11);
        // `StrictNoPanic` rejects `PANIC` with `DeviceIneligible`.
        let trap_2027_declared = ComputeContractChecker::for_edition(
            Some(BlazeEdition::Blaze2027),
            EffectSet::PANIC,
            Some(DeviceMode::TrapOnPanic),
        );
        let trap_proof = trap_2027_declared
            .check_body_effects(EffectSet::PANIC)
            .expect("declared panic allowed in TrapOnPanic")
            .expect("returns DeviceProof");
        assert_eq!(trap_proof.mode(), DeviceMode::TrapOnPanic);

        let trap_2027_undeclared = ComputeContractChecker::for_edition(
            Some(BlazeEdition::Blaze2027),
            EffectSet::PURE,
            Some(DeviceMode::TrapOnPanic),
        );
        assert_eq!(
            trap_2027_undeclared.check_body_effects(EffectSet::PANIC),
            Err(ComputeContractDiag::UndeclaredEffectInBlaze2027 { missing: EffectSet::PANIC })
        );

        let strict_device = ComputeContractChecker::for_edition(
            Some(BlazeEdition::Blaze2027),
            EffectSet::PANIC,
            Some(DeviceMode::StrictNoPanic),
        );
        let strict_panic_err = strict_device.check_body_effects(EffectSet::PANIC).unwrap_err();
        let ComputeContractDiag::DeviceIneligible(reason) = strict_panic_err else {
            panic!("expected DeviceIneligible for panic in StrictNoPanic, got {strict_panic_err:?}");
        };
        assert_eq!(reason.mode(), DeviceMode::StrictNoPanic);
        assert_eq!(reason.forbidden(), EffectSet::PANIC);
        assert!(reason.is_panic_only_in_strict());

        // `ALLOC`, `BLOCK`, `DIVERGE`, `STATE`, and `SUSPEND` are rejected in both device modes.
        for forbidden in [
            EffectSet::ALLOC,
            EffectSet::BLOCK,
            EffectSet::DIVERGE,
            EffectSet::STATE,
            EffectSet::SUSPEND,
        ] {
            for mode in [DeviceMode::StrictNoPanic, DeviceMode::TrapOnPanic] {
                let checker = ComputeContractChecker::for_edition(
                    Some(BlazeEdition::Blaze2027),
                    forbidden,
                    Some(mode),
                );
                let err = checker.check_body_effects(forbidden).unwrap_err();
                let ComputeContractDiag::DeviceIneligible(reason) = err else {
                    panic!("expected DeviceIneligible for {forbidden} in {mode}, got {err:?}");
                };
                assert_eq!(reason.mode(), mode);
                assert_eq!(reason.forbidden(), forbidden);
                assert!(!reason.is_panic_only_in_strict());
            }
        }
    }

    #[test]
    fn lexical_numeric_scope_stack_and_callee_refinement() {
        let mut checker = ComputeContractChecker::for_edition(
            Some(BlazeEdition::Blaze2027),
            EffectSet::PURE,
            Some(DeviceMode::StrictNoPanic),
        );

        // Root scope is STRICT: no online reductions, no tensor cores, root cannot be popped.
        assert_eq!(checker.current_numeric(), NumericContract::STRICT);
        assert_eq!(checker.numeric_depth(), 1);
        assert!(!checker.allows_online_reduction());
        assert!(!checker.allows_tensor_core());
        assert_eq!(checker.pop_numeric_scope(), None);

        // STRICT scope accepts STRICT callee and rejects TENSOR_CORE_F32 (`ExceedsAllowedRelaxation`).
        let strict_proof: NumericProof =
            checker.check_callee_numeric(NumericContract::STRICT).expect("STRICT refines STRICT");
        assert_eq!(core::mem::size_of_val(&strict_proof), 0);

        let relax_err = checker.check_callee_numeric(NumericContract::TENSOR_CORE_F32).unwrap_err();
        assert_eq!(
            relax_err,
            ComputeContractDiag::NumericRefinementViolation(
                NumericContractError::ExceedsAllowedRelaxation {
                    disallowed: NumericFlags::FAST_COMPUTE,
                    allowed: NumericFlags::NONE,
                }
            )
        );
        assert!(fmt_diag(relax_err).as_str().contains("disallowed relaxations"));

        // Enter `with numeric(TENSOR_CORE_F32)`: enables online reductions & tensor cores,
        // accepts strict f32, REASSOCIATIVE_F32, and TENSOR_CORE_F32 callees.
        checker
            .push_numeric_scope(NumericContract::TENSOR_CORE_F32)
            .expect("push TENSOR_CORE_F32 scope");
        assert_eq!(checker.numeric_depth(), 2);
        assert_eq!(checker.current_numeric(), NumericContract::TENSOR_CORE_F32);
        assert!(checker.allows_online_reduction());
        assert!(checker.allows_tensor_core());

        let strict_f32 = NumericContract {
            accum: AccumTy::F32,
            flags: NumericFlags::STRICT,
            fast_exp_ulp: 0,
        };
        let p_strict_f32 = checker
            .check_callee_numeric(strict_f32)
            .expect("strict f32 refines TENSOR_CORE_F32");
        let p_reassoc = checker
            .check_callee_numeric(NumericContract::REASSOCIATIVE_F32)
            .expect("REASSOCIATIVE_F32 refines TENSOR_CORE_F32");
        let p_tensor = checker
            .check_callee_numeric(NumericContract::TENSOR_CORE_F32)
            .expect("TENSOR_CORE_F32 refines TENSOR_CORE_F32");
        assert_eq!(p_strict_f32, p_reassoc);
        assert_eq!(p_reassoc, p_tensor);

        // `STRICT` (`AccumTy::Native`) fails `AccumPrecisionTooLow` under `TENSOR_CORE_F32` (which
        // requires widened `AccumTy::F32`), whereas a native-accum fast scope accepts `STRICT`,
        // `REASSOCIATIVE_F32`, and `TENSOR_CORE_F32` alike.
        assert_eq!(
            checker.check_callee_numeric(NumericContract::STRICT),
            Err(ComputeContractDiag::NumericRefinementViolation(
                NumericContractError::AccumPrecisionTooLow {
                    actual: AccumTy::Native,
                    required: AccumTy::F32,
                }
            ))
        );

        let fast_native = NumericContract {
            accum: AccumTy::Native,
            flags: NumericFlags::FAST_COMPUTE,
            fast_exp_ulp: 2,
        };
        checker.push_numeric_scope(fast_native).expect("push fast_native scope");
        assert_eq!(checker.numeric_depth(), 3);
        assert!(checker.allows_online_reduction());
        assert!(!checker.allows_tensor_core());
        let p_nat_strict = checker
            .check_callee_numeric(NumericContract::STRICT)
            .expect("STRICT refines fast_native");
        let p_nat_reassoc = checker
            .check_callee_numeric(NumericContract::REASSOCIATIVE_F32)
            .expect("REASSOCIATIVE_F32 refines fast_native");
        let p_nat_tensor = checker
            .check_callee_numeric(NumericContract::TENSOR_CORE_F32)
            .expect("TENSOR_CORE_F32 refines fast_native");
        assert_eq!(p_nat_strict, p_nat_reassoc);
        assert_eq!(p_nat_reassoc, p_nat_tensor);

        // Popping unwinds back to TENSOR_CORE_F32, then restores STRICT cleanly.
        assert_eq!(checker.pop_numeric_scope(), Some(fast_native));
        assert_eq!(checker.current_numeric(), NumericContract::TENSOR_CORE_F32);
        assert!(checker.allows_online_reduction());
        assert!(checker.allows_tensor_core());

        assert_eq!(checker.pop_numeric_scope(), Some(NumericContract::TENSOR_CORE_F32));
        assert_eq!(checker.numeric_depth(), 1);
        assert_eq!(checker.current_numeric(), NumericContract::STRICT);
        assert!(!checker.allows_online_reduction());
        assert!(!checker.allows_tensor_core());
        assert!(checker.check_callee_numeric(NumericContract::TENSOR_CORE_F32).is_err());

        // Bounded stack guard (Rule 18): pushing past `MAX_NUMERIC_SCOPE_DEPTH` returns overflow.
        for _ in 1..MAX_NUMERIC_SCOPE_DEPTH {
            checker
                .push_numeric_scope(NumericContract::REASSOCIATIVE_F32)
                .expect("within depth bound");
        }
        assert_eq!(checker.numeric_depth(), MAX_NUMERIC_SCOPE_DEPTH);
        let overflow = checker.push_numeric_scope(NumericContract::TENSOR_CORE_F32).unwrap_err();
        assert_eq!(
            overflow,
            ComputeContractDiag::NumericStackOverflow { max_depth: MAX_NUMERIC_SCOPE_DEPTH }
        );
        assert!(fmt_diag(overflow).as_str().contains("32"));
    }

    #[test]
    fn divergent_reduction_rejected_under_varying_control_flow() {
        let mut checker = ComputeContractChecker::for_edition(
            Some(BlazeEdition::Blaze2027),
            EffectSet::DEVICE.union(EffectSet::CONVERGENT),
            Some(DeviceMode::StrictNoPanic),
        );

        // Default uniform control flow allows both workgroup and subgroup reductions.
        assert_eq!(checker.ctrl_uniformity(), Uniformity::Uniform);
        assert_eq!(checker.check_convergent_reduction(Uniformity::Uniform), Ok(()));
        assert_eq!(checker.check_convergent_reduction(Uniformity::SubgroupUniform), Ok(()));

        // Subgroup-uniform control flow permits subgroup reductions, rejects workgroup reductions.
        assert_eq!(
            checker.join_ctrl_uniformity(Uniformity::SubgroupUniform),
            Uniformity::SubgroupUniform
        );
        assert_eq!(checker.check_convergent_reduction(Uniformity::SubgroupUniform), Ok(()));
        assert_eq!(
            checker.check_convergent_reduction(Uniformity::Uniform),
            Err(ComputeContractDiag::DivergentReduction {
                required: Uniformity::Uniform,
                found: Uniformity::SubgroupUniform,
            })
        );

        // Divergent (`Varying`) control flow rejects both workgroup and subgroup reductions.
        assert_eq!(checker.join_ctrl_uniformity(Uniformity::Varying), Uniformity::Varying);
        let workgroup_err = checker.check_convergent_reduction(Uniformity::Uniform).unwrap_err();
        assert_eq!(
            workgroup_err,
            ComputeContractDiag::DivergentReduction {
                required: Uniformity::Uniform,
                found: Uniformity::Varying,
            }
        );
        let msg = fmt_diag(workgroup_err);
        assert!(msg.as_str().contains("uniform"));
        assert!(msg.as_str().contains("varying"));

        assert_eq!(
            checker.check_convergent_reduction(Uniformity::SubgroupUniform),
            Err(ComputeContractDiag::DivergentReduction {
                required: Uniformity::SubgroupUniform,
                found: Uniformity::Varying,
            })
        );

        // Restoring uniform control flow after branch reconvergence permits reductions again.
        checker.set_ctrl_uniformity(Uniformity::Uniform);
        assert_eq!(checker.check_convergent_reduction(Uniformity::Uniform), Ok(()));
    }
}
