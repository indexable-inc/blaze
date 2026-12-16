//! Guaranteed `inline fn` Non-Local Control Flow Closures & Effect Polymorphism
//! (`blaze-ty::inline_closure`).
//!
//! Models Kotlin-style guaranteed-inlined closure parameters (`inline fn`) inside Blaze's type
//! system so higher-order visitors, iterators, and scoped combinators pay zero indirect-call and
//! zero `ControlFlow` boxing overhead:
//!
//! - [`InlineClosureParam`]: marks a closure parameter of an `inline fn` with non-local control
//!   flow permission (`is_non_local`), non-escape enforcement (`must_not_escape`), and effect
//!   polymorphism (`effect_poly`).
//! - [`NonLocalTarget`]: typed destinations (`Return`, `Break`, `Continue`, `TryErr`) that a
//!   non-local jump inside an inlined closure may target directly in the enclosing caller frame.
//! - [`InlineFnSig`]: allocator-explicit signature carrying `base_effects`, return [`Ty`], and
//!   inline closure parameter metadata.
//! - [`propagate_inline_effects`]: exact effect-polymorphic propagation — calling a pure
//!   `inline fn` with a pure closure keeps [`EffectSet::PURE`] with zero indirect call, while
//!   passing an allocating/panicking/suspending closure propagates only those exact effects.
//! - [`InlineClosureError`] / [`NonLocalTargetError`] / [`InlineCheckError`]: refuses escaping
//!   inline parameters, struct storage, `fn`-pointer / `dyn Fn` coercion, non-local jumps from
//!   non-inline closures, and effect mismatches.

use core::alloc::Allocator;
use core::fmt;

use blaze_own::{Refused, Vec};

use crate::effect_ty::{EffectPolyError, EffectSet, LoweringMode};
use crate::ids::Ty;

/// Metadata for a closure parameter of an `inline fn`.
///
/// Soundness invariant: non-local control flow (`is_non_local == true`) is only sound when the
/// closure cannot outlive the call frame (`must_not_escape == true`); [`Self::allows_non_local`]
/// enforces both bits together.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct InlineClosureParam {
    /// Whether the closure body may issue non-local `return`, `break`, `continue`, or `?` jumps
    /// directly to the enclosing caller frame.
    pub is_non_local: bool,
    /// Whether the closure parameter is forbidden from escaping the `inline fn` body (returned,
    /// stored in an ADT/collection, captured by an escaping closure, or coerced to `fn`/`dyn Fn`).
    pub must_not_escape: bool,
    /// Whether the closure's [`EffectSet`] propagates polymorphically into the instantiated call
    /// site via [`propagate_inline_effects`] rather than being bounded by the callee's fixed base.
    pub effect_poly: bool,
}

impl InlineClosureParam {
    /// Standard `inline fn` closure parameter: supports non-local `return`/`break`/`continue`/`?`,
    /// cannot escape, and is effect-polymorphic.
    #[inline]
    pub const fn non_local() -> Self {
        Self { is_non_local: true, must_not_escape: true, effect_poly: true }
    }

    /// Inlined closure parameter without non-local control flow (analogous to `crossinline`):
    /// cannot escape and is effect-polymorphic, but forbids non-local jumps.
    #[inline]
    pub const fn inline_local() -> Self {
        Self { is_non_local: false, must_not_escape: true, effect_poly: true }
    }

    /// Non-inlined closure parameter (analogous to `noinline`): may escape, no non-local jumps,
    /// and not effect-polymorphic through inlining.
    #[inline]
    pub const fn non_inline() -> Self {
        Self { is_non_local: false, must_not_escape: false, effect_poly: false }
    }

    /// Returns `true` iff this parameter soundly permits non-local control flow jumps.
    #[inline]
    pub const fn allows_non_local(self) -> bool {
        self.is_non_local && self.must_not_escape
    }

    /// Checks one use of this parameter inside the `inline fn` body against its escape contract.
    #[inline]
    pub const fn check_use(
        self,
        param_index: u16,
        use_kind: InlineParamUse,
    ) -> Result<(), InlineClosureError> {
        if !self.must_not_escape {
            return Ok(());
        }
        match use_kind {
            InlineParamUse::DirectCall | InlineParamUse::ForwardedToInlineParam => Ok(()),
            InlineParamUse::EscapesBody => Err(InlineClosureError::EscapesInlineParam { param_index }),
            InlineParamUse::StoredInStruct => Err(InlineClosureError::StoredInStruct { param_index }),
            InlineParamUse::CoercedToFnPtr => Err(InlineClosureError::CoercedToFnPtr { param_index }),
        }
    }
}

/// How an inline closure parameter is consumed inside an `inline fn` body.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum InlineParamUse {
    /// Invoked directly (`f(x)`), statically inlined with zero indirect call.
    DirectCall,
    /// Forwarded directly to another `inline fn`'s non-escaping inline closure parameter.
    ForwardedToInlineParam,
    /// Returned from the `inline fn`, captured by a non-inline/escaping closure, or passed to a
    /// regular non-inline parameter.
    EscapesBody,
    /// Stored inside a struct, enum, tuple, or collection field.
    StoredInStruct,
    /// Coerced into a `fn(...)` function pointer or `dyn Fn` trait object.
    CoercedToFnPtr,
}

/// Typed control-flow destination targeted by a non-local jump inside an `inline fn` closure.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum NonLocalTarget {
    /// Non-local `return expr` exiting the enclosing caller function with type `Ty`.
    Return(Ty),
    /// Non-local `break 'label expr` exiting enclosing loop `loop_id` with value type `value`.
    Break { loop_id: u32, value: Ty },
    /// Non-local `continue 'label` jumping to the next iteration of enclosing loop `loop_id`.
    Continue { loop_id: u32 },
    /// Non-local `?` error propagation exiting the enclosing caller with error type `Ty`.
    TryErr(Ty),
}

impl NonLocalTarget {
    /// Enclosing loop identifier referenced by `Break` or `Continue`, if any.
    #[inline]
    pub const fn loop_id(self) -> Option<u32> {
        match self {
            NonLocalTarget::Return(_) | NonLocalTarget::TryErr(_) => None,
            NonLocalTarget::Break { loop_id, .. } | NonLocalTarget::Continue { loop_id } => {
                Some(loop_id)
            }
        }
    }

    /// Value type carried by this jump edge (`None` for `Continue`).
    #[inline]
    pub const fn carried_ty(self) -> Option<Ty> {
        match self {
            NonLocalTarget::Return(ty)
            | NonLocalTarget::Break { value: ty, .. }
            | NonLocalTarget::TryErr(ty) => Some(ty),
            NonLocalTarget::Continue { .. } => None,
        }
    }

    /// Validates that this non-local target resolves to a valid enclosing caller frame destination.
    pub fn validate_target(self, ctx: &EnclosingControlCtx<'_>) -> Result<(), NonLocalTargetError> {
        match self {
            NonLocalTarget::Return(found) => {
                if found == ctx.caller_ret {
                    Ok(())
                } else {
                    Err(NonLocalTargetError::ReturnTypeMismatch {
                        expected: ctx.caller_ret,
                        found,
                    })
                }
            }
            NonLocalTarget::Break { loop_id, value } => {
                for &(active_id, expected) in ctx.active_loops {
                    if active_id == loop_id {
                        return if value == expected {
                            Ok(())
                        } else {
                            Err(NonLocalTargetError::BreakTypeMismatch {
                                loop_id,
                                expected,
                                found: value,
                            })
                        };
                    }
                }
                Err(NonLocalTargetError::UnknownLoopTarget { loop_id })
            }
            NonLocalTarget::Continue { loop_id } => {
                for &(active_id, _) in ctx.active_loops {
                    if active_id == loop_id {
                        return Ok(());
                    }
                }
                Err(NonLocalTargetError::UnknownLoopTarget { loop_id })
            }
            NonLocalTarget::TryErr(found) => match ctx.caller_try_err {
                Some(expected) if expected == found => Ok(()),
                Some(expected) => Err(NonLocalTargetError::TryErrMismatch { expected, found }),
                None => Err(NonLocalTargetError::MissingTryCarrier { err_ty: found }),
            },
        }
    }
}

impl fmt::Display for NonLocalTarget {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            NonLocalTarget::Return(ty) => write!(f, "non-local `return` (ty#{})", ty.index()),
            NonLocalTarget::Break { loop_id, value } => {
                write!(f, "non-local `break` to loop#{loop_id} (ty#{})", value.index())
            }
            NonLocalTarget::Continue { loop_id } => {
                write!(f, "non-local `continue` to loop#{loop_id}")
            }
            NonLocalTarget::TryErr(ty) => write!(f, "non-local `?` error (ty#{})", ty.index()),
        }
    }
}

/// Enclosing caller control-flow context visible at an `inline fn` call site.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct EnclosingControlCtx<'a> {
    /// Return type of the enclosing caller function.
    pub caller_ret: Ty,
    /// Active enclosing loops at the call site as `(loop_id, break_value_ty)` pairs.
    pub active_loops: &'a [(u32, Ty)],
    /// Enclosing caller's try/error residual type if the caller supports `?` propagation.
    pub caller_try_err: Option<Ty>,
    /// Maximum [`EffectSet`] permitted in the enclosing caller function.
    pub caller_allowed_effects: EffectSet,
}

/// One parameter slot in an [`InlineFnSig`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct InlineSigParam {
    /// Type of the parameter.
    pub ty: Ty,
    /// Present iff this parameter is an inline closure parameter.
    pub inline_closure: Option<InlineClosureParam>,
}

/// Type signature of a guaranteed-inlined function (`inline fn`), carrying its base effects,
/// return type, and per-parameter inline closure specifications in an explicit allocator `A`.
pub struct InlineFnSig<A: Allocator> {
    /// Effects performed by the `inline fn` body itself before instantiating closure parameters.
    pub base_effects: EffectSet,
    /// Return type of the `inline fn` when it completes normally.
    pub ret: Ty,
    /// Ordered parameter list (ordinary value parameters and inline closure parameters).
    pub params: Vec<InlineSigParam, A>,
}

impl<A: Allocator> InlineFnSig<A> {
    /// Creates an empty `inline fn` signature in `alloc` (zero heap allocation until params are
    /// pushed).
    #[inline]
    pub const fn new_in(base_effects: EffectSet, ret: Ty, alloc: A) -> Self {
        Self { base_effects, ret, params: Vec::new_in(alloc) }
    }

    /// Appends a regular non-inline value parameter.
    #[inline]
    pub fn push_value_param(&mut self, ty: Ty) {
        self.params.push(InlineSigParam { ty, inline_closure: None });
    }

    /// Fallibly appends a regular non-inline value parameter.
    #[inline]
    pub fn try_push_value_param(&mut self, ty: Ty) -> Result<(), Refused<InlineSigParam>> {
        self.params.try_push(InlineSigParam { ty, inline_closure: None })
    }

    /// Appends an inline closure parameter with specification `spec`.
    #[inline]
    pub fn push_inline_closure_param(&mut self, ty: Ty, spec: InlineClosureParam) {
        self.params.push(InlineSigParam { ty, inline_closure: Some(spec) });
    }

    /// Fallibly appends an inline closure parameter with specification `spec`.
    #[inline]
    pub fn try_push_inline_closure_param(
        &mut self,
        ty: Ty,
        spec: InlineClosureParam,
    ) -> Result<(), Refused<InlineSigParam>> {
        self.params.try_push(InlineSigParam { ty, inline_closure: Some(spec) })
    }

    /// Returns the inline closure specification for `param_index`, if that parameter is inline.
    #[inline]
    pub fn inline_param_at(&self, param_index: usize) -> Option<InlineClosureParam> {
        self.params.get(param_index).and_then(|p| p.inline_closure)
    }

    /// Number of parameters in this signature.
    #[inline]
    pub fn param_count(&self) -> usize {
        self.params.len()
    }

    /// Validates a parameter use inside the `inline fn` body against its escape contract.
    #[inline]
    pub fn check_param_use(
        &self,
        param_index: u16,
        use_kind: InlineParamUse,
    ) -> Result<(), InlineClosureError> {
        let Some(param) = self.params.get(usize::from(param_index)) else {
            return Err(InlineClosureError::UnknownParam { param_index });
        };
        match param.inline_closure {
            Some(spec) => spec.check_use(param_index, use_kind),
            None => Ok(()),
        }
    }

    /// Validates a non-local jump originating from the closure passed at `param_index`.
    pub fn check_non_local_jump(
        &self,
        param_index: u16,
        target: NonLocalTarget,
        ctx: &EnclosingControlCtx<'_>,
    ) -> Result<(), InlineCheckError> {
        let Some(spec) = self.inline_param_at(usize::from(param_index)) else {
            return Err(InlineClosureError::NonLocalFromNonInline { target }.into());
        };
        if !spec.allows_non_local() {
            return Err(InlineClosureError::NonLocalFromNonInline { target }.into());
        }
        target.validate_target(ctx)?;
        Ok(())
    }

    /// Computes the exact instantiated [`EffectSet`] and [`LoweringMode`] for a call passing
    /// `closure_effects` (one entry per inline closure parameter in parameter order), verifying
    /// effect-polymorphism flags and `instantiated ⊆ caller_allowed`.
    pub fn instantiate_effects(
        &self,
        closure_effects: &[EffectSet],
        caller_allowed: EffectSet,
    ) -> Result<(EffectSet, LoweringMode), InlineClosureError> {
        let closures = self.params.as_slice().iter().filter_map(|param| param.inline_closure);
        let expected = closures.clone().count();
        if expected != closure_effects.len() {
            return Err(InlineClosureError::EffectArity {
                expected,
                found: closure_effects.len(),
            });
        }
        let mut acc = self.base_effects;
        for (spec, &eff) in closures.zip(closure_effects) {
            if spec.effect_poly {
                acc = propagate_inline_effects(acc, &[eff]);
            } else if !eff.is_subset_of(self.base_effects) {
                return Err(InlineClosureError::EffectMismatch {
                    required: eff,
                    allowed: self.base_effects,
                });
            }
        }
        if !acc.is_subset_of(caller_allowed) {
            return Err(InlineClosureError::EffectMismatch {
                required: acc,
                allowed: caller_allowed,
            });
        }
        Ok((acc, LoweringMode::for_effects(acc)))
    }
}

impl<A: Allocator> fmt::Debug for InlineFnSig<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("InlineFnSig")
            .field("base_effects", &self.base_effects)
            .field("ret", &self.ret)
            .field("params", &self.params.as_slice())
            .finish()
    }
}

impl<A: Allocator, B: Allocator> PartialEq<InlineFnSig<B>> for InlineFnSig<A> {
    fn eq(&self, other: &InlineFnSig<B>) -> bool {
        self.base_effects == other.base_effects
            && self.ret == other.ret
            && self.params.as_slice() == other.params.as_slice()
    }
}

impl<A: Allocator> Eq for InlineFnSig<A> {}

/// Errors produced when an `inline fn` closure violates non-escape, non-local, or effect rules.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum InlineClosureError {
    /// The use does not correspond to a parameter of this signature.
    UnknownParam { param_index: u16 },
    /// Each closure slot needs exactly one entry, including pure and fixed-effect closures.
    EffectArity { expected: usize, found: usize },
    /// Inline closure parameter escaped the `inline fn` body (returned, captured by an escaping
    /// closure, or passed to a non-inline parameter).
    EscapesInlineParam { param_index: u16 },
    /// Inline closure parameter was stored in a struct, enum, tuple, or container field.
    StoredInStruct { param_index: u16 },
    /// Inline closure parameter was coerced to a `fn(...)` pointer or `dyn Fn` trait object.
    CoercedToFnPtr { param_index: u16 },
    /// Non-local `return`/`break`/`continue`/`?` was used inside a non-inline or non-non-local
    /// closure.
    NonLocalFromNonInline { target: NonLocalTarget },
    /// Instantiated call or closure effects exceed what the callee or caller permits.
    EffectMismatch { required: EffectSet, allowed: EffectSet },
}

impl fmt::Display for InlineClosureError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            InlineClosureError::UnknownParam { param_index } => {
                write!(f, "unknown inline function parameter #{param_index}")
            }
            InlineClosureError::EffectArity { expected, found } => {
                write!(f, "expected {expected} closure effect sets, found {found}")
            }
            InlineClosureError::EscapesInlineParam { param_index } => {
                write!(
                    f,
                    "inline closure parameter #{param_index} cannot escape its enclosing `inline fn`"
                )
            }
            InlineClosureError::StoredInStruct { param_index } => {
                write!(
                    f,
                    "inline closure parameter #{param_index} cannot be stored in a struct or container"
                )
            }
            InlineClosureError::CoercedToFnPtr { param_index } => {
                write!(
                    f,
                    "inline closure parameter #{param_index} cannot be coerced to a `fn` pointer or `dyn Fn`"
                )
            }
            InlineClosureError::NonLocalFromNonInline { target } => {
                write!(f, "{target} is only allowed inside a non-local `inline fn` closure")
            }
            InlineClosureError::EffectMismatch { required, allowed } => {
                write!(
                    f,
                    "inline closure effect mismatch: required '{required}' exceeds allowed '{allowed}'"
                )
            }
        }
    }
}

/// Errors validating a [`NonLocalTarget`] against the enclosing caller's control-flow context.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum NonLocalTargetError {
    /// Non-local `return` value type does not match the enclosing function's return type.
    ReturnTypeMismatch { expected: Ty, found: Ty },
    /// Non-local `break` or `continue` targeted a loop not active at the `inline fn` call site.
    UnknownLoopTarget { loop_id: u32 },
    /// Non-local `break` value type does not match the target loop's break type.
    BreakTypeMismatch { loop_id: u32, expected: Ty, found: Ty },
    /// Non-local `?` was used where the enclosing caller has no try/error carrier.
    MissingTryCarrier { err_ty: Ty },
    /// Non-local `?` error type does not match the enclosing caller's try error type.
    TryErrMismatch { expected: Ty, found: Ty },
}

impl fmt::Display for NonLocalTargetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            NonLocalTargetError::ReturnTypeMismatch { expected, found } => write!(
                f,
                "non-local `return` type mismatch: enclosing function returns ty#{}, found ty#{}",
                expected.index(),
                found.index()
            ),
            NonLocalTargetError::UnknownLoopTarget { loop_id } => {
                write!(f, "non-local loop jump references inactive loop#{loop_id}")
            }
            NonLocalTargetError::BreakTypeMismatch { loop_id, expected, found } => write!(
                f,
                "non-local `break` type mismatch for loop#{loop_id}: expected ty#{}, found ty#{}",
                expected.index(),
                found.index()
            ),
            NonLocalTargetError::MissingTryCarrier { err_ty } => write!(
                f,
                "non-local `?` with error ty#{} requires an enclosing function with a try carrier",
                err_ty.index()
            ),
            NonLocalTargetError::TryErrMismatch { expected, found } => write!(
                f,
                "non-local `?` error type mismatch: enclosing caller expects ty#{}, found ty#{}",
                expected.index(),
                found.index()
            ),
        }
    }
}

/// Unified error for inline closure parameter, non-local jump target, and effect-polymorphism
/// checking.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum InlineCheckError {
    /// Violation of inline closure escape, non-local permission, or effect allowance.
    Closure(InlineClosureError),
    /// Violation of enclosing control-flow target resolution or type agreement.
    Target(NonLocalTargetError),
    /// Violation of general effect-polymorphism specialization rules.
    EffectPoly(EffectPolyError),
}

blaze_own::enum_from!(InlineCheckError {
    Closure(InlineClosureError),
    Target(NonLocalTargetError),
    EffectPoly(EffectPolyError),
});

impl fmt::Display for InlineCheckError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            InlineCheckError::Closure(err) => err.fmt(f),
            InlineCheckError::Target(err) => err.fmt(f),
            InlineCheckError::EffectPoly(err) => err.fmt(f),
        }
    }
}

/// Effect-polymorphic propagation for `inline fn` calls: unions `callee_base` with the concrete
/// [`EffectSet`] of every inline closure argument.
///
/// Calling a pure `inline fn` (`EffectSet::PURE`) with pure closures preserves `EffectSet::PURE`
/// with zero indirect call; passing an allocating, panicking, or suspending closure propagates
/// only those exact effects to the caller.
#[inline]
pub const fn propagate_inline_effects(
    callee_base: EffectSet,
    mut closure_effects: &[EffectSet],
) -> EffectSet {
    let mut acc = callee_base;
    while let Some((&eff, rest)) = closure_effects.split_first() {
        acc = acc.union(eff);
        closure_effects = rest;
    }
    acc
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;

    use crate::effect_ty::{EffectSet, LoweringMode};
    use crate::ids::{IntTy, Ty, UintTy};
    use crate::inline_closure::{
        EnclosingControlCtx, InlineCheckError, InlineClosureError, InlineClosureParam,
        InlineFnSig, InlineParamUse, NonLocalTarget, NonLocalTargetError,
        propagate_inline_effects,
    };

    #[test]
    fn closure_effects_must_cover_exactly_the_closure_slots() {
        let h = heap();
        let mut sig = InlineFnSig::new_in(EffectSet::PURE, Ty::UNIT, h.alloc());
        sig.push_inline_closure_param(Ty::UNIT, InlineClosureParam::non_local());
        sig.push_value_param(Ty::UNIT);
        sig.push_inline_closure_param(Ty::UNIT, InlineClosureParam::non_inline());
        let effects = [EffectSet::PURE, EffectSet::PURE, EffectSet::SUSPEND];
        for found in [1usize, 3] {
            assert_eq!(
                sig.instantiate_effects(&effects[..found], EffectSet::PURE),
                Err(InlineClosureError::EffectArity { expected: 2, found })
            );
        }
        assert_eq!(
            sig.instantiate_effects(&effects[..2], EffectSet::PURE),
            Ok((EffectSet::PURE, LoweringMode::PlainFn))
        );
    }

    #[test]
    fn unknown_parameter_cannot_bypass_escape_validation() {
        let h = heap();
        let mut sig = InlineFnSig::new_in(EffectSet::PURE, Ty::UNIT, h.alloc());
        sig.push_value_param(Ty::UNIT);
        assert_eq!(sig.check_param_use(0, InlineParamUse::EscapesBody), Ok(()));
        assert_eq!(
            sig.check_param_use(1, InlineParamUse::EscapesBody),
            Err(InlineClosureError::UnknownParam { param_index: 1 })
        );
    }

    #[test]
    fn effect_polymorphism_pure_vs_allocating_closure() {
        // Pure `inline fn` + pure closure stays PURE with zero indirect call and PlainFn lowering.
        let pure_call = propagate_inline_effects(EffectSet::PURE, &[EffectSet::PURE]);
        assert_eq!(pure_call, EffectSet::PURE);
        assert!(pure_call.is_pure());
        assert_eq!(LoweringMode::for_effects(pure_call), LoweringMode::PlainFn);

        // Same `inline fn` + allocating closure propagates exactly ALLOC (no PANIC/BLOCK/SUSPEND).
        let alloc_call = propagate_inline_effects(EffectSet::PURE, &[EffectSet::ALLOC]);
        assert_eq!(alloc_call, EffectSet::ALLOC);
        assert!(!alloc_call.is_pure());
        assert!(alloc_call.contains(EffectSet::ALLOC));
        assert!(!alloc_call.contains(EffectSet::PANIC));
        assert_eq!(LoweringMode::for_effects(alloc_call), LoweringMode::PlainFn);

        // Multiple inline closures union cleanly.
        let multi = propagate_inline_effects(
            EffectSet::PURE,
            &[EffectSet::ALLOC, EffectSet::PANIC, EffectSet::SUSPEND],
        );
        assert_eq!(multi, EffectSet::ALLOC.union(EffectSet::PANIC).union(EffectSet::SUSPEND));
        assert_eq!(LoweringMode::for_effects(multi), LoweringMode::MachineCoroutine);

        // Signature-level instantiation verifies caller_allowed and `effect_poly`.
        let h = heap();
        let alloc = h.alloc();
        let u32_ty = Ty::uint(UintTy::U32);
        let mut sig = InlineFnSig::new_in(EffectSet::PURE, Ty::UNIT, alloc);
        sig.push_value_param(u32_ty);
        sig.push_inline_closure_param(Ty::UNIT, InlineClosureParam::non_local());

        assert_eq!(
            sig.instantiate_effects(&[EffectSet::PURE], EffectSet::PURE),
            Ok((EffectSet::PURE, LoweringMode::PlainFn))
        );
        assert_eq!(
            sig.instantiate_effects(&[EffectSet::ALLOC], EffectSet::ALLOC),
            Ok((EffectSet::ALLOC, LoweringMode::PlainFn))
        );
        assert_eq!(
            sig.instantiate_effects(&[EffectSet::ALLOC], EffectSet::PURE),
            Err(InlineClosureError::EffectMismatch {
                required: EffectSet::ALLOC,
                allowed: EffectSet::PURE,
            })
        );
    }

    #[test]
    fn non_local_target_validation_accepts_matching_and_rejects_mismatched() {
        let h = heap();
        let alloc = h.alloc();
        let u32_ty = Ty::uint(UintTy::U32);
        let i32_ty = Ty::int(IntTy::I32);
        let u8_ty = Ty::uint(UintTy::U8);

        let mut sig = InlineFnSig::new_in(EffectSet::PURE, Ty::UNIT, alloc);
        sig.push_inline_closure_param(Ty::UNIT, InlineClosureParam::non_local());
        sig.push_inline_closure_param(Ty::UNIT, InlineClosureParam::inline_local());
        sig.push_value_param(u32_ty);

        let loops = [(7u32, u32_ty), (11u32, Ty::UNIT)];
        let ctx = EnclosingControlCtx {
            caller_ret: i32_ty,
            active_loops: &loops,
            caller_try_err: Some(u8_ty),
            caller_allowed_effects: EffectSet::PURE,
        };

        // Param 0 (non-local inline): all four target kinds succeed when matching `ctx`.
        assert_eq!(sig.check_non_local_jump(0, NonLocalTarget::Return(i32_ty), &ctx), Ok(()));
        assert_eq!(
            sig.check_non_local_jump(0, NonLocalTarget::Break { loop_id: 7, value: u32_ty }, &ctx),
            Ok(())
        );
        assert_eq!(
            sig.check_non_local_jump(0, NonLocalTarget::Continue { loop_id: 11 }, &ctx),
            Ok(())
        );
        assert_eq!(sig.check_non_local_jump(0, NonLocalTarget::TryErr(u8_ty), &ctx), Ok(()));

        // Mismatched return type, unknown loop, wrong break type, and wrong `?` error type fail.
        assert_eq!(
            sig.check_non_local_jump(0, NonLocalTarget::Return(u32_ty), &ctx),
            Err(InlineCheckError::Target(NonLocalTargetError::ReturnTypeMismatch {
                expected: i32_ty,
                found: u32_ty,
            }))
        );
        assert_eq!(
            sig.check_non_local_jump(0, NonLocalTarget::Continue { loop_id: 99 }, &ctx),
            Err(InlineCheckError::Target(NonLocalTargetError::UnknownLoopTarget { loop_id: 99 }))
        );
        assert_eq!(
            sig.check_non_local_jump(0, NonLocalTarget::Break { loop_id: 7, value: i32_ty }, &ctx),
            Err(InlineCheckError::Target(NonLocalTargetError::BreakTypeMismatch {
                loop_id: 7,
                expected: u32_ty,
                found: i32_ty,
            }))
        );
        assert_eq!(
            sig.check_non_local_jump(0, NonLocalTarget::TryErr(u32_ty), &ctx),
            Err(InlineCheckError::Target(NonLocalTargetError::TryErrMismatch {
                expected: u8_ty,
                found: u32_ty,
            }))
        );

        // Caller without a try carrier rejects `TryErr`.
        let no_try_ctx = EnclosingControlCtx { caller_try_err: None, ..ctx };
        assert_eq!(
            sig.check_non_local_jump(0, NonLocalTarget::TryErr(u8_ty), &no_try_ctx),
            Err(InlineCheckError::Target(NonLocalTargetError::MissingTryCarrier {
                err_ty: u8_ty,
            }))
        );

        // Param 1 (`inline_local`: `is_non_local = false`) and Param 2 (non-inline value) reject non-local jumps.
        let ret_target = NonLocalTarget::Return(i32_ty);
        assert_eq!(
            sig.check_non_local_jump(1, ret_target, &ctx),
            Err(InlineCheckError::Closure(InlineClosureError::NonLocalFromNonInline {
                target: ret_target,
            }))
        );
        assert_eq!(
            sig.check_non_local_jump(2, ret_target, &ctx),
            Err(InlineCheckError::Closure(InlineClosureError::NonLocalFromNonInline {
                target: ret_target,
            }))
        );
    }

    #[test]
    fn refuses_escaping_stored_and_fn_ptr_coerced_inline_closures() {
        let h = heap();
        let alloc = h.alloc();
        let mut sig = InlineFnSig::new_in(EffectSet::PURE, Ty::UNIT, alloc);
        sig.push_inline_closure_param(Ty::UNIT, InlineClosureParam::non_local());
        sig.push_inline_closure_param(Ty::UNIT, InlineClosureParam::non_inline());

        // Direct call and forwarding to another inline param are permitted.
        assert_eq!(sig.check_param_use(0, InlineParamUse::DirectCall), Ok(()));
        assert_eq!(sig.check_param_use(0, InlineParamUse::ForwardedToInlineParam), Ok(()));

        // Escaping, storing in a struct, or coercing to fn ptr / dyn Fn are all refused.
        assert_eq!(
            sig.check_param_use(0, InlineParamUse::EscapesBody),
            Err(InlineClosureError::EscapesInlineParam { param_index: 0 })
        );
        assert_eq!(
            sig.check_param_use(0, InlineParamUse::StoredInStruct),
            Err(InlineClosureError::StoredInStruct { param_index: 0 })
        );
        assert_eq!(
            sig.check_param_use(0, InlineParamUse::CoercedToFnPtr),
            Err(InlineClosureError::CoercedToFnPtr { param_index: 0 })
        );

        // A `noinline` (`must_not_escape = false`) parameter may escape, but forbids non-local jumps.
        assert_eq!(sig.check_param_use(1, InlineParamUse::EscapesBody), Ok(()));
        assert_eq!(sig.check_param_use(1, InlineParamUse::StoredInStruct), Ok(()));
        assert_eq!(sig.check_param_use(1, InlineParamUse::CoercedToFnPtr), Ok(()));
        assert!(!InlineClosureParam::non_inline().allows_non_local());
    }
}
