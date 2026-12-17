//! Enforced `#[blaze::pure]` Purity Witnesses & Guaranteed `inline fn` Non-Local Call Checking
//! (`blaze-typeck::rules::pure_inline`).
//!
//! Two coupled compiler passes that reinforce each other:
//!
//! 1. **[`check_blaze_pure`]**: proves that a `#[blaze::pure]` item satisfies strict referential
//!    transparency:
//!    - `EffectSet::PURE` (no `panic`, `alloc`, `block`, `diverge`, or `suspend`),
//!    - reads/writes zero mutable or interior-mutable statics,
//!    - takes/captures zero `#[blaze::capability]` values,
//!    - contains zero inline assembly (`asm!`),
//!    - invokes only callees carrying a verified [`PureProof`] witness matching their [`ItemKey`].
//!    On success, mints a deterministic [`PureProof`] witness (Rule 74: `verify-once`, private
//!    fields) consumed by:
//!    - **LIR `egraph` / LICM**: safely hoists and CSEs pure calls across arbitrary memory stores.
//!    - **Incremental `blaze test`**: skips runtime machine-code purity scanning for verified
//!      pure items.
//!
//! 2. **[`check_inline_fn_call`]**: validates calls to guaranteed-inlined functions (`inline fn`)
//!    and non-local control flow (`return` / `break` / `continue` / `?`) inside closure arguments:
//!    - refuses non-local jumps from regular non-inline closures or `crossinline`/escaping closures,
//!    - refuses escaping, struct-stored, or `fn`-pointer-coerced inline closure parameters,
//!    - propagates exact closure effects polymorphically (`propagate_inline_effects`) so calling a
//!      pure `inline fn` with a pure closure preserves `EffectSet::PURE`,
//!    - computes a direct-branch [`NonLocalLoweringPlan`] with zero `ControlFlow` boxing and zero
//!      indirect calls.

use core::fmt;

use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};
use blaze_ty::effect_ty::{EffectSet, LoweringMode};
use blaze_ty::inline_closure::{
    EnclosingControlCtx, InlineCheckError, InlineClosureError, InlineClosureParam, InlineParamUse,
    NonLocalTarget, propagate_inline_effects,
};

use crate::hash::StableHasher;
use crate::ids::{ExprId, ItemKey};

/// Domain tag separating `PureProof` witness digests from all other compiler hashes.
const PURE_PROOF_DOMAIN: &str = "blaze.pure_proof.v1";

/// One violation of `#[blaze::pure]` referential transparency.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum PureViolation {
    /// Body (including any inlined closures) performs non-empty effects (`effects != PURE`).
    ImpureEffect { effects: EffectSet },
    /// Body reads or writes a mutable or interior-mutable static item.
    ReadsMutableStatic { static_item: ItemKey },
    /// Body calls a callee without a valid [`PureProof`] matching its [`ItemKey`].
    CallsNonPure { callee: ItemKey, call_expr: ExprId },
    /// Function takes or captures a `#[blaze::capability]` parameter.
    TakesCapability { param_index: u16, capability: ItemKey },
    /// Body contains inline assembly (`asm!`), which cannot be statically proven pure.
    InlineAsm { expr: ExprId },
}

impl fmt::Display for PureViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            PureViolation::ImpureEffect { effects } => {
                write!(f, "`#[blaze::pure]` function performs disallowed effects '{effects}'")
            }
            PureViolation::ReadsMutableStatic { static_item } => {
                write!(
                    f,
                    "`#[blaze::pure]` function reads or writes mutable static {:#034x}",
                    static_item.0
                )
            }
            PureViolation::CallsNonPure { callee, call_expr } => {
                write!(
                    f,
                    "`#[blaze::pure]` function calls non-pure callee {:#034x} at expr#{}",
                    callee.0, call_expr.0
                )
            }
            PureViolation::TakesCapability { param_index, capability } => {
                write!(
                    f,
                    "`#[blaze::pure]` function takes capability {:#034x} at parameter #{param_index}",
                    capability.0
                )
            }
            PureViolation::InlineAsm { expr } => {
                write!(
                    f,
                    "`#[blaze::pure]` function contains inline assembly at expr#{}",
                    expr.0
                )
            }
        }
    }
}

/// Compiler-minted proof witness attesting that an item passed [`check_blaze_pure`].
///
/// Fields are private so a [`PureProof`] can only be constructed by [`check_blaze_pure`] after all
/// purity invariants are verified (Rule 74: `verify-once`). The witness digest is deterministic
/// across runs and machines (Rule 21) and commits to the item's `body_hash` and every transitive
/// callee's `PureProof`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct PureProof {
    item: ItemKey,
    body_hash: u64,
    witness_digest: u64,
    callee_count: u32,
}

impl PureProof {
    /// Item proven `#[blaze::pure]`.
    #[inline]
    pub const fn item(self) -> ItemKey {
        self.item
    }

    /// Content hash of the verified body/signature.
    #[inline]
    pub const fn body_hash(self) -> u64 {
        self.body_hash
    }

    /// Deterministic cryptographic/stable witness digest committing to this item and all callee
    /// proofs.
    #[inline]
    pub const fn witness_digest(self) -> u64 {
        self.witness_digest
    }

    /// Number of verified pure callees bound into this witness.
    #[inline]
    pub const fn callee_count(self) -> u32 {
        self.callee_count
    }

    /// LIR `egraph` / LICM witness query: a `PureProof`-verified call reads no mutable global
    /// state and has no side effects, so it may be hoisted or CSEd across arbitrary memory stores.
    #[inline]
    pub const fn can_hoist_across_stores(self) -> bool {
        true
    }

    /// LIR `egraph` witness query: identical calls with identical inputs always produce identical
    /// outputs and may be deduplicated by CSE.
    #[inline]
    pub const fn can_cse(self) -> bool {
        true
    }

    /// Incremental `blaze test` witness query: compiler-proven purity lets the test runner skip
    /// runtime machine-code purity scanning for this item.
    #[inline]
    pub const fn skips_runtime_purity_scan(self) -> bool {
        true
    }

    /// LIR lowering witness query (Rule 74: `verify-once`): authorizes stamping `FnAttrs::PURE`
    /// onto this item's LIR function and `Flags::PURE` onto direct call sites invoking it without
    /// re-verifying purity downstream.
    #[inline]
    pub const fn authorizes_lir_pure(self) -> bool {
        true
    }
}

/// A callee invoked from inside a `#[blaze::pure]` body.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct PureCallee {
    /// Identity of the called item.
    pub item: ItemKey,
    /// Expression id of the call site.
    pub call_expr: ExprId,
    /// Verified [`PureProof`] of `item`, if the callee is itself proven `#[blaze::pure]`.
    pub proof: Option<PureProof>,
}

/// A `#[blaze::capability]` parameter or capture detected on a function.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct CapabilityParam {
    /// Parameter index (or capture slot index).
    pub param_index: u16,
    /// Identity of the capability type.
    pub capability: ItemKey,
}

/// Facts collected for one `#[blaze::pure]` function body to be checked by [`check_blaze_pure`].
#[derive(Clone, Copy, Debug)]
pub struct PureCheckInput<'a> {
    /// Identity of the function being verified.
    pub item: ItemKey,
    /// Deterministic content hash of the item's signature and body.
    pub body_hash: u64,
    /// Effective [`EffectSet`] of the body (already incorporating any inlined closure effects).
    pub effects: EffectSet,
    /// Mutable or interior-mutable statics accessed anywhere in the body.
    pub mutable_statics: &'a [ItemKey],
    /// Capability-typed parameters or captures observed on the function.
    pub capability_params: &'a [CapabilityParam],
    /// Inline assembly expressions present in the body.
    pub inline_asm_exprs: &'a [ExprId],
    /// All callees invoked by the body together with their [`PureProof`]s (when pure).
    pub callees: &'a [PureCallee],
}

/// Verifies every `#[blaze::pure]` invariant on `input` in one pass, returning either a
/// deterministic [`PureProof`] witness or all [`PureViolation`]s allocated in `alloc`.
///
/// The outer error reports incomplete collection on allocation failure. The
/// passing fast path allocates nothing.
pub fn check_blaze_pure<'a>(
    input: &PureCheckInput<'_>,
) -> Result<Result<PureProof, Vec<PureViolation>>, crate::AllocationCause> using alloc: Alloc<'a> {
    let mut violations = crate::scratch_vec::<PureViolation>(alloc);

    if !input.effects.is_pure() {
        violations.try_push(PureViolation::ImpureEffect { effects: input.effects }).map_err(|r| crate::AllocationCause::from(r.why))?;
    }

    for &static_item in input.mutable_statics {
        violations.try_push(PureViolation::ReadsMutableStatic { static_item }).map_err(|r| crate::AllocationCause::from(r.why))?;
    }

    for &cap in input.capability_params {
        violations.try_push(PureViolation::TakesCapability {
            param_index: cap.param_index,
            capability: cap.capability,
        }).map_err(|r| crate::AllocationCause::from(r.why))?;
    }

    for &expr in input.inline_asm_exprs {
        violations.try_push(PureViolation::InlineAsm { expr }).map_err(|r| crate::AllocationCause::from(r.why))?;
    }

    let mut hasher = StableHasher::new(PURE_PROOF_DOMAIN);
    hasher.u128(input.item.0);
    hasher.u64(input.body_hash);
    hasher.u64(u64::from(input.effects.bits()));
    hasher.u64(u64::try_from(input.callees.len()).unwrap_or(u64::MAX));

    for &callee in input.callees {
        match callee.proof {
            Some(proof) if proof.item() == callee.item => {
                hasher.u128(callee.item.0);
                hasher.u64(proof.witness_digest());
            }
            Some(_) | None => {
                violations.try_push(PureViolation::CallsNonPure {
                    callee: callee.item,
                    call_expr: callee.call_expr,
                }).map_err(|r| crate::AllocationCause::from(r.why))?;
            }
        }
    }

    if !violations.is_empty() {
        return Ok(Err(LinearGuard::dismiss(violations)));
    }

    Ok(Ok(PureProof {
        item: input.item,
        body_hash: input.body_hash,
        witness_digest: hasher.finish(),
        callee_count: u32::try_from(input.callees.len()).unwrap_or(u32::MAX),
    }))
}

/// Checks a Wave-1 `pure fn` (`sig::PURE`) or empty effect-row (`! {}`) declaration together with
/// its body facts via [`check_blaze_pure`].
///
/// - When `sig_is_pure` is `true` and a non-empty `declared_effect_row` was also written, the
///   contradictory declared effects are merged into the checked effect set so they are reported as
///   [`PureViolation::ImpureEffect`].
/// The outer error denotes allocation failure. The inner result has these outcomes.
/// - Returns `Ok(Some(PureProof))` when the function declares purity (`sig_is_pure` or
///   `declared_effect_row == Some(EffectSet::PURE)`) and passes all checks.
/// - Returns `Ok(None)` when the function does not declare strict purity (e.g. `! {Fs, Alloc}` or
///   unmarked).
/// - Returns `Err(violations)` whenever a `pure fn` or `! {}` body performs `Fs`, `Net`, `Alloc`,
///   `Panic`, `Block`, `Diverge`, `State`, `Suspend`, reads mutable statics, takes capabilities,
///   runs inline asm, or calls a non-pure callee.
pub fn check_pure_fn_with_effect_row<'a>(
    sig_is_pure: bool,
    declared_effect_row: Option<EffectSet>,
    input: &PureCheckInput<'_>,
) -> Result<Result<Option<PureProof>, Vec<PureViolation>>, crate::AllocationCause> using alloc: Alloc<'a> {
    let requires_pure = sig_is_pure || declared_effect_row == Some(EffectSet::PURE);
    if !requires_pure {
        return Ok(Ok(None));
    }
    let declared_impure = match declared_effect_row {
        Some(row) if sig_is_pure && !row.is_pure() => row,
        Some(_) | None => EffectSet::PURE,
    };
    let effective = PureCheckInput {
        effects: input.effects.union(declared_impure),
        ..*input
    };
    Ok(check_blaze_pure(&effective)?.map(Some))
}

/// One non-local jump site (`return`, `break`, `continue`, or `?`) inside a closure body.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct NonLocalJumpSite {
    /// Expression id of the jump inside the closure.
    pub expr: ExprId,
    /// Enclosing caller destination targeted by `expr`.
    pub target: NonLocalTarget,
}

/// One closure argument passed to a call site inspected by [`check_inline_fn_call`].
#[derive(Clone, Copy, Debug)]
pub struct ClosureArgCheck<'a> {
    /// Parameter index in the callee signature.
    pub param_index: u16,
    /// Callee parameter's inline closure specification (`Some`) when declared as an inline closure
    /// parameter, or `None` for a regular non-inline closure parameter.
    pub param_spec: Option<InlineClosureParam>,
    /// Uses of this closure parameter observed inside the callee body.
    pub param_uses: &'a [InlineParamUse],
    /// Concrete [`EffectSet`] performed by the closure argument's own body.
    pub closure_effects: EffectSet,
    /// Non-local control-flow jumps inside this closure argument.
    pub non_local_jumps: &'a [NonLocalJumpSite],
}

/// Call-site facts inspected by [`check_inline_fn_call`].
#[derive(Clone, Copy, Debug)]
pub struct InlineCallCheck<'a> {
    /// Expression id of the call site.
    pub call_expr: ExprId,
    /// Identity of the callee function.
    pub callee: ItemKey,
    /// Whether the callee is declared `inline fn` (guaranteed inlining, zero indirect calls).
    pub callee_is_inline: bool,
    /// Base [`EffectSet`] of the callee before instantiating its inline closure arguments.
    pub callee_base_effects: EffectSet,
    /// Enclosing caller control-flow context (return type, active loops, try error type, effects).
    pub enclosing: EnclosingControlCtx<'a>,
    /// Closure arguments passed at this call site.
    pub closure_args: &'a [ClosureArgCheck<'a>],
}

/// Resolved CFG destination for a direct non-local branch in [`NonLocalLoweringPlan`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum BranchTargetKind {
    /// Direct branch to the enclosing caller function's return epilogue.
    CallerReturn,
    /// Direct branch to the exit block of enclosing loop `loop_id`.
    EnclosingLoopBreak { loop_id: u32 },
    /// Direct branch to the loop header of enclosing loop `loop_id`.
    EnclosingLoopContinue { loop_id: u32 },
    /// Direct branch to the enclosing caller's try-residual error return path.
    CallerTryErr,
}

/// One direct-branch lowering edge replacing `ControlFlow` enum boxing at MIR/LIR lowering.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct DirectBranchEdge {
    /// Source `return`/`break`/`continue`/`?` expression inside the inlined closure.
    pub source_expr: ExprId,
    /// Callee parameter index of the inline closure containing `source_expr`.
    pub param_index: u16,
    /// Resolved direct branch target in the enclosing caller's CFG.
    pub destination: BranchTargetKind,
    /// Type of the value carried along this branch (`None` for `continue`).
    pub carried_ty: Option<blaze_ty::Ty>,
}

/// Validated lowering plan emitted by [`check_inline_fn_call`].
///
/// Records the exact instantiated [`EffectSet`], chosen [`LoweringMode`], zero-indirect-call
/// guarantee, and every direct-branch edge to splice into the caller's CFG when inlining the call.
#[derive(Debug, PartialEq, Eq)]
#[blaze::linear]
pub struct NonLocalLoweringPlan {
    /// Expression id of the checked call site.
    pub call_expr: ExprId,
    /// Identity of the callee.
    pub callee: ItemKey,
    /// Exact instantiated effect set (`callee_base ∪ inlined_closure_effects`).
    pub instantiated_effects: EffectSet,
    /// Lowering mode chosen from `instantiated_effects` (`PlainFn` unless `SUSPEND` is present).
    pub lowering_mode: LoweringMode,
    /// `true` iff the callee is statically inlined with zero indirect closure calls.
    pub zero_indirect_calls: bool,
    /// `true` iff the instantiated call remains `EffectSet::PURE`.
    pub is_pure_call: bool,
    /// Direct CFG branch edges for all validated non-local jumps inside inlined closures.
    pub branches: Vec<DirectBranchEdge>,
}

impl DropWith<Alloc<'_>> for NonLocalLoweringPlan {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.branches.drop_with(alloc);
    }
}

/// Validates an `inline fn` (or regular) call site with closure arguments, refusing escaping or
/// stored inline closures, non-local jumps from non-inline closures, invalid enclosing targets,
/// and disallowed effects, and produces a direct-branch [`NonLocalLoweringPlan`].
pub fn check_inline_fn_call<'a>(
    check: &InlineCallCheck<'_>,
) -> Result<NonLocalLoweringPlan, PureInlineError> using alloc: Alloc<'a> {
    let mut instantiated = check.callee_base_effects;
    let mut branches = crate::scratch_vec::<DirectBranchEdge>(alloc);

    for arg in check.closure_args {
        let effective_spec = if check.callee_is_inline { arg.param_spec } else { None };

        match effective_spec {
            Some(spec) => {
                // 1. Enforce non-escape / no-struct-store / no-fn-ptr-coercion on the callee body.
                for &use_kind in arg.param_uses {
                    spec.check_use(arg.param_index, use_kind)?;
                }

                // 2. Effect-polymorphic propagation (or strict base bound if `!effect_poly`).
                if spec.effect_poly {
                    instantiated = propagate_inline_effects(instantiated, &[arg.closure_effects]);
                } else if !arg.closure_effects.is_subset_of(check.callee_base_effects) {
                    return Err(InlineClosureError::EffectMismatch {
                        required: arg.closure_effects,
                        allowed: check.callee_base_effects,
                    }
                    .into());
                }

                // 3. Validate every non-local jump and record its direct-branch lowering edge.
                for &jump in arg.non_local_jumps {
                    if !spec.allows_non_local() {
                        return Err(InlineClosureError::NonLocalFromNonInline {
                            target: jump.target,
                        }
                        .into());
                    }
                    jump.target.validate_target(&check.enclosing).map_err(InlineCheckError::from)?;
                    branches.try_push(DirectBranchEdge {
                        source_expr: jump.expr,
                        param_index: arg.param_index,
                        destination: branch_target_for(jump.target),
                        carried_ty: jump.target.carried_ty(),
                    }).map_err(|r| PureInlineError::Allocation(r.why.into()))?;
                }
            }
            None => {
                // Regular non-inline closure: any non-local jump is immediately refused.
                if let Some(&first_jump) = arg.non_local_jumps.first() {
                    return Err(InlineClosureError::NonLocalFromNonInline {
                        target: first_jump.target,
                    }
                    .into());
                }
                if !arg.closure_effects.is_subset_of(check.callee_base_effects) {
                    return Err(InlineClosureError::EffectMismatch {
                        required: arg.closure_effects,
                        allowed: check.callee_base_effects,
                    }
                    .into());
                }
            }
        }
    }

    if !instantiated.is_subset_of(check.enclosing.caller_allowed_effects) {
        return Err(InlineClosureError::EffectMismatch {
            required: instantiated,
            allowed: check.enclosing.caller_allowed_effects,
        }
        .into());
    }

    Ok(NonLocalLoweringPlan {
        call_expr: check.call_expr,
        callee: check.callee,
        instantiated_effects: instantiated,
        lowering_mode: LoweringMode::for_effects(instantiated),
        zero_indirect_calls: check.callee_is_inline,
        is_pure_call: instantiated.is_pure(),
        branches: LinearGuard::dismiss(branches),
    })
}

#[inline]
const fn branch_target_for(target: NonLocalTarget) -> BranchTargetKind {
    match target {
        NonLocalTarget::Return(_) => BranchTargetKind::CallerReturn,
        NonLocalTarget::Break { loop_id, .. } => BranchTargetKind::EnclosingLoopBreak { loop_id },
        NonLocalTarget::Continue { loop_id } => BranchTargetKind::EnclosingLoopContinue { loop_id },
        NonLocalTarget::TryErr(_) => BranchTargetKind::CallerTryErr,
    }
}

/// Composed error bridging `#[blaze::pure]` and `inline fn` checking at call sites where a pure
/// function invokes an `inline fn`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PureInlineError {
    Allocation(crate::AllocationCause),
    /// Purity invariant violation in `#[blaze::pure]`.
    Pure(PureViolation),
    /// Inline closure or non-local control-flow violation.
    Inline(InlineCheckError),
}

blaze_own::enum_from!(PureInlineError {
    Pure(PureViolation),
    Inline(InlineCheckError),
});

impl From<InlineClosureError> for PureInlineError {
    fn from(err: InlineClosureError) -> Self {
        Self::Inline(InlineCheckError::Closure(err))
    }
}

impl fmt::Display for PureInlineError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            PureInlineError::Allocation(cause) => write!(f, "branch allocation failed: {cause:?}"),
            PureInlineError::Pure(err) => err.fmt(f),
            PureInlineError::Inline(err) => err.fmt(f),
        }
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::{DropWith, testing::heap};
    use blaze_ty::effect_ty::{EffectSet, LoweringMode};
    use blaze_ty::inline_closure::{
        EnclosingControlCtx, InlineCheckError, InlineClosureError, InlineClosureParam,
        InlineParamUse, NonLocalTarget, NonLocalTargetError,
    };
    use blaze_ty::{IntTy, Ty, UintTy};

    use crate::ids::{ExprId, ItemKey};
    use crate::rules::pure_inline::{
        BranchTargetKind, CapabilityParam, ClosureArgCheck, DirectBranchEdge, InlineCallCheck,
        NonLocalJumpSite, PureCallee, PureCheckInput, PureInlineError, PureViolation,
        check_blaze_pure, check_inline_fn_call,
    };

    #[test]
    fn valid_blaze_pure_emits_deterministic_witness_with_verified_callees() {
        let h = heap();
        let alloc = h.alloc();

        let leaf_item = ItemKey(0x1111_0001);
        let leaf_input = PureCheckInput {
            item: leaf_item,
            body_hash: 0xAAAA_BBBB_CCCC_DDDD,
            effects: EffectSet::PURE,
            mutable_statics: &[],
            capability_params: &[],
            inline_asm_exprs: &[],
            callees: &[],
        };
        let result = with alloc = alloc { check_blaze_pure(&leaf_input) };
        let Ok(Ok(leaf_proof_a)) = result.map(|verdict| verdict.map_err(|v| v.drop_with(alloc))) else {
            panic!("pure leaf function must mint a PureProof");
        };
        let result = with alloc = alloc { check_blaze_pure(&leaf_input) };
        let Ok(Ok(leaf_proof_b)) = result.map(|verdict| verdict.map_err(|v| v.drop_with(alloc))) else {
            panic!("pure leaf function must mint a PureProof on repeat check");
        };
        assert_eq!(leaf_proof_a, leaf_proof_b, "PureProof witness must be deterministic");
        assert_eq!(leaf_proof_a.item(), leaf_item);
        assert_eq!(leaf_proof_a.callee_count(), 0);
        assert!(leaf_proof_a.can_hoist_across_stores());
        assert!(leaf_proof_a.can_cse());
        assert!(leaf_proof_a.skips_runtime_purity_scan());

        // Caller invoking the verified pure leaf also passes and binds the leaf proof's digest.
        let caller_item = ItemKey(0x1111_0002);
        let callees = [PureCallee {
            item: leaf_item,
            call_expr: ExprId(10),
            proof: Some(leaf_proof_a),
        }];
        let caller_input = PureCheckInput {
            item: caller_item,
            body_hash: 0x1234_5678_9ABC_DEF0,
            effects: EffectSet::PURE,
            mutable_statics: &[],
            capability_params: &[],
            inline_asm_exprs: &[],
            callees: &callees,
        };
        let result = with alloc = alloc { check_blaze_pure(&caller_input) };
        let Ok(Ok(caller_proof)) = result.map(|verdict| verdict.map_err(|v| v.drop_with(alloc))) else {
            panic!("pure caller invoking PureProof-verified callee must pass");
        };
        assert_eq!(caller_proof.item(), caller_item);
        assert_eq!(caller_proof.callee_count(), 1);
        assert_ne!(caller_proof.witness_digest(), leaf_proof_a.witness_digest());
    }

    #[test]
    fn blaze_pure_rejects_all_five_violation_kinds() {
        let h = heap();
        let alloc = h.alloc();

        let target_item = ItemKey(0x2222_0001);
        let other_item = ItemKey(0x2222_9999);
        let static_item = ItemKey(0x3333_0001);
        let cap_item = ItemKey(0x4444_0001);
        let non_pure_callee = ItemKey(0x5555_0001);
        let asm_expr = ExprId(7);
        let call_expr = ExprId(12);

        // 1. ImpureEffect
        let impure = PureCheckInput {
            item: target_item,
            body_hash: 1,
            effects: EffectSet::ALLOC,
            mutable_statics: &[],
            capability_params: &[],
            inline_asm_exprs: &[],
            callees: &[],
        };
        let result = with alloc = alloc { check_blaze_pure(&impure) };
        let Ok(Err(v1)) = result else {
            panic!("allocating body must fail check_blaze_pure");
        };
        let v1 = crate::zir::Guarded::new(v1, alloc);
        assert_eq!(v1.as_slice(), &[PureViolation::ImpureEffect { effects: EffectSet::ALLOC }]);

        // 2. ReadsMutableStatic
        let reads_static = PureCheckInput {
            item: target_item,
            body_hash: 2,
            effects: EffectSet::PURE,
            mutable_statics: &[static_item],
            capability_params: &[],
            inline_asm_exprs: &[],
            callees: &[],
        };
        let result = with alloc = alloc { check_blaze_pure(&reads_static) };
        let Ok(Err(v2)) = result else {
            panic!("mutable static access must fail check_blaze_pure");
        };
        let v2 = crate::zir::Guarded::new(v2, alloc);
        assert_eq!(v2.as_slice(), &[PureViolation::ReadsMutableStatic { static_item }]);

        // 3. CallsNonPure (both missing proof and mismatched-item proof)
        let result = with alloc = alloc { check_blaze_pure(
            &PureCheckInput {
                item: other_item,
                body_hash: 99,
                effects: EffectSet::PURE,
                mutable_statics: &[],
                capability_params: &[],
                inline_asm_exprs: &[],
                callees: &[],
            }) };
        let Ok(Ok(other_proof)) = result.map(|verdict| verdict.map_err(|v| v.drop_with(alloc))) else {
            panic!("helper pure item must succeed");
        };
        let bad_callees = [
            PureCallee { item: non_pure_callee, call_expr, proof: None },
            PureCallee {
                item: non_pure_callee,
                call_expr: ExprId(13),
                proof: Some(other_proof),
            },
        ];
        let calls_impure = PureCheckInput {
            item: target_item,
            body_hash: 3,
            effects: EffectSet::PURE,
            mutable_statics: &[],
            capability_params: &[],
            inline_asm_exprs: &[],
            callees: &bad_callees,
        };
        let result = with alloc = alloc { check_blaze_pure(&calls_impure) };
        let Ok(Err(v3)) = result else {
            panic!("calling non-pure callee must fail check_blaze_pure");
        };
        let v3 = crate::zir::Guarded::new(v3, alloc);
        assert_eq!(
            v3.as_slice(),
            &[
                PureViolation::CallsNonPure { callee: non_pure_callee, call_expr },
                PureViolation::CallsNonPure {
                    callee: non_pure_callee,
                    call_expr: ExprId(13),
                },
            ]
        );

        // 4. TakesCapability
        let caps = [CapabilityParam { param_index: 0, capability: cap_item }];
        let takes_cap = PureCheckInput {
            item: target_item,
            body_hash: 4,
            effects: EffectSet::PURE,
            mutable_statics: &[],
            capability_params: &caps,
            inline_asm_exprs: &[],
            callees: &[],
        };
        let result = with alloc = alloc { check_blaze_pure(&takes_cap) };
        let Ok(Err(v4)) = result else {
            panic!("capability parameter must fail check_blaze_pure");
        };
        let v4 = crate::zir::Guarded::new(v4, alloc);
        assert_eq!(
            v4.as_slice(),
            &[PureViolation::TakesCapability { param_index: 0, capability: cap_item }]
        );

        // 5. InlineAsm
        let has_asm = PureCheckInput {
            item: target_item,
            body_hash: 5,
            effects: EffectSet::PURE,
            mutable_statics: &[],
            capability_params: &[],
            inline_asm_exprs: &[asm_expr],
            callees: &[],
        };
        let result = with alloc = alloc { check_blaze_pure(&has_asm) };
        let Ok(Err(v5)) = result else {
            panic!("inline asm must fail check_blaze_pure");
        };
        let v5 = crate::zir::Guarded::new(v5, alloc);
        assert_eq!(v5.as_slice(), &[PureViolation::InlineAsm { expr: asm_expr }]);

        // Verify `blaze_own::enum_from!` conversion for PureInlineError.
        let composed: PureInlineError =
            PureViolation::InlineAsm { expr: asm_expr }.into();
        assert_eq!(composed, PureInlineError::Pure(PureViolation::InlineAsm { expr: asm_expr }));
    }

    #[test]
    fn inline_fn_call_lowers_valid_non_local_return_break_continue_and_try() {
        let h = heap();
        let alloc = h.alloc();

        let u32_ty = Ty::uint(UintTy::U32);
        let i32_ty = Ty::int(IntTy::I32);
        let u8_ty = Ty::uint(UintTy::U8);
        let loops = [(42u32, u32_ty)];

        let jumps = [
            NonLocalJumpSite { expr: ExprId(1), target: NonLocalTarget::Return(i32_ty) },
            NonLocalJumpSite {
                expr: ExprId(2),
                target: NonLocalTarget::Break { loop_id: 42, value: u32_ty },
            },
            NonLocalJumpSite {
                expr: ExprId(3),
                target: NonLocalTarget::Continue { loop_id: 42 },
            },
            NonLocalJumpSite { expr: ExprId(4), target: NonLocalTarget::TryErr(u8_ty) },
        ];
        let uses = [InlineParamUse::DirectCall];
        let args = [ClosureArgCheck {
            param_index: 1,
            param_spec: Some(InlineClosureParam::non_local()),
            param_uses: &uses,
            closure_effects: EffectSet::PURE,
            non_local_jumps: &jumps,
        }];

        let call = InlineCallCheck {
            call_expr: ExprId(100),
            callee: ItemKey(0x7777_0001),
            callee_is_inline: true,
            callee_base_effects: EffectSet::PURE,
            enclosing: EnclosingControlCtx {
                caller_ret: i32_ty,
                active_loops: &loops,
                caller_try_err: Some(u8_ty),
                caller_allowed_effects: EffectSet::PURE,
            },
            closure_args: &args,
        };

        let result = with alloc = alloc { check_inline_fn_call(&call) };
        let Ok(plan) = result else {
            panic!("valid inline fn non-local call must produce a lowering plan");
        };
        let plan = crate::zir::Guarded::new(plan, alloc);
        assert_eq!(plan.instantiated_effects, EffectSet::PURE);
        assert_eq!(plan.lowering_mode, LoweringMode::PlainFn);
        assert!(plan.zero_indirect_calls);
        assert!(plan.is_pure_call);
        assert_eq!(
            plan.branches.as_slice(),
            &[
                DirectBranchEdge {
                    source_expr: ExprId(1),
                    param_index: 1,
                    destination: BranchTargetKind::CallerReturn,
                    carried_ty: Some(i32_ty),
                },
                DirectBranchEdge {
                    source_expr: ExprId(2),
                    param_index: 1,
                    destination: BranchTargetKind::EnclosingLoopBreak { loop_id: 42 },
                    carried_ty: Some(u32_ty),
                },
                DirectBranchEdge {
                    source_expr: ExprId(3),
                    param_index: 1,
                    destination: BranchTargetKind::EnclosingLoopContinue { loop_id: 42 },
                    carried_ty: None,
                },
                DirectBranchEdge {
                    source_expr: ExprId(4),
                    param_index: 1,
                    destination: BranchTargetKind::CallerTryErr,
                    carried_ty: Some(u8_ty),
                },
            ]
        );
    }

    #[test]
    fn inline_fn_call_rejects_non_inline_escaping_and_mismatched_non_local_jumps() {
        let h = heap();
        let alloc = h.alloc();

        let u32_ty = Ty::uint(UintTy::U32);
        let i32_ty = Ty::int(IntTy::I32);
        let u8_ty = Ty::uint(UintTy::U8);
        let loops = [(5u32, u32_ty)];

        let ret_jump = [NonLocalJumpSite {
            expr: ExprId(20),
            target: NonLocalTarget::Return(i32_ty),
        }];
        let enclosing = EnclosingControlCtx {
            caller_ret: i32_ty,
            active_loops: &loops,
            caller_try_err: Some(u8_ty),
            caller_allowed_effects: EffectSet::PURE,
        };

        // 1. Regular non-inline callee refuses non-local `return`.
        let non_inline_args = [ClosureArgCheck {
            param_index: 0,
            param_spec: None,
            param_uses: &[InlineParamUse::DirectCall],
            closure_effects: EffectSet::PURE,
            non_local_jumps: &ret_jump,
        }];
        let non_inline_call = InlineCallCheck {
            call_expr: ExprId(200),
            callee: ItemKey(0x8888_0001),
            callee_is_inline: false,
            callee_base_effects: EffectSet::PURE,
            enclosing,
            closure_args: &non_inline_args,
        };
        assert_eq!(
            with alloc = alloc { check_inline_fn_call(&non_inline_call) }.map(|plan| plan.drop_with(alloc)),
            Err(PureInlineError::Inline(InlineCheckError::Closure(InlineClosureError::NonLocalFromNonInline {
                target: NonLocalTarget::Return(i32_ty),
            })))
        );

        // 2. Escaping inline closure parameter is refused before lowering.
        let escaping_args = [ClosureArgCheck {
            param_index: 0,
            param_spec: Some(InlineClosureParam::non_local()),
            param_uses: &[InlineParamUse::EscapesBody],
            closure_effects: EffectSet::PURE,
            non_local_jumps: &ret_jump,
        }];
        let escaping_call = InlineCallCheck {
            call_expr: ExprId(201),
            callee: ItemKey(0x8888_0002),
            callee_is_inline: true,
            callee_base_effects: EffectSet::PURE,
            enclosing,
            closure_args: &escaping_args,
        };
        assert_eq!(
            with alloc = alloc { check_inline_fn_call(&escaping_call) }.map(|plan| plan.drop_with(alloc)),
            Err(PureInlineError::Inline(InlineCheckError::Closure(InlineClosureError::EscapesInlineParam {
                param_index: 0,
            })))
        );

        // 3. Mismatched `?` error type inside an `inline fn` closure is refused.
        let bad_try_jump = [NonLocalJumpSite {
            expr: ExprId(21),
            target: NonLocalTarget::TryErr(u32_ty),
        }];
        let bad_try_args = [ClosureArgCheck {
            param_index: 0,
            param_spec: Some(InlineClosureParam::non_local()),
            param_uses: &[InlineParamUse::DirectCall],
            closure_effects: EffectSet::PURE,
            non_local_jumps: &bad_try_jump,
        }];
        let bad_try_call = InlineCallCheck {
            call_expr: ExprId(202),
            callee: ItemKey(0x8888_0003),
            callee_is_inline: true,
            callee_base_effects: EffectSet::PURE,
            enclosing,
            closure_args: &bad_try_args,
        };
        assert_eq!(
            with alloc = alloc { check_inline_fn_call(&bad_try_call) }.map(|plan| plan.drop_with(alloc)),
            Err(PureInlineError::Inline(InlineCheckError::Target(NonLocalTargetError::TryErrMismatch {
                expected: u8_ty,
                found: u32_ty,
            })))
        );

        // 4. Pure caller invoking `inline fn` with an allocating closure fails with EffectMismatch.
        let alloc_args = [ClosureArgCheck {
            param_index: 0,
            param_spec: Some(InlineClosureParam::non_local()),
            param_uses: &[InlineParamUse::DirectCall],
            closure_effects: EffectSet::ALLOC,
            non_local_jumps: &[],
        }];
        let alloc_call = InlineCallCheck {
            call_expr: ExprId(203),
            callee: ItemKey(0x8888_0004),
            callee_is_inline: true,
            callee_base_effects: EffectSet::PURE,
            enclosing,
            closure_args: &alloc_args,
        };
        assert_eq!(
            with alloc = alloc { check_inline_fn_call(&alloc_call) }.map(|plan| plan.drop_with(alloc)),
            Err(PureInlineError::Inline(InlineCheckError::Closure(InlineClosureError::EffectMismatch {
                required: EffectSet::ALLOC,
                allowed: EffectSet::PURE,
            })))
        );
    }

    #[test]
    fn pure_fn_rejects_fs_net_alloc_panic_and_mints_pure_proof_for_pure_body() {
        let h = heap();
        let alloc = h.alloc();

        let pure_item = ItemKey(0x9999_0001);
        let pure_input = PureCheckInput {
            item: pure_item,
            body_hash: 0xDEAD_BEEF_CAFE_0001,
            effects: EffectSet::PURE,
            mutable_statics: &[],
            capability_params: &[],
            inline_asm_exprs: &[],
            callees: &[],
        };

        // 1. `pure fn` (`sig_is_pure = true`) with a pure body mints a deterministic `PureProof`.
        let result = with alloc = alloc { super::check_pure_fn_with_effect_row(true, None, &pure_input) };
        let Ok(Ok(Some(proof_a))) = result.map(|verdict| verdict.map_err(|v| v.drop_with(alloc))) else {
            panic!("unexpected purity verdict");
        };
        let result = with alloc = alloc { super::check_pure_fn_with_effect_row(false, Some(EffectSet::PURE), &pure_input) };
        let Ok(Ok(Some(proof_b))) = result.map(|verdict| verdict.map_err(|v| v.drop_with(alloc))) else {
            panic!("unexpected purity verdict");
        };
        assert_eq!(proof_a, proof_b);
        assert_eq!(proof_a.item(), pure_item);

        // 2. Effectful `pure fn` bodies performing `Fs`, `Net`, `Alloc`, or `Panic` are rejected.
        for bad_effect in [EffectSet::FS, EffectSet::NET, EffectSet::ALLOC, EffectSet::PANIC] {
            let impure_input = PureCheckInput { effects: bad_effect, ..pure_input };
            let result = with alloc = alloc { super::check_pure_fn_with_effect_row(true, None, &impure_input) };
            let Ok(Err(errs)) = result else { panic!("effectful pure fn must be rejected") };
            let errs = crate::zir::Guarded::new(errs, alloc);
            assert_eq!(errs.as_slice(), &[PureViolation::ImpureEffect { effects: bad_effect }]);
        }

        // 3. `pure fn` calling a non-pure effectful callee is rejected with both ImpureEffect & CallsNonPure.
        let fs_callee = ItemKey(0x9999_0002);
        let call_expr = ExprId(42);
        let callees = [PureCallee { item: fs_callee, call_expr, proof: None }];
        let calls_fs = PureCheckInput {
            effects: EffectSet::FS,
            callees: &callees,
            ..pure_input
        };
        let result = with alloc = alloc { super::check_pure_fn_with_effect_row(true, None, &calls_fs) };
        let Ok(Err(errs)) = result else { panic!("pure fn calling Fs callee must fail") };
        let errs = crate::zir::Guarded::new(errs, alloc);
        assert_eq!(
            errs.as_slice(),
            &[
                PureViolation::ImpureEffect { effects: EffectSet::FS },
                PureViolation::CallsNonPure { callee: fs_callee, call_expr },
            ]
        );

        // 4. Non-pure function declaring `! {Fs, Net}` does not require `PureProof`.
        let fs_net_input = PureCheckInput {
            effects: EffectSet::FS.union(EffectSet::NET),
            ..pure_input
        };
        let result = with alloc = alloc { super::check_pure_fn_with_effect_row(
            false,
            Some(EffectSet::FS.union(EffectSet::NET)),
            &fs_net_input) };
        let Ok(Ok(skipped)) = result.map(|verdict| verdict.map_err(|v| v.drop_with(alloc))) else {
            panic!("unexpected purity verdict");
        };
        assert_eq!(skipped, None);

        // 5. Contradictory `pure fn ... ! {Fs}` is rejected cleanly.
        let result = with alloc = alloc { super::check_pure_fn_with_effect_row(true, Some(EffectSet::FS), &pure_input) };
        let Ok(Err(conflict)) = result else { panic!("pure fn with Fs must be rejected") };
        let conflict = crate::zir::Guarded::new(conflict, alloc);
        assert_eq!(conflict.as_slice(), &[PureViolation::ImpureEffect { effects: EffectSet::FS }]);
    }
}
