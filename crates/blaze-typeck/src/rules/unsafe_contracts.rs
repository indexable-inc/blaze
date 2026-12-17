//! Scoped `unsafe(caps)` Capability Enforcement & Tiered Safety Contract Discharge
//! (`blaze-typeck::rules::unsafe_contracts`).
//!
//! Enforces least-privilege unsafe boundaries and machine-checked `requires(...)` safety
//! contracts inside `blaze-typeck`:
//!
//! 1. **[`check_scoped_unsafe_block`]**: inspects every unsafe operation inside
//!    `unsafe(granted) { ... }` and refuses privilege escalation with an exact
//!    [`UnsafeContractError::CapabilityDenied`] naming `{ expr, op, needed, granted }`. Operations
//!    whose safety obligation was already discharged at Tier 1 require [`UnsafeCapSet::NONE`].
//! 2. **[`discharge_safety_contract`]**: discharges every [`SafetyPredicate`] in a
//!    [`SafetyContract`] in strict tier priority:
//!    - **Tier 1 ([`DischargeTier::TypeSystem`])**: existing type proofs (`LenRefinedIdx` via
//!      `blaze_ty::pat_ty::proves_in_bounds`, verified `PodProofWitness` / `InitProofWitness`,
//!      [`PureProof`], and static `Aligned`/`NonNull`/`Disjoint`/`WxState` facts). When Tier 1
//!      discharges every obligation covering `contract.required_caps`, **zero `unsafe` capability is
//!      required** (`zero_unsafe_needed == true`).
//!    - **Tier 2 ([`DischargeTier::FastSmt`])**: bounded SMT / linear-arithmetic proof witness.
//!    - **Tier 3 ([`DischargeTier::LeanTheorem`])**: verified `#[blaze::theorem]` Lean 4 kernel
//!      witness.
//!    - **Tier 4 ([`DischargeTier::RuntimeAssert`])**: emits deterministic [`RuntimeAssertSite`]
//!      entries in debug/DST builds (`BuildProfile::DebugOrDst`) or refuses undischarged
//!      obligations under `BuildProfile::ReleaseStrict`.

use core::alloc::Allocator;
use core::fmt;

use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};
use blaze_ty::pat_ty::{LenRefinedIdx, proves_in_bounds};
use blaze_ty::unsafe_cap::{
    ContractVerdict, DischargeTier, SafetyContract, SafetyPlace, SafetyPredicate, UnsafeCapError,
    UnsafeCapSet, WxPerm,
};

use crate::diag::UnsafeOp;
use crate::hash::StableHasher;
use crate::ids::{ExprId, ItemKey};
use crate::rules::pure_inline::PureProof;

/// Domain separation tag for deterministic [`RuntimeAssertSite::deterministic_tag`] digests.
const RUNTIME_ASSERT_DOMAIN: &str = "blaze.safety_contract.runtime_assert.v1";

/// Error produced by scoped `unsafe(caps)` checking or strict safety-contract discharge.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum UnsafeContractError {
    Allocation(crate::AllocationCause),
    /// An unsafe operation inside `unsafe(granted) { ... }` required capabilities outside
    /// `granted` (privilege escalation refused).
    CapabilityDenied {
        expr: ExprId,
        op: UnsafeOp,
        needed: UnsafeCapSet,
        granted: UnsafeCapSet,
    },
    /// A `SafetyPredicate` could not be statically discharged and runtime assertions are
    /// forbidden by [`BuildProfile::ReleaseStrict`].
    UndischargedObligation {
        expr: ExprId,
        predicate: SafetyPredicate,
    },
    /// Underlying capability parsing or grant error from `blaze-ty::unsafe_cap` (Rule 93).
    Cap(UnsafeCapError),
}

blaze_own::enum_from!(UnsafeContractError {
    Cap(UnsafeCapError),
});

impl fmt::Display for UnsafeContractError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            UnsafeContractError::CapabilityDenied { expr, op, needed, granted } => {
                let missing = granted.missing(needed);
                write!(
                    f,
                    "expr #{}: unsafe op `{op:?}` requires {needed}, but enclosing block grants {granted} (missing: {missing})",
                    expr.0
                )
            }
            UnsafeContractError::UndischargedObligation { expr, predicate } => {
                write!(
                    f,
                    "expr #{}: safety contract obligation `{predicate}` could not be discharged statically in release-strict mode",
                    expr.0
                )
            }
            UnsafeContractError::Allocation(cause) => write!(f, "contract allocation failed: {cause:?}"),
            UnsafeContractError::Cap(err) => err.fmt(f),
        }
    }
}

impl core::error::Error for UnsafeContractError {}

/// One unsafe operation observed inside a scoped `unsafe(granted) { ... }` block.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ScopedUnsafeOp {
    /// Expression id of the unsafe operation.
    pub expr: ExprId,
    /// Kind of Rust/Blaze unsafe operation.
    pub op: UnsafeOp,
    /// Optional explicit capability override declared on the callee's safety contract (e.g.
    /// `unsafe(bounds)` for `slice::get_unchecked` or `unsafe(init)` for `MaybeUninit::assume_init`).
    /// When `None`, falls back to [`UnsafeOp::required_cap`].
    pub explicit_caps: Option<UnsafeCapSet>,
    /// `true` when Tier-1 type proofs (`LenRefinedIdx`, `PodProof`, `InitProof`, `PureProof`)
    /// already statically eliminated this operation's unsafety (needs [`UnsafeCapSet::NONE`]).
    pub discharged_by_tier1: bool,
}

impl ScopedUnsafeOp {
    /// Constructs a [`ScopedUnsafeOp`] using [`UnsafeOp::required_cap`].
    #[inline]
    pub const fn new(expr: ExprId, op: UnsafeOp) -> Self {
        Self { expr, op, explicit_caps: None, discharged_by_tier1: false }
    }

    /// Constructs a [`ScopedUnsafeOp`] with an explicit least-privilege capability requirement
    /// (e.g. a callee declaring `unsafe(bounds)` or `unsafe(init)`).
    #[inline]
    pub const fn with_caps(expr: ExprId, op: UnsafeOp, caps: UnsafeCapSet) -> Self {
        Self { expr, op, explicit_caps: Some(caps), discharged_by_tier1: false }
    }

    /// Constructs a [`ScopedUnsafeOp`] whose safety contract was already discharged at Tier 1
    /// (`TypeSystem`), requiring zero unsafe capabilities.
    #[inline]
    pub const fn elided_by_tier1(expr: ExprId, op: UnsafeOp) -> Self {
        Self { expr, op, explicit_caps: None, discharged_by_tier1: true }
    }

    /// Effective [`UnsafeCapSet`] required by this operation.
    #[inline]
    pub const fn effective_caps(self) -> UnsafeCapSet {
        if self.discharged_by_tier1 {
            UnsafeCapSet::NONE
        } else {
            match self.explicit_caps {
                Some(caps) => caps,
                None => self.op.required_cap(),
            }
        }
    }
}

/// One scoped `unsafe(granted) { ... }` block inspected by [`check_scoped_unsafe_block`].
#[derive(Clone, Copy, Debug)]
pub struct ScopedUnsafeBlock<'b> {
    /// Expression id of the `unsafe(granted) { ... }` block itself.
    pub block_expr: ExprId,
    /// Least-privilege capabilities granted by this block (`UnsafeCapSet::ALL` for legacy `unsafe`).
    pub granted: UnsafeCapSet,
    /// Unsafe operations occurring directly inside this block.
    pub ops: &'b [ScopedUnsafeOp],
}

/// Passing summary returned by [`check_scoped_unsafe_block`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ScopedUnsafeOutcome {
    /// Checked `unsafe(granted) { ... }` block expression.
    pub block_expr: ExprId,
    /// Capabilities granted by the block header.
    pub granted: UnsafeCapSet,
    /// Union of capabilities actually exercised by operations inside the block.
    pub used: UnsafeCapSet,
    /// Capabilities granted by the block header that no operation needed (`granted \ used`).
    pub unused: UnsafeCapSet,
    /// Number of operations whose unsafety was completely eliminated by Tier-1 proofs.
    pub zero_unsafe_elided: u32,
}

/// Verifies that every unsafe operation inside `block` uses ONLY capabilities granted by
/// `block.granted`.
///
/// Refuses every privilege-escalation attempt with [`UnsafeContractError::CapabilityDenied`].
/// The passing fast path allocates nothing. The outer error indicates incomplete collection.
pub fn check_scoped_unsafe_block<'a>(
    block: &ScopedUnsafeBlock<'_>,
) -> Result<Result<ScopedUnsafeOutcome, Vec<UnsafeContractError>>, crate::AllocationCause> using alloc: Alloc<'a> {
    let mut errors = crate::scratch_vec::<UnsafeContractError>(alloc);
    let mut used = UnsafeCapSet::NONE;
    let mut zero_unsafe_elided: u32 = 0;

    for &site in block.ops {
        if site.discharged_by_tier1 {
            zero_unsafe_elided = zero_unsafe_elided.saturating_add(1);
            continue;
        }
        let needed = site.effective_caps();
        if !block.granted.contains(needed) {
            errors.try_push(UnsafeContractError::CapabilityDenied {
                expr: site.expr,
                op: site.op,
                needed,
                granted: block.granted,
            }).map_err(|r| crate::AllocationCause::from(r.why))?;
        } else {
            used = used.union(needed);
        }
    }

    if !errors.is_empty() {
        return Ok(Err(LinearGuard::dismiss(errors)));
    }

    Ok(Ok(ScopedUnsafeOutcome {
        block_expr: block.block_expr,
        granted: block.granted,
        used,
        unused: block.granted.difference(used),
        zero_unsafe_elided,
    }))
}

/// Tier-1 binding pairing a [`SafetyPlace`] with its length-refined index type (`T is 0..LEN`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct RefinedIdxProof {
    /// Local index place (`idx`).
    pub place: SafetyPlace,
    /// Refined index type (`base is 0..bound`) from `blaze-ty::pat_ty`.
    pub refined: LenRefinedIdx,
}

/// Tier-1 proof witness certifying that `ty` satisfies `Pod` (zero padding, all bit patterns valid).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct PodProofWitness {
    /// Type proven plain-old-data.
    pub ty: blaze_ty::Ty,
    /// Deterministic compiler witness digest from the `Pod` proof checker.
    pub witness_digest: u64,
}

impl PodProofWitness {
    /// Constructs a [`PodProofWitness`] for `ty` carrying its verified digest.
    #[inline]
    pub const fn new(ty: blaze_ty::Ty, witness_digest: u64) -> Self {
        Self { ty, witness_digest }
    }
}

/// Tier-1 proof witness certifying that `place` (`&out T` / `MaybeUninit<T>`) is definitely
/// initialized along all control-flow paths reaching the contract site.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct InitProofWitness {
    /// Definitely-initialized storage place.
    pub place: SafetyPlace,
    /// Deterministic compiler witness digest from definite-initialization checking.
    pub witness_digest: u64,
}

impl InitProofWitness {
    /// Constructs an [`InitProofWitness`] for `place` carrying its verified digest.
    #[inline]
    pub const fn new(place: SafetyPlace, witness_digest: u64) -> Self {
        Self { place, witness_digest }
    }
}

/// Tier-1 static proof facts available from Blaze's type checker at a contract site.
#[derive(Clone, Copy, Debug)]
pub struct TypeProofFacts<'p> {
    /// Active length-refined index proofs (`u32 is 0..soa.len`).
    pub len_refined: &'p [RefinedIdxProof],
    /// Verified `Pod` type witnesses.
    pub pod_proofs: &'p [PodProofWitness],
    /// Verified definite-initialization witnesses (`&out T` / `InitProof`).
    pub init_proofs: &'p [InitProofWitness],
    /// Verified `#[blaze::pure]` purity witnesses (`PureProof`).
    pub pure_proofs: &'p [PureProof],
    /// Proven pointer alignments `(ptr, align_bytes)` where `align_bytes` is a power of two.
    pub aligned: &'p [(SafetyPlace, u32)],
    /// Pointers statically proven non-null (`&T`, `&mut T`, `NonNull<T>`).
    pub non_null: &'p [SafetyPlace],
    /// Pairs of memory places statically proven disjoint (symmetric: `(a, b)` proves `(b, a)`).
    pub disjoint: &'p [(SafetyPlace, SafetyPlace)],
    /// Memory pages with statically tracked W^X permission states.
    pub wx_states: &'p [(SafetyPlace, WxPerm)],
}

impl TypeProofFacts<'static> {
    /// Empty Tier-1 proof environment (no static type proofs in scope).
    pub const EMPTY: TypeProofFacts<'static> = TypeProofFacts {
        len_refined: &[],
        pod_proofs: &[],
        init_proofs: &[],
        pure_proofs: &[],
        aligned: &[],
        non_null: &[],
        disjoint: &[],
        wx_states: &[],
    };
}

impl TypeProofFacts<'_> {
    /// Returns `true` iff a verified [`PureProof`] for `item` is present in scope.
    pub fn has_pure_proof_for(&self, item: ItemKey) -> bool {
        self.pure_proofs.iter().any(|proof| proof.item() == item)
    }

    /// Attempts to discharge `predicate` purely at Tier 1 (`DischargeTier::TypeSystem`).
    pub fn discharges(&self, predicate: SafetyPredicate) -> bool {
        match predicate {
            SafetyPredicate::InBounds { idx, len } => self
                .len_refined
                .iter()
                .any(|entry| entry.place == idx && proves_in_bounds(&entry.refined, len)),
            SafetyPredicate::Aligned { ptr, align } => {
                if align == 0 || !align.is_power_of_two() {
                    return false;
                }
                self.aligned.iter().any(|&(p, proven)| {
                    p == ptr && proven != 0 && proven.is_power_of_two() && proven >= align
                })
            }
            SafetyPredicate::NonNull { ptr } => self.non_null.contains(&ptr),
            SafetyPredicate::ValidPod { ty } => {
                self.pod_proofs.iter().any(|proof| proof.ty == ty)
            }
            SafetyPredicate::Disjoint { a, b } => {
                self.disjoint.iter().any(|&(x, y)| (x == a && y == b) || (x == b && y == a))
            }
            SafetyPredicate::Initialized { place } => {
                self.init_proofs.iter().any(|proof| proof.place == place)
            }
            SafetyPredicate::WxState { page, required } => {
                self.wx_states.iter().any(|&(p, state)| p == page && state == required)
            }
            SafetyPredicate::CustomTheorem { lean_id } => {
                self.pure_proofs.iter().any(|proof| proof.witness_digest() == lean_id)
            }
        }
    }
}

/// Tier-2 bounded SMT solver proof witness discharging one [`SafetyPredicate`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SmtWitness {
    /// Predicate statically proven valid by the fast SMT / linear-arithmetic solver.
    pub predicate: SafetyPredicate,
    /// Deterministic solver certificate digest (Rule 21).
    pub proof_digest: u64,
}

/// Tier-3 verified `#[blaze::theorem]` Lean 4 kernel proof witness.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct LeanWitness {
    /// Verified Lean theorem identifier recorded in [`DischargeTier::LeanTheorem`].
    pub theorem_id: u64,
    /// Predicate attested by this theorem.
    pub predicate: SafetyPredicate,
    /// Content-addressed Lean kernel proof hash.
    pub proof_hash: u64,
}

/// All proof witnesses available across Tiers 1, 2, and 3 when discharging a [`SafetyContract`].
#[derive(Clone, Copy, Debug)]
pub struct ContractProofEnv<'p> {
    /// Tier-1 type-system proofs (checked first — highest priority).
    pub tier1: TypeProofFacts<'p>,
    /// Tier-2 fast SMT witnesses (checked second).
    pub smt_witnesses: &'p [SmtWitness],
    /// Tier-3 `#[blaze::theorem]` Lean witnesses (checked third).
    pub lean_witnesses: &'p [LeanWitness],
}

impl ContractProofEnv<'static> {
    /// Empty proof environment with no Tier-1, Tier-2, or Tier-3 witnesses.
    pub const EMPTY: ContractProofEnv<'static> = ContractProofEnv {
        tier1: TypeProofFacts::EMPTY,
        smt_witnesses: &[],
        lean_witnesses: &[],
    };
}

/// Build profile governing how undischarged Tier-4 obligations are handled.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum BuildProfile {
    /// Debug and deterministic simulation test (DST) builds: emits explicit [`RuntimeAssertSite`]
    /// entries for every undischarged obligation.
    DebugOrDst,
    /// Strict release mode: refuses any obligation not discharged statically at Tiers 1–3.
    ReleaseStrict,
}

/// Execution mode for a generated [`RuntimeAssertSite`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum RuntimeAssertKind {
    /// Active in debug builds and under deterministic simulation testing (`blaze-sim` / DST).
    DebugAndDst,
    /// Always enforced at runtime (even when optimizations are enabled).
    Always,
}

/// Explicit runtime assertion site emitted for an undischarged safety obligation in debug/DST
/// builds, replacing silent UB from unchecked `// SAFETY:` comments.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct RuntimeAssertSite {
    /// Expression id where the safety contract check must be lowered.
    pub expr: ExprId,
    /// Undischarged [`SafetyPredicate`] checked by this assertion.
    pub predicate: SafetyPredicate,
    /// Build configurations in which this runtime assertion executes.
    pub kind: RuntimeAssertKind,
    /// Deterministic item-relative digest identifying this assertion site across replays.
    pub deterministic_tag: u64,
}

/// Recorded discharge tier for one individual obligation in a [`SafetyContract`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ObligationDischarge {
    /// Checked safety predicate.
    pub predicate: SafetyPredicate,
    /// Winning discharge tier chosen in strict priority order (`TypeSystem > FastSmt > LeanTheorem > RuntimeAssert`).
    pub tier: DischargeTier,
}

/// Complete discharge report returned by [`discharge_safety_contract`].
#[derive(Debug, PartialEq, Eq)]
#[blaze::linear]
pub struct ContractDischargeReport {
    /// Expression id of the contract site.
    pub expr: ExprId,
    /// Final contract verdict (`DischargedStatically`, `NeedsRuntimeAssert`, or `CapabilityDenied`).
    pub verdict: ContractVerdict,
    /// `true` iff Tier-1 type proofs discharged every obligation covering `contract.required_caps`
    /// so zero `unsafe` capability is required (`remaining_caps == NONE`).
    pub zero_unsafe_needed: bool,
    /// Capabilities eliminated by Tier-1 type proofs.
    pub elided_caps: UnsafeCapSet,
    /// Residual capabilities still required from the enclosing `unsafe(granted)` block.
    pub remaining_caps: UnsafeCapSet,
    /// Per-obligation discharge tier breakdown in contract order.
    pub discharges: Vec<ObligationDischarge>,
    /// Explicit runtime assertion sites emitted for undischarged Tier-4 obligations (empty when
    /// statically discharged or capability-denied).
    pub runtime_asserts: Vec<RuntimeAssertSite>,
}

impl DropWith<Alloc<'_>> for ContractDischargeReport {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.discharges.drop_with(alloc);
        self.runtime_asserts.drop_with(alloc);
    }
}

/// Discharges `predicate` against `proofs` in strict tier priority:
/// `TypeSystem > FastSmt > LeanTheorem(id) > RuntimeAssert`.
pub fn discharge_predicate(
    predicate: SafetyPredicate,
    proofs: &ContractProofEnv<'_>,
) -> DischargeTier {
    // Tier 1: TypeSystem proofs (highest priority).
    if proofs.tier1.discharges(predicate) {
        return DischargeTier::TypeSystem;
    }

    // Tier 2: Fast bounded SMT witnesses.
    if proofs.smt_witnesses.iter().any(|w| w.predicate == predicate) {
        return DischargeTier::FastSmt;
    }

    // Tier 3: Verified `#[blaze::theorem]` Lean 4 kernel witnesses.
    for witness in proofs.lean_witnesses {
        let matches = match predicate {
            SafetyPredicate::CustomTheorem { lean_id } => {
                witness.theorem_id == lean_id && witness.predicate == predicate
            }
            SafetyPredicate::InBounds { .. }
            | SafetyPredicate::Aligned { .. }
            | SafetyPredicate::NonNull { .. }
            | SafetyPredicate::ValidPod { .. }
            | SafetyPredicate::Disjoint { .. }
            | SafetyPredicate::Initialized { .. }
            | SafetyPredicate::WxState { .. } => witness.predicate == predicate,
        };
        if matches {
            return DischargeTier::LeanTheorem(witness.theorem_id);
        }
    }

    // Tier 4: Fallback to explicit debug/DST runtime assertion.
    DischargeTier::RuntimeAssert
}

/// Verifies `contract` at `expr` under enclosing capabilities `granted`, proof environment
/// `proofs`, and `profile`, allocating results explicitly in `alloc`.
///
/// Soundness rules:
/// 1. Every obligation is discharged in strict priority order
///    `TypeSystem > FastSmt > LeanTheorem > RuntimeAssert`.
/// 2. A capability `c` in `contract.required_caps` is elided (`zero_unsafe_needed`) **only** when
///    at least one obligation covering `c` was discharged at Tier 1 (`TypeSystem`) AND no
///    obligation covering `c` fell below Tier 1.
/// 3. If `granted` lacks any residual required capability (`remaining_caps`), returns
///    [`ContractVerdict::CapabilityDenied`] (refusing privilege escalation).
/// 4. Any undischarged Tier-4 obligation produces explicit [`RuntimeAssertSite`] entries under
///    [`BuildProfile::DebugOrDst`] (with [`ContractVerdict::NeedsRuntimeAssert`]), or returns
///    [`UnsafeContractError::UndischargedObligation`] under [`BuildProfile::ReleaseStrict`].
pub fn discharge_safety_contract<'a, A: Allocator>(
    expr: ExprId,
    contract: &SafetyContract<A>,
    granted: UnsafeCapSet,
    proofs: &ContractProofEnv<'_>,
    profile: BuildProfile,
) -> Result<ContractDischargeReport, UnsafeContractError> using alloc: Alloc<'a> {
    let obligations = contract.obligations();
    let mut discharges = crate::scratch_vec::<ObligationDischarge>(alloc);
    discharges.try_reserve(obligations.len().min(64))
        .map_err(|cause| UnsafeContractError::Allocation(cause.into()))?;
    let mut tier1_caps = UnsafeCapSet::NONE;
    let mut non_tier1_caps = UnsafeCapSet::NONE;
    let mut overall_tier = DischargeTier::TypeSystem;
    let mut first_undischarged: Option<SafetyPredicate> = None;

    for &predicate in obligations {
        let tier = discharge_predicate(predicate, proofs);
        discharges.try_push(ObligationDischarge { predicate, tier })
            .map_err(|r| UnsafeContractError::Allocation(r.why.into()))?;
        overall_tier = DischargeTier::combine_weakest(overall_tier, tier);

        let pred_cap = predicate.required_cap();
        if tier == DischargeTier::TypeSystem {
            tier1_caps = tier1_caps.union(pred_cap);
        } else {
            non_tier1_caps = non_tier1_caps.union(pred_cap);
            if tier == DischargeTier::RuntimeAssert && first_undischarged.is_none() {
                first_undischarged = Some(predicate);
            }
        }
    }

    // A capability bit is eliminated only if Tier-1 proofs covered it with zero non-Tier-1 gaps.
    let elided_caps = tier1_caps.difference(non_tier1_caps).intersection(contract.required_caps);
    let remaining_caps = contract.required_caps.difference(elided_caps);
    let zero_unsafe_needed = remaining_caps.is_empty() && first_undischarged.is_none();

    if !granted.contains(remaining_caps) {
        return Ok(ContractDischargeReport {
            expr,
            verdict: ContractVerdict::CapabilityDenied {
                needed: contract.required_caps,
                granted,
            },
            zero_unsafe_needed: false,
            elided_caps,
            remaining_caps,
            discharges: LinearGuard::dismiss(discharges),
            runtime_asserts: Vec::new(),
        });
    }

    if let Some(first_pred) = first_undischarged {
        match profile {
            BuildProfile::ReleaseStrict => {
                return Err(UnsafeContractError::UndischargedObligation {
                    expr,
                    predicate: first_pred,
                });
            }
            BuildProfile::DebugOrDst => {
                let mut runtime_asserts = crate::scratch_vec::<RuntimeAssertSite>(alloc);
                for entry in discharges.as_slice() {
                    if entry.tier == DischargeTier::RuntimeAssert {
                        runtime_asserts.try_push(RuntimeAssertSite {
                            expr,
                            predicate: entry.predicate,
                            kind: RuntimeAssertKind::DebugAndDst,
                            deterministic_tag: runtime_assert_tag(expr, entry.predicate),
                        }).map_err(|r| UnsafeContractError::Allocation(r.why.into()))?;
                    }
                }
                return Ok(ContractDischargeReport {
                    expr,
                    verdict: ContractVerdict::NeedsRuntimeAssert { predicate: first_pred },
                    zero_unsafe_needed: false,
                    elided_caps,
                    remaining_caps,
                    discharges: LinearGuard::dismiss(discharges),
                    runtime_asserts: LinearGuard::dismiss(runtime_asserts),
                });
            }
        }
    }

    Ok(ContractDischargeReport {
        expr,
        verdict: ContractVerdict::DischargedStatically { tier: overall_tier },
        zero_unsafe_needed,
        elided_caps,
        remaining_caps,
        discharges: LinearGuard::dismiss(discharges),
        runtime_asserts: Vec::new(),
    })
}

/// Computes a deterministic, item-relative tag for a [`RuntimeAssertSite`] (Rule 21).
fn runtime_assert_tag(expr: ExprId, predicate: SafetyPredicate) -> u64 {
    let mut h = StableHasher::new(RUNTIME_ASSERT_DOMAIN);
    h.u32(expr.0);
    match predicate {
        SafetyPredicate::InBounds { idx, len } => {
            h.tag(1);
            h.u32(idx.id());
            h.u32(len.id());
        }
        SafetyPredicate::Aligned { ptr, align } => {
            h.tag(2);
            h.u32(ptr.id());
            h.u32(align);
        }
        SafetyPredicate::NonNull { ptr } => {
            h.tag(3);
            h.u32(ptr.id());
        }
        SafetyPredicate::ValidPod { ty } => {
            h.tag(4);
            h.u32(ty.index());
        }
        SafetyPredicate::Disjoint { a, b } => {
            h.tag(5);
            h.u32(a.id());
            h.u32(b.id());
        }
        SafetyPredicate::Initialized { place } => {
            h.tag(6);
            h.u32(place.id());
        }
        SafetyPredicate::WxState { page, required } => {
            h.tag(7);
            h.u32(page.id());
            let perm_tag = match required {
                WxPerm::ReadOnly => 0u8,
                WxPerm::ReadWrite => 1u8,
                WxPerm::ReadExec => 2u8,
            };
            h.tag(perm_tag);
        }
        SafetyPredicate::CustomTheorem { lean_id } => {
            h.tag(8);
            h.u64(lean_id);
        }
    }
    h.finish()
}

#[cfg(test)]
mod tests {
    use blaze_own::{DropWith, testing::heap};
    use blaze_ty::effect_ty::EffectSet;
    use blaze_ty::pat_ty::{LenRefinedIdx, SymLen};
    use blaze_ty::unsafe_cap::{
        CapParseError, ContractVerdict, DischargeTier, SafetyContract, SafetyPlace,
        SafetyPredicate, UnsafeCapError, UnsafeCapSet, WxPerm,
    };
    use blaze_ty::{Ty, UintTy};

    use crate::diag::UnsafeOp;
    use crate::ids::{ExprId, ItemKey};
    use crate::rules::pure_inline::{PureCheckInput, check_blaze_pure};
    use crate::rules::unsafe_contracts::{
        BuildProfile, ContractProofEnv, InitProofWitness, LeanWitness, ObligationDischarge,
        PodProofWitness, RefinedIdxProof, RuntimeAssertKind, ScopedUnsafeBlock, ScopedUnsafeOp,
        ScopedUnsafeOutcome, SmtWitness, TypeProofFacts, UnsafeContractError,
        check_scoped_unsafe_block, discharge_safety_contract,
    };

    #[test]
    fn scoped_unsafe_block_enforces_least_privilege_and_refuses_escalation() {
        let h = heap();
        let alloc = h.alloc();

        let ffi_fn = ItemKey(0xF1F1_0001);
        let bounds_fn = ItemKey(0xB0B0_0001);

        // `unsafe(bounds)` permits explicit `unsafe(bounds)` call and Tier-1-elided op,
        // while refusing FFI, TRANSMUTE (`UnionField`), ASM (`InlineAsm`), and RAW_PTR (`RawDeref`).
        let ops = [
            ScopedUnsafeOp::with_caps(ExprId(1), UnsafeOp::Call(Some(bounds_fn)), UnsafeCapSet::BOUNDS),
            ScopedUnsafeOp::elided_by_tier1(ExprId(2), UnsafeOp::RawDeref),
            ScopedUnsafeOp::new(ExprId(3), UnsafeOp::Call(Some(ffi_fn))),
            ScopedUnsafeOp::new(ExprId(4), UnsafeOp::UnionField),
            ScopedUnsafeOp::new(ExprId(5), UnsafeOp::InlineAsm),
        ];
        let block = ScopedUnsafeBlock {
            block_expr: ExprId(100),
            granted: UnsafeCapSet::BOUNDS,
            ops: &ops,
        };

        let result = with alloc = alloc { check_scoped_unsafe_block(&block) };
        let Ok(Err(errs)) = result else {
            panic!("unsafe(bounds) must refuse FFI, TRANSMUTE, and ASM privilege escalation");
        };
        let errs = crate::zir::Guarded::new(errs, alloc);
        assert_eq!(
            errs.as_slice(),
            &[
                UnsafeContractError::CapabilityDenied {
                    expr: ExprId(3),
                    op: UnsafeOp::Call(Some(ffi_fn)),
                    needed: UnsafeCapSet::FFI,
                    granted: UnsafeCapSet::BOUNDS,
                },
                UnsafeContractError::CapabilityDenied {
                    expr: ExprId(4),
                    op: UnsafeOp::UnionField,
                    needed: UnsafeCapSet::TRANSMUTE,
                    granted: UnsafeCapSet::BOUNDS,
                },
                UnsafeContractError::CapabilityDenied {
                    expr: ExprId(5),
                    op: UnsafeOp::InlineAsm,
                    needed: UnsafeCapSet::ASM,
                    granted: UnsafeCapSet::BOUNDS,
                },
            ]
        );

        // Narrow passing block reports exact `used`, `unused`, and `zero_unsafe_elided`.
        let valid_ops = [
            ScopedUnsafeOp::with_caps(ExprId(10), UnsafeOp::Call(Some(bounds_fn)), UnsafeCapSet::BOUNDS),
            ScopedUnsafeOp::elided_by_tier1(ExprId(11), UnsafeOp::RawDeref),
        ];
        let ok_block = ScopedUnsafeBlock {
            block_expr: ExprId(101),
            granted: UnsafeCapSet::BOUNDS.union(UnsafeCapSet::INIT),
            ops: &valid_ops,
        };
        let result = with alloc = alloc { check_scoped_unsafe_block(&ok_block) };
        let Ok(Ok(outcome)) = result.map(|verdict| verdict.map_err(|v| v.drop_with(alloc))) else {
            panic!("scoped block covering all exercised capabilities must pass");
        };
        assert_eq!(
            outcome,
            ScopedUnsafeOutcome {
                block_expr: ExprId(101),
                granted: UnsafeCapSet::BOUNDS.union(UnsafeCapSet::INIT),
                used: UnsafeCapSet::BOUNDS,
                unused: UnsafeCapSet::INIT,
                zero_unsafe_elided: 1,
            }
        );

        // Rule 93 `enum_from!` bridge from `UnsafeCapError` into `UnsafeContractError`.
        let cap_err: UnsafeCapError = CapParseError::UnknownCapability.into();
        let contract_err: UnsafeContractError = cap_err.into();
        assert_eq!(
            contract_err,
            UnsafeContractError::Cap(UnsafeCapError::Parse(CapParseError::UnknownCapability))
        );
    }

    #[test]
    fn tier1_type_proofs_discharge_automatically_with_zero_unsafe_needed() {
        let h = heap();
        let alloc = h.alloc();

        let idx_place = SafetyPlace::new(1);
        let init_slot = SafetyPlace::new(2);
        let ptr_a = SafetyPlace::new(3);
        let ptr_b = SafetyPlace::new(4);
        let jit_page = SafetyPlace::new(5);
        let soa_len = SymLen(9);
        let u64_ty = Ty::uint(UintTy::U64);

        // Mint a real `PureProof` witness to verify PureProof integration in Tier 1.
        let pure_item = ItemKey(0x7000_0001);
        let result = with alloc = alloc { check_blaze_pure(
            &PureCheckInput {
                item: pure_item,
                body_hash: 0xABCD_1234,
                effects: EffectSet::PURE,
                mutable_statics: &[],
                capability_params: &[],
                inline_asm_exprs: &[],
                callees: &[],
            }) };
        let Ok(Ok(pure_proof)) = result.map(|verdict| verdict.map_err(|v| v.drop_with(alloc))) else {
            panic!("pure item must mint PureProof");
        };

        let contract = SafetyContract::with_obligations_in(
            UnsafeCapSet::BOUNDS
                .union(UnsafeCapSet::TRANSMUTE)
                .union(UnsafeCapSet::INIT)
                .union(UnsafeCapSet::ALIAS)
                .union(UnsafeCapSet::RAW_PTR),
            &[
                SafetyPredicate::InBounds { idx: idx_place, len: soa_len },
                SafetyPredicate::ValidPod { ty: u64_ty },
                SafetyPredicate::Initialized { place: init_slot },
                SafetyPredicate::Disjoint { a: ptr_b, b: ptr_a }, // reversed order tests symmetry!
                SafetyPredicate::Aligned { ptr: ptr_a, align: 8 },
                SafetyPredicate::NonNull { ptr: ptr_a },
                SafetyPredicate::WxState { page: jit_page, required: WxPerm::ReadExec },
                SafetyPredicate::CustomTheorem { lean_id: pure_proof.witness_digest() },
            ],
            alloc,
        );

        let len_refined = [RefinedIdxProof {
            place: idx_place,
            refined: LenRefinedIdx::uint(UintTy::U32, soa_len),
        }];
        let pod_proofs = [PodProofWitness::new(u64_ty, 0x1111)];
        let init_proofs = [InitProofWitness::new(init_slot, 0x2222)];
        let pure_proofs = [pure_proof];
        let aligned = [(ptr_a, 16u32)]; // 16-byte alignment satisfies 8-byte requirement!
        let non_null = [ptr_a];
        let disjoint = [(ptr_a, ptr_b)];
        let wx_states = [(jit_page, WxPerm::ReadExec)];

        // Even if SMT/Lean witnesses ALSO exist, Tier 1 (`TypeSystem`) must take priority!
        let smt_witnesses = [SmtWitness {
            predicate: SafetyPredicate::InBounds { idx: idx_place, len: soa_len },
            proof_digest: 0x5555,
        }];
        let proofs = ContractProofEnv {
            tier1: TypeProofFacts {
                len_refined: &len_refined,
                pod_proofs: &pod_proofs,
                init_proofs: &init_proofs,
                pure_proofs: &pure_proofs,
                aligned: &aligned,
                non_null: &non_null,
                disjoint: &disjoint,
                wx_states: &wx_states,
            },
            smt_witnesses: &smt_witnesses,
            lean_witnesses: &[],
        };
        assert!(proofs.tier1.has_pure_proof_for(pure_item));

        // Safe code (`granted = UnsafeCapSet::NONE`): 0 unsafe needed!
        let result = with alloc = alloc {
            discharge_safety_contract(
                ExprId(42),
                &contract,
                UnsafeCapSet::NONE,
                &proofs,
                BuildProfile::ReleaseStrict,
            )
        };
        let Ok(report) = result else {
            panic!("Tier-1 proof discharge must succeed in safe code even under ReleaseStrict");
        };
        let report = crate::zir::Guarded::new(report, alloc);

        assert_eq!(
            report.verdict,
            ContractVerdict::DischargedStatically { tier: DischargeTier::TypeSystem }
        );
        assert!(report.zero_unsafe_needed);
        assert_eq!(report.remaining_caps, UnsafeCapSet::NONE);
        assert_eq!(report.elided_caps, contract.required_caps);
        assert!(report.runtime_asserts.is_empty());
        assert!(report.discharges.iter().all(|d| d.tier == DischargeTier::TypeSystem));
    }

    #[test]
    fn tier2_smt_and_tier3_lean_witnesses_discharge_with_strict_priority() {
        let h = heap();
        let alloc = h.alloc();

        let idx_place = SafetyPlace::new(10);
        let ptr_a = SafetyPlace::new(11);
        let ptr_b = SafetyPlace::new(12);
        let len = SymLen(3);
        let theorem_id = 0x1EA4_0000_0000_0077u64;

        let p_bounds = SafetyPredicate::InBounds { idx: idx_place, len };
        let p_disjoint = SafetyPredicate::Disjoint { a: ptr_a, b: ptr_b };
        let p_custom = SafetyPredicate::CustomTheorem { lean_id: theorem_id };

        // Contract requiring BOUNDS + ALIAS with an SMT witness for `p_bounds` and Lean witnesses
        // for `p_bounds` (lower priority!), `p_disjoint`, and `p_custom`.
        let contract = SafetyContract::with_obligations_in(
            UnsafeCapSet::BOUNDS.union(UnsafeCapSet::ALIAS),
            &[p_bounds, p_disjoint, p_custom],
            alloc,
        );
        let smt = [SmtWitness { predicate: p_bounds, proof_digest: 0xAAA1 }];
        let lean = [
            LeanWitness { theorem_id: 999, predicate: p_bounds, proof_hash: 0xBBB1 },
            LeanWitness { theorem_id, predicate: p_disjoint, proof_hash: 0xBBB2 },
            LeanWitness { theorem_id, predicate: p_custom, proof_hash: 0xBBB3 },
        ];
        let proofs = ContractProofEnv {
            tier1: TypeProofFacts::EMPTY,
            smt_witnesses: &smt,
            lean_witnesses: &lean,
        };

        // Without granting `BOUNDS | ALIAS`, Tier-2/3 proofs do NOT bypass capability grants!
        let result = with alloc = alloc {
            discharge_safety_contract(
                ExprId(50),
                &contract,
                UnsafeCapSet::BOUNDS,
                &proofs,
                BuildProfile::ReleaseStrict,
            )
        };
        let Ok(denied) = result else {
            panic!("capability denial is returned as ContractVerdict::CapabilityDenied");
        };
        let denied = crate::zir::Guarded::new(denied, alloc);
        assert_eq!(
            denied.verdict,
            ContractVerdict::CapabilityDenied {
                needed: UnsafeCapSet::BOUNDS.union(UnsafeCapSet::ALIAS),
                granted: UnsafeCapSet::BOUNDS,
            }
        );
        assert!(!denied.zero_unsafe_needed);
        assert!(denied.runtime_asserts.is_empty());

        // With `unsafe(bounds, alias)`, all obligations discharge statically; `p_bounds` chooses
        // Tier-2 `FastSmt` over the lower-priority Tier-3 Lean witness, and the overall contract
        // tier reflects the weakest static tier (`LeanTheorem(theorem_id)`).
        let result = with alloc = alloc {
            discharge_safety_contract(
                ExprId(51),
                &contract,
                UnsafeCapSet::BOUNDS.union(UnsafeCapSet::ALIAS),
                &proofs,
                BuildProfile::ReleaseStrict,
            )
        };
        let Ok(ok) = result else {
            panic!("Tier-2 and Tier-3 witnesses must statically discharge under granted caps");
        };
        let ok = crate::zir::Guarded::new(ok, alloc);
        assert_eq!(
            ok.verdict,
            ContractVerdict::DischargedStatically {
                tier: DischargeTier::LeanTheorem(theorem_id),
            }
        );
        assert!(!ok.zero_unsafe_needed);
        assert!(ok.runtime_asserts.is_empty());
        assert_eq!(
            ok.discharges.as_slice(),
            &[
                ObligationDischarge { predicate: p_bounds, tier: DischargeTier::FastSmt },
                ObligationDischarge {
                    predicate: p_disjoint,
                    tier: DischargeTier::LeanTheorem(theorem_id),
                },
                ObligationDischarge {
                    predicate: p_custom,
                    tier: DischargeTier::LeanTheorem(theorem_id),
                },
            ]
        );
    }

    #[test]
    fn undischarged_obligations_emit_debug_dst_runtime_asserts_and_fail_release_strict() {
        let h = heap();
        let alloc = h.alloc();

        let idx_place = SafetyPlace::new(20);
        let ptr = SafetyPlace::new(21);
        let p_bounds = SafetyPredicate::InBounds { idx: idx_place, len: SymLen(4) };
        let p_aligned = SafetyPredicate::Aligned { ptr, align: 16 };

        let contract = SafetyContract::with_obligations_in(
            UnsafeCapSet::BOUNDS.union(UnsafeCapSet::RAW_PTR),
            &[p_bounds, p_aligned],
            alloc,
        );
        let granted = UnsafeCapSet::BOUNDS.union(UnsafeCapSet::RAW_PTR);

        // Debug / DST build: emits deterministic `RuntimeAssertSite`s for every undischarged
        // obligation and returns `ContractVerdict::NeedsRuntimeAssert`.
        let result = with alloc = alloc {
            discharge_safety_contract(
                ExprId(77),
                &contract,
                granted,
                &ContractProofEnv::EMPTY,
                BuildProfile::DebugOrDst,
            )
        };
        let Ok(debug_report_a) = result else {
            panic!("DebugOrDst must emit RuntimeAssertSite entries rather than hard-failing");
        };
        let debug_report_a = crate::zir::Guarded::new(debug_report_a, alloc);
        let result = with alloc = alloc {
            discharge_safety_contract(
                ExprId(77),
                &contract,
                granted,
                &ContractProofEnv::EMPTY,
                BuildProfile::DebugOrDst,
            )
        };
        let Ok(debug_report_b) = result else {
            panic!("repeat DebugOrDst discharge must succeed");
        };
        let debug_report_b = crate::zir::Guarded::new(debug_report_b, alloc);
        assert_eq!(*debug_report_a, *debug_report_b, "runtime assert tags must be deterministic");
        assert_eq!(
            debug_report_a.verdict,
            ContractVerdict::NeedsRuntimeAssert { predicate: p_bounds }
        );
        assert!(!debug_report_a.zero_unsafe_needed);
        assert_eq!(debug_report_a.runtime_asserts.len(), 2);
        assert_eq!(debug_report_a.runtime_asserts[0].expr, ExprId(77));
        assert_eq!(debug_report_a.runtime_asserts[0].predicate, p_bounds);
        assert_eq!(debug_report_a.runtime_asserts[0].kind, RuntimeAssertKind::DebugAndDst);
        assert_eq!(debug_report_a.runtime_asserts[1].predicate, p_aligned);
        assert_ne!(
            debug_report_a.runtime_asserts[0].deterministic_tag,
            debug_report_a.runtime_asserts[1].deterministic_tag
        );

        // Strict release build refuses undischarged obligations with typed error.
        let strict = with alloc = alloc {
            discharge_safety_contract(
                ExprId(77),
                &contract,
                granted,
                &ContractProofEnv::EMPTY,
                BuildProfile::ReleaseStrict,
            )
        }.map(|report| report.drop_with(alloc));
        assert_eq!(
            strict,
            Err(UnsafeContractError::UndischargedObligation {
                expr: ExprId(77),
                predicate: p_bounds,
            })
        );
    }
}
