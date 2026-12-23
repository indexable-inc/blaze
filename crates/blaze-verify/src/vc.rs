//! Unbounded inductive Verification Condition (VC) generator via weakest-precondition (WP)
//! calculus with frame-preserving loop havoc.
//!
//! For every `while cond invariant(I) { body }` loop, this generator emits **unbounded inductive**
//! Hoare verification conditions — proving properties for ALL `N ∈ 0..usize::MAX` without loop
//! unrolling:
//!
//! 1. **Loop Base Case:** `pre ==> I`
//! 2. **Loop Inductive Step:** `(I[M := v_iter] ∧ cond[M := v_iter]) ==> wp(body, I)[M := v_iter]`
//! 3. **Body Safety Obligations:** every `IndexCheck`, `DisjointCheck`, `NonOverflowCheck`, and
//!    `Assert` inside `body` under `I[M := v_iter] ∧ cond[M := v_iter]`
//! 4. **Post-Loop & Postcondition:** `(I[M := v_exit] ∧ ¬cond[M := v_exit]) ==> Q[M := v_exit]`
//!
//! Variables **not** modified by the loop body (`v ∉ M`) remain un-havoced so facts established
//! before the loop (such as `n == len(xs)`) are automatically preserved across every iteration
//! and after loop exit.

#![blaze::sans_io]

use core::marker::PhantomData;

use blaze_own::cap::{CompactVec, Vec};
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{Alloc, Brand, BrandedAlloc, DropWith, LinearGuard, swap_linear};

use crate::ir::{
    Expr, ExprId, FnContract, FnMode, FuncSymId, IntSort, Pred, PredId, StepBudget, Stmt, StmtId, VarId, VcId,
    VerifyError, VerifyIr,
};
use crate::plant::VerifyPlant;
use crate::scratch_vec;
use crate::rewrite::{substitute_expr, substitute_pred};
use crate::spec::{SpecEnv, argument_domain};

/// Semantic origin of a generated verification condition.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum VcKind {
    /// Function `ensures` postcondition.
    Postcondition,
    /// Loop invariant established upon entering `loop_stmt` (`pre ==> invariant`).
    LoopBaseCase { loop_stmt: StmtId },
    /// Loop invariant preserved by an arbitrary iteration (`(invariant && cond) ==> wp(body, invariant)`).
    LoopInductiveStep { loop_stmt: StmtId },
    /// Array/slice index safety (`0 <= idx && idx < len`).
    IndexBounds { label: u32 },
    /// Disjoint index safety (`i != j`, enabling zero-cost `get_disjoint_mut`).
    DisjointIndex { label: u32 },
    /// Non-overflow / explicit integer range obligation (`min <= expr && expr <= max`).
    Overflow { label: u32 },
    /// The caller establishes the callee's instantiated precondition.
    CallRequires { callee: FuncSymId, label: u32 },
    /// The measure strictly decreases on this recursive edge.
    RecursiveDecrease { callee: FuncSymId, label: u32 },
    /// The measure belongs to the naturals at entry or on a recursive edge.
    MeasureDomain { label: u32 },
    /// Explicit user `assert` obligation.
    Assertion { label: u32 },
    /// Post-borrow `&mut` prophecy resolution invariant check (Thrust PLDI '25).
    ProphecyResolution { label: u32 },
}

impl VcKind {
    /// Human-readable static tag for diagnostics and SMT-LIB2 comments.
    #[inline]
    pub const fn tag(self) -> &'static str {
        match self {
            VcKind::Postcondition => "postcondition",
            VcKind::LoopBaseCase { .. } => "loop_base_case",
            VcKind::LoopInductiveStep { .. } => "loop_inductive_step",
            VcKind::IndexBounds { .. } => "index_bounds",
            VcKind::DisjointIndex { .. } => "disjoint_index",
            VcKind::Overflow { .. } => "overflow",
            VcKind::CallRequires { .. } => "call_requires",
            VcKind::RecursiveDecrease { .. } => "recursive_decrease",
            VcKind::MeasureDomain { .. } => "measure_domain",
            VcKind::Assertion { .. } => "assertion",
            VcKind::ProphecyResolution { .. } => "prophecy_resolution",
        }
    }
}

/// Statistics recorded by Verus-style unreachable-context pruning (SOSP '24).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct PruneStats {
    /// Hypothesis/assumption conjuncts kept because they are transitively reachable from the goal
    /// formula (or ground/closed) and compatible with the isolated theory slice.
    pub kept_assumptions: u32,
    /// Unrelated or out-of-theory hypothesis/assumption conjuncts pruned prior to solving or
    /// SMT-LIB2 emission.
    pub pruned_assumptions: u32,
}

impl PruneStats {
    /// Zero kept and zero pruned assumptions.
    pub const ZERO: PruneStats = PruneStats { kept_assumptions: 0, pruned_assumptions: 0 };

    /// Accumulates two [`PruneStats`] counters saturating on overflow.
    #[inline]
    pub const fn add(self, other: PruneStats) -> PruneStats {
        PruneStats {
            kept_assumptions: self.kept_assumptions.saturating_add(other.kept_assumptions),
            pruned_assumptions: self.pruned_assumptions.saturating_add(other.pruned_assumptions),
        }
    }
}

/// Isolated SMT/solver theory slice for a verification obligation or sub-query (Verus SOSP '24).
///
/// Partitioning obligations into isolated theory slices ensures linear/difference-logic goals
/// never drag nonlinear multiplication or bitvector axioms into the solver, and SMT-LIB2
/// emission selects minimal logic headers (`QF_LIA` vs `QF_BV` vs `QF_NIA`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum TheorySlice {
    /// Quantifier-free linear/difference integer arithmetic (`QF_LIA` / `QF_UFLIA`).
    LinearInt,
    /// Quantifier-free fixed-width bitvector arithmetic (`QF_BV` / `QF_UFBV`).
    BitVector,
    /// Quantifier-free nonlinear integer arithmetic (`QF_NIA` / `QF_UFNIA`).
    NonlinearArith,
}

impl TheorySlice {
    /// Minimal pure SMT-LIB2 logic header for this isolated theory slice.
    #[inline]
    pub const fn smt_logic_header(self) -> &'static str {
        match self {
            TheorySlice::LinearInt => "QF_LIA",
            TheorySlice::BitVector => "QF_BV",
            TheorySlice::NonlinearArith => "QF_NIA",
        }
    }

    /// Minimal SMT-LIB2 logic header accounting for uninterpreted functions in the slice.
    #[inline]
    pub const fn smt_logic_header_with_uf(self, has_uf: bool) -> &'static str {
        match (self, has_uf) {
            (TheorySlice::LinearInt, false) => "QF_LIA",
            (TheorySlice::LinearInt, true) => "QF_UFLIA",
            (TheorySlice::BitVector, false) => "QF_BV",
            (TheorySlice::BitVector, true) => "QF_UFBV",
            (TheorySlice::NonlinearArith, false) => "QF_NIA",
            (TheorySlice::NonlinearArith, true) => "QF_UFNIA",
        }
    }

    /// Short static diagnostic tag.
    #[inline]
    pub const fn tag(self) -> &'static str {
        match self {
            TheorySlice::LinearInt => "linear_int",
            TheorySlice::BitVector => "bit_vector",
            TheorySlice::NonlinearArith => "nonlinear_arith",
        }
    }
}

/// Read-only view of an obligation after Verus-style unreachable-context pruning and sound
/// theory isolation (zero stored allocators).
pub struct PrunedObligation<'id> {
    _brand: PhantomData<Brand<'id>>,
    /// Kept hypothesis conjuncts in deterministic original order.
    pub kept_assumptions: CompactVec<PredId>,
    /// Goal formula after stripping top-level implication premises.
    pub goal: PredId,
    /// Exact kept/pruned assumption counts.
    pub stats: PruneStats,
    /// Isolated theory slice required by `goal`.
    pub slice: TheorySlice,
}

impl<'id> PrunedObligation<'id> {
    /// Releases the backing vector explicitly.
    #[inline]
    pub fn free(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.kept_assumptions.drop_with(*alloc.alloc());
    }
}

impl<'id> DropWith<&BrandedAlloc<'id, Alloc<'_>>> for PrunedObligation<'id> {
    #[inline]
    fn drop_with(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.free(alloc);
    }
}

/// Partition of verification obligations into isolated [`TheorySlice`] buckets (Verus SOSP '24,
/// zero stored allocators).
pub struct TheoryPartition<'id> {
    _brand: PhantomData<Brand<'id>>,
    pub linear_int: CompactVec<VcObligation>,
    pub bit_vector: CompactVec<VcObligation>,
    pub nonlinear_arith: CompactVec<VcObligation>,
}

impl<'id> TheoryPartition<'id> {
    /// Total number of obligations across all three theory slices.
    #[inline]
    pub fn total_len(&self) -> usize {
        self.linear_int
            .len()
            .saturating_add(self.bit_vector.len())
            .saturating_add(self.nonlinear_arith.len())
    }

    /// Releases all three bucket vectors explicitly.
    #[inline]
    #[blaze::consumes]
    pub fn free(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.linear_int.drop_with(*alloc.alloc());
        self.bit_vector.drop_with(*alloc.alloc());
        self.nonlinear_arith.drop_with(*alloc.alloc());
    }
}

impl<'id> DropWith<&BrandedAlloc<'id, Alloc<'_>>> for TheoryPartition<'id> {
    #[inline]
    fn drop_with(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.free(alloc);
    }
}

/// Freshly synthesized `&mut` borrow prophecy variables (`*r` and `^r`) for `owner`
/// (Thrust PLDI '25).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ProphecyHandle {
    /// Borrowed owner variable whose post-borrow state receives `prophecy`.
    pub owner: VarId,
    /// Dereference variable (`*r`) holding the live value during the borrow.
    pub current: VarId,
    /// Prophecy variable (`^r`) naming `*r`'s final value when the borrow expires.
    pub prophecy: VarId,
}

impl ProphecyHandle {
    /// Attaches a post-borrow refined invariant relating `current` (`*r`) and `prophecy` (`^r`),
    /// producing a [`ProphecyBinding`] for VC lowering or propagation.
    #[inline]
    pub const fn with_invariant(self, post_invariant: PredId) -> ProphecyBinding {
        ProphecyBinding {
            owner: self.owner,
            current: self.current,
            prophecy: self.prophecy,
            post_invariant,
        }
    }
}

/// Lightweight prophecy-variable binding for a `&mut` borrow post-state (Thrust PLDI '25).
///
/// Propagates refined post-borrow invariants back to `owner` purely with scalar variables,
/// avoiding heap-array modeling blowup.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ProphecyBinding {
    pub owner: VarId,
    pub current: VarId,
    pub prophecy: VarId,
    pub post_invariant: PredId,
}

impl ProphecyBinding {
    fn validate(self, ir: &VerifyIr<'_>) -> Result<(), VerifyError> {
        ir.pred(self.post_invariant)?;
        let owner = ir.var_info(self.owner)?;
        for var in [self.current, self.prophecy] {
            let info = ir.var_info(var)?;
            if self.current == self.prophecy || !info.synthetic
                || info.source_var != self.owner || info.sort != owner.sort
            {
                return Err(VerifyError::InvalidVar { var, count: ir.var_count() });
            }
        }
        Ok(())
    }
}

/// One array or slice access requiring `0 <= idx && idx < len` in the current IR.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BoundsObligation {
    pub idx: ExprId,
    pub len: ExprId,
}

impl BoundsObligation {
    pub(crate) fn predicate<'id>(
        self,
        ir: &mut VerifyIr<'id>,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<PredId, VerifyError> {
        let zero = ir.const_int(0, alloc)?;
        let ge_zero = ir.le(zero, self.idx, alloc)?;
        let lt_len = ir.lt(self.idx, self.len, alloc)?;
        ir.and(ge_zero, lt_len, alloc)
    }
}

/// One standalone verification obligation produced by [`generate_vcs`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VcObligation {
    pub id: VcId,
    pub kind: VcKind,
    pub pred: PredId,
}

/// Collection of all VCs generated for one [`FnContract`] (zero stored allocators).
pub struct VcSet<'id> {
    _brand: PhantomData<Brand<'id>>,
    obligations: CompactVec<VcObligation>,
    steps_used: u32,
}

impl<'id> VcSet<'id> {
    /// Slice of generated obligations in deterministic order.
    #[inline]
    pub fn obligations(&self) -> &[VcObligation] {
        self.obligations.as_slice()
    }

    /// Number of step-budget units consumed by VC generation.
    #[inline]
    pub const fn steps_used(&self) -> u32 {
        self.steps_used
    }

    /// Releases the backing vector explicitly.
    #[inline]
    pub fn free(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.obligations.drop_with(*alloc.alloc());
    }
}

impl<'id> DropWith<&BrandedAlloc<'id, Alloc<'_>>> for VcSet<'id> {
    #[inline]
    fn drop_with(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.free(alloc);
    }
}

#[derive(Clone, Copy)]
struct PendingOb {
    kind: VcKind,
    pred: PredId,
}

/// Generates all unbounded inductive verification conditions for `contract`.
/// External lemma calls require [`generate_vcs_with_specs`].
pub fn generate_vcs<'id>(
    ir: &mut VerifyIr<'id>,
    contract: &FnContract,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<VcSet<'id>, VerifyError> {
    generate_vcs_planted(ir, contract, alloc, NoPlant)
}

/// Generates VCs with an optional planted-bug seam for `blaze-sim` negative controls.
pub fn generate_vcs_planted<'id>(
    ir: &mut VerifyIr<'id>,
    contract: &FnContract,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
    plant: impl Planted<VerifyPlant>,
) -> Result<VcSet<'id>, VerifyError> {
    let max_steps = ir.limits().max_steps;
    generate_vcs_budgeted(ir, contract, max_steps, alloc, plant, None)
}

/// Resolve proof calls against their declarations before either solver sees the VC.
pub fn generate_vcs_with_specs<'id>(
    ir: &mut VerifyIr<'id>,
    contract: &FnContract,
    env: &SpecEnv<'id>,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<VcSet<'id>, VerifyError> {
    let max_steps = ir.limits().max_steps;
    generate_vcs_budgeted(ir, contract, max_steps, alloc, NoPlant, Some(env))
}

pub(crate) fn generate_vcs_budgeted<'id>(
    ir: &mut VerifyIr<'id>,
    contract: &FnContract,
    max_steps: u32,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
    plant: impl Planted<VerifyPlant>,
    env: Option<&SpecEnv<'id>>,
) -> Result<VcSet<'id>, VerifyError> {
    let mut budget = StepBudget::new(max_steps.min(ir.limits().max_steps));
    generate_vcs_in(ir, contract, &mut budget, alloc, plant, env)
}

fn generate_vcs_in<'id>(
    ir: &mut VerifyIr<'id>,
    contract: &FnContract,
    budget: &mut StepBudget,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
    plant: impl Planted<VerifyPlant>,
    env: Option<&SpecEnv<'id>>,
) -> Result<VcSet<'id>, VerifyError> {
    ir.validate_contract(contract, budget)?;
    ir.pred(contract.requires)?;
    ir.pred(contract.ensures)?;
    ir.stmt(contract.body)?;
    let scratch_alloc = *alloc.alloc();

    let mut pending = scratch_vec::<PendingOb>(scratch_alloc);
    with alloc = scratch_alloc {
        pending.try_push(PendingOb { kind: VcKind::Postcondition, pred: contract.ensures })
    }.map_err(|_| VerifyError::AllocFailure)?;

    let mut params = scratch_vec(scratch_alloc);
    if contract.decreases.is_some() {
        with alloc = scratch_alloc { params.try_extend_from_slice(ir.contract_params(contract)) }
            .map_err(|_| VerifyError::AllocFailure)?;
    }
    let mut vc_gen = VcGen {
        env,
        caller: Some(*contract),
        params: params.as_slice(),
        decreases: contract.decreases,
        frozen_measure: None,
        ir,
        budget,
        plant_drop_inductive: cfg!(test) && plant.has(VerifyPlant::DropLoopInductiveStep),
    };

    // Freeze the caller's rank outside WP when assignment or loop havoc can
    // change it. The callee's rank still uses the original expression template.
    let mut pre = contract.requires;
    if let Some(mu) = contract.decreases {
        let mut modified = scratch_vec(scratch_alloc);
        vc_gen.collect_modified_vars(contract.body, &mut modified, 0, scratch_alloc)?;
        if !modified.is_empty() {
            let mut written = false;
            let depth = vc_gen.ir.limits().max_depth;
            visit_exprs(vc_gen.ir, Node::Expr(mu), 0, depth, vc_gen.budget, |expr, _, _| {
                if let Expr::Var(var) | Expr::Len(var) = expr {
                    written |= modified.as_slice().contains(&var);
                }
                Ok(())
            })?;
            if written {
                let rank = vc_gen.ir.fresh_var(IntSort::Int, alloc)?;
                let frozen = vc_gen.ir.var(rank, alloc)?;
                let initial = vc_gen.ir.eq(frozen, mu, alloc)?;
                pre = vc_gen.ir.and(pre, initial, alloc)?;
                vc_gen.frozen_measure = Some(frozen);
            }
        }
    }
    vc_gen.wp_stmt(contract.body, &mut pending, 0, alloc)?;
    vc_gen.entry_domain(&mut pending, alloc)?;
    finish_vcs(&mut vc_gen, pending.as_slice(), Some(pre), alloc)
}

/// Prove that every direct recursive application in a spec decreases within
/// the naturals. An ITE evaluates its condition on the incoming path, then
/// evaluates only the selected arm. Argument expressions inherit the call path.
pub fn generate_spec_termination_vcs<'id>(
    ir: &mut VerifyIr<'id>,
    def: crate::spec::SpecDef,
    env: &crate::spec::SpecEnv<'id>,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<VcSet<'id>, VerifyError> {
    let max_steps = ir.limits().max_steps;
    generate_spec_termination_vcs_budgeted(ir, def, env, max_steps, alloc)
}

pub(crate) fn generate_spec_termination_vcs_budgeted<'id>(
    ir: &mut VerifyIr<'id>,
    def: crate::spec::SpecDef,
    env: &SpecEnv<'id>,
    max_steps: u32,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<VcSet<'id>, VerifyError> {
    if env.spec_def(def.symbol) != Some(def) {
        return Err(VerifyError::InvalidSpecDef { func: def.symbol });
    }
    let limits = ir.limits();
    let mut budget = StepBudget::new(max_steps.min(limits.max_steps));
    // Unrelated definitions must not consume this definition's proof budget.
    env.check_no_mutual_recursion_budgeted(ir, &[def], &mut budget, alloc)?;
    let mut vc_gen = VcGen {
        env: None,
        caller: None,
        ir,
        budget: &mut budget,
        params: env.spec_params(def),
        decreases: def.decreases,
        frozen_measure: None,
        plant_drop_inductive: false,
    };
    let mut obs = scratch_vec(*alloc.alloc());
    vc_gen.entry_domain(&mut obs, alloc)?;

    let mut work = scratch_vec(*alloc.alloc());
    with alloc = *alloc.alloc() { work.try_push((Node::Expr(def.body), 0u32, None::<PredId>)) }
        .map_err(|_| VerifyError::AllocFailure)?;
    while let Some((node, depth, path)) = work.pop() {
        vc_gen.budget.step()?;
        if depth > limits.max_depth {
            return Err(VerifyError::DepthExceeded { depth, limit: limits.max_depth });
        }
        let expr = match node {
            Node::Expr(id) => Some(vc_gen.ir.expr(id)?),
            Node::Pred(_) | Node::Args { .. } => None,
        };
        if let Some(Expr::Ite { cond, then_expr, else_expr }) = expr {
            let negated = vc_gen.ir.not(cond, alloc)?;
            let (on_true, on_false) = match path {
                Some(guard) => (
                    vc_gen.ir.and(guard, cond, alloc)?,
                    vc_gen.ir.and(guard, negated, alloc)?,
                ),
                None => (cond, negated),
            };
            let child = depth.checked_add(1).ok_or(VerifyError::DepthExceeded { depth, limit: limits.max_depth })?;
            with alloc = *alloc.alloc() {
                work.try_extend_from_slice(&[
                    (Node::Expr(else_expr), child, Some(on_false)),
                    (Node::Expr(then_expr), child, Some(on_true)),
                    (Node::Pred(cond), child, path),
                ])
            }.map_err(|_| VerifyError::AllocFailure)?;
        } else {
            if let (Node::Expr(id), Some(Expr::App { func, args_start, args_len })) = (node, expr) {
                if func == def.symbol {
                    vc_gen.recursive_edge(
                        RecursiveEdge {
                            callee: func,
                            args_start,
                            args_len,
                            label: id.0.saturating_add(1),
                            path,
                        },
                        &mut obs,
                        alloc,
                    )?;
                }
            }
            node.children(vc_gen.ir, depth, |child, level| {
                with alloc = *alloc.alloc() { work.try_push((child, level, path)) }
                    .map_err(|_| VerifyError::AllocFailure)
            })?;
        }
    }
    finish_vcs(&mut vc_gen, obs.as_slice(), None, alloc)
}

fn finish_vcs<'id>(
    vc_gen: &mut VcGen<'_, 'id>,
    after: &[PendingOb],
    requires: Option<PredId>,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<VcSet<'id>, VerifyError> {
    vc_gen.ir.check_vc_cap(after.len())?;

    let mut out = LinearGuard::new(CompactVec::new(), move |v: CompactVec<VcObligation>| {
        v.drop_with(*alloc.alloc());
    });
    with alloc = *alloc.alloc() { out.try_reserve(after.len()) }
        .map_err(|_| VerifyError::AllocFailure)?;

    for (i, &ob) in after.iter().enumerate() {
        vc_gen.budget.step()?;
        let guarded = match requires {
            Some(pre) => vc_gen.ir.implies(pre, ob.pred, alloc)?,
            None => ob.pred,
        };
        let id = u32::try_from(i).map_err(|_| VerifyError::TooManyVcs {
            count: u32::MAX, limit: vc_gen.ir.limits().max_vcs,
        })?;
        with alloc = *alloc.alloc() {
            out.try_push(VcObligation {
                id: VcId(id),
                kind: ob.kind,
                pred: guarded,
            })
        }
        .map_err(|_| VerifyError::AllocFailure)?;
    }

    let obligations = LinearGuard::dismiss(out);
    Ok(VcSet { _brand: PhantomData, obligations, steps_used: vc_gen.budget.used() })
}

struct RecursiveEdge {
    callee: FuncSymId,
    args_start: u32,
    args_len: u16,
    label: u32,
    path: Option<PredId>,
}

struct VcGen<'a, 'id> {
    env: Option<&'a SpecEnv<'id>>,
    caller: Option<FnContract>,
    ir: &'a mut VerifyIr<'id>,
    budget: &'a mut StepBudget,
    params: &'a [VarId],
    decreases: Option<ExprId>,
    frozen_measure: Option<ExprId>,
    plant_drop_inductive: bool,
}

impl VerifyIr<'_> {
    pub(crate) fn check_vc_cap(&self, count: usize) -> Result<(), VerifyError> {
        let limit = self.limits().max_vcs;
        match u32::try_from(count) {
            Ok(n) if n <= limit => Ok(()),
            Ok(n) => Err(VerifyError::TooManyVcs { count: n, limit }),
            Err(_) => Err(VerifyError::TooManyVcs { count: u32::MAX, limit }),
        }
    }
}

impl<'a, 'id> VcGen<'a, 'id> {
    fn check_vc_add(&self, obs: &[PendingOb], add: usize) -> Result<(), VerifyError> {
        let next = obs.len().checked_add(add).ok_or(VerifyError::TooManyVcs {
            count: u32::MAX,
            limit: self.ir.limits().max_vcs,
        })?;
        self.ir.check_vc_cap(next)
    }

    fn entry_domain(
        &mut self,
        obs: &mut Vec<PendingOb>,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<(), VerifyError> {
        if let Some(mu) = self.decreases {
            self.check_vc_add(obs.as_slice(), 1)?;
            let zero = self.ir.const_int(0, alloc)?;
            let pred = self.ir.le(zero, mu, alloc)?;
            with alloc = *alloc.alloc() {
                obs.try_push(PendingOb { kind: VcKind::MeasureDomain { label: 0 }, pred })
            }.map_err(|_| VerifyError::AllocFailure)?;
        }
        Ok(())
    }

    fn recursive_edge(
        &mut self,
        edge: RecursiveEdge,
        obs: &mut Vec<PendingOb>,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<(), VerifyError> {
        let RecursiveEdge { callee, args_start, args_len, label, path } = edge;
        let mu = self.decreases.ok_or(VerifyError::MissingDecreases { func: callee })?;
        self.check_vc_add(obs.as_slice(), 2)?;
        // A caller-supplied rank could decrease even on a call with identical arguments.
        let call_mu = substitute_expr(
            self.ir, mu, self.params, args_start, args_len, self.budget, alloc,
        )?;
        let zero = self.ir.const_int(0, alloc)?;
        let caller_mu = match self.frozen_measure {
            Some(entry) => entry,
            None => mu,
        };
        let decreases = self.ir.lt(call_mu, caller_mu, alloc)?;
        let mut domain = self.ir.le(zero, call_mu, alloc)?;
        // In proof bodies CallRequires already checks argument domains. A spec
        // has no such statement, so require closure on the recursive edge here.
        if self.caller.is_none() {
            if let Some(valid) = argument_domain(self.ir, self.params, args_start, args_len, alloc)? {
                domain = self.ir.and(domain, valid, alloc)?;
            }
        }
        for (kind, goal) in [
            (VcKind::RecursiveDecrease { callee, label }, decreases),
            (VcKind::MeasureDomain { label }, domain),
        ] {
            let pred = match path {
                Some(guard) => self.ir.implies(guard, goal, alloc)?,
                None => goal,
            };
            with alloc = *alloc.alloc() { obs.try_push(PendingOb { kind, pred }) }
                .map_err(|_| VerifyError::AllocFailure)?;
        }
        Ok(())
    }

    /// Each transformed continuation costs a step even if implication
    /// simplifies to a constant without allocating a node.
    fn guard_continuation(
        &mut self,
        obs: &mut [PendingOb],
        guard: PredId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<(), VerifyError> {
        for ob in obs {
            self.budget.step()?;
            ob.pred = self.ir.implies(guard, ob.pred, alloc)?;
        }
        Ok(())
    }

    // The caller guards the continuation across recursive calls. Branches and loops
    // swap in their completed result, leaving the old storage under a local guard.
    fn wp_stmt(
        &mut self,
        stmt_id: StmtId,
        obs: &mut Vec<PendingOb>,
        depth: u32,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<(), VerifyError> {
        let scratch_alloc = *alloc.alloc();
        let max_depth = self.ir.limits().max_depth.min(crate::ir::VerifyLimits::SHIPPED.max_depth);
        if depth > max_depth {
            return Err(VerifyError::DepthExceeded { depth, limit: max_depth });
        }
        self.budget.step()?;

        let child_depth = depth.checked_add(1).ok_or(VerifyError::DepthExceeded { depth, limit: max_depth })?;
        let stmt = self.ir.stmt(stmt_id)?;
        match stmt {
            Stmt::Nop => Ok(()),
            Stmt::Seq { start, len } => {
                // Copy statement IDs into a local scratch buffer so `self.ir` can be mutated cleanly.
                let mut items = scratch_vec::<StmtId>(scratch_alloc);
                with alloc = scratch_alloc { items.try_extend_from_slice(self.ir.seq_items(start, len)) }
                    .map_err(|_| VerifyError::AllocFailure)?;
                for &item in items.as_slice().iter().rev() {
                    self.wp_stmt(item, obs, child_depth, alloc)?;
                }
                Ok(())
            }
            Stmt::Assign { var, expr } => {
                // Lemma callers instantiate the postcondition at the original
                // arguments. Rewriting a formal would instead prove a fact
                // about its final value.
                if let Some(caller @ FnContract { mode: FnMode::Proof, .. }) = self.caller {
                    if self.ir.contract_params(&caller).contains(&var) {
                        return Err(VerifyError::InvalidVar { var, count: self.ir.var_count() });
                    }
                }
                for ob in obs.as_mut_slice().iter_mut() {
                    ob.pred = substitute_pred(
                        self.ir, ob.pred, &[(var, expr)], self.budget, alloc,
                    )?;
                }
                Ok(())
            }
            Stmt::Call {
                callee, args_start, args_len, is_recursive, label, ..
            } => {
                let invalid = VerifyError::InvalidSpecDef { func: callee };
                let caller = self.caller.ok_or(invalid)?;
                let recursive = caller.self_symbol == Some(callee);
                if is_recursive && !recursive {
                    return Err(invalid);
                }
                let (params, pre, post) = if recursive {
                    if caller.decreases.is_none() {
                        return Err(VerifyError::MissingDecreases { func: callee });
                    }
                    (self.params, caller.requires, caller.ensures)
                } else {
                    // A call-site postcondition is not evidence of a lemma.
                    let env = self.env.ok_or(invalid)?;
                    let lemma = env.lemma_contract(callee).ok_or(invalid)?;
                    (env.lemma_params(lemma), lemma.requires, lemma.ensures)
                };
                let (requires, ensures) = {
                    let args = self.ir.app_args(args_start, args_len);
                    if params.len() != args.len() || args.len() != usize::from(args_len) {
                        return Err(VerifyError::SubstitutionArity {
                            params: params.len(), args: args.len(),
                        });
                    }
                    let mut map = scratch_vec(scratch_alloc);
                    for (&param, &value) in params.iter().zip(args) {
                        with alloc = scratch_alloc { map.try_push((param, value)) }
                            .map_err(|_| VerifyError::AllocFailure)?;
                    }
                    let mut pre = substitute_pred(self.ir, pre, map.as_slice(), self.budget, alloc)?;
                    let post = substitute_pred(self.ir, post, map.as_slice(), self.budget, alloc)?;
                    if let Some(domain) = argument_domain(self.ir, params, args_start, args_len, alloc)? {
                        pre = self.ir.and(pre, domain, alloc)?;
                    }
                    (pre, post)
                };
                // Only the continuation may use the postcondition. Every call-site
                // check must stand independently under the incoming path assumptions.
                self.guard_continuation(obs.as_mut_slice(), ensures, alloc)?;
                if recursive {
                    self.recursive_edge(
                        RecursiveEdge { callee, args_start, args_len, label, path: None },
                        obs,
                        alloc,
                    )?;
                }
                self.check_vc_add(obs.as_slice(), 1)?;
                with alloc = scratch_alloc {
                    obs.try_push(PendingOb { kind: VcKind::CallRequires { callee, label }, pred: requires })
                }.map_err(|_| VerifyError::AllocFailure)?;
                Ok(())
            }
            Stmt::Assume { pred } | Stmt::Assert { pred, .. } => {
                self.guard_continuation(obs.as_mut_slice(), pred, alloc)?;
                let label = if let Stmt::Assert { label, .. } = stmt {
                    label
                } else if matches!(self.caller, Some(FnContract { mode: FnMode::Proof, .. })) {
                    // A proof cannot export its local assumptions as a theorem.
                    stmt_id.0
                } else {
                    return Ok(());
                };
                self.check_vc_add(obs.as_slice(), 1)?;
                with alloc = scratch_alloc {
                    obs.try_push(PendingOb { kind: VcKind::Assertion { label }, pred })
                }.map_err(|_| VerifyError::AllocFailure)?;
                Ok(())
            }
            Stmt::IndexCheck { idx, len, label } => {
                let ok = BoundsObligation { idx, len }.predicate(self.ir, alloc)?;
                self.guard_continuation(obs.as_mut_slice(), ok, alloc)?;
                self.check_vc_add(obs.as_slice(), 1)?;
                with alloc = scratch_alloc {
                    obs.try_push(PendingOb { kind: VcKind::IndexBounds { label }, pred: ok })
                }.map_err(|_| VerifyError::AllocFailure)?;
                Ok(())
            }
            Stmt::DisjointCheck { i: lhs, j: rhs, label } => {
                let ok = self.ir.ne(lhs, rhs, alloc)?;
                self.guard_continuation(obs.as_mut_slice(), ok, alloc)?;
                self.check_vc_add(obs.as_slice(), 1)?;
                with alloc = scratch_alloc {
                    obs.try_push(PendingOb { kind: VcKind::DisjointIndex { label }, pred: ok })
                }.map_err(|_| VerifyError::AllocFailure)?;
                Ok(())
            }
            Stmt::NonOverflowCheck { expr, min, max, label } => {
                let min_e = self.ir.const_int(min, alloc)?;
                let max_e = self.ir.const_int(max, alloc)?;
                let lo_ok = self.ir.le(min_e, expr, alloc)?;
                let hi_ok = self.ir.le(expr, max_e, alloc)?;
                let ok = self.ir.and(lo_ok, hi_ok, alloc)?;
                self.guard_continuation(obs.as_mut_slice(), ok, alloc)?;
                self.check_vc_add(obs.as_slice(), 1)?;
                with alloc = scratch_alloc {
                    obs.try_push(PendingOb { kind: VcKind::Overflow { label }, pred: ok })
                }.map_err(|_| VerifyError::AllocFailure)?;
                Ok(())
            }
            Stmt::If { cond, then_branch, else_branch } => {
                let mut then_out = scratch_vec::<PendingOb>(scratch_alloc);
                with alloc = scratch_alloc { then_out.try_extend_from_slice(obs.as_slice()) }
                    .map_err(|_| VerifyError::AllocFailure)?;

                let orig_len = then_out.len();
                self.wp_stmt(then_branch, &mut then_out, child_depth, alloc)?;
                self.wp_stmt(else_branch, obs, child_depth, alloc)?;
                let not_cond = self.ir.not(cond, alloc)?;

                let mut combined = scratch_vec::<PendingOb>(scratch_alloc);

                // Merge shared post-branch obligations without doubling VC count.
                let mut then_obs = then_out.as_slice().iter();
                let mut else_obs = obs.as_slice().iter();
                // A short branch would silently discard a continuation if zipped.
                for _ in 0..orig_len {
                    self.budget.step()?;
                    let (Some(left), Some(right)) = (then_obs.next(), else_obs.next()) else {
                        return Err(VerifyError::InvalidStmt { stmt: stmt_id, count: self.ir.stmt_count() });
                    };
                    let g_then = self.ir.implies(cond, left.pred, alloc)?;
                    let g_else = self.ir.implies(not_cond, right.pred, alloc)?;
                    let both = self.ir.and(g_then, g_else, alloc)?;
                    with alloc = scratch_alloc {
                        combined.try_push(PendingOb { kind: left.kind, pred: both })
                    }.map_err(|_| VerifyError::AllocFailure)?;
                }
                // Branch-local obligations (checks/loops inside then or else).
                for ob in then_obs {
                    self.budget.step()?;
                    self.check_vc_add(combined.as_slice(), 1)?;
                    let g = self.ir.implies(cond, ob.pred, alloc)?;
                    with alloc = scratch_alloc { combined.try_push(PendingOb { kind: ob.kind, pred: g }) }
                        .map_err(|_| VerifyError::AllocFailure)?;
                }
                for ob in else_obs {
                    self.budget.step()?;
                    self.check_vc_add(combined.as_slice(), 1)?;
                    let g = self.ir.implies(not_cond, ob.pred, alloc)?;
                    with alloc = scratch_alloc { combined.try_push(PendingOb { kind: ob.kind, pred: g }) }
                        .map_err(|_| VerifyError::AllocFailure)?;
                }
                swap_linear(obs, &mut *combined);
                Ok(())
            }
            Stmt::While { invariant, cond, body } => {
                // A loop invariant establishes partial correctness only. Without
                // a loop rank, a diverging proof could establish any lemma.
                if let Some(FnContract { mode: FnMode::Proof, self_symbol, .. }) = self.caller {
                    return Err(match self_symbol {
                        Some(func) => VerifyError::MissingDecreases { func },
                        None => VerifyError::InvalidStmt { stmt: stmt_id, count: self.ir.stmt_count() },
                    });
                }
                // 1. Collect all variables modified inside the loop body.
                let mut modified = scratch_vec::<VarId>(scratch_alloc);
                self.collect_modified_vars(body, &mut modified, 0, scratch_alloc)?;

                // 2. Synthesize fresh havoc variables for an arbitrary iteration (`v_iter`)
                //    and for arbitrary loop exit (`v_exit`). Assignment substitutes
                //    mathematical integers without enforcing the entry sort. Only
                //    bounds established by the invariant survive a loop back edge.
                let mut iter_map = scratch_vec::<(VarId, ExprId)>(scratch_alloc);
                let mut exit_map = scratch_vec::<(VarId, ExprId)>(scratch_alloc);
                for &v in modified.as_slice() {
                    let v_iter = self.ir.add_synthetic_var(v, IntSort::Int, "_iter", alloc)?;
                    let v_iter_e = self.ir.var(v_iter, alloc)?;
                    with alloc = scratch_alloc { iter_map.try_push((v, v_iter_e)) }
                        .map_err(|_| VerifyError::AllocFailure)?;

                    let v_exit = self.ir.add_synthetic_var(v, IntSort::Int, "_exit", alloc)?;
                    let v_exit_e = self.ir.var(v_exit, alloc)?;
                    with alloc = scratch_alloc { exit_map.try_push((v, v_exit_e)) }
                        .map_err(|_| VerifyError::AllocFailure)?;
                }

                // 3. Compute WP of loop body with target invariant (inductive step + body checks).
                let mut body_obs = scratch_vec::<PendingOb>(scratch_alloc);
                if !self.plant_drop_inductive {
                    with alloc = scratch_alloc {
                        body_obs.try_push(PendingOb {
                            kind: VcKind::LoopInductiveStep { loop_stmt: stmt_id },
                            pred: invariant,
                        })
                    }.map_err(|_| VerifyError::AllocFailure)?;
                }
                self.wp_stmt(body, &mut body_obs, child_depth, alloc)?;

                // Build `(invariant && cond)[M := v_iter]`.
                let inv_iter =
                    substitute_pred(self.ir, invariant, iter_map.as_slice(), self.budget, alloc)?;
                let cond_iter =
                    substitute_pred(self.ir, cond, iter_map.as_slice(), self.budget, alloc)?;
                let iter_guard = self.ir.and(inv_iter, cond_iter, alloc)?;

                // Build `(invariant && !cond)[M := v_exit]`.
                let inv_exit =
                    substitute_pred(self.ir, invariant, exit_map.as_slice(), self.budget, alloc)?;
                let cond_exit =
                    substitute_pred(self.ir, cond, exit_map.as_slice(), self.budget, alloc)?;
                let not_cond_exit = self.ir.not(cond_exit, alloc)?;
                let exit_guard = self.ir.and(inv_exit, not_cond_exit, alloc)?;

                let mut result = scratch_vec::<PendingOb>(scratch_alloc);

                // If merges the first obs.len() entries positionally. Preserve
                // the continuation prefix even when one arm contains a loop.
                for ob in obs.as_slice() {
                    self.budget.step()?;
                    self.check_vc_add(result.as_slice(), 1)?;
                    let havoced =
                        substitute_pred(self.ir, ob.pred, exit_map.as_slice(), self.budget, alloc)?;
                    let guarded = self.ir.implies(exit_guard, havoced, alloc)?;
                    with alloc = scratch_alloc { result.try_push(PendingOb { kind: ob.kind, pred: guarded }) }
                        .map_err(|_| VerifyError::AllocFailure)?;
                }

                // (a) Loop Base Case: `pre ==> invariant` (evaluated in pre-loop state).
                self.check_vc_add(result.as_slice(), 1)?;
                with alloc = scratch_alloc {
                    result.try_push(PendingOb {
                        kind: VcKind::LoopBaseCase { loop_stmt: stmt_id },
                        pred: invariant,
                    })
                }.map_err(|_| VerifyError::AllocFailure)?;

                // (b) Inductive Step & Body Safety Obligations (havoced over `M`, preserving unmodified vars).
                for ob in body_obs.as_slice() {
                    self.budget.step()?;
                    self.check_vc_add(result.as_slice(), 1)?;
                    let havoced =
                        substitute_pred(self.ir, ob.pred, iter_map.as_slice(), self.budget, alloc)?;
                    let guarded = self.ir.implies(iter_guard, havoced, alloc)?;
                    with alloc = scratch_alloc { result.try_push(PendingOb { kind: ob.kind, pred: guarded }) }
                        .map_err(|_| VerifyError::AllocFailure)?;
                }

                swap_linear(obs, &mut *result);
                Ok(())
            }
        }
    }

    fn collect_modified_vars(
        &mut self,
        stmt_id: StmtId,
        out: &mut Vec<VarId>,
        depth: u32,
        scratch_alloc: Alloc<'_>,
    ) -> Result<(), VerifyError> {
        let max_depth = self.ir.limits().max_depth.min(crate::ir::VerifyLimits::SHIPPED.max_depth);
        if depth > max_depth {
            return Err(VerifyError::DepthExceeded { depth, limit: max_depth });
        }
        self.budget.step()?;
        let child_depth = depth.checked_add(1).ok_or(VerifyError::DepthExceeded { depth, limit: max_depth })?;
        match self.ir.stmt(stmt_id)? {
            Stmt::Nop
            | Stmt::Call { .. }
            | Stmt::IndexCheck { .. }
            | Stmt::DisjointCheck { .. }
            | Stmt::NonOverflowCheck { .. }
            | Stmt::Assert { .. }
            | Stmt::Assume { .. } => Ok(()),
            Stmt::Assign { var, .. } => {
                if !out.as_slice().contains(&var) {
                    with alloc = scratch_alloc { out.try_push(var) }.map_err(|_| VerifyError::AllocFailure)?;
                }
                Ok(())
            }
            Stmt::Seq { start, len } => {
                let mut items = scratch_vec::<StmtId>(scratch_alloc);
                with alloc = scratch_alloc { items.try_extend_from_slice(self.ir.seq_items(start, len)) }
                    .map_err(|_| VerifyError::AllocFailure)?;
                for &item in items.as_slice() {
                    self.collect_modified_vars(item, out, child_depth, scratch_alloc)?;
                }
                Ok(())
            }
            Stmt::If { then_branch, else_branch, .. } => {
                self.collect_modified_vars(then_branch, out, child_depth, scratch_alloc)?;
                self.collect_modified_vars(else_branch, out, child_depth, scratch_alloc)
            }
            Stmt::While { body, .. } => self.collect_modified_vars(body, out, child_depth, scratch_alloc),
        }
    }

}

// ============================================================================
// Verus-style Unreachable-Context Pruning & Sound Theory Isolation (SOSP '24)
// ============================================================================

/// Returns `true` if `name` is a built-in SMT-LIB2 bitvector operator supported natively
/// under `QF_BV` without an uninterpreted function declaration.
#[inline]
pub(crate) fn is_builtin_smt_bv_op(name: &str) -> bool {
    matches!(
        name,
        "bvand"
            | "bvor"
            | "bvxor"
            | "bvnot"
            | "bvshl"
            | "bvlshr"
            | "bvashr"
            | "bvadd"
            | "bvsub"
            | "bvmul"
            | "bvudiv"
            | "bvurem"
            | "bvsdiv"
            | "bvsrem"
    )
}

/// Returns `true` if `name` denotes a bitvector operator for [`TheorySlice::BitVector`]
/// classification.
#[inline]
pub(crate) fn is_bitvector_func_name(name: &str) -> bool {
    is_builtin_smt_bv_op(name)
        || matches!(name, "bitand" | "bitor" | "bitxor" | "shl" | "shr" | "rotl" | "rotr")
        || name.starts_with("bv_")
}

/// Fixed stack capacity for zero-allocation iterative AST traversals (`SHIPPED.max_depth == 128`).
const ITER_STACK_CAP: usize = 512;

#[inline]
fn stack_push<T: Copy>(
    buf: &mut [T; ITER_STACK_CAP],
    sp: &mut usize,
    item: T,
    depth: u32,
    max_depth: u32,
) -> Result<(), VerifyError> {
    let Some(slot) = buf.get_mut(*sp) else {
        return Err(VerifyError::DepthExceeded { depth, limit: max_depth });
    };
    *slot = item;
    *sp = sp.checked_add(1).ok_or(VerifyError::DepthExceeded { depth, limit: max_depth })?;
    Ok(())
}

/// Returns `true` iff `expr` evaluates solely from integer constants (no variables, lengths, or
/// function calls), so multiplying by it remains strictly linear.
pub(crate) fn is_const_expr(
    ir: &VerifyIr<'_>,
    expr: ExprId,
    initial_depth: u32,
    max_depth: u32,
) -> Result<bool, VerifyError> {
    is_const_expr_budgeted(ir, expr, initial_depth, max_depth, &mut StepBudget::new(ir.limits().max_steps))
}

fn is_const_expr_budgeted(
    ir: &VerifyIr<'_>,
    expr: ExprId,
    initial_depth: u32,
    max_depth: u32,
    steps: &mut StepBudget,
) -> Result<bool, VerifyError> {
    let mut stack = [(expr, initial_depth); ITER_STACK_CAP];
    let mut sp = 1usize;
    while let Some(top) = sp.checked_sub(1) {
        steps.step()?;
        sp = top;
        let &(cur, depth) = stack.get(sp).ok_or(VerifyError::DepthExceeded {
            depth: initial_depth, limit: max_depth,
        })?;
        if depth > max_depth {
            return Err(VerifyError::DepthExceeded { depth, limit: max_depth });
        }
        let next = depth.checked_add(1)
            .ok_or(VerifyError::DepthExceeded { depth, limit: max_depth })?;
        match ir.expr(cur)? {
            Expr::Const(_) => {}
            Expr::Neg(a) => stack_push(&mut stack, &mut sp, (a, next), next, max_depth)?,
            Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) => {
                stack_push(&mut stack, &mut sp, (b, next), next, max_depth)?;
                stack_push(&mut stack, &mut sp, (a, next), next, max_depth)?;
            }
            Expr::Var(_) | Expr::Len(_) | Expr::App { .. } | Expr::Ite { .. } | Expr::Bool(_) => {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Classifies `pred` into its minimal required [`TheorySlice`].
pub fn classify_pred_theory(ir: &VerifyIr<'_>, pred: PredId) -> Result<TheorySlice, VerifyError> {
    classify_pred_theory_budgeted(ir, pred, &mut StepBudget::new(ir.limits().max_steps))
}

fn classify_pred_theory_budgeted(
    ir: &VerifyIr<'_>,
    pred: PredId,
    steps: &mut StepBudget,
) -> Result<TheorySlice, VerifyError> {
    let max_depth = ir.limits().max_depth;
    let mut has_nonlinear = false;
    let mut has_bv = false;
    visit_exprs(ir, Node::Pred(pred), 0, max_depth, steps, |expr, depth, steps| {
        match expr {
            Expr::Mul(a, b) => {
                let next = depth.checked_add(1).ok_or(VerifyError::DepthExceeded { depth, limit: max_depth })?;
                if !is_const_expr_budgeted(ir, a, next, max_depth, steps)?
                    && !is_const_expr_budgeted(ir, b, next, max_depth, steps)?
                {
                    has_nonlinear = true;
                }
            }
            Expr::App { func, .. } => has_bv |= is_bitvector_func_name(ir.func_name(func)),
            Expr::Const(_) | Expr::Var(_) | Expr::Len(_) | Expr::Neg(_) | Expr::Add(..)
            | Expr::Sub(..) | Expr::Ite { .. } | Expr::Bool(_) => {}
        }
        Ok(())
    })?;
    if has_nonlinear {
        Ok(TheorySlice::NonlinearArith)
    } else if has_bv {
        Ok(TheorySlice::BitVector)
    } else {
        Ok(TheorySlice::LinearInt)
    }
}

#[derive(Clone, Copy)]
enum Node {
    Expr(ExprId),
    Pred(PredId),
    // Resume a wide argument list without consuming one frame per sibling.
    Args { start: u32, len: u16 },
}

impl Node {
    fn children(
        self,
        ir: &VerifyIr<'_>,
        depth: u32,
        mut push: impl FnMut(Node, u32) -> Result<(), VerifyError>,
    ) -> Result<(), VerifyError> {
        let next = depth.checked_add(1)
            .ok_or(VerifyError::DepthExceeded { depth, limit: ir.limits().max_depth })?;
        match self {
            Node::Pred(id) => match ir.pred(id)? {
                Pred::True | Pred::False => {}
                Pred::Cmp { lhs, rhs, .. } => {
                    push(Node::Expr(rhs), next)?;
                    push(Node::Expr(lhs), next)?;
                }
                Pred::Not(p) => push(Node::Pred(p), next)?,
                Pred::And(a, b) | Pred::Or(a, b) | Pred::Implies(a, b) => {
                    push(Node::Pred(b), next)?;
                    push(Node::Pred(a), next)?;
                }
            },
            Node::Expr(id) => match ir.expr(id)? {
                Expr::Const(_) | Expr::Var(_) | Expr::Len(_) => {}
                Expr::Neg(a) => push(Node::Expr(a), next)?,
                Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) => {
                    push(Node::Expr(b), next)?;
                    push(Node::Expr(a), next)?;
                }
                Expr::Bool(p) => push(Node::Pred(p), next)?,
                Expr::Ite { cond, then_expr, else_expr } => {
                    push(Node::Expr(else_expr), next)?;
                    push(Node::Expr(then_expr), next)?;
                    push(Node::Pred(cond), next)?;
                }
                Expr::App { args_start, args_len, .. } => {
                    if args_len > 0 {
                        push(Node::Args { start: args_start, len: args_len }, next)?;
                    }
                }
            },
            Node::Args { start, len } => {
                let args = ir.app_args(start, len);
                let &arg = args.first().ok_or(VerifyError::SubstitutionArity {
                    params: usize::from(len), args: args.len(),
                })?;
                if len > 1 {
                    let invalid = VerifyError::SubstitutionArity { params: usize::from(len), args: args.len() };
                    let start = start.checked_add(1).ok_or(invalid)?;
                    let len = len.checked_sub(1).ok_or(invalid)?;
                    push(Node::Args { start, len }, depth)?;
                }
                push(Node::Expr(arg), depth)?;
            }
        }
        Ok(())
    }
}

fn visit_exprs(
    ir: &VerifyIr<'_>,
    root: Node,
    initial_depth: u32,
    max_depth: u32,
    steps: &mut StepBudget,
    mut visit: impl FnMut(Expr, u32, &mut StepBudget) -> Result<(), VerifyError>,
) -> Result<(), VerifyError> {
    let mut stack = [(root, initial_depth); ITER_STACK_CAP];
    let mut sp = 1usize;
    while let Some(top) = sp.checked_sub(1) {
        steps.step()?;
        sp = top;
        let &(node, depth) = stack.get(sp).ok_or(VerifyError::DepthExceeded {
            depth: initial_depth, limit: max_depth,
        })?;
        if depth > max_depth {
            return Err(VerifyError::DepthExceeded { depth, limit: max_depth });
        }
        if let Node::Expr(id) = node {
            visit(ir.expr(id)?, depth, steps)?;
        }
        node.children(ir, depth, |child, level| {
            stack_push(&mut stack, &mut sp, (child, level), level, max_depth)
        })?;
    }
    Ok(())
}

#[inline]
const fn hypothesis_compatible_with_slice(hyp: TheorySlice, target: TheorySlice) -> bool {
    match target {
        TheorySlice::LinearInt => matches!(hyp, TheorySlice::LinearInt),
        TheorySlice::BitVector => matches!(hyp, TheorySlice::LinearInt | TheorySlice::BitVector),
        TheorySlice::NonlinearArith => {
            matches!(hyp, TheorySlice::LinearInt | TheorySlice::NonlinearArith)
        }
    }
}

/// Strips top-level `Implies` wrappers from `pred`, returning the conclusion goal formula.
pub(crate) fn unwrap_goal(
    ir: &VerifyIr<'_>,
    pred: PredId,
    steps: &mut StepBudget,
) -> Result<PredId, VerifyError> {
    let max_depth = ir.limits().max_depth;
    let mut cur = pred;
    let mut depth = 0u32;
    while let Pred::Implies(_, rhs) = ir.pred(cur)? {
        steps.step()?;
        if depth >= max_depth {
            return Err(VerifyError::DepthExceeded { depth, limit: max_depth });
        }
        cur = rhs;
        depth = depth.saturating_add(1);
    }
    Ok(cur)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ReachSym {
    Var(VarId),
    Func(FuncSymId),
}

fn push_unique_sym_from(
    syms: &mut Vec<ReachSym>,
    start: usize,
    sym: ReachSym,
    scratch: Alloc<'_>,
) -> Result<(), VerifyError> {
    let tail = match syms.as_slice().get(start..) {
        Some(s) => s,
        None => &[],
    };
    if !tail.contains(&sym) {
        with alloc = scratch { syms.try_push(sym) }.map_err(|_| VerifyError::AllocFailure)?;
    }
    Ok(())
}

fn shares_any_sym(a: &[ReachSym], b: &[ReachSym]) -> bool {
    for sym in a {
        if b.contains(sym) {
            return true;
        }
    }
    false
}

fn flatten_and_conjuncts(
    ir: &VerifyIr<'_>,
    pred: PredId,
    out: &mut Vec<(PredId, u32)>,
    initial_depth: u32,
    max_depth: u32,
    steps: &mut StepBudget,
    scratch: Alloc<'_>,
) -> Result<(), VerifyError> {
    let mut stack = scratch_vec::<(PredId, u32)>(scratch);
    with alloc = scratch { stack.try_push((pred, initial_depth)) }.map_err(|_| VerifyError::AllocFailure)?;
    while let Some((cur, depth)) = stack.pop() {
        steps.step()?;
        if depth > max_depth {
            return Err(VerifyError::DepthExceeded { depth, limit: max_depth });
        }
        match ir.pred(cur)? {
            Pred::True => {}
            Pred::And(a, b) => {
                let next = depth.checked_add(1)
                    .ok_or(VerifyError::DepthExceeded { depth, limit: max_depth })?;
                with alloc = scratch { stack.try_push((b, next)) }.map_err(|_| VerifyError::AllocFailure)?;
                with alloc = scratch { stack.try_push((a, next)) }.map_err(|_| VerifyError::AllocFailure)?;
            }
            Pred::False | Pred::Cmp { .. } | Pred::Not(_) | Pred::Or(..) | Pred::Implies(..) => {
                with alloc = scratch { out.try_push((cur, depth)) }.map_err(|_| VerifyError::AllocFailure)?;
            }
        }
    }
    Ok(())
}

fn collect_pred_syms(
    ir: &VerifyIr<'_>,
    pred: PredId,
    out: &mut Vec<ReachSym>,
    start: usize,
    initial_depth: u32,
    max_depth: u32,
    steps: &mut StepBudget,
    scratch: Alloc<'_>,
) -> Result<(), VerifyError> {
    visit_exprs(ir, Node::Pred(pred), initial_depth, max_depth, steps, |expr, _, _| {
        match expr {
            Expr::Var(v) | Expr::Len(v) => push_unique_sym_from(out, start, ReachSym::Var(v), scratch),
            Expr::App { func, .. } => push_unique_sym_from(out, start, ReachSym::Func(func), scratch),
            Expr::Const(_) | Expr::Neg(_) | Expr::Add(..) | Expr::Sub(..) | Expr::Mul(..)
            | Expr::Ite { .. } | Expr::Bool(_) => Ok(()),
        }
    })
}

pub(crate) fn classify_goal_theory(
    ir: &VerifyIr<'_>,
    pred: PredId,
    steps: &mut StepBudget,
) -> Result<TheorySlice, VerifyError> {
    classify_pred_theory_budgeted(ir, unwrap_goal(ir, pred, steps)?, steps)
}

/// Decomposes `pred` into `(assumptions ==> goal)`, classifies `goal`'s [`TheorySlice`],
/// prunes all unreachable and out-of-slice assumptions by transitive variable/function
/// reachability (Verus SOSP '24), and returns the isolated [`PrunedObligation`].
pub fn prune_and_isolate_context<'id>(
    ir: &VerifyIr<'_>,
    pred: PredId,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<PrunedObligation<'id>, VerifyError> {
    let mut steps = StepBudget::new(ir.limits().max_steps);
    let slice = classify_goal_theory(ir, pred, &mut steps)?;
    prune_context_for_slice_budgeted(ir, pred, slice, &mut steps, alloc)
}

/// Decomposes `pred` into `(assumptions ==> goal)` and prunes all assumptions unreachable from
/// `goal` or incompatible with `target_slice` (Verus SOSP '24).
pub fn prune_context_for_slice<'id>(
    ir: &VerifyIr<'_>,
    pred: PredId,
    target_slice: TheorySlice,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<PrunedObligation<'id>, VerifyError> {
    prune_context_for_slice_budgeted(
        ir, pred, target_slice, &mut StepBudget::new(ir.limits().max_steps), alloc,
    )
}

pub(crate) fn prune_context_for_slice_budgeted<'id>(
    ir: &VerifyIr<'_>,
    pred: PredId,
    target_slice: TheorySlice,
    steps: &mut StepBudget,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<PrunedObligation<'id>, VerifyError> {
    let max_depth = ir.limits().max_depth;
    let scratch = *alloc.alloc();
    // Flattening must not reset the depth allowance of a nested hypothesis.
    let mut all_assumptions = scratch_vec::<(PredId, u32)>(scratch);

    let mut cur = pred;
    let mut depth = 0u32;
    while let Pred::Implies(lhs, rhs) = ir.pred(cur)? {
        steps.step()?;
        if depth >= max_depth {
            return Err(VerifyError::DepthExceeded { depth, limit: max_depth });
        }
        depth = depth.saturating_add(1);
        flatten_and_conjuncts(ir, lhs, &mut all_assumptions, depth, max_depth, steps, scratch)?;
        cur = rhs;
    }
    let goal = cur;

    let m = all_assumptions.len();
    if m == 0 {
        // Even an empty context can have a goal below stripped implications.
        visit_exprs(ir, Node::Pred(goal), depth, max_depth, steps, |_, _, _| Ok(()))?;
        return Ok(PrunedObligation {
            _brand: PhantomData,
            kept_assumptions: CompactVec::new(),
            goal,
            stats: PruneStats::ZERO,
            slice: target_slice,
        });
    }

    // Seed reachable symbols from the goal formula.
    let mut reachable = scratch_vec::<ReachSym>(scratch);
    collect_pred_syms(ir, goal, &mut reachable, 0, depth, max_depth, steps, scratch)?;
    let goal_is_ground = reachable.is_empty();

    // Collect symbol spans and theory eligibility for every assumption conjunct.
    let mut hyp_syms = scratch_vec::<ReachSym>(scratch);
    let mut hyp_spans = scratch_vec::<(usize, usize)>(scratch);
    let mut eligible = scratch_vec::<u8>(scratch);
    let mut kept_flags = scratch_vec::<u8>(scratch);
    with alloc = scratch { hyp_spans.try_reserve(m) }.map_err(|_| VerifyError::AllocFailure)?;
    with alloc = scratch { eligible.try_reserve(m) }.map_err(|_| VerifyError::AllocFailure)?;
    with alloc = scratch { kept_flags.try_reserve(m) }.map_err(|_| VerifyError::AllocFailure)?;

    for &(h, hyp_depth) in all_assumptions.as_slice() {
        let h_slice = classify_pred_theory_budgeted(ir, h, steps)?;
        let is_ok = hypothesis_compatible_with_slice(h_slice, target_slice);
        with alloc = scratch { eligible.try_push(u8::from(is_ok)) }
            .map_err(|_| VerifyError::AllocFailure)?;

        let start = hyp_syms.len();
        collect_pred_syms(ir, h, &mut hyp_syms, start, hyp_depth, max_depth, steps, scratch)?;
        let len = hyp_syms.len().saturating_sub(start);
        with alloc = scratch { hyp_spans.try_push((start, len)) }.map_err(|_| VerifyError::AllocFailure)?;

        // Always keep eligible ground assumptions (e.g. `false` or `1 == 2`) and all eligible
        // assumptions when the goal itself has zero symbols (contradiction proof).
        let keep_init = is_ok && (len == 0 || goal_is_ground);
        with alloc = scratch { kept_flags.try_push(u8::from(keep_init)) }
            .map_err(|_| VerifyError::AllocFailure)?;
    }

    // Transitive variable/predicate reachability fixpoint from `goal`.
    if !goal_is_ground {
        let mut changed = true;
        while changed {
            changed = false;
            for ((&elig, kept_slot), &(start, len)) in eligible
                .as_slice()
                .iter()
                .zip(kept_flags.as_mut_slice().iter_mut())
                .zip(hyp_spans.as_slice().iter())
            {
                steps.step()?;
                if elig != 0 && *kept_slot == 0 {
                    let slice_syms = match hyp_syms.as_slice().get(start..).and_then(|tail| tail.get(..len)) {
                        Some(s) => s,
                        None => &[],
                    };
                    if shares_any_sym(slice_syms, reachable.as_slice()) {
                        *kept_slot = 1;
                        for &sym in slice_syms {
                            push_unique_sym_from(&mut reachable, 0, sym, scratch)?;
                        }
                        changed = true;
                    }
                }
            }
        }
    }

    let mut kept_guard = LinearGuard::new(
        CompactVec::new(),
        move |v: CompactVec<PredId>| v.drop_with(*alloc.alloc()),
    );
    let mut kept_count = 0u32;
    let mut pruned_count = 0u32;
    for (&flag, &(hyp, _)) in kept_flags.as_slice().iter().zip(all_assumptions.as_slice().iter()) {
        if flag != 0 {
            with alloc = *alloc.alloc() { kept_guard.try_push(hyp) }
                .map_err(|_| VerifyError::AllocFailure)?;
            kept_count = kept_count.saturating_add(1);
        } else {
            pruned_count = pruned_count.saturating_add(1);
        }
    }

    Ok(PrunedObligation {
        _brand: PhantomData,
        kept_assumptions: LinearGuard::dismiss(kept_guard),
        goal,
        stats: PruneStats { kept_assumptions: kept_count, pruned_assumptions: pruned_count },
        slice: target_slice,
    })
}

/// Partitions `obligations` into isolated [`TheorySlice`] buckets based on each obligation's
/// goal formula (ignoring unrelated/out-of-slice outer hypotheses).
pub fn partition_obligations_by_theory<'id>(
    ir: &VerifyIr<'_>,
    obligations: &[VcObligation],
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<TheoryPartition<'id>, VerifyError> {
    partition_obligations_by_theory_budgeted(
        ir,
        obligations,
        &mut StepBudget::new(ir.limits().max_steps),
        alloc,
    )
}

pub(crate) fn partition_obligations_by_theory_budgeted<'id>(
    ir: &VerifyIr<'_>,
    obligations: &[VcObligation],
    steps: &mut StepBudget,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<TheoryPartition<'id>, VerifyError> {
    let mut part = LinearGuard::new(
        TheoryPartition {
            _brand: PhantomData,
            linear_int: CompactVec::new(),
            bit_vector: CompactVec::new(),
            nonlinear_arith: CompactVec::new(),
        },
        move |p: TheoryPartition<'id>| p.free(alloc),
    );
    for &ob in obligations {
        let slice = classify_goal_theory(ir, ob.pred, steps)?;
        let bucket = match slice {
            TheorySlice::LinearInt => &mut part.linear_int,
            TheorySlice::BitVector => &mut part.bit_vector,
            TheorySlice::NonlinearArith => &mut part.nonlinear_arith,
        };
        with alloc = *alloc.alloc() { bucket.try_push(ob) }.map_err(|_| VerifyError::AllocFailure)?;
    }
    Ok(LinearGuard::dismiss(part))
}

// ============================================================================
// Thrust-style Prophecy Variable Support for `&mut` Borrows (PLDI '25)
// ============================================================================

/// Synthesizes fresh `(current, prophecy)` variables (`*r`, `^r`) with `owner`'s exact
/// [`crate::ir::IntSort`] to model `let r = &mut owner;` without heap modeling.
pub fn bind_mut_borrow_prophecy<'id>(
    ir: &mut VerifyIr<'id>,
    owner: VarId,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<ProphecyHandle, VerifyError> {
    let sort = ir.var_info(owner)?.sort;
    let current = ir.add_synthetic_var(owner, sort, "_cur", alloc)?;
    let prophecy = ir.add_synthetic_var(owner, sort, "_proph", alloc)?;
    Ok(ProphecyHandle { owner, current, prophecy })
}

/// Lowers a contract-summarized `&mut` borrow call (`callee(&mut owner)` establishing
/// `binding.post_invariant` over `binding.current` (`*r`) and `binding.prophecy` (`^r`))
/// into a pure prophecy-resolved [`StmtId`] sequence (`current = owner; assume(inv); owner = prophecy`).
pub fn lower_mut_borrow_call<'id>(
    ir: &mut VerifyIr<'id>,
    binding: ProphecyBinding,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<StmtId, VerifyError> {
    binding.validate(ir)?;
    let owner_e = ir.var(binding.owner, alloc)?;
    let proph_e = ir.var(binding.prophecy, alloc)?;
    let init_cur = ir.assign(binding.current, owner_e, alloc)?;
    let assume_inv = ir.assume_stmt(binding.post_invariant, alloc)?;
    let resolve_owner = ir.assign(binding.owner, proph_e, alloc)?;
    ir.seq(&[init_cur, assume_inv, resolve_owner], alloc)
}

/// Lowers an inline `&mut` borrow scope whose `borrow_body` mutates `binding.current` (`*r`)
/// into a verified prophecy-resolution [`StmtId`] sequence.
/// The invariant relates the entry dereference to the final prophecy, as at a call.
pub fn lower_mut_borrow_scope<'id>(
    ir: &mut VerifyIr<'id>,
    binding: ProphecyBinding,
    borrow_body: StmtId,
    label: u32,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<StmtId, VerifyError> {
    ir.stmt(borrow_body)?;
    binding.validate(ir)?;
    let owner_e = ir.var(binding.owner, alloc)?;
    let cur_e = ir.var(binding.current, alloc)?;
    let proph_e = ir.var(binding.prophecy, alloc)?;
    let init_cur = ir.assign(binding.current, owner_e, alloc)?;
    let resolve_proph = ir.assign(binding.prophecy, cur_e, alloc)?;
    let entry = ir.fresh_var(IntSort::Int, alloc)?;
    let snapshot = ir.assign(entry, owner_e, alloc)?;
    let entry_e = ir.var(entry, alloc)?;
    let mut steps = StepBudget::new(ir.limits().max_steps);
    let invariant = substitute_pred(
        ir, binding.post_invariant, &[(binding.current, entry_e)], &mut steps, alloc,
    )?;
    let check_inv = ir.assert_stmt(invariant, label, alloc)?;
    let write_back = ir.assign(binding.owner, proph_e, alloc)?;
    ir.seq(&[snapshot, init_cur, borrow_body, resolve_proph, check_inv, write_back], alloc)
}

/// Propagates a sequence of resolved `&mut` borrow [`ProphecyBinding`]s backward through
/// `post_pred` (Thrust PLDI '25 WP rule): for each binding in reverse order, substitutes
/// `owner := prophecy` and `current := owner` simultaneously in `post_pred`
/// and guards by `post_invariant[current := owner]`, as in [`lower_mut_borrow_call`].
pub fn propagate_prophecy_bindings<'id>(
    ir: &mut VerifyIr<'id>,
    bindings: &[ProphecyBinding],
    post_pred: PredId,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<PredId, VerifyError> {
    let mut budget = StepBudget::new(ir.limits().max_steps);
    propagate_bindings_in(ir, bindings, post_pred, &mut budget, alloc)
}

fn propagate_bindings_in<'id>(
    ir: &mut VerifyIr<'id>,
    bindings: &[ProphecyBinding],
    post_pred: PredId,
    budget: &mut StepBudget,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<PredId, VerifyError> {
    ir.pred(post_pred)?;
    let mut cur_pred = post_pred;
    let mut seen = blaze_own::BTreeSet::new_in(*alloc.alloc());
    for &b in bindings.iter().rev() {
        budget.step()?;
        b.validate(ir)?;
        for var in [b.current, b.prophecy] {
            if !seen.try_insert(var).map_err(|_| VerifyError::AllocFailure)? {
                return Err(VerifyError::InvalidVar { var, count: ir.var_count() });
            }
        }
        let proph_e = ir.var(b.prophecy, alloc)?;
        let owner_e = ir.var(b.owner, alloc)?;
        let renamed_post = substitute_pred(
            ir, cur_pred, &[(b.owner, proph_e), (b.current, owner_e)], budget, alloc,
        )?;
        let bound_inv = substitute_pred(
            ir, b.post_invariant, &[(b.current, owner_e)], budget, alloc,
        )?;
        cur_pred = ir.implies(bound_inv, renamed_post, alloc)?;
    }
    Ok(cur_pred)
}

/// Generates all unbounded inductive VCs for `contract` after propagating post-body `&mut` borrow
/// [`ProphecyBinding`]s into `contract.ensures`.
/// Proof bodies must lower borrows explicitly so that WP checks every assignment and assumption.
pub fn generate_vcs_with_prophecies<'id>(
    ir: &mut VerifyIr<'id>,
    contract: &FnContract,
    prophecies: &[ProphecyBinding],
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<VcSet<'id>, VerifyError> {
    if let (FnMode::Proof, Some(binding)) = (contract.mode, prophecies.first()) {
        // Propagation alone would trust the invariant and replace the owner's
        // entry value before the proof-body checks ever see the borrow.
        return Err(VerifyError::InvalidVar { var: binding.owner, count: ir.var_count() });
    }
    ir.pred(contract.requires)?;
    let mut budget = StepBudget::new(ir.limits().max_steps);
    let propagated_ensures = propagate_bindings_in(ir, prophecies, contract.ensures, &mut budget, alloc)?;
    let resolved_contract = FnContract { ensures: propagated_ensures, ..*contract };
    generate_vcs_in(ir, &resolved_contract, &mut budget, alloc, NoPlant, None)
}
