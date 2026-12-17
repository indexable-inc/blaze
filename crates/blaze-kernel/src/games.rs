//! 4 Pluggable Library "Games" Built Over the Solver Basis -> Canonical [`MemSafetyProof`].
//!
//! Each game is an **untrusted library** over [`EgglogEngine`], [`ResourceSolver`], and
//! [`ArithOracle`] that compiles its domain rules into certificates checked by the same
//! immutable [`ProofKernel`]. Lookup cost depends on the ordering of rules and assumptions.
//!
//! The borrow, region and separation examples supply their own `*_WELL_FORMED` facts.
//! The kernel checks the derivation of `MEM_SAFE` from those assumptions. A consumer
//! must independently validate the premises and rules before trusting that result.
//!
//! 1. **[`RustTraitGame`]:** trait impl resolution, supertrait & blanket-impl Horn clauses,
//!    coherence overlap detection (`C1 != C2`), AND e-graph congruence closure for associated-type
//!    normalization (`<T as Iter>::Item == u32` -> `Container<<T as Iter>::Item> == Container<u32>`).
//! 2. **[`BorrowGame`]:** Rust-style ownership, shared-vs-exclusive alias & CFG liveness Horn
//!    clauses + non-monotonic loan/release/consume [`ResourceSolver`] -> [`MemSafetyProof`].
//! 3. **[`RegionGame`]:** lexical/arena region-outlives (`T in r`, zero lifetime annotations
//!    inside a region) Horn clauses + non-monotonic `EndScope` teardown -> [`MemSafetyProof`].
//! 4. **[`SepLogicGame`]:** separating conjunction (`P * Q`) disjoint heaplet Horn clauses +
//!    `SplitFrame`/`JoinFrame` [`ResourceSolver`] + [`ArithOracle`] byte-range disjointness ->
//!    [`MemSafetyProof`].

#![blaze::sans_io]

use blaze_hash::cap::{Map, Set};
use blaze_own::{Alloc, DropWith, LinearGuard, cap::CompactVec};
use blaze_qtt::Qty;

use crate::arith::{ArithError, ArithOracle};
use crate::egglog::{EgglogEngine, EgglogError, FuelBudget};
use crate::graph::DefHash;
use crate::kernel::{
    AccessMode, ArithProof, ArgPattern, Atom, BoundaryContract, DisjointClass, Fact, HornClause,
    KernelError, LoanId, MemSafetyProof, ProofKernel, QttBindingDecl, QttCheckOp, QttTermCert,
    RelationId, ResourceId, ResourceSlot, RuleId, SafetyGameKind, ScopeId, TermOp,
    VerifiedDerivation, VerifiedEquality, VerifiedMemSafety, compute_mem_safety_digest,
};
use crate::resource::{ResourceError, ResourceSolver};

/// Typed errors emitted by the 4 pluggable library games.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GameError {
    Egglog(EgglogError),
    Resource(ResourceError),
    Arith(ArithError),
    Kernel(KernelError),
    /// Trait coherence violated: two distinct crates implemented `(ty, trait_id)`.
    TraitCoherenceOverlap { ty: u32, trait_id: u32 },
    /// Trait obligation could not be satisfied.
    TraitUnsatisfied { ty: u32, trait_id: u32 },
    /// Borrow checker detected an active alias conflict (`&mut` vs `&mut` or `&mut` vs `&`).
    BorrowAliasConflict,
    /// Borrow checker detected a use-after-move along the CFG.
    BorrowUseAfterMove,
    /// Region calculus detected a value escaping into an outliving region or used after end.
    RegionEscapeViolation,
    /// Separation logic detected overlapping cell ownership in `P * Q`.
    SepLogicFrameOverlap,
    /// Positive safety goal was not derivable from the game's facts.
    SafetyNotDerivable,
}

impl From<EgglogError> for GameError {
    #[inline]
    fn from(e: EgglogError) -> Self {
        Self::Egglog(e)
    }
}

impl From<ResourceError> for GameError {
    #[inline]
    fn from(e: ResourceError) -> Self {
        Self::Resource(e)
    }
}

impl From<ArithError> for GameError {
    #[inline]
    fn from(e: ArithError) -> Self {
        Self::Arith(e)
    }
}

impl From<KernelError> for GameError {
    #[inline]
    fn from(e: KernelError) -> Self {
        Self::Kernel(e)
    }
}

// ---------------------------------------------------------------------------
// 1. RustTraitGame (Horn Clauses + Coherence + E-Graph Associated-Type Normalization)
// ---------------------------------------------------------------------------

/// Relation & rule IDs for [`RustTraitGame`].
pub mod trait_rel {
    use crate::kernel::{RelationId, RuleId};

    pub const IMPL: RelationId = RelationId(100);
    pub const SUPERTRAIT: RelationId = RelationId(101);
    pub const BLANKET_RULE: RelationId = RelationId(102);
    pub const COHERENT_IMPL: RelationId = RelationId(103);
    pub const SATISFIED: RelationId = RelationId(104);
    pub const OVERLAP: RelationId = RelationId(105);

    pub const R_BASE_IMPL: RuleId = RuleId(1000);
    pub const R_SUPERTRAIT_TRANS: RuleId = RuleId(1001);
    pub const R_SUPERTRAIT_SAT: RuleId = RuleId(1002);
    pub const R_BLANKET_SAT: RuleId = RuleId(1003);
    pub const R_COHERENCE_OVERLAP: RuleId = RuleId(1004);
    pub const R_ASSOC_EQ: RuleId = RuleId(1005);
}

/// Specification of a trait resolution & coherence query for [`RustTraitGame`].
#[derive(Clone, Copy, Debug)]
pub struct TraitQuery<'a> {
    /// Direct `(ty, trait_id, crate_id)` impls.
    pub impls: &'a [(u32, u32, u32)],
    /// `(sub_trait, super_trait)` hierarchy edges.
    pub supertraits: &'a [(u32, u32)],
    /// `(target_trait, required_trait)` blanket impls (`impl<T: Req> Target for T`).
    pub blankets: &'a [(u32, u32)],
    /// Target `(ty, trait_id)` obligation to prove.
    pub target_ty: u32,
    pub target_trait: u32,
}

/// Pluggable Rust Trait Resolution, Coherence, and Associated-Type Normalization Game.
pub struct RustTraitGame;

impl RustTraitGame {
    /// Installs the canonical Horn clauses for trait resolution, supertraits, blanket impls, and
    /// coherence checking into `engine`.
    pub fn install_rules(
        engine: &mut EgglogEngine,
    ) -> Result<(), EgglogError> using alloc: Alloc<'_> {
        use trait_rel::{
            BLANKET_RULE, COHERENT_IMPL, IMPL, OVERLAP, R_BASE_IMPL, R_BLANKET_SAT,
            R_COHERENCE_OVERLAP, R_SUPERTRAIT_SAT, R_SUPERTRAIT_TRANS, SATISFIED, SUPERTRAIT,
        };
        let v0 = ArgPattern::Var(0);
        let v1 = ArgPattern::Var(1);
        let v2 = ArgPattern::Var(2);
        let v3 = ArgPattern::Var(3);

        // SATISFIED(T, Tr) :- IMPL(T, Tr).
        engine.add_rule(
            HornClause::rule1(R_BASE_IMPL, Atom::new2(SATISFIED, v0, v1), Atom::new2(IMPL, v0, v1)),
        )?;
        // SUPERTRAIT(A, C) :- SUPERTRAIT(A, B), SUPERTRAIT(B, C).
        engine.add_rule(
            HornClause::rule2(
                R_SUPERTRAIT_TRANS,
                Atom::new2(SUPERTRAIT, v0, v2),
                Atom::new2(SUPERTRAIT, v0, v1),
                Atom::new2(SUPERTRAIT, v1, v2),
            ),
        )?;
        // SATISFIED(T, Sup) :- SATISFIED(T, Sub), SUPERTRAIT(Sub, Sup).
        engine.add_rule(
            HornClause::rule2(
                R_SUPERTRAIT_SAT,
                Atom::new2(SATISFIED, v0, v2),
                Atom::new2(SATISFIED, v0, v1),
                Atom::new2(SUPERTRAIT, v1, v2),
            ),
        )?;
        // SATISFIED(T, Target) :- SATISFIED(T, Req), BLANKET_RULE(Target, Req).
        engine.add_rule(
            HornClause::rule2(
                R_BLANKET_SAT,
                Atom::new2(SATISFIED, v0, v2),
                Atom::new2(SATISFIED, v0, v1),
                Atom::new2(BLANKET_RULE, v2, v1),
            ),
        )?;
        // OVERLAP(T, Tr) :- COHERENT_IMPL(T, Tr, C1), COHERENT_IMPL(T, Tr, C2), C1 != C2.
        engine.add_rule(
            HornClause::rule2(
                R_COHERENCE_OVERLAP,
                Atom::new2(OVERLAP, v0, v1),
                Atom::new3(COHERENT_IMPL, v0, v1, v2),
                Atom::new3(COHERENT_IMPL, v0, v1, v3),
            )
            .with_neq(2, 3),
        )?;
        Ok(())
    }

    /// Resolves `query`, rejects any coherence overlap, extracts the [`crate::kernel::ProofTree`],
    /// and verifies it via [`ProofKernel::verify_proof_tree`].
    pub fn solve_and_verify(
        query: &TraitQuery<'_>,
    ) -> Result<VerifiedDerivation, GameError> using alloc: Alloc<'_> {
        use trait_rel::{BLANKET_RULE, COHERENT_IMPL, IMPL, OVERLAP, SATISFIED, SUPERTRAIT};

        let mut engine = LinearGuard::new(EgglogEngine::new(), |e| e.drop_with(alloc));
        Self::install_rules(&mut engine)?;

        let mut base_facts =
            LinearGuard::new(CompactVec::<Fact>::new(), |v| v.drop_with(alloc));

        for &(ty, tr, crate_id) in query.impls {
            let f_impl = Fact::new2(IMPL, ty, tr);
            let f_coh = Fact::new3(COHERENT_IMPL, ty, tr, crate_id);
            let _ = engine.add_base_fact(f_impl)?;
            let _ = engine.add_base_fact(f_coh)?;
            base_facts.try_push(f_impl).map_err(|_| EgglogError::AllocFailed)?;
            base_facts.try_push(f_coh).map_err(|_| EgglogError::AllocFailed)?;
        }
        for &(sub, sup) in query.supertraits {
            let f = Fact::new2(SUPERTRAIT, sub, sup);
            let _ = engine.add_base_fact(f)?;
            base_facts.try_push(f).map_err(|_| EgglogError::AllocFailed)?;
        }
        for &(target, req) in query.blankets {
            let f = Fact::new2(BLANKET_RULE, target, req);
            let _ = engine.add_base_fact(f)?;
            base_facts.try_push(f).map_err(|_| EgglogError::AllocFailed)?;
        }

        let _stats = engine.saturate(FuelBudget::DEFAULT)?;

        let overlap_fact = Fact::new2(OVERLAP, query.target_ty, query.target_trait);
        if engine.contains_fact(&overlap_fact) || engine.has_any_in_relation(OVERLAP) {
            return Err(GameError::TraitCoherenceOverlap {
                ty: query.target_ty,
                trait_id: query.target_trait,
            });
        }

        let goal = Fact::new2(SATISFIED, query.target_ty, query.target_trait);
        let Some(tree) = engine.extract_proof(goal)? else {
            return Err(GameError::TraitUnsatisfied {
                ty: query.target_ty,
                trait_id: query.target_trait,
            });
        };
        let tree_guard = LinearGuard::new(tree, |t| t.drop_with(alloc));
        base_facts.as_mut_slice().sort_unstable();
        let verified =
            ProofKernel::verify_proof_tree(engine.rules(), base_facts.as_slice(), &tree_guard)?;
        Ok(verified)
    }

    /// Proves associated-type congruence normalization using [`EgglogEngine`]'s e-graph:
    /// given `<ty_op as Iter>::Item == concrete_item_op`, proves
    /// `container_op(<ty_op as Iter>::Item) == container_op(concrete_item_op)` and verifies the
    /// emitted [`EqualityProof`] via [`ProofKernel::verify_equality`].
    pub fn prove_assoc_type_congruence(
        container_op: TermOp,
        assoc_proj_op: TermOp,
        self_ty_op: TermOp,
        concrete_item_op: TermOp,
    ) -> Result<VerifiedEquality, GameError> using alloc: Alloc<'_> {
        let mut engine = LinearGuard::new(EgglogEngine::new(), |e| e.drop_with(alloc));

        let self_ty = engine.egraph_mut().add_term(self_ty_op, &[])?;
        let proj = engine.egraph_mut().add_term(assoc_proj_op, &[self_ty])?;
        let concrete = engine.egraph_mut().add_term(concrete_item_op, &[])?;

        let lhs_container = engine.egraph_mut().add_term(container_op, &[proj])?;
        let rhs_container = engine.egraph_mut().add_term(container_op, &[concrete])?;

        // Assert `<SelfTy as Iter>::Item == ConcreteItem` and saturate congruence closure!
        let _ax = engine.add_eq_axiom(proj, concrete, trait_rel::R_ASSOC_EQ)?;
        let _ = engine.egraph_mut().rebuild(FuelBudget::DEFAULT.max_merges)?;

        let Some(eq_proof) = engine.egraph().explain_eq(lhs_container, rhs_container)? else {
            return Err(GameError::SafetyNotDerivable);
        };
        let eq_guard = LinearGuard::new(eq_proof, |p| p.drop_with(alloc));
        let verified = ProofKernel::verify_equality(engine.declared_axioms(), &eq_guard)?;
        Ok(verified)
    }
}

// ---------------------------------------------------------------------------
// 2. BorrowGame (Ownership, Shared/Mut Aliasing & CFG Liveness -> MemSafetyProof)
// ---------------------------------------------------------------------------

/// Relation & rule IDs for [`BorrowGame`].
pub mod borrow_rel {
    use crate::kernel::{RelationId, RuleId};

    pub const CFG_EDGE: RelationId = RelationId(200);
    pub const CFG_REACH: RelationId = RelationId(201);
    pub const LOAN_ORIGIN_SHARED: RelationId = RelationId(202);
    pub const LOAN_ORIGIN_MUT: RelationId = RelationId(203);
    pub const LOAN_LIVE: RelationId = RelationId(204);
    pub const NOT_KILLED: RelationId = RelationId(205);
    pub const ACTIVE_SHARED: RelationId = RelationId(206);
    pub const ACTIVE_MUT: RelationId = RelationId(207);
    pub const ALIAS_CONFLICT: RelationId = RelationId(208);
    pub const MOVED_AT: RelationId = RelationId(209);
    pub const USED_AT: RelationId = RelationId(210);
    pub const USE_AFTER_MOVE: RelationId = RelationId(211);
    pub const BORROW_WELL_FORMED: RelationId = RelationId(212);
    pub const MEM_SAFE: RelationId = RelationId(213);

    pub const R_CFG_BASE: RuleId = RuleId(2000);
    pub const R_CFG_TRANS: RuleId = RuleId(2001);
    pub const R_LOAN_PROP: RuleId = RuleId(2002);
    pub const R_ACTIVE_SHARED: RuleId = RuleId(2003);
    pub const R_ACTIVE_MUT: RuleId = RuleId(2004);
    pub const R_CONFLICT_MUT_MUT: RuleId = RuleId(2005);
    pub const R_CONFLICT_MUT_SHARED: RuleId = RuleId(2006);
    pub const R_USE_AFTER_MOVE: RuleId = RuleId(2007);
    pub const R_MEM_SAFE: RuleId = RuleId(2008);
}

/// Input program fragment checked by [`BorrowGame`].
#[derive(Clone, Copy, Debug)]
pub struct BorrowProgram<'a> {
    pub fn_id: u32,
    pub fn_hash: DefHash,
    pub scope: ScopeId,
    /// CFG edges `(from_pt, to_pt)`.
    pub cfg_edges: &'a [(u32, u32)],
    /// Shared loans `(loan_id, place_id, start_pt, end_pt_exclusive)`.
    pub shared_loans: &'a [(u32, u32, u32, u32)],
    /// Exclusive loans `(loan_id, place_id, start_pt, end_pt_exclusive)`.
    pub mut_loans: &'a [(u32, u32, u32, u32)],
    /// `(place_id, move_pt)` move events.
    pub moves: &'a [(u32, u32)],
    /// `(place_id, use_pt)` use events, including accesses through a loan.
    /// These pairs drive move checks but carry no loan ID. During an exclusive
    /// loan, a direct access and a use through the loan look identical here.
    /// Callers must independently establish that each such use goes through
    /// the owning loan on every incoming path. CFG propagation only establishes
    /// that a loan may be live at a point.
    pub uses: &'a [(u32, u32)],
    /// Boundary resource slots exported by this function.
    pub boundary_slots: &'a [ResourceSlot],
}

/// Pluggable Rust-style Ownership & Borrow Checker Game discharging into [`MemSafetyProof`].
pub struct BorrowGame;

impl BorrowGame {
    pub fn install_rules(
        engine: &mut EgglogEngine,
    ) -> Result<(), EgglogError> using alloc: Alloc<'_> {
        use borrow_rel::{
            ACTIVE_MUT, ACTIVE_SHARED, ALIAS_CONFLICT, BORROW_WELL_FORMED, CFG_EDGE, CFG_REACH,
            LOAN_LIVE, LOAN_ORIGIN_MUT, LOAN_ORIGIN_SHARED, MEM_SAFE, MOVED_AT, NOT_KILLED,
            R_ACTIVE_MUT, R_ACTIVE_SHARED, R_CFG_BASE, R_CFG_TRANS, R_CONFLICT_MUT_MUT,
            R_CONFLICT_MUT_SHARED, R_LOAN_PROP, R_MEM_SAFE, R_USE_AFTER_MOVE, USED_AT,
            USE_AFTER_MOVE,
        };
        let v0 = ArgPattern::Var(0);
        let v1 = ArgPattern::Var(1);
        let v2 = ArgPattern::Var(2);
        let v3 = ArgPattern::Var(3);

        engine.add_rule(
            HornClause::rule1(R_CFG_BASE, Atom::new2(CFG_REACH, v0, v1), Atom::new2(CFG_EDGE, v0, v1)),
        )?;
        engine.add_rule(
            HornClause::rule2(
                R_CFG_TRANS,
                Atom::new2(CFG_REACH, v0, v2),
                Atom::new2(CFG_REACH, v0, v1),
                Atom::new2(CFG_EDGE, v1, v2),
            ),
        )?;
        // LOAN_LIVE(L, P2) :- LOAN_LIVE(L, P1), CFG_EDGE(P1, P2), NOT_KILLED(L, P2).
        engine.add_rule(
            HornClause::rule3(
                R_LOAN_PROP,
                Atom::new2(LOAN_LIVE, v0, v2),
                Atom::new2(LOAN_LIVE, v0, v1),
                Atom::new2(CFG_EDGE, v1, v2),
                Atom::new2(NOT_KILLED, v0, v2),
            ),
        )?;
        engine.add_rule(
            HornClause::rule2(
                R_ACTIVE_SHARED,
                Atom::new3(ACTIVE_SHARED, v0, v1, v2),
                Atom::new2(LOAN_ORIGIN_SHARED, v0, v1),
                Atom::new2(LOAN_LIVE, v0, v2),
            ),
        )?;
        engine.add_rule(
            HornClause::rule2(
                R_ACTIVE_MUT,
                Atom::new3(ACTIVE_MUT, v0, v1, v2),
                Atom::new2(LOAN_ORIGIN_MUT, v0, v1),
                Atom::new2(LOAN_LIVE, v0, v2),
            ),
        )?;
        // ALIAS_CONFLICT(Place, Pt) :- ACTIVE_MUT(L1, Place, Pt), ACTIVE_MUT(L2, Place, Pt), L1 != L2.
        engine.add_rule(
            HornClause::rule2(
                R_CONFLICT_MUT_MUT,
                Atom::new2(ALIAS_CONFLICT, v1, v2),
                Atom::new3(ACTIVE_MUT, v0, v1, v2),
                Atom::new3(ACTIVE_MUT, v3, v1, v2),
            )
            .with_neq(0, 3),
        )?;
        // ALIAS_CONFLICT(Place, Pt) :- ACTIVE_MUT(L1, Place, Pt), ACTIVE_SHARED(L2, Place, Pt).
        engine.add_rule(
            HornClause::rule2(
                R_CONFLICT_MUT_SHARED,
                Atom::new2(ALIAS_CONFLICT, v1, v2),
                Atom::new3(ACTIVE_MUT, v0, v1, v2),
                Atom::new3(ACTIVE_SHARED, v3, v1, v2),
            ),
        )?;
        // USE_AFTER_MOVE(Place, P2) :- MOVED_AT(Place, P1), CFG_REACH(P1, P2), USED_AT(Place, P2).
        engine.add_rule(
            HornClause::rule3(
                R_USE_AFTER_MOVE,
                Atom::new2(USE_AFTER_MOVE, v0, v2),
                Atom::new2(MOVED_AT, v0, v1),
                Atom::new2(CFG_REACH, v1, v2),
                Atom::new2(USED_AT, v0, v2),
            ),
        )?;
        // A second move needs the value too. A back edge to the original
        // move counts, but a single move without a cycle is valid.
        engine.add_rule(
            HornClause::rule3(
                RuleId(2012),
                Atom::new2(USE_AFTER_MOVE, v0, v2),
                Atom::new2(MOVED_AT, v0, v1),
                Atom::new2(CFG_REACH, v1, v2),
                Atom::new2(MOVED_AT, v0, v2),
            ),
        )?;
        // Same-point move + use: USE_AFTER_MOVE(Place, P) :- MOVED_AT(Place, P), USED_AT(Place, P).
        engine.add_rule(
            HornClause::rule2(
                RuleId(2009),
                Atom::new2(USE_AFTER_MOVE, v0, v1),
                Atom::new2(MOVED_AT, v0, v1),
                Atom::new2(USED_AT, v0, v1),
            ),
        )?;
        // Move while borrowed: ALIAS_CONFLICT(Place, P) :- MOVED_AT(Place, P), ACTIVE_SHARED(L, Place, P).
        engine.add_rule(
            HornClause::rule2(
                RuleId(2010),
                Atom::new2(ALIAS_CONFLICT, v1, v2),
                Atom::new2(MOVED_AT, v1, v2),
                Atom::new3(ACTIVE_SHARED, v0, v1, v2),
            ),
        )?;
        // Move while mut-borrowed: ALIAS_CONFLICT(Place, P) :- MOVED_AT(Place, P), ACTIVE_MUT(L, Place, P).
        engine.add_rule(
            HornClause::rule2(
                RuleId(2011),
                Atom::new2(ALIAS_CONFLICT, v1, v2),
                Atom::new2(MOVED_AT, v1, v2),
                Atom::new3(ACTIVE_MUT, v0, v1, v2),
            ),
        )?;
        // MEM_SAFE(Fn) :- BORROW_WELL_FORMED(Fn).
        engine.add_rule(
            HornClause::rule1(
                R_MEM_SAFE,
                Atom::new1(MEM_SAFE, v0),
                Atom::new1(BORROW_WELL_FORMED, v0),
            ),
        )?;
        Ok(())
    }

    /// Checks `prog` with Horn-clause alias/liveness saturation + non-monotonic
    /// [`ResourceSolver`], then certifies a canonical [`VerifiedMemSafety`] via [`ProofKernel`].
    pub fn check_and_certify(
        prog: &BorrowProgram<'_>,
    ) -> Result<VerifiedMemSafety, GameError> using alloc: Alloc<'_> {
        use borrow_rel::{
            ALIAS_CONFLICT, BORROW_WELL_FORMED, CFG_EDGE, LOAN_LIVE, LOAN_ORIGIN_MUT,
            LOAN_ORIGIN_SHARED, MEM_SAFE, MOVED_AT, NOT_KILLED, USED_AT, USE_AFTER_MOVE,
        };

        let mut engine = LinearGuard::new(EgglogEngine::new(), |e| e.drop_with(alloc));
        Self::install_rules(&mut engine)?;
        let mut base_facts =
            LinearGuard::new(CompactVec::<Fact>::new(), |v| v.drop_with(alloc));

        if prog.boundary_slots.len() > crate::kernel::MAX_BOUNDARY_SLOTS {
            return Err(ResourceError::CapacityExceeded.into());
        }
        // Only CFG destinations can match the propagation rule. Index them once,
        // so a sparse u32 range never expands into billions of ground facts.
        let mut targets = LinearGuard::new(CompactVec::<u32>::new(), |v| v.drop_with(alloc));
        for &(u, v) in prog.cfg_edges {
            let f = Fact::new2(CFG_EDGE, u, v);
            if engine.add_base_fact(f)? {
                base_facts.try_push(f).map_err(|_| EgglogError::AllocFailed)?;
                targets.try_push(v).map_err(|_| EgglogError::AllocFailed)?;
            }
        }
        targets.as_mut_slice().sort_unstable();
        let points = targets.as_slice();
        let mut ids = LinearGuard::new(Set::<u32>::new(), |s| s.drop_with(alloc));
        for (origin, loans) in [
            (LOAN_ORIGIN_SHARED, prog.shared_loans),
            (LOAN_ORIGIN_MUT, prog.mut_loans),
        ] {
            for &(loan, place, start, end) in loans {
                if start >= end || !ids.try_insert(loan).map_err(|_| EgglogError::AllocFailed)? {
                    return Err(GameError::BorrowAliasConflict);
                }
                // Creating a loan reads its place, even without an explicit use.
                for f in [
                    Fact::new2(origin, loan, place),
                    Fact::new2(LOAN_LIVE, loan, start),
                    Fact::new2(USED_AT, place, start),
                ] {
                    if engine.add_base_fact(f)? {
                        base_facts.try_push(f).map_err(|_| EgglogError::AllocFailed)?;
                    }
                }
                let pos = points.partition_point(|&pt| pt < start);
                let mut remaining = points.get(pos..).ok_or(GameError::SafetyNotDerivable)?;
                while let Some(&pt) = remaining.first() {
                    if pt >= end {
                        break;
                    }
                    let facts = u32::try_from(engine.facts().len())
                        .map_err(|_| EgglogError::AllocFailed)?;
                    if facts >= FuelBudget::DEFAULT.max_facts {
                        return Err(EgglogError::FuelExhausted {
                            iterations: 0,
                            facts,
                            merges: 0,
                            join_steps: 0,
                        }.into());
                    }
                    let f = Fact::new2(NOT_KILLED, loan, pt);
                    let _ = engine.add_base_fact(f)?;
                    base_facts.try_push(f).map_err(|_| EgglogError::AllocFailed)?;
                    let run = remaining.partition_point(|&other| other == pt);
                    remaining = remaining.get(run..).ok_or(GameError::SafetyNotDerivable)?;
                }
            }
        }
        for &(place, pt) in prog.moves {
            let f = Fact::new2(MOVED_AT, place, pt);
            if prog.boundary_slots.iter().any(|slot| {
                slot.res == ResourceId(place)
                    && (slot.mode != AccessMode::OwnedConsume || slot.qty == Qty::Zero)
            }) || !engine.add_base_fact(f)? {
                return Err(GameError::BorrowUseAfterMove);
            }
            base_facts.try_push(f).map_err(|_| EgglogError::AllocFailed)?;
        }
        for &(place, pt) in prog.uses {
            if prog.boundary_slots.iter().any(|slot| {
                slot.res == ResourceId(place) && slot.qty == Qty::Zero
            }) {
                return Err(ResourceError::UnknownResource(ResourceId(place)).into());
            }
            let f = Fact::new2(USED_AT, place, pt);
            if engine.add_base_fact(f)? {
                base_facts.try_push(f).map_err(|_| EgglogError::AllocFailed)?;
            }
        }

        let wf_fact = Fact::new1(BORROW_WELL_FORMED, prog.fn_id);
        let _ = engine.add_base_fact(wf_fact)?;
        base_facts.try_push(wf_fact).map_err(|_| EgglogError::AllocFailed)?;

        let _stats = engine.saturate(FuelBudget::DEFAULT)?;
        if engine.has_any_in_relation(ALIAS_CONFLICT) {
            return Err(GameError::BorrowAliasConflict);
        }
        if engine.has_any_in_relation(USE_AFTER_MOVE) {
            return Err(GameError::BorrowUseAfterMove);
        }

        // Build non-monotonic resource witness over boundary slots + sequential loan checks.
        let mut solver = LinearGuard::new(ResourceSolver::new(), |s| s.drop_with(alloc));
        let mut boundary = BoundaryContract::new();
        let mut qtt = QttTermCert::new();
        let mut stride: i128 = 0;

        // Declare one erased `Qty::Zero` borrow-proof witness to verify 0-byte ghost erasure.
        qtt.bindings.push(QttBindingDecl {
            id: 0,
            qty: Qty::Zero,
            node: prog.fn_hash,
        }).map_err(|_| ResourceError::CapacityExceeded)?;
        qtt.ops
            .push(QttCheckOp::EraseGhost { binding: 0 })
            .map_err(|_| ResourceError::CapacityExceeded)?;

        for &slot in prog.boundary_slots {
            let lo = stride;
            let hi = stride.checked_add(64).ok_or(ArithError::ArithmeticOverflow)?;
            stride = hi;
            solver.alloc_resource(
                slot.res,
                slot.mode,
                slot.qty,
                slot.scope,
                slot.disjoint_group,
                lo,
                hi,
            )?;
            boundary.slots.push(slot).map_err(|_| ResourceError::CapacityExceeded)?;
            let bid = u16::try_from(boundary.slots.len()).map_err(|_| ResourceError::CapacityExceeded)?;
            qtt.bindings.push(QttBindingDecl {
                id: bid,
                qty: slot.qty,
                node: prog.fn_hash,
            }).map_err(|_| ResourceError::CapacityExceeded)?;
            if slot.qty == Qty::One {
                qtt.ops.push(QttCheckOp::Use {
                    binding: bid,
                    ctx_qty: Qty::One,
                    sink_is_runtime: true,
                }).map_err(|_| ResourceError::CapacityExceeded)?;
            } else if slot.qty == Qty::Zero {
                qtt.ops
                    .push(QttCheckOp::EraseGhost { binding: bid })
                    .map_err(|_| ResourceError::CapacityExceeded)?;
            }
        }

        // Replay each declared loan as non-monotonic acquire + release over its slot.
        for &(loan, place, _, _) in prog.shared_loans {
            let res = ResourceId(place);
            if prog.boundary_slots.iter().any(|s| s.res == res) {
                solver.borrow_shared(res, LoanId(loan), prog.scope)?;
                solver.release_loan(LoanId(loan))?;
            }
        }
        for &(loan, place, _, _) in prog.mut_loans {
            let res = ResourceId(place);
            if prog.boundary_slots.iter().any(|s| s.res == res) {
                solver.borrow_mut(res, LoanId(loan), prog.scope)?;
                solver.release_loan(LoanId(loan))?;
            }
        }

        let res_proof = LinearGuard::new(solver.emit_proof(&boundary)?, |p| p.drop_with(alloc));
        let goal = Fact::new1(MEM_SAFE, prog.fn_id);
        let Some(tree) = engine.extract_proof(goal)? else {
            return Err(GameError::SafetyNotDerivable);
        };
        let tree_guard = LinearGuard::new(tree, |t| t.drop_with(alloc));

        let qtt_verified = ProofKernel::verify_qtt(&qtt)?;
        let mut proof = MemSafetyProof {
            fn_hash: prog.fn_hash,
            game: SafetyGameKind::Borrow,
            abi_boundary: boundary,
            derivation_goal: goal,
            derivation_digest: tree_guard.digest,
            resource_digest: res_proof.digest,
            arith_digest: None,
            qtt_erased_ghosts: qtt_verified.erased_ghosts,
            qtt_linear_consumed: qtt_verified.linear_consumed,
            runtime_tag_bytes: 0,
            proof_digest: DefHash::ZERO,
        };
        proof.proof_digest = compute_mem_safety_digest(&proof);

        let verified = ProofKernel::certify_mem_safety(
            proof,
            &qtt,
            engine.rules(),
            base_facts.as_slice(),
            &tree_guard,
            &res_proof,
            None,
        )?;
        Ok(verified)
    }
}

// ---------------------------------------------------------------------------
// 3. RegionGame (Lexical / Arena Region Calculus `T in r` -> MemSafetyProof)
// ---------------------------------------------------------------------------

/// Relation & rule IDs for [`RegionGame`].
pub mod region_rel {
    use crate::kernel::{RelationId, RuleId};

    pub const REGION_DECL: RelationId = RelationId(300);
    pub const REGION_PARENT: RelationId = RelationId(301);
    pub const REGION_STRICTLY_OUTLIVES: RelationId = RelationId(302);
    pub const REGION_OUTLIVES: RelationId = RelationId(303);
    pub const ALLOC_IN: RelationId = RelationId(304);
    pub const USED_IN: RelationId = RelationId(305);
    pub const REGION_ENDED: RelationId = RelationId(306);
    pub const USED_AFTER_POINT: RelationId = RelationId(307);
    pub const REGION_VALID_USE: RelationId = RelationId(308);
    pub const REGION_ESCAPE: RelationId = RelationId(309);
    pub const USE_AFTER_REGION_END: RelationId = RelationId(310);
    pub const REGION_WELL_FORMED: RelationId = RelationId(311);
    pub const MEM_SAFE: RelationId = RelationId(312);

    pub const R_REFL_OUTLIVES: RuleId = RuleId(3000);
    pub const R_STRICT_BASE: RuleId = RuleId(3001);
    pub const R_STRICT_TRANS: RuleId = RuleId(3002);
    pub const R_STRICT_TO_OUTLIVES: RuleId = RuleId(3003);
    pub const R_VALID_USE: RuleId = RuleId(3004);
    pub const R_ESCAPE: RuleId = RuleId(3005);
    pub const R_USE_AFTER_END: RuleId = RuleId(3006);
    pub const R_MEM_SAFE: RuleId = RuleId(3007);
}

/// Input lexical/arena region program checked by [`RegionGame`].
#[derive(Clone, Copy, Debug)]
pub struct RegionProgram<'a> {
    pub fn_id: u32,
    pub fn_hash: DefHash,
    /// Declared lexical regions.
    pub regions: &'a [ScopeId],
    /// Nesting edges `(outer_scope, inner_scope)` where `outer` strictly outlives `inner`.
    pub parents: &'a [(ScopeId, ScopeId)],
    /// Local arena allocations `(val_id, region)` (`let val: T in region`).
    pub allocs: &'a [(u32, ScopeId)],
    /// Value dereferences/escapes `(val_id, use_region)`.
    pub uses_in_region: &'a [(u32, ScopeId)],
    /// Region end points `(region, pt)` and post-end uses `(val_id, pt)`.
    pub region_ends: &'a [(ScopeId, u32)],
    pub uses_at_pt: &'a [(u32, u32)],
    /// Scopes torn down cleanly inside the function body (non-monotonic `EndScope`).
    pub closed_scopes: &'a [ScopeId],
    /// Exported boundary contract slots (none may reference a closed inner region).
    pub boundary_slots: &'a [ResourceSlot],
}

/// Pluggable Lexical/Arena Region Game discharging into [`MemSafetyProof`].
pub struct RegionGame;

impl RegionGame {
    pub fn install_rules(
        engine: &mut EgglogEngine,
    ) -> Result<(), EgglogError> using alloc: Alloc<'_> {
        use region_rel::{
            ALLOC_IN, MEM_SAFE, R_ESCAPE, R_MEM_SAFE, R_REFL_OUTLIVES, R_STRICT_BASE,
            R_STRICT_TO_OUTLIVES, R_STRICT_TRANS, R_USE_AFTER_END, R_VALID_USE, REGION_DECL,
            REGION_ENDED, REGION_ESCAPE, REGION_OUTLIVES, REGION_PARENT, REGION_STRICTLY_OUTLIVES,
            REGION_VALID_USE, REGION_WELL_FORMED, USED_AFTER_POINT, USED_IN, USE_AFTER_REGION_END,
        };
        let v0 = ArgPattern::Var(0);
        let v1 = ArgPattern::Var(1);
        let v2 = ArgPattern::Var(2);

        engine.add_rule(
            HornClause::rule1(
                R_REFL_OUTLIVES,
                Atom::new2(REGION_OUTLIVES, v0, v0),
                Atom::new1(REGION_DECL, v0),
            ),
        )?;
        engine.add_rule(
            HornClause::rule1(
                R_STRICT_BASE,
                Atom::new2(REGION_STRICTLY_OUTLIVES, v0, v1),
                Atom::new2(REGION_PARENT, v0, v1),
            ),
        )?;
        engine.add_rule(
            HornClause::rule2(
                R_STRICT_TRANS,
                Atom::new2(REGION_STRICTLY_OUTLIVES, v0, v2),
                Atom::new2(REGION_STRICTLY_OUTLIVES, v0, v1),
                Atom::new2(REGION_PARENT, v1, v2),
            ),
        )?;
        engine.add_rule(
            HornClause::rule1(
                R_STRICT_TO_OUTLIVES,
                Atom::new2(REGION_OUTLIVES, v0, v1),
                Atom::new2(REGION_STRICTLY_OUTLIVES, v0, v1),
            ),
        )?;
        // REGION_VALID_USE(V, U) :- ALLOC_IN(V, R), USED_IN(V, U), REGION_OUTLIVES(R, U).
        engine.add_rule(
            HornClause::rule3(
                R_VALID_USE,
                Atom::new2(REGION_VALID_USE, v0, v2),
                Atom::new2(ALLOC_IN, v0, v1),
                Atom::new2(USED_IN, v0, v2),
                Atom::new2(REGION_OUTLIVES, v1, v2),
            ),
        )?;
        // REGION_ESCAPE(V, R, U) :- ALLOC_IN(V, R), USED_IN(V, U), REGION_STRICTLY_OUTLIVES(U, R).
        engine.add_rule(
            HornClause::rule3(
                R_ESCAPE,
                Atom::new3(REGION_ESCAPE, v0, v1, v2),
                Atom::new2(ALLOC_IN, v0, v1),
                Atom::new2(USED_IN, v0, v2),
                Atom::new2(REGION_STRICTLY_OUTLIVES, v2, v1),
            ),
        )?;
        // USE_AFTER_REGION_END(V, R, Pt) :- ALLOC_IN(V, R), REGION_ENDED(R, Pt), USED_AFTER_POINT(V, Pt).
        engine.add_rule(
            HornClause::rule3(
                R_USE_AFTER_END,
                Atom::new3(USE_AFTER_REGION_END, v0, v1, v2),
                Atom::new2(ALLOC_IN, v0, v1),
                Atom::new2(REGION_ENDED, v1, v2),
                Atom::new2(USED_AFTER_POINT, v0, v2),
            ),
        )?;
        engine.add_rule(
            HornClause::rule1(
                R_MEM_SAFE,
                Atom::new1(MEM_SAFE, v0),
                Atom::new1(REGION_WELL_FORMED, v0),
            ),
        )?;
        Ok(())
    }

    /// Checks `prog` for region escapes and use-after-region-end, runs non-monotonic `EndScope`
    /// teardown in [`ResourceSolver`], and certifies a canonical [`VerifiedMemSafety`].
    pub fn check_and_certify(
        prog: &RegionProgram<'_>,
    ) -> Result<VerifiedMemSafety, GameError> using alloc: Alloc<'_> {
        use region_rel::{
            ALLOC_IN, MEM_SAFE, REGION_DECL, REGION_ENDED, REGION_ESCAPE, REGION_PARENT,
            REGION_VALID_USE, REGION_WELL_FORMED, USED_IN,
        };

        let mut engine = LinearGuard::new(EgglogEngine::new(), |e| e.drop_with(alloc));
        Self::install_rules(&mut engine)?;
        let mut base_facts =
            LinearGuard::new(CompactVec::<Fact>::new(), |v| v.drop_with(alloc));

        for &r in prog.regions {
            let f = Fact::new1(REGION_DECL, r.0);
            if !engine.add_base_fact(f)? {
                return Err(GameError::RegionEscapeViolation);
            }
            base_facts.try_push(f).map_err(|_| EgglogError::AllocFailed)?;
        }
        for &(outer, inner) in prog.parents {
            if !engine.contains_fact(&Fact::new1(REGION_DECL, outer.0))
                || !engine.contains_fact(&Fact::new1(REGION_DECL, inner.0))
            {
                return Err(GameError::RegionEscapeViolation);
            }
            let f = Fact::new2(REGION_PARENT, outer.0, inner.0);
            let _ = engine.add_base_fact(f)?;
            base_facts.try_push(f).map_err(|_| EgglogError::AllocFailed)?;
        }
        let mut owners = LinearGuard::new(Map::<u32, ScopeId>::new(), |m| m.drop_with(alloc));
        for &(val, r) in prog.allocs {
            if !engine.contains_fact(&Fact::new1(REGION_DECL, r.0))
                || owners.try_insert(val, r).map_err(|_| EgglogError::AllocFailed)?.is_some()
            {
                return Err(GameError::RegionEscapeViolation);
            }
            let f = Fact::new2(ALLOC_IN, val, r.0);
            let _ = engine.add_base_fact(f)?;
            base_facts.try_push(f).map_err(|_| EgglogError::AllocFailed)?;
        }
        for &(val, u) in prog.uses_in_region {
            let f = Fact::new2(USED_IN, val, u.0);
            let _ = engine.add_base_fact(f)?;
            base_facts.try_push(f).map_err(|_| EgglogError::AllocFailed)?;
        }
        let mut closed = LinearGuard::new(Set::<ScopeId>::new(), |s| s.drop_with(alloc));
        for &r in prog.closed_scopes {
            if !engine.contains_fact(&Fact::new1(REGION_DECL, r.0))
                || !closed.try_insert(r).map_err(|_| EgglogError::AllocFailed)?
            {
                return Err(GameError::RegionEscapeViolation);
            }
        }
        let mut ends = LinearGuard::new(Map::<ScopeId, u32>::new(), |m| m.drop_with(alloc));
        for &(r, end_pt) in prog.region_ends {
            if !engine.contains_fact(&Fact::new1(REGION_DECL, r.0))
                || ends.try_insert(r, end_pt).map_err(|_| EgglogError::AllocFailed)?.is_some()
            {
                return Err(GameError::RegionEscapeViolation);
            }
            let f = Fact::new2(REGION_ENDED, r.0, end_pt);
            let _ = engine.add_base_fact(f)?;
            base_facts.try_push(f).map_err(|_| EgglogError::AllocFailed)?;
        }
        let wf = Fact::new1(REGION_WELL_FORMED, prog.fn_id);
        let _ = engine.add_base_fact(wf)?;
        base_facts.try_push(wf).map_err(|_| EgglogError::AllocFailed)?;

        let _stats = engine.saturate(FuelBudget::DEFAULT)?;

        // The saturated relation contains every ancestor pair. One pass
        // propagates the earliest end, independent of fact insertion order.
        for fact in engine.facts() {
            if fact.rel == region_rel::REGION_STRICTLY_OUTLIVES {
                let &[outer_id, inner_id] = fact.args_slice() else {
                    return Err(GameError::RegionEscapeViolation);
                };
                let outer = ScopeId(outer_id);
                let inner = ScopeId(inner_id);
                if outer == inner {
                    return Err(GameError::RegionEscapeViolation);
                }
                if closed.contains(&outer) {
                    let _ = closed.try_insert(inner).map_err(|_| EgglogError::AllocFailed)?;
                }
                if let Some(end) = ends.get(&outer).copied() {
                    let limit = ends.get(&inner).copied().map_or(end, |p| p.min(end));
                    let _ = ends.try_insert(inner, limit).map_err(|_| EgglogError::AllocFailed)?;
                }
            }
        }
        for &(val, pt) in prog.uses_at_pt {
            let owner = owners.get(&val).ok_or(GameError::RegionEscapeViolation)?;
            if ends.get(owner).is_some_and(|&end| pt >= end) {
                return Err(GameError::RegionEscapeViolation);
            }
        }
        if engine.has_any_in_relation(REGION_ESCAPE) {
            return Err(GameError::RegionEscapeViolation);
        }
        // Every recorded use MUST be positively witnessed by `REGION_VALID_USE`.
        for &(val, u) in prog.uses_in_region {
            if !engine.contains_fact(&Fact::new2(REGION_VALID_USE, val, u.0)) {
                return Err(GameError::RegionEscapeViolation);
            }
        }

        // Non-monotonic resource trace: allocate boundary slots + local scratch, then close scopes.
        let mut solver = LinearGuard::new(ResourceSolver::new(), |s| s.drop_with(alloc));
        let mut boundary = BoundaryContract::new();
        let mut qtt = QttTermCert::new();
        let mut stride: i128 = 0;

        qtt.bindings.push(QttBindingDecl {
            id: 0,
            qty: Qty::Zero,
            node: prog.fn_hash,
        }).map_err(|_| ResourceError::CapacityExceeded)?;
        qtt.ops
            .push(QttCheckOp::EraseGhost { binding: 0 })
            .map_err(|_| ResourceError::CapacityExceeded)?;

        for &slot in prog.boundary_slots {
            if !engine.contains_fact(&Fact::new1(REGION_DECL, slot.scope.0))
                || closed.contains(&slot.scope)
                || ends.contains_key(&slot.scope)
            {
                return Err(GameError::RegionEscapeViolation);
            }
            let lo = stride;
            let hi = stride.checked_add(64).ok_or(ArithError::ArithmeticOverflow)?;
            stride = hi;
            solver.alloc_resource(
                slot.res,
                slot.mode,
                slot.qty,
                slot.scope,
                slot.disjoint_group,
                lo,
                hi,
            )?;
            boundary.slots.push(slot).map_err(|_| ResourceError::CapacityExceeded)?;
            let bid = u16::try_from(boundary.slots.len()).map_err(|_| ResourceError::CapacityExceeded)?;
            qtt.bindings.push(QttBindingDecl {
                id: bid,
                qty: slot.qty,
                node: prog.fn_hash,
            }).map_err(|_| ResourceError::CapacityExceeded)?;
            if slot.qty == Qty::One {
                qtt.ops.push(QttCheckOp::Use {
                    binding: bid,
                    ctx_qty: Qty::One,
                    sink_is_runtime: true,
                }).map_err(|_| ResourceError::CapacityExceeded)?;
            } else if slot.qty == Qty::Zero {
                qtt.ops
                    .push(QttCheckOp::EraseGhost { binding: bid })
                    .map_err(|_| ResourceError::CapacityExceeded)?;
            }
        }

        // Local scratch allocations inside closed regions are bulk-reclaimed on `end_scope`.
        let mut next_local = 0u32;
        for &(_, r) in prog.allocs {
            if closed.contains(&r) || ends.contains_key(&r) {
                // Local witness IDs share a namespace with arbitrary boundary IDs.
                // The resource and boundary limits bound this cursor well below u32::MAX.
                while prog.boundary_slots.iter().any(|slot| {
                    slot.res == ResourceId(next_local) || slot.disjoint_group == DisjointClass(next_local)
                }) {
                    next_local = next_local.checked_add(1).ok_or(ResourceError::CapacityExceeded)?;
                }
                let raw_id = next_local;
                next_local = next_local.checked_add(1).ok_or(ResourceError::CapacityExceeded)?;
                let res = ResourceId(raw_id);
                let lo = stride;
                let hi = stride.checked_add(32).ok_or(ArithError::ArithmeticOverflow)?;
                stride = hi;
                solver.alloc_resource(
                    res,
                    AccessMode::ExclusiveWrite,
                    Qty::Many,
                    r,
                    DisjointClass(raw_id),
                    lo,
                    hi,
                )?;
            }
        }
        for &scope in prog.regions {
            if closed.contains(&scope) || ends.contains_key(&scope) {
                solver.end_scope(scope)?;
            }
        }

        let res_proof = LinearGuard::new(solver.emit_proof(&boundary)?, |p| p.drop_with(alloc));
        let goal = Fact::new1(MEM_SAFE, prog.fn_id);
        let Some(tree) = engine.extract_proof(goal)? else {
            return Err(GameError::SafetyNotDerivable);
        };
        let tree_guard = LinearGuard::new(tree, |t| t.drop_with(alloc));

        let qtt_verified = ProofKernel::verify_qtt(&qtt)?;
        let mut proof = MemSafetyProof {
            fn_hash: prog.fn_hash,
            game: SafetyGameKind::Region,
            abi_boundary: boundary,
            derivation_goal: goal,
            derivation_digest: tree_guard.digest,
            resource_digest: res_proof.digest,
            arith_digest: None,
            qtt_erased_ghosts: qtt_verified.erased_ghosts,
            qtt_linear_consumed: qtt_verified.linear_consumed,
            runtime_tag_bytes: 0,
            proof_digest: DefHash::ZERO,
        };
        proof.proof_digest = compute_mem_safety_digest(&proof);

        let verified = ProofKernel::certify_mem_safety(
            proof,
            &qtt,
            engine.rules(),
            base_facts.as_slice(),
            &tree_guard,
            &res_proof,
            None,
        )?;
        Ok(verified)
    }
}

// ---------------------------------------------------------------------------
// 4. SepLogicGame (`P * Q` Disjoint Heaplets + Frame Split + Arith -> MemSafetyProof)
// ---------------------------------------------------------------------------

/// Relation & rule IDs for [`SepLogicGame`].
pub mod sep_rel {
    use crate::kernel::{RelationId, RuleId};

    pub const CELL_OWNED: RelationId = RelationId(400);
    pub const SEP_CONJ: RelationId = RelationId(401);
    pub const FRAME_OVERLAP: RelationId = RelationId(402);
    pub const SEP_WELL_FORMED: RelationId = RelationId(403);
    pub const MEM_SAFE: RelationId = RelationId(404);

    pub const R_OWN_LEFT: RuleId = RuleId(4000);
    pub const R_OWN_RIGHT: RuleId = RuleId(4001);
    pub const R_FRAME_OVERLAP: RuleId = RuleId(4002);
    pub const R_MEM_SAFE: RuleId = RuleId(4003);
}

/// Optional byte-slice partition `whole -> left * right` proven by [`ArithOracle`].
#[derive(Clone, Copy, Debug)]
pub struct FrameSplitSpec {
    pub whole: ResourceId,
    pub left: ResourceId,
    pub right: ResourceId,
    pub mode: AccessMode,
    pub left_group: DisjointClass,
    pub right_group: DisjointClass,
    pub base: i128,
    pub len: i128,
    pub mid: i128,
    pub scope: ScopeId,
}

/// Input separation-logic kernel checked by [`SepLogicGame`].
#[derive(Clone, Copy, Debug)]
pub struct SepLogicProgram<'a> {
    pub fn_id: u32,
    pub fn_hash: DefHash,
    /// `(heaplet_id, cell_addr)` ownership assertions.
    pub owned_cells: &'a [(u32, u32)],
    /// `(whole_heaplet, left_heaplet, right_heaplet)` separating conjunctions `whole = left * right`.
    pub sep_conjs: &'a [(u32, u32, u32)],
    /// Optional byte-slice `SplitFrame` verified jointly by [`ArithOracle`] & [`ResourceSolver`].
    pub frame_split: Option<FrameSplitSpec>,
    /// Exported boundary contract slots (each exclusive slot carries a disjoint class).
    pub boundary_slots: &'a [ResourceSlot],
}

/// Pluggable Separation Logic (`P * Q`) Game discharging into [`MemSafetyProof`].
pub struct SepLogicGame;

impl SepLogicGame {
    pub fn install_rules(
        engine: &mut EgglogEngine,
    ) -> Result<(), EgglogError> using alloc: Alloc<'_> {
        use sep_rel::{
            CELL_OWNED, FRAME_OVERLAP, MEM_SAFE, R_FRAME_OVERLAP, R_MEM_SAFE, R_OWN_LEFT,
            R_OWN_RIGHT, SEP_CONJ, SEP_WELL_FORMED,
        };
        let v0 = ArgPattern::Var(0);
        let v1 = ArgPattern::Var(1);
        let v2 = ArgPattern::Var(2);
        let v3 = ArgPattern::Var(3);

        // CELL_OWNED(W, A) :- SEP_CONJ(W, L, R), CELL_OWNED(L, A).
        engine.add_rule(
            HornClause::rule2(
                R_OWN_LEFT,
                Atom::new2(CELL_OWNED, v0, v3),
                Atom::new3(SEP_CONJ, v0, v1, v2),
                Atom::new2(CELL_OWNED, v1, v3),
            ),
        )?;
        // CELL_OWNED(W, A) :- SEP_CONJ(W, L, R), CELL_OWNED(R, A).
        engine.add_rule(
            HornClause::rule2(
                R_OWN_RIGHT,
                Atom::new2(CELL_OWNED, v0, v3),
                Atom::new3(SEP_CONJ, v0, v1, v2),
                Atom::new2(CELL_OWNED, v2, v3),
            ),
        )?;
        // FRAME_OVERLAP(W, A) :- SEP_CONJ(W, L, R), CELL_OWNED(L, A), CELL_OWNED(R, A).
        engine.add_rule(
            HornClause::rule3(
                R_FRAME_OVERLAP,
                Atom::new2(FRAME_OVERLAP, v0, v3),
                Atom::new3(SEP_CONJ, v0, v1, v2),
                Atom::new2(CELL_OWNED, v1, v3),
                Atom::new2(CELL_OWNED, v2, v3),
            ),
        )?;
        engine.add_rule(
            HornClause::rule1(
                R_MEM_SAFE,
                Atom::new1(MEM_SAFE, v0),
                Atom::new1(SEP_WELL_FORMED, v0),
            ),
        )?;
        Ok(())
    }

    /// Checks `prog` for `P * Q` disjointness (via Horn clauses, [`ResourceSolver`] frame split,
    /// and [`ArithOracle`] slice partition) and certifies a canonical [`VerifiedMemSafety`].
    pub fn check_and_certify(
        prog: &SepLogicProgram<'_>,
    ) -> Result<VerifiedMemSafety, GameError> using alloc: Alloc<'_> {
        use sep_rel::{CELL_OWNED, FRAME_OVERLAP, MEM_SAFE, SEP_CONJ, SEP_WELL_FORMED};

        let mut engine = LinearGuard::new(EgglogEngine::new(), |e| e.drop_with(alloc));
        Self::install_rules(&mut engine)?;
        let mut base_facts =
            LinearGuard::new(CompactVec::<Fact>::new(), |v| v.drop_with(alloc));

        for &(h, addr) in prog.owned_cells {
            let f = Fact::new2(CELL_OWNED, h, addr);
            let _ = engine.add_base_fact(f)?;
            base_facts.try_push(f).map_err(|_| EgglogError::AllocFailed)?;
        }
        for &(w, l, r) in prog.sep_conjs {
            let f = Fact::new3(SEP_CONJ, w, l, r);
            let _ = engine.add_base_fact(f)?;
            base_facts.try_push(f).map_err(|_| EgglogError::AllocFailed)?;
        }
        let wf = Fact::new1(SEP_WELL_FORMED, prog.fn_id);
        let _ = engine.add_base_fact(wf)?;
        base_facts.try_push(wf).map_err(|_| EgglogError::AllocFailed)?;

        let _stats = engine.saturate(FuelBudget::DEFAULT)?;
        if engine.has_any_in_relation(FRAME_OVERLAP) {
            return Err(GameError::SepLogicFrameOverlap);
        }

        let mut solver = LinearGuard::new(ResourceSolver::new(), |s| s.drop_with(alloc));
        let mut boundary = BoundaryContract::new();
        let mut qtt = QttTermCert::new();

        qtt.bindings.push(QttBindingDecl {
            id: 0,
            qty: Qty::Zero,
            node: prog.fn_hash,
        }).map_err(|_| ResourceError::CapacityExceeded)?;
        qtt.ops
            .push(QttCheckOp::EraseGhost { binding: 0 })
            .map_err(|_| ResourceError::CapacityExceeded)?;

        let mut arith_proof: Option<ArithProof> = None;
        let mut stride: i128 = 0;

        if let Some(split) = prog.frame_split {
            let ap = ArithOracle::prove_slice_partition(split.base, split.len, split.mid)?;
            arith_proof = Some(ap);
            let end = split.base.checked_add(split.len).ok_or(ArithError::ArithmeticOverflow)?;
            let split_at =
                split.base.checked_add(split.mid).ok_or(ArithError::ArithmeticOverflow)?;
            solver.alloc_resource(
                split.whole,
                split.mode,
                Qty::One,
                split.scope,
                DisjointClass(split.whole.0),
                split.base,
                end,
            )?;
            solver.split_frame(
                split.whole,
                split.left,
                split.right,
                split.left_group,
                split.right_group,
                split_at,
            )?;
            stride = end.checked_add(64).ok_or(ArithError::ArithmeticOverflow)?;
        }

        for &slot in prog.boundary_slots {
            let already_split_child = prog
                .frame_split
                .is_some_and(|s| s.left == slot.res || s.right == slot.res);
            if !already_split_child {
                let lo = stride;
                let hi = stride.checked_add(64).ok_or(ArithError::ArithmeticOverflow)?;
                stride = hi;
                solver.alloc_resource(
                    slot.res,
                    slot.mode,
                    slot.qty,
                    slot.scope,
                    slot.disjoint_group,
                    lo,
                    hi,
                )?;
            }
            boundary.slots.push(slot).map_err(|_| ResourceError::CapacityExceeded)?;
            let bid = u16::try_from(boundary.slots.len()).map_err(|_| ResourceError::CapacityExceeded)?;
            qtt.bindings.push(QttBindingDecl {
                id: bid,
                qty: slot.qty,
                node: prog.fn_hash,
            }).map_err(|_| ResourceError::CapacityExceeded)?;
            if slot.qty == Qty::One {
                qtt.ops.push(QttCheckOp::Use {
                    binding: bid,
                    ctx_qty: Qty::One,
                    sink_is_runtime: true,
                }).map_err(|_| ResourceError::CapacityExceeded)?;
            } else if slot.qty == Qty::Zero {
                qtt.ops
                    .push(QttCheckOp::EraseGhost { binding: bid })
                    .map_err(|_| ResourceError::CapacityExceeded)?;
            }
        }

        let res_proof = LinearGuard::new(solver.emit_proof(&boundary)?, |p| p.drop_with(alloc));
        let goal = Fact::new1(MEM_SAFE, prog.fn_id);
        let Some(tree) = engine.extract_proof(goal)? else {
            return Err(GameError::SafetyNotDerivable);
        };
        let tree_guard = LinearGuard::new(tree, |t| t.drop_with(alloc));

        let qtt_verified = ProofKernel::verify_qtt(&qtt)?;
        let mut proof = MemSafetyProof {
            fn_hash: prog.fn_hash,
            game: SafetyGameKind::SepLogic,
            abi_boundary: boundary,
            derivation_goal: goal,
            derivation_digest: tree_guard.digest,
            resource_digest: res_proof.digest,
            arith_digest: arith_proof.as_ref().map(|a| a.digest),
            qtt_erased_ghosts: qtt_verified.erased_ghosts,
            qtt_linear_consumed: qtt_verified.linear_consumed,
            runtime_tag_bytes: 0,
            proof_digest: DefHash::ZERO,
        };
        proof.proof_digest = compute_mem_safety_digest(&proof);

        let verified = ProofKernel::certify_mem_safety(
            proof,
            &qtt,
            engine.rules(),
            base_facts.as_slice(),
            &tree_guard,
            &res_proof,
            arith_proof.as_ref(),
        )?;
        Ok(verified)
    }
}
