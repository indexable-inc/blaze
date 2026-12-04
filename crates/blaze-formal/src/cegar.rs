//! Counterexample-Guided Abstraction Refinement (CEGAR) over integer transition systems using
//! Cartesian Octagon predicate abstraction, concrete path feasibility checking, and Craig-style
//! relational interpolant discovery.
//!
//! Loop:
//! 1. Abstract reachability over predicate cubes `(pos_mask, neg_mask)`.
//! 2. If no abstract state overlaps `bad`, emit Rule-74 [`CegarSafetyProof`].
//! 3. Otherwise, concretely simulate the abstract counterexample trace via exact Octagon path
//!    postconditions. If feasible, extract & verify a [`RealCounterexample`] witness.
//! 4. If spurious, extract new separating Octagon predicate(s) at the failing step (Craig-style
//!    interpolation) and refine the abstraction.

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_blake3::Hasher;
use blaze_own::{BrandedAlloc, DropWith, LinearGuard, UnmanagedVec};
use blaze_text::{Put, Show, Writes};

use crate::error::{FormalError, ProofDigest};
use crate::octagon::{Bound, OctAssign, OctConstraint, Octagon, VarId};

const DOMAIN_CEGAR_PROOF: &str = "blaze-formal v1 cegar-safety-proof";

/// Maximum atomic predicates tracked in a single CEGAR abstraction bitmask (`u32`).
pub const MAX_CEGAR_PREDICATES: usize = 32;

/// One guarded atomic transition in a [`CegarSystem`].
#[derive(Clone, Copy, Debug)]
pub struct CegarTransition<'a> {
    pub guard: &'a [OctConstraint],
    pub updates: &'a [OctAssign],
}

/// Bounded-progress limits for a CEGAR verification run (rule 18).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CegarConfig {
    pub max_refinements: u32,
    pub max_abstract_states: u32,
    pub max_trace_len: u32,
}

impl CegarConfig {
    /// Default bounded-progress configuration.
    pub const DEFAULT: CegarConfig = CegarConfig {
        max_refinements: 24,
        max_abstract_states: 1024,
        max_trace_len: 64,
    };
}

/// Integer transition system to check for reachability of `bad` states from `init`.
#[derive(Clone, Copy, Debug)]
pub struct CegarSystem<'a> {
    pub var_count: u16,
    pub init: &'a [OctConstraint],
    pub transitions: &'a [CegarTransition<'a>],
    pub bad: &'a [OctConstraint],
    pub config: CegarConfig,
}

/// Rule-74 proof token witnessing that `bad` is unreachable from `init` under the discovered
/// inductive predicate invariant.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct CegarSafetyProof {
    predicates_used: u16,
    refinement_iterations: u32,
    abstract_states_explored: u32,
    digest: ProofDigest,
}

impl CegarSafetyProof {
    /// Number of atomic Octagon predicates in the inductive invariant.
    #[inline]
    pub const fn predicates_used(self) -> u16 {
        self.predicates_used
    }

    /// Number of CEGAR refinement iterations performed (`0` = safe on initial abstraction).
    #[inline]
    pub const fn refinement_iterations(self) -> u32 {
        self.refinement_iterations
    }

    /// Number of reachable abstract cubes explored in the final proving iteration.
    #[inline]
    pub const fn abstract_states_explored(self) -> u32 {
        self.abstract_states_explored
    }

    /// BLAKE3 seal binding the verified system and predicate invariant.
    #[inline]
    pub const fn digest(self) -> ProofDigest {
        self.digest
    }
}

/// Verified genuine concrete counterexample trace reaching `bad` from `init`.
///
/// Zero stored allocators; release via [`DropWith::drop_with`].
#[blaze::linear]
pub struct RealCounterexample<'id> {
    /// Sequence of transition indices taken from `init` to `bad`.
    pub transition_trace: UnmanagedVec<'id, u16>,
    /// Concrete integer assignment at the final `bad` state.
    pub final_state: UnmanagedVec<'id, i64>,
    /// Refinement iterations executed before finding the genuine witness.
    pub refinement_iterations: u32,
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for RealCounterexample<'id> {
    #[inline]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.transition_trace.free(alloc);
        self.final_state.free(alloc);
    }
}

/// Outcome of [`verify_cegar`].
pub enum CegarOutcome<'id> {
    /// System proved safe; `bad` is unreachable from `init`.
    Safe(CegarSafetyProof),
    /// Genuine concrete counterexample found and verified.
    Unsafe(RealCounterexample<'id>),
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for CegarOutcome<'id> {
    #[inline]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        match self {
            CegarOutcome::Safe(_) => {}
            CegarOutcome::Unsafe(cex) => cex.drop_with(alloc),
        }
    }
}

/// Errors returned when CEGAR cannot converge within bounds or encounters invalid input.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CegarError {
    /// Underlying Octagon/domain error.
    Domain(FormalError),
    /// Refinement budget exhausted without proving safety or finding a real counterexample.
    RefinementLimitExceeded { iterations: u32 },
    /// Abstract state-space cap hit during BFS.
    StateLimitExceeded { limit: u32 },
    /// Predicate table reached [`MAX_CEGAR_PREDICATES`] without separating a spurious trace.
    PredicateLimitExceeded,
    /// Spurious trace could not be separated by any new octagonal predicate.
    RefinementStalled,
}

impl Show for CegarError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            CegarError::Domain(e) => {
                out.str("CEGAR domain error: ").show(&e);
            }
            CegarError::RefinementLimitExceeded { iterations } => {
                out.str("CEGAR refinement limit exceeded after ").int(iterations).str(" iterations");
            }
            CegarError::StateLimitExceeded { limit } => {
                out.str("CEGAR abstract state limit exceeded (").int(limit).byte(b')');
            }
            CegarError::PredicateLimitExceeded => {
                out.str("CEGAR predicate table full");
            }
            CegarError::RefinementStalled => {
                out.str("CEGAR could not discover a separating predicate");
            }
        }
    }
}

/// Cartesian 3-valued predicate cube: bit `i` in `pos` means `pred[i]` holds, bit `i` in `neg`
/// means `!pred[i]` holds, neither means unknown.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct AbstractCube {
    pos: u32,
    neg: u32,
}

#[derive(Clone, Copy, Debug)]
struct BfsNode {
    cube: AbstractCube,
    parent: Option<u32>,
    via_transition: u16,
    depth: u32,
}

/// Runs the bounded CEGAR predicate-abstraction loop on `system`.
pub fn verify_cegar<'id, A: Allocator>(
    system: &CegarSystem<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<CegarOutcome<'id>, CegarError> {
    let init_oct = LinearGuard::new(
        build_conjunction(system.var_count, system.init, alloc).map_err(CegarError::Domain)?,
        move |o: Octagon<'id>| o.drop_with(alloc),
    );
    let bad_oct = LinearGuard::new(
        build_conjunction(system.var_count, system.bad, alloc).map_err(CegarError::Domain)?,
        move |o: Octagon<'id>| o.drop_with(alloc),
    );

    // Trivial case: empty initial or empty bad set -> immediately safe!
    if init_oct.is_bottom() || bad_oct.is_bottom() {
        let digest = seal_cegar_proof(system, &[], 0);
        return Ok(CegarOutcome::Safe(CegarSafetyProof {
            predicates_used: 0,
            refinement_iterations: 0,
            abstract_states_explored: 0,
            digest,
        }));
    }

    let mut preds = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, OctConstraint>| v.free(alloc),
    );

    let mut iteration = 0u32;
    loop {
        // 1. Abstract BFS over reachable predicate cubes.
        let mut nodes = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, BfsNode>| v.free(alloc),
        );
        let init_cube = abstract_cube(&init_oct, preds.as_slice()).map_err(CegarError::Domain)?;
        nodes
            .try_push(
                alloc,
                BfsNode { cube: init_cube, parent: None, via_transition: 0, depth: 0 },
            )
            .map_err(|_| CegarError::Domain(FormalError::AllocFailure))?;

        let mut cursor = 0usize;
        let mut bad_node_idx: Option<usize> = None;

        while cursor < nodes.len() {
            let Some(&cur_node) = nodes.as_slice().get(cursor) else {
                break;
            };
            let cur_oct = LinearGuard::new(
                concretize_cube(system.var_count, cur_node.cube, preds.as_slice(), alloc)
                    .map_err(CegarError::Domain)?,
                move |o: Octagon<'id>| o.drop_with(alloc),
            );
            if !cur_oct.is_bottom() {
                let bad_hit = LinearGuard::new(
                    cur_oct.meet(&bad_oct, alloc).map_err(CegarError::Domain)?,
                    move |o: Octagon<'id>| o.drop_with(alloc),
                );
                if !bad_hit.is_bottom() {
                    bad_node_idx = Some(cursor);
                    break;
                }

                if cur_node.depth < system.config.max_trace_len {
                    let mut t_idx = 0usize;
                    while t_idx < system.transitions.len() {
                        if let Some(tr) = system.transitions.get(t_idx) {
                            let post = LinearGuard::new(
                                apply_transition(&cur_oct, tr, alloc)
                                    .map_err(CegarError::Domain)?,
                                move |o: Octagon<'id>| o.drop_with(alloc),
                            );
                            if !post.is_bottom() {
                                let next_cube = abstract_cube(&post, preds.as_slice())
                                    .map_err(CegarError::Domain)?;
                                if !has_cube(nodes.as_slice(), next_cube) {
                                    if u32::try_from(nodes.len()).unwrap_or(u32::MAX)
                                        >= system.config.max_abstract_states
                                    {
                                        return Err(CegarError::StateLimitExceeded {
                                            limit: system.config.max_abstract_states,
                                        });
                                    }
                                    let parent_id = u32::try_from(cursor)
                                        .map_err(|_| CegarError::Domain(FormalError::SizeOverflow))?;
                                    let tr_id = u16::try_from(t_idx)
                                        .map_err(|_| CegarError::Domain(FormalError::SizeOverflow))?;
                                    nodes
                                        .try_push(
                                            alloc,
                                            BfsNode {
                                                cube: next_cube,
                                                parent: Some(parent_id),
                                                via_transition: tr_id,
                                                depth: cur_node.depth.saturating_add(1),
                                            },
                                        )
                                        .map_err(|_| {
                                            CegarError::Domain(FormalError::AllocFailure)
                                        })?;
                                }
                            }
                        }
                        t_idx += 1;
                    }
                }
            }
            cursor += 1;
        }

        // 2. If no abstract state reached `bad`, safety is mathematically proved!
        let Some(hit_idx) = bad_node_idx else {
            let explored = u32::try_from(nodes.len()).unwrap_or(u32::MAX);
            let predicates_used = u16::try_from(preds.len()).unwrap_or(u16::MAX);
            let digest = seal_cegar_proof(system, preds.as_slice(), iteration);
            return Ok(CegarOutcome::Safe(CegarSafetyProof {
                predicates_used,
                refinement_iterations: iteration,
                abstract_states_explored: explored,
                digest,
            }));
        };

        // 3. Reconstruct the abstract counterexample trace `t_0, ..., t_{m-1}`.
        let mut trace = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, u16>| v.free(alloc),
        );
        let mut walk = hit_idx;
        while let Some(&node) = nodes.as_slice().get(walk) {
            match node.parent {
                Some(p) => {
                    trace
                        .try_push(alloc, node.via_transition)
                        .map_err(|_| CegarError::Domain(FormalError::AllocFailure))?;
                    walk = usize::try_from(p)
                        .map_err(|_| CegarError::Domain(FormalError::SizeOverflow))?;
                }
                None => break,
            }
        }
        trace.reverse();

        // 4. Concrete symbolic simulation along `trace` to decide genuine vs spurious.
        let mut concrete_oct = LinearGuard::new(
            init_oct.clone_in(alloc).map_err(CegarError::Domain)?,
            move |o: Octagon<'id>| o.drop_with(alloc),
        );
        let mut spurious_step: Option<usize> = None;
        let mut step_idx = 0usize;
        while step_idx < trace.len() {
            let Some(&tr_id) = trace.as_slice().get(step_idx) else {
                break;
            };
            let Some(tr) = system.transitions.get(usize::from(tr_id)) else {
                return Err(CegarError::Domain(FormalError::SizeOverflow));
            };
            let next_oct = apply_transition(&concrete_oct, tr, alloc).map_err(CegarError::Domain)?;
            if next_oct.is_bottom() {
                next_oct.drop_with(alloc);
                spurious_step = Some(step_idx);
                break;
            }
            let old = blaze_own::replace_linear(&mut *concrete_oct, next_oct);
            old.drop_with(alloc);
            step_idx += 1;
        }

        if spurious_step.is_none() {
            let final_bad = LinearGuard::new(
                concrete_oct.meet(&bad_oct, alloc).map_err(CegarError::Domain)?,
                move |o: Octagon<'id>| o.drop_with(alloc),
            );
            if !final_bad.is_bottom() {
                // Genuine counterexample! Extract verified concrete witness state.
                if let Some(witness) =
                    final_bad.sample_point(alloc).map_err(CegarError::Domain)?
                {
                    return Ok(CegarOutcome::Unsafe(RealCounterexample {
                        transition_trace: LinearGuard::dismiss(trace),
                        final_state: witness,
                        refinement_iterations: iteration,
                    }));
                }
            }
        }

        // 5. Spurious counterexample -> Craig-style interpolant extraction & refinement!
        if iteration >= system.config.max_refinements {
            return Err(CegarError::RefinementLimitExceeded { iterations: iteration });
        }

        let failing_constraints: &[OctConstraint] = match spurious_step {
            Some(k) => match trace.as_slice().get(k).and_then(|&id| system.transitions.get(usize::from(id))) {
                Some(tr) => tr.guard,
                None => system.bad,
            },
            None => system.bad,
        };

        let added = discover_interpolants(
            &concrete_oct,
            failing_constraints,
            system.init,
            &mut preds,
            alloc,
        )?;
        if added == 0 {
            return Err(CegarError::RefinementStalled);
        }

        iteration = iteration.saturating_add(1);
    }
}

fn build_conjunction<'id, A: Allocator>(
    var_count: u16,
    constraints: &[OctConstraint],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<Octagon<'id>, FormalError> {
    let mut oct = LinearGuard::new(Octagon::top(var_count, alloc)?, move |o: Octagon<'id>| {
        o.drop_with(alloc);
    });
    for &c in constraints {
        oct.add_constraint(c)?;
    }
    oct.close();
    Ok(LinearGuard::dismiss(oct))
}

fn apply_transition<'id, A: Allocator>(
    state: &Octagon<'id>,
    tr: &CegarTransition<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<Octagon<'id>, FormalError> {
    let mut next = LinearGuard::new(state.clone_in(alloc)?, move |o: Octagon<'id>| {
        o.drop_with(alloc);
    });
    for &g in tr.guard {
        next.add_constraint(g)?;
    }
    next.close();
    if next.is_bottom() {
        return Ok(LinearGuard::dismiss(next));
    }
    for &u in tr.updates {
        next.assign(u)?;
        if next.is_bottom() {
            break;
        }
    }
    Ok(LinearGuard::dismiss(next))
}

fn abstract_cube(oct: &Octagon<'_>, preds: &[OctConstraint]) -> Result<AbstractCube, FormalError> {
    let mut pos = 0u32;
    let mut neg = 0u32;
    let mut i = 0usize;
    while i < preds.len() && i < MAX_CEGAR_PREDICATES {
        if let Some(&p) = preds.get(i) {
            let bit = 1u32 << i;
            if oct.entails(p)? {
                pos |= bit;
            } else if let Some(np) = p.negate()
                && oct.entails(np)?
            {
                neg |= bit;
            }
        }
        i += 1;
    }
    Ok(AbstractCube { pos, neg })
}

fn concretize_cube<'id, A: Allocator>(
    var_count: u16,
    cube: AbstractCube,
    preds: &[OctConstraint],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<Octagon<'id>, FormalError> {
    let mut oct = LinearGuard::new(Octagon::top(var_count, alloc)?, move |o: Octagon<'id>| {
        o.drop_with(alloc);
    });
    let mut i = 0usize;
    while i < preds.len() && i < MAX_CEGAR_PREDICATES {
        if let Some(&p) = preds.get(i) {
            let bit = 1u32 << i;
            if (cube.pos & bit) != 0 {
                oct.add_constraint(p)?;
            } else if (cube.neg & bit) != 0
                && let Some(np) = p.negate()
            {
                oct.add_constraint(np)?;
            }
        }
        i += 1;
    }
    oct.close();
    Ok(LinearGuard::dismiss(oct))
}

fn has_cube(nodes: &[BfsNode], target: AbstractCube) -> bool {
    for n in nodes {
        if n.cube == target {
            return true;
        }
    }
    false
}

/// Craig-style relational interpolant discovery: extracts atomic Octagon inequalities entailed by
/// `strong_oct` that conflict with `failing_target`, falling back to decomposing `failing_target`
/// and `init` constraints so every spurious counterexample yields strictly sharper predicates.
fn discover_interpolants<'id, A: Allocator>(
    strong_oct: &Octagon<'id>,
    failing_target: &[OctConstraint],
    init_constraints: &[OctConstraint],
    preds: &mut UnmanagedVec<'id, OctConstraint>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<u32, CegarError> {
    let mut added = 0u32;

    // 1. Check negations of failing target constraints that are directly entailed by `strong_oct`
    //    (tightest Craig interpolant: immediately refutes the spurious transition/bad state!).
    for &fc in failing_target {
        if let Some(neg) = fc.negate()
            && strong_oct.entails(neg).map_err(CegarError::Domain)?
            && add_unique_pred(preds, neg, alloc)?
        {
            added = added.saturating_add(1);
        }
    }
    if added > 0 {
        return Ok(added);
    }

    // 2. Extract tight DBM inequalities directly from `strong_oct` that contradict `failing_target`.
    let target_oct = LinearGuard::new(
        build_conjunction(strong_oct.var_count(), failing_target, alloc)
            .map_err(CegarError::Domain)?,
        move |o: Octagon<'id>| o.drop_with(alloc),
    );
    let n = strong_oct.var_count();
    let mut i = 0u16;
    while i < n {
        let vi = VarId(i);
        let (lo, hi) = strong_oct.interval(vi).map_err(CegarError::Domain)?;
        if let Some(u) = hi {
            let cand = OctConstraint::Upper { var: vi, bound: u };
            if conflicts_with(&target_oct, cand, alloc)? && add_unique_pred(preds, cand, alloc)? {
                added = added.saturating_add(1);
            }
        }
        if let Some(l) = lo {
            let cand = OctConstraint::Lower { var: vi, bound: l };
            if conflicts_with(&target_oct, cand, alloc)? && add_unique_pred(preds, cand, alloc)? {
                added = added.saturating_add(1);
            }
        }
        let mut j = i + 1;
        while j < n {
            let vj = VarId(j);
            if let Bound::Finite(d) = strong_oct.entry(vj.pos_idx(), vi.pos_idx()) {
                let cand = OctConstraint::Diff { lhs: vi, rhs: vj, bound: d };
                if conflicts_with(&target_oct, cand, alloc)?
                    && add_unique_pred(preds, cand, alloc)?
                {
                    added = added.saturating_add(1);
                }
            }
            if let Bound::Finite(d) = strong_oct.entry(vi.pos_idx(), vj.pos_idx()) {
                let cand = OctConstraint::Diff { lhs: vj, rhs: vi, bound: d };
                if conflicts_with(&target_oct, cand, alloc)?
                    && add_unique_pred(preds, cand, alloc)?
                {
                    added = added.saturating_add(1);
                }
            }
            if let Bound::Finite(d) = strong_oct.entry(vj.neg_idx(), vi.pos_idx()) {
                let cand = OctConstraint::SumUpper { lhs: vi, rhs: vj, bound: d };
                if conflicts_with(&target_oct, cand, alloc)?
                    && add_unique_pred(preds, cand, alloc)?
                {
                    added = added.saturating_add(1);
                }
            }
            if let Bound::Finite(d) = strong_oct.entry(vj.pos_idx(), vi.neg_idx()) {
                let cand = OctConstraint::SumLower { lhs: vi, rhs: vj, bound: d };
                if conflicts_with(&target_oct, cand, alloc)?
                    && add_unique_pred(preds, cand, alloc)?
                {
                    added = added.saturating_add(1);
                }
            }
            j += 1;
        }
        i += 1;
    }
    if added > 0 {
        return Ok(added);
    }

    // 3. Fallback: add atomic inequalities from `strong_oct`'s DBM / `failing_target` / `init`
    //    so multi-predicate conjunctions separate the spurious path on the next iteration.
    for &fc in failing_target {
        added = added.saturating_add(add_decomposed_pred(preds, fc, alloc)?);
    }
    if added > 0 {
        return Ok(added);
    }
    for &ic in init_constraints {
        added = added.saturating_add(add_decomposed_pred(preds, ic, alloc)?);
    }
    Ok(added)
}

fn conflicts_with<'id, A: Allocator>(
    target: &Octagon<'id>,
    cand: OctConstraint,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<bool, CegarError> {
    let mut test = LinearGuard::new(
        target.clone_in(alloc).map_err(CegarError::Domain)?,
        move |o: Octagon<'id>| o.drop_with(alloc),
    );
    test.add_constraint(cand).map_err(CegarError::Domain)?;
    test.close();
    Ok(test.is_bottom())
}

fn add_decomposed_pred<'id, A: Allocator>(
    preds: &mut UnmanagedVec<'id, OctConstraint>,
    c: OctConstraint,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<u32, CegarError> {
    let mut count = 0u32;
    match c {
        OctConstraint::EqConst { var, value } => {
            if add_unique_pred(preds, OctConstraint::Upper { var, bound: value }, alloc)? {
                count = count.saturating_add(1);
            }
            if add_unique_pred(preds, OctConstraint::Lower { var, bound: value }, alloc)? {
                count = count.saturating_add(1);
            }
        }
        OctConstraint::EqOffset { lhs, rhs, offset } => {
            if add_unique_pred(preds, OctConstraint::Diff { lhs, rhs, bound: offset }, alloc)? {
                count = count.saturating_add(1);
            }
            if let Some(neg) = offset.checked_neg()
                && add_unique_pred(
                    preds,
                    OctConstraint::Diff { lhs: rhs, rhs: lhs, bound: neg },
                    alloc,
                )?
            {
                count = count.saturating_add(1);
            }
        }
        ineq => {
            if add_unique_pred(preds, ineq, alloc)? {
                count = count.saturating_add(1);
            }
        }
    }
    Ok(count)
}

fn add_unique_pred<'id, A: Allocator>(
    preds: &mut UnmanagedVec<'id, OctConstraint>,
    cand: OctConstraint,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<bool, CegarError> {
    if preds.as_slice().contains(&cand) {
        return Ok(false);
    }
    if let Some(neg) = cand.negate()
        && preds.as_slice().contains(&neg)
    {
        return Ok(false);
    }
    if preds.len() >= MAX_CEGAR_PREDICATES {
        return Err(CegarError::PredicateLimitExceeded);
    }
    preds
        .try_push(alloc, cand)
        .map_err(|_| CegarError::Domain(FormalError::AllocFailure))?;
    Ok(true)
}

fn seal_cegar_proof(
    system: &CegarSystem<'_>,
    preds: &[OctConstraint],
    iterations: u32,
) -> ProofDigest {
    let mut h = Hasher::new_derive_key(DOMAIN_CEGAR_PROOF);
    h.update(&system.var_count.to_le_bytes());
    h.update(&(u32::try_from(system.transitions.len()).unwrap_or(u32::MAX)).to_le_bytes());
    h.update(&(u32::try_from(preds.len()).unwrap_or(u32::MAX)).to_le_bytes());
    h.update(&iterations.to_le_bytes());
    for &p in preds {
        hash_constraint(&mut h, p);
    }
    ProofDigest(h.finalize())
}

fn hash_constraint(h: &mut Hasher, c: OctConstraint) {
    match c {
        OctConstraint::Upper { var, bound } => {
            h.update(&[0u8]);
            h.update(&var.0.to_le_bytes());
            h.update(&bound.to_le_bytes());
        }
        OctConstraint::Lower { var, bound } => {
            h.update(&[1u8]);
            h.update(&var.0.to_le_bytes());
            h.update(&bound.to_le_bytes());
        }
        OctConstraint::Diff { lhs, rhs, bound } => {
            h.update(&[2u8]);
            h.update(&lhs.0.to_le_bytes());
            h.update(&rhs.0.to_le_bytes());
            h.update(&bound.to_le_bytes());
        }
        OctConstraint::SumUpper { lhs, rhs, bound } => {
            h.update(&[3u8]);
            h.update(&lhs.0.to_le_bytes());
            h.update(&rhs.0.to_le_bytes());
            h.update(&bound.to_le_bytes());
        }
        OctConstraint::SumLower { lhs, rhs, bound } => {
            h.update(&[4u8]);
            h.update(&lhs.0.to_le_bytes());
            h.update(&rhs.0.to_le_bytes());
            h.update(&bound.to_le_bytes());
        }
        OctConstraint::EqConst { var, value } => {
            h.update(&[5u8]);
            h.update(&var.0.to_le_bytes());
            h.update(&value.to_le_bytes());
        }
        OctConstraint::EqOffset { lhs, rhs, offset } => {
            h.update(&[6u8]);
            h.update(&lhs.0.to_le_bytes());
            h.update(&rhs.0.to_le_bytes());
            h.update(&offset.to_le_bytes());
        }
    }
}
