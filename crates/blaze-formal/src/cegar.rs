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
use core::num::NonZeroU32;

use blaze_blake3::Hasher;
use blaze_own::{Alloc, BrandedAlloc, DropWith, LinearGuard, cap::{BTreeSet, CompactVec}};
use blaze_text::{Put, Show, Writes};

use crate::error::{FormalError, ProofDigest};
use crate::octagon::{Bound, OctAssign, OctConstraint, Octagon, VarId};

const DOMAIN_CEGAR_PROOF: &str = "blaze-formal v2 cegar-safety-proof";

/// Maximum atomic predicates tracked in a single CEGAR abstraction bitmask (`u32`).
pub const MAX_CEGAR_PREDICATES: usize = core::mem::size_of::<u32>() * 8;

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
pub struct RealCounterexample {
    /// Sequence of transition indices taken from `init` to `bad`.
    pub transition_trace: CompactVec<u16>,
    /// Concrete integer assignment at the final `bad` state.
    pub final_state: CompactVec<i64>,
    /// Refinement iterations executed before finding the genuine witness.
    pub refinement_iterations: u32,
}

impl<'a> DropWith<Alloc<'a>> for RealCounterexample {
    #[inline]
    fn drop_with(self, alloc: Alloc<'a>) {
        (self.transition_trace, self.final_state).drop_with(alloc);
    }
}

/// Outcome of [`verify_cegar`].
#[blaze::linear]
pub enum CegarOutcome {
    /// System proved safe; `bad` is unreachable from `init`.
    Safe(CegarSafetyProof),
    /// Genuine concrete counterexample found and verified.
    Unsafe(RealCounterexample),
}

impl<'a> DropWith<Alloc<'a>> for CegarOutcome {
    #[inline]
    fn drop_with(self, alloc: Alloc<'a>) {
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
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
struct AbstractCube {
    pos: u32,
    neg: u32,
}

#[derive(Clone, Copy, Debug)]
struct BfsNode {
    cube: AbstractCube,
    /// One-based node index. Only the root has no parent.
    parent: Option<NonZeroU32>,
    via_transition: u16,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<BfsNode>() == 16);

/// Runs the bounded CEGAR predicate-abstraction loop on `system`.
pub fn verify_cegar(
    system: &CegarSystem<'_>,
) -> Result<CegarOutcome, CegarError> using alloc: Alloc<'_> {
    // Octagon's matrix operations require an invariant allocator brand.
    BrandedAlloc::scope(alloc, |branded| verify_branded(system, branded))
}

fn verify_branded<'id>(
    system: &CegarSystem<'_>,
    branded: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<CegarOutcome, CegarError> using alloc: Alloc<'_> {
    // Even dead transitions must be well formed. Bottom validates operands
    // without allocating a matrix or computing the transition's image.
    {
        let mut domain = Octagon::bottom(system.var_count, branded).map_err(CegarError::Domain)?;
        for (index, tr) in system.transitions.iter().enumerate() {
            if u16::try_from(index).is_err() {
                domain.drop_with(branded);
                return Err(CegarError::Domain(FormalError::SizeOverflow));
            }
            let valid = tr.guard.iter().try_for_each(|&guard| domain.add_constraint(guard))
                .and_then(|()| tr.updates.iter().try_for_each(|&op| domain.assign(op)));
            if let Err(err) = valid {
                domain.drop_with(branded);
                return Err(CegarError::Domain(err));
            }
        }
        domain.drop_with(branded);
    }
    let init_oct = LinearGuard::new(
        build_conjunction(system.var_count, system.init, branded).map_err(CegarError::Domain)?,
        move |o: Octagon<'id>| o.drop_with(branded),
    );
    let bad_oct = LinearGuard::new(
        build_conjunction(system.var_count, system.bad, branded).map_err(CegarError::Domain)?,
        move |o: Octagon<'id>| o.drop_with(branded),
    );

    if system.config.max_abstract_states == 0 {
        return Err(CegarError::StateLimitExceeded { limit: 0 });
    }

    // Empty initial or bad sets require no refinement.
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
        CompactVec::new(),
        move |v: CompactVec<OctConstraint>| v.drop_with(alloc),
    );

    let mut iteration = 0u32;
    loop {
        // 1. Abstract BFS over reachable predicate cubes.
        let mut nodes = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<BfsNode>| v.drop_with(alloc),
        );
        let mut seen = LinearGuard::new(
            BTreeSet::new(),
            move |set: BTreeSet<AbstractCube>| set.drop_with(alloc),
        );
        let init_cube = abstract_cube(&init_oct, preds.as_slice()).map_err(CegarError::Domain)?;
        seen.try_insert(init_cube)
            .map_err(|_| CegarError::Domain(FormalError::AllocFailure))?;
        nodes
            .try_push(
                BfsNode { cube: init_cube, parent: None, via_transition: 0 },
            )
            .map_err(|_| CegarError::Domain(FormalError::AllocFailure))?;

        let mut cursor = 0usize;
        // FIFO discovery appends the next depth after the entire current layer.
        let mut layer_end = nodes.len();
        let mut depth = 0u32;
        let mut bad_node_idx: Option<usize> = None;
        let mut truncated_limit: Option<CegarError> = None;

        while cursor < nodes.len() {
            if cursor == layer_end {
                layer_end = nodes.len();
                depth = depth.checked_add(1).ok_or(CegarError::Domain(FormalError::SizeOverflow))?;
            }
            let cur_node = *nodes.as_slice().get(cursor)
                .ok_or(CegarError::Domain(FormalError::SizeOverflow))?;
            let cur_oct = LinearGuard::new(
                concretize_cube(system.var_count, cur_node.cube, preds.as_slice(), branded)
                    .map_err(CegarError::Domain)?,
                move |o: Octagon<'id>| o.drop_with(branded),
            );
            if !cur_oct.is_bottom() {
                let bad_hit = cur_oct.meet(&bad_oct, branded).map_err(CegarError::Domain)?;
                let reached_bad = !bad_hit.is_bottom();
                bad_hit.drop_with(branded);
                if reached_bad {
                    bad_node_idx = Some(cursor);
                    break;
                }

                // The boundary still has to be inductive. Only an already
                // discovered successor can be discharged without another node.
                for (t_idx, tr) in system.transitions.iter().enumerate() {
                    let post = apply_transition(&cur_oct, tr, branded).map_err(CegarError::Domain)?;
                    if post.is_bottom() {
                        post.drop_with(branded);
                        continue;
                    }
                    let successor = abstract_cube(&post, preds.as_slice());
                    post.drop_with(branded);
                    let next_cube = successor.map_err(CegarError::Domain)?;
                    if !seen.contains(&next_cube) {
                        if depth >= system.config.max_trace_len {
                            if truncated_limit.is_none() {
                                truncated_limit = Some(CegarError::Domain(
                                    FormalError::LimitExceeded {
                                        limit: system.config.max_trace_len,
                                    },
                                ));
                            }
                            continue;
                        }
                        if u32::try_from(nodes.len())
                            .map_err(|_| CegarError::Domain(FormalError::SizeOverflow))?
                            >= system.config.max_abstract_states
                        {
                            if truncated_limit.is_none() {
                                truncated_limit = Some(CegarError::StateLimitExceeded {
                                    limit: system.config.max_abstract_states,
                                });
                            }
                            continue;
                        }
                        let parent_id = u32::try_from(cursor)
                            .map_err(|_| CegarError::Domain(FormalError::SizeOverflow))?
                            .checked_add(1)
                            .and_then(NonZeroU32::new)
                            .ok_or(CegarError::Domain(FormalError::SizeOverflow))?;
                        let tr_id = u16::try_from(t_idx)
                            .map_err(|_| CegarError::Domain(FormalError::SizeOverflow))?;
                        seen.try_insert(next_cube)
                            .map_err(|_| CegarError::Domain(FormalError::AllocFailure))?;
                        nodes.try_push(BfsNode {
                            cube: next_cube,
                            parent: Some(parent_id),
                            via_transition: tr_id,
                        }).map_err(|_| CegarError::Domain(FormalError::AllocFailure))?;
                    }
                }
            }
            cursor = cursor.strict_add(1);
        }

        // 2. If no abstract state reached `bad`, safety is proved only when exploration was complete!
        let Some(hit_idx) = bad_node_idx else {
            if let Some(limit_err) = truncated_limit {
                return Err(limit_err);
            }
            let explored = u32::try_from(nodes.len())
                .map_err(|_| CegarError::Domain(FormalError::SizeOverflow))?;
            let predicates_used = u16::try_from(preds.len())
                .map_err(|_| CegarError::Domain(FormalError::SizeOverflow))?;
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
            CompactVec::new(),
            move |v: CompactVec<u16>| v.drop_with(alloc),
        );
        let mut walk = hit_idx;
        loop {
            let node = nodes.as_slice().get(walk)
                .ok_or(CegarError::Domain(FormalError::SizeOverflow))?;
            match node.parent {
                Some(p) => {
                    trace
                        .try_push(node.via_transition)
                        .map_err(|_| CegarError::Domain(FormalError::AllocFailure))?;
                    walk = usize::try_from(p.get().strict_sub(1))
                        .map_err(|_| CegarError::Domain(FormalError::SizeOverflow))?;
                }
                None => break,
            }
        }
        trace.reverse();

        // 4. Concrete symbolic simulation along `trace` to decide genuine vs spurious.
        let mut concrete_oct = LinearGuard::new(
            init_oct.clone_in(branded).map_err(CegarError::Domain)?,
            move |o: Octagon<'id>| o.drop_with(branded),
        );
        let mut failed_guard: Option<&[OctConstraint]> = None;
        for &tr_id in trace.as_slice() {
            let Some(tr) = system.transitions.get(usize::from(tr_id)) else {
                return Err(CegarError::Domain(FormalError::SizeOverflow));
            };
            let next_oct = apply_transition(&concrete_oct, tr, branded).map_err(CegarError::Domain)?;
            if next_oct.is_bottom() {
                next_oct.drop_with(branded);
                failed_guard = Some(tr.guard);
                break;
            }
            let old = blaze_own::replace_linear(&mut *concrete_oct, next_oct);
            old.drop_with(branded);
        }

        if failed_guard.is_none() {
            let final_bad = LinearGuard::new(
                concrete_oct.meet(&bad_oct, branded).map_err(CegarError::Domain)?,
                move |o: Octagon<'id>| o.drop_with(branded),
            );
            if !final_bad.is_bottom() {
                // Guard intersection, signed copies with offsets, and projection
                // (havoc) are exact on tightly closed integer octagons. Thus every
                // point in the final meet has a predecessor along the whole path.
                // Failure to encode one in i64 does not make the trace spurious.
                let witness = final_bad.sample_point(branded).map_err(CegarError::Domain)?
                    .ok_or(CegarError::Domain(FormalError::SizeOverflow))?;
                return Ok(CegarOutcome::Unsafe(RealCounterexample {
                    transition_trace: LinearGuard::dismiss(trace),
                    final_state: witness,
                    refinement_iterations: iteration,
                }));
            }
        }

        // A genuine witness survives truncation, but a spurious one cannot
        // reset the exhausted frontier budget by starting another iteration.
        if let Some(limit_err) = truncated_limit {
            return Err(limit_err);
        }

        // 5. Spurious counterexample -> Craig-style interpolant extraction & refinement!
        if iteration >= system.config.max_refinements {
            return Err(CegarError::RefinementLimitExceeded { iterations: iteration });
        }

        let failing_constraints = failed_guard.unwrap_or(system.bad);

        let added = discover_interpolants(
            &concrete_oct,
            failing_constraints,
            system.init,
            &mut preds,
            branded,
        )?;
        if added == 0 {
            return Err(CegarError::RefinementStalled);
        }

        iteration = iteration.strict_add(1);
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
    let mut next = state.clone_in(alloc)?;
    for &g in tr.guard {
        if let Err(err) = next.add_constraint(g) {
            next.drop_with(alloc);
            return Err(err);
        }
    }
    next.close();
    if next.is_bottom() {
        return Ok(next);
    }
    for &u in tr.updates {
        if let Err(err) = next.assign(u) {
            next.drop_with(alloc);
            return Err(err);
        }
        if next.is_bottom() {
            break;
        }
    }
    Ok(next)
}

fn abstract_cube(oct: &Octagon<'_>, preds: &[OctConstraint]) -> Result<AbstractCube, FormalError> {
    let mut pos = 0u32;
    let mut neg = 0u32;
    if preds.len() > MAX_CEGAR_PREDICATES {
        return Err(FormalError::LimitExceeded { limit: u32::BITS });
    }
    for (shift, &p) in (0..u32::BITS).zip(preds) {
        let bit = 1u32.strict_shl(shift);
        if oct.entails(p)? {
            pos |= bit;
        } else if let Some(np) = p.negate() {
            if oct.entails(np)? {
                neg |= bit;
            }
        }
    }
    Ok(AbstractCube { pos, neg })
}

fn concretize_cube<'id, A: Allocator>(
    var_count: u16,
    cube: AbstractCube,
    preds: &[OctConstraint],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<Octagon<'id>, FormalError> {
    let mut oct = Octagon::top(var_count, alloc)?;
    if preds.len() > MAX_CEGAR_PREDICATES {
        oct.drop_with(alloc);
        return Err(FormalError::LimitExceeded { limit: u32::BITS });
    }
    for (shift, &p) in (0..u32::BITS).zip(preds) {
        let bit = 1u32.strict_shl(shift);
        let constraint = if (cube.pos & bit) != 0 {
            p
        } else if (cube.neg & bit) != 0 {
            let Some(negated) = p.negate() else {
                oct.drop_with(alloc);
                return Err(FormalError::SizeOverflow);
            };
            negated
        } else {
            continue;
        };
        if let Err(err) = oct.add_constraint(constraint) {
            oct.drop_with(alloc);
            return Err(err);
        }
    }
    oct.close();
    Ok(oct)
}

/// Craig-style relational interpolant discovery: extracts atomic Octagon inequalities entailed by
/// `strong_oct` that conflict with `failing_target`, falling back to decomposing `failing_target`
/// and `init` constraints so every spurious counterexample yields strictly sharper predicates.
fn discover_interpolants<'id, A: Allocator>(
    strong_oct: &Octagon<'id>,
    failing_target: &[OctConstraint],
    init_constraints: &[OctConstraint],
    preds: &mut CompactVec<OctConstraint>,
    branded: &BrandedAlloc<'id, A>,
) -> Result<u32, CegarError> using alloc: Alloc<'_> {
    let mut added = 0u32;

    // 1. Check negations of failing target constraints that are directly entailed by `strong_oct`
    //    (tightest Craig interpolants: immediately refute the spurious transition/bad state!).
    for &fc in failing_target {
        if added > 0 && preds.len() >= MAX_CEGAR_PREDICATES {
            break;
        }
        if let Some(neg) = fc.negate() {
            if strong_oct.entails(neg).map_err(CegarError::Domain)?
                && add_unique_pred(preds, neg)?
            {
                added = added.saturating_add(1);
            }
        }
    }
    if added > 0 {
        return Ok(added);
    }
    // 2. Extract tight DBM inequalities directly from `strong_oct` that contradict `failing_target`.
    let target_oct = LinearGuard::new(
        build_conjunction(strong_oct.var_count(), failing_target, branded)
            .map_err(CegarError::Domain)?,
        move |o: Octagon<'id>| o.drop_with(branded),
    );
    let n = strong_oct.var_count();
    for i in 0..n {
        let vi = VarId(i);
        let (lo, hi) = strong_oct.interval(vi).map_err(CegarError::Domain)?;
        if let Some(u) = hi {
            let cand = OctConstraint::Upper { var: vi, bound: u };
            if conflicts_with(&target_oct, cand)? && add_unique_pred(preds, cand)? {
                return Ok(1);
            }
        }
        if let Some(l) = lo {
            let cand = OctConstraint::Lower { var: vi, bound: l };
            if conflicts_with(&target_oct, cand)? && add_unique_pred(preds, cand)? {
                return Ok(1);
            }
        }
        for j in (i..n).skip(1) {
            let vj = VarId(j);
            if let Bound::Finite(d) = strong_oct.entry(vj.pos_idx(), vi.pos_idx()) {
                let cand = OctConstraint::Diff { lhs: vi, rhs: vj, bound: d };
                if conflicts_with(&target_oct, cand)? && add_unique_pred(preds, cand)? {
                    return Ok(1);
                }
            }
            if let Bound::Finite(d) = strong_oct.entry(vi.pos_idx(), vj.pos_idx()) {
                let cand = OctConstraint::Diff { lhs: vj, rhs: vi, bound: d };
                if conflicts_with(&target_oct, cand)? && add_unique_pred(preds, cand)? {
                    return Ok(1);
                }
            }
            if let Bound::Finite(d) = strong_oct.entry(vj.neg_idx(), vi.pos_idx()) {
                let cand = OctConstraint::SumUpper { lhs: vi, rhs: vj, bound: d };
                if conflicts_with(&target_oct, cand)? && add_unique_pred(preds, cand)? {
                    return Ok(1);
                }
            }
            if let Bound::Finite(d) = strong_oct.entry(vj.pos_idx(), vi.neg_idx()) {
                let cand = OctConstraint::SumLower { lhs: vi, rhs: vj, bound: d };
                if conflicts_with(&target_oct, cand)? && add_unique_pred(preds, cand)? {
                    return Ok(1);
                }
            }
        }
    }
    // 3. Try conjunctions from the target and initial conditions.
    for &fc in failing_target {
        added = added.saturating_add(add_decomposed_pred(preds, fc)?);
    }
    if added > 0 {
        return Ok(added);
    }
    for &ic in init_constraints {
        added = added.saturating_add(add_decomposed_pred(preds, ic)?);
    }
    Ok(added)
}

// A closed target conflicts with a single atom exactly when it entails
// its complement. Avoid cloning and closing a DBM for each of O(n²) atoms.
fn conflicts_with(target: &Octagon<'_>, cand: OctConstraint) -> Result<bool, CegarError> {
    if let Some(neg) = cand.negate() {
        return target.entails(neg).map_err(CegarError::Domain);
    }
    // Extreme unary endpoints have no i64 complement.
    match cand {
        OctConstraint::Upper { var, bound } => {
            Ok(target.raw(var.pos_idx(), var.neg_idx()) < i128::from(bound).strict_mul(-2))
        }
        OctConstraint::Lower { var, bound } => {
            Ok(target.raw(var.neg_idx(), var.pos_idx()) < i128::from(bound).strict_mul(2))
        }
        OctConstraint::Diff { .. } | OctConstraint::SumLower { .. }
        | OctConstraint::SumUpper { .. } | OctConstraint::EqOffset { .. }
        | OctConstraint::EqConst { .. } => Err(CegarError::Domain(FormalError::SizeOverflow)),
    }
}

fn add_decomposed_pred(
    preds: &mut CompactVec<OctConstraint>,
    c: OctConstraint,
) -> Result<u32, CegarError> using alloc: Alloc<'_> {
    let mut count = 0u32;
    match c {
        OctConstraint::EqConst { var, value } => {
            if add_unique_pred(preds, OctConstraint::Upper { var, bound: value })? {
                count = count.saturating_add(1);
            }
            if add_unique_pred(preds, OctConstraint::Lower { var, bound: value })? {
                count = count.saturating_add(1);
            }
        }
        OctConstraint::EqOffset { lhs, rhs, offset } => {
            if add_unique_pred(preds, OctConstraint::Diff { lhs, rhs, bound: offset })? {
                count = count.saturating_add(1);
            }
            if let Some(neg) = offset.checked_neg() {
                if add_unique_pred(
                    preds,
                    OctConstraint::Diff { lhs: rhs, rhs: lhs, bound: neg },
                )? {
                    count = count.saturating_add(1);
                }
            } else if add_unique_pred(preds, c)? {
                count = count.saturating_add(1);
            }
        }
        OctConstraint::Upper { .. } | OctConstraint::Lower { .. }
        | OctConstraint::Diff { .. } | OctConstraint::SumLower { .. }
        | OctConstraint::SumUpper { .. } => {
            if add_unique_pred(preds, c)? {
                count = count.saturating_add(1);
            }
        }
    }
    Ok(count)
}

fn add_unique_pred(
    preds: &mut CompactVec<OctConstraint>,
    cand: OctConstraint,
) -> Result<bool, CegarError> using alloc: Alloc<'_> {
    if preds.as_slice().contains(&cand) {
        return Ok(false);
    }
    if let Some(neg) = cand.negate() {
        if preds.as_slice().contains(&neg) {
            return Ok(false);
        }
    }
    if preds.len() >= MAX_CEGAR_PREDICATES {
        return Err(CegarError::PredicateLimitExceeded);
    }
    preds
        .try_push(cand)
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
    h.update(&system.config.max_refinements.to_le_bytes());
    h.update(&system.config.max_abstract_states.to_le_bytes());
    h.update(&system.config.max_trace_len.to_le_bytes());
    hash_constraints(&mut h, system.init);
    hash_constraints(&mut h, system.bad);
    h.update(&u64::try_from(system.transitions.len()).unwrap_or(u64::MAX).to_le_bytes());
    for tr in system.transitions {
        hash_constraints(&mut h, tr.guard);
        h.update(&u64::try_from(tr.updates.len()).unwrap_or(u64::MAX).to_le_bytes());
        for &op in tr.updates {
            hash_assign(&mut h, op);
        }
    }
    h.update(&iterations.to_le_bytes());
    hash_constraints(&mut h, preds);
    ProofDigest(h.finalize())
}

fn hash_constraints(h: &mut Hasher, constraints: &[OctConstraint]) {
    h.update(&u64::try_from(constraints.len()).unwrap_or(u64::MAX).to_le_bytes());
    for &c in constraints {
        hash_constraint(h, c);
    }
}

pub(crate) fn hash_constraint(h: &mut Hasher, c: OctConstraint) {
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

pub(crate) fn hash_assign(h: &mut Hasher, a: OctAssign) {
    match a {
        OctAssign::Const { dst, value } => {
            h.update(&[0]);
            h.update(&dst.0.to_le_bytes());
            h.update(&value.to_le_bytes());
        }
        OctAssign::AddConst { dst, src, delta } => {
            h.update(&[1]);
            h.update(&dst.0.to_le_bytes());
            h.update(&src.0.to_le_bytes());
            h.update(&delta.to_le_bytes());
        }
        OctAssign::NegAddConst { dst, src, delta } => {
            h.update(&[2]);
            h.update(&dst.0.to_le_bytes());
            h.update(&src.0.to_le_bytes());
            h.update(&delta.to_le_bytes());
        }
        OctAssign::Unknown { dst } => {
            h.update(&[3]);
            h.update(&dst.0.to_le_bytes());
        }
    }
}
