//! Namjoshi / Well-Founded Stuttering Simulation checker (`#[blaze::refines]`) and Rule-74
//! [`StutteringRefinementProof`].
//!
//! Decides whether an optimized implementation transition system `impl_lts` (e.g., a vectorized or
//! batched fast path) is a well-founded stuttering refinement of a scalar reference specification
//! `spec_lts`:
//!
//! - Preserves observable state labels (`label(s) == label(t)`).
//! - Covers every initial implementation state (`forall s0 in Init_impl, exists t0 in Init_spec`).
//! - Matches every implementation step `s -> s'` by either:
//!   1. a nonempty spec path whose proper prefix stays related to `s`, OR
//!   2. a strictly well-founded internal implementation stuttering step (`rank(s', t) < rank(s, t)`),
//!      refusing silent divergence / livelock!
//!
//! Returns either a BLAKE3-sealed [`StutteringRefinementProof`] or a minimal distinguishing
//! [`StutterCounterexample`].

#![blaze::sans_io]

use core::num::NonZeroU32;

use blaze_blake3::Hasher;
use blaze_own::{Alloc, DropWith, LinearGuard, cap::CompactVec};
use blaze_text::{Put, Show, Writes};

use crate::error::{FormalError, ProofDigest, alloc_vec};

const DOMAIN_STUTTER_PROOF: &str = "blaze-formal v2 stuttering-refinement-proof";

/// State identifier inside a finite-state [`Lts`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct StateId(pub u16);

/// Observable label / externally visible state output.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct ObsLabel(pub u32);

/// Finite-state Labeled Transition System borrowed with zero stored allocators.
#[derive(Clone, Copy, Debug)]
pub struct Lts<'a> {
    /// Total number of states `StateId(0)..StateId(state_count)`.
    pub state_count: u16,
    /// Nonempty initial state set.
    pub initial: &'a [StateId],
    /// Observable label of each state (must have length `state_count`).
    pub labels: &'a [ObsLabel],
    /// Directed transitions `(src, dst)`.
    pub edges: &'a [(StateId, StateId)],
}

/// Rule-74 proof token witnessing that `impl_lts` is a well-founded stuttering simulation of
/// `spec_lts`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct StutteringRefinementProof {
    relation_size: u32,
    max_stutter_rank: u32,
    digest: ProofDigest,
}

impl StutteringRefinementProof {
    /// Number of state pairs `(s, t)` in the greatest well-founded stuttering simulation.
    #[inline]
    pub const fn relation_size(self) -> u32 {
        self.relation_size
    }

    /// Maximum finite internal implementation stuttering rank witnessed across matched states.
    #[inline]
    pub const fn max_stutter_rank(self) -> u32 {
        self.max_stutter_rank
    }

    /// BLAKE3 seal binding both transition systems to the refinement proof.
    #[inline]
    pub const fn digest(self) -> ProofDigest {
        self.digest
    }
}

/// Why a candidate implementation state failed to be simulated by the specification.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StutterRefusalReason {
    /// No initial specification state shares the observable label of `impl_state`.
    NoMatchingInitialLabel,
    /// Implementation can diverge silently or take a transition with no matching spec path.
    UnmatchedTransitionOrDivergence,
}

/// Minimal distinguishing counterexample when `impl_lts` does NOT stutter-refine `spec_lts`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StutterCounterexample {
    /// Initial implementation state that no initial specification state simulates.
    pub impl_state: StateId,
    /// Observable label of `impl_state`.
    pub impl_label: ObsLabel,
    /// An unmatched successor for the first same-label initial candidate, if one exists.
    pub witness_succ: Option<StateId>,
    /// Distinguishing refusal reason.
    pub reason: StutterRefusalReason,
}

impl Show for StutterCounterexample {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("stuttering refinement failed at impl state s")
            .int(self.impl_state.0)
            .str(" (label=")
            .int(self.impl_label.0)
            .str("): ");
        match self.reason {
            StutterRefusalReason::NoMatchingInitialLabel => {
                out.str("no initial spec state has matching label");
            }
            StutterRefusalReason::UnmatchedTransitionOrDivergence => {
                out.str("unmatched transition or silent divergence");
                if let Some(succ) = self.witness_succ {
                    out.str(" via s").int(succ.0);
                }
            }
        }
    }
}

/// Outcome of [`verify_stuttering_simulation`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StutterOutcome {
    /// Refinement holds; emits Rule-74 proof token.
    Refines(StutteringRefinementProof),
    /// Refinement fails; emits minimal distinguishing counterexample.
    Refuted(StutterCounterexample),
}

/// Errors returned on malformed [`Lts`] inputs or allocation failures.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StutterError {
    Domain(FormalError),
    LabelCountMismatch { expected: u16, actual: usize },
    StateOutOfRange { state: StateId, count: u16 },
}

impl Show for StutterError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            StutterError::Domain(e) => {
                out.str("stutter domain error: ").show(&e);
            }
            StutterError::LabelCountMismatch { expected, actual } => {
                out.str("LTS label count mismatch: expected ")
                    .int(expected)
                    .str(", got ")
                    .int(actual);
            }
            StutterError::StateOutOfRange { state, count } => {
                out.str("state s").int(state.0).str(" out of range (count=").int(count).byte(b')');
            }
        }
    }
}

fn validate_lts(lts: &Lts<'_>) -> Result<(), StutterError> {
    if lts.labels.len() != usize::from(lts.state_count) {
        return Err(StutterError::LabelCountMismatch {
            expected: lts.state_count,
            actual: lts.labels.len(),
        });
    }
    if lts.initial.is_empty() {
        return Err(StutterError::Domain(FormalError::DimensionMismatch { lhs: 0, rhs: 1 }));
    }
    for &s in lts.initial {
        if s.0 >= lts.state_count {
            return Err(StutterError::StateOutOfRange { state: s, count: lts.state_count });
        }
    }
    for &(u, v) in lts.edges {
        if u.0 >= lts.state_count {
            return Err(StutterError::StateOutOfRange { state: u, count: lts.state_count });
        }
        if v.0 >= lts.state_count {
            return Err(StutterError::StateOutOfRange { state: v, count: lts.state_count });
        }
    }
    Ok(())
}

/// Decides Namjoshi well-founded stuttering simulation (`impl_lts <=_st spec_lts`) via greatest
/// fixpoint refinement paired with well-founded rank computation.
pub fn verify_stuttering_simulation(
    impl_lts: &Lts<'_>,
    spec_lts: &Lts<'_>,
) -> Result<StutterOutcome, StutterError> using alloc: Alloc<'_> {
    let mut fuel = WORK_LIMIT;
    charge(&mut fuel, impl_lts.labels.len())?;
    charge(&mut fuel, spec_lts.labels.len())?;
    charge(&mut fuel, impl_lts.initial.len())?;
    charge(&mut fuel, spec_lts.initial.len())?;
    charge(&mut fuel, impl_lts.edges.len())?;
    charge(&mut fuel, spec_lts.edges.len())?;

    validate_lts(impl_lts)?;
    validate_lts(spec_lts)?;

    let n_impl = usize::from(impl_lts.state_count);
    let n_spec = usize::from(spec_lts.state_count);
    let pairs = n_impl
        .checked_mul(n_spec)
        .ok_or(StutterError::Domain(FormalError::SizeOverflow))?;

    // Charge the product before allocation. Each strict outer round removes a pair.
    charge(&mut fuel, pairs)?;
    let mut rel = LinearGuard::new(
        alloc_vec(pairs).map_err(StutterError::Domain)?,
        move |v: CompactVec<bool>| v.drop_with(alloc),
    );
    for &left in impl_lts.labels {
        for &right in spec_lts.labels {
            rel.try_push(left == right)
                .map_err(|_| StutterError::Domain(FormalError::AllocFailure))?;
        }
    }
    let mut edges = LinearGuard::new(
        alloc_vec(spec_lts.edges.len()).map_err(StutterError::Domain)?,
        move |v: CompactVec<(StateId, StateId)>| v.drop_with(alloc),
    );
    edges.try_extend_from_slice(spec_lts.edges)
        .map_err(|_| StutterError::Domain(FormalError::AllocFailure))?;
    edges.as_mut_slice().sort_unstable();
    let mut seen = LinearGuard::new(
        CompactVec::try_from_elem(false, n_spec)
            .map_err(|_| StutterError::Domain(FormalError::AllocFailure))?,
        move |v: CompactVec<bool>| v.drop_with(alloc),
    );
    let mut queue = LinearGuard::new(
        alloc_vec(n_spec).map_err(StutterError::Domain)?,
        move |v: CompactVec<StateId>| v.drop_with(alloc),
    );
    let mut nodes = LinearGuard::new(
        CompactVec::try_from_elem(RankNode::default(), n_impl)
            .map_err(|_| StutterError::Domain(FormalError::AllocFailure))?,
        move |v: CompactVec<RankNode>| v.drop_with(alloc),
    );
    let mut dependencies = LinearGuard::new(
        alloc_vec(impl_lts.edges.len()).map_err(StutterError::Domain)?,
        move |v: CompactVec<(StateId, Option<NonZeroU32>)>| v.drop_with(alloc),
    );
    let mut ready = LinearGuard::new(
        alloc_vec(n_impl).map_err(StutterError::Domain)?,
        move |v: CompactVec<StateId>| v.drop_with(alloc),
    );

    let overflow = StutterError::Domain(FormalError::SizeOverflow);
    let max_stutter_rank = loop {
        let mut changed = false;
        let mut round_max = 0u32;
        for t in 0..n_spec {
            charge(&mut fuel, n_impl)?;
            charge(&mut fuel, impl_lts.edges.len())?;
            nodes.as_mut_slice().fill(RankNode::default());
            dependencies.clear();
            ready.clear();
            // Test each implementation edge once per column. Every unmatched edge requires
            // its destination to have a finite, strictly smaller rank at the same spec state.
            for &(src, dst) in impl_lts.edges {
                let s = usize::from(src.0);
                let d = usize::from(dst.0);
                let source = row(rel.as_slice(), s, n_spec)?;
                if *source.get(t).ok_or(overflow)?
                    && !matches_path(
                        t, edges.as_slice(), source,
                        row(rel.as_slice(), d, n_spec)?, seen.as_mut_slice(), &mut queue, &mut fuel,
                    )?
                {
                    let dst_node = nodes.as_mut_slice().get_mut(d).ok_or(overflow)?;
                    dependencies.try_push((src, dst_node.head))
                        .map_err(|_| StutterError::Domain(FormalError::AllocFailure))?;
                    let end = u32::try_from(dependencies.len()).map_err(|_| overflow)?;
                    dst_node.head = Some(NonZeroU32::new(end).ok_or(overflow)?);
                    let src_node = nodes.as_mut_slice().get_mut(s).ok_or(overflow)?;
                    src_node.pending = src_node.pending.checked_add(1).ok_or(overflow)?;
                }
            }
            for (s, node) in nodes.as_slice().iter().enumerate() {
                if node.pending == 0 && *row(rel.as_slice(), s, n_spec)?.get(t).ok_or(overflow)? {
                    let state = StateId(u16::try_from(s).map_err(|_| overflow)?);
                    ready.try_push(state).map_err(|_| StutterError::Domain(FormalError::AllocFailure))?;
                }
            }
            let mut cursor = 0usize;
            while let Some(&index) = ready.as_slice().get(cursor) {
                let &node = nodes.as_slice().get(usize::from(index.0)).ok_or(overflow)?;
                cursor = cursor.strict_add(1);
                round_max = round_max.max(node.rank);
                let mut link = node.head;
                while let Some(index) = link {
                    let index = usize::try_from(index.get().strict_sub(1)).map_err(|_| overflow)?;
                    let &(src, next) = dependencies.as_slice().get(index).ok_or(overflow)?;
                    link = next;
                    let parent = nodes.as_mut_slice().get_mut(usize::from(src.0)).ok_or(overflow)?;
                    parent.pending = parent.pending.checked_sub(1).ok_or(overflow)?;
                    // Every ranked dependency chain is simple and has at most u16::MAX nodes.
                    parent.rank = parent.rank.max(node.rank.strict_add(1));
                    if parent.pending == 0 {
                        ready.try_push(src)
                            .map_err(|_| StutterError::Domain(FormalError::AllocFailure))?;
                    }
                }
            }
            // Cycles and dependencies on absent pairs never enter the ready queue.
            for (s, node) in nodes.as_slice().iter().enumerate() {
                if node.pending != 0 {
                    let index = s.checked_mul(n_spec).and_then(|i| i.checked_add(t)).ok_or(overflow)?;
                    *rel.as_mut_slice().get_mut(index).ok_or(overflow)? = false;
                    changed = true;
                }
            }
        }
        if !changed {
            break round_max;
        }
    };

    for &s0 in impl_lts.initial {
        charge(&mut fuel, spec_lts.initial.len())?;
        let s = usize::from(s0.0);
        let &label = impl_lts.labels.get(s).ok_or(overflow)?;
        let source = row(rel.as_slice(), s, n_spec)?;
        let mut candidate = None;
        let mut covered = false;
        for &t0 in spec_lts.initial {
            let t = usize::from(t0.0);
            if *source.get(t).ok_or(overflow)? {
                covered = true;
                break;
            }
            if candidate.is_none() && *spec_lts.labels.get(t).ok_or(overflow)? == label {
                candidate = Some(t);
            }
        }
        if !covered {
            let mut witness_succ = None;
            let reason = if let Some(t) = candidate {
                for &(src, dst) in impl_lts.edges {
                    let dest = row(rel.as_slice(), usize::from(dst.0), n_spec)?;
                    if src == s0 && !*dest.get(t).ok_or(overflow)? && !matches_path(
                        t, edges.as_slice(), source,
                        dest, seen.as_mut_slice(), &mut queue, &mut fuel,
                    )? {
                        witness_succ = Some(dst);
                        break;
                    }
                }
                StutterRefusalReason::UnmatchedTransitionOrDivergence
            } else {
                StutterRefusalReason::NoMatchingInitialLabel
            };
            return Ok(StutterOutcome::Refuted(StutterCounterexample {
                impl_state: s0, impl_label: label, witness_succ, reason,
            }));
        }
    }
    let relation_size = u32::try_from(rel.as_slice().iter().filter(|&&b| b).count())
        .map_err(|_| StutterError::Domain(FormalError::SizeOverflow))?;
    let digest = seal_stutter_proof(impl_lts, spec_lts, relation_size, max_stutter_rank)?;
    Ok(StutterOutcome::Refines(StutteringRefinementProof {
        relation_size,
        max_stutter_rank,
        digest,
    }))
}

const WORK_LIMIT: u32 = 64 * 1024 * 1024;

fn charge(fuel: &mut u32, steps: usize) -> Result<(), StutterError> {
    let exhausted = StutterError::Domain(FormalError::LimitExceeded { limit: WORK_LIMIT });
    *fuel = fuel.checked_sub(u32::try_from(steps).map_err(|_| exhausted)?).ok_or(exhausted)?;
    Ok(())
}

#[derive(Clone, Copy, Default)]
struct RankNode {
    /// One-based dependency index. Each edge was charged against WORK_LIMIT.
    head: Option<NonZeroU32>,
    pending: u32,
    rank: u32,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<RankNode>() == 12);
#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<(StateId, Option<NonZeroU32>)>() == 8);

fn row(rel: &[bool], s: usize, width: usize) -> Result<&[bool], StutterError> {
    let overflow = StutterError::Domain(FormalError::SizeOverflow);
    let start = s.checked_mul(width).ok_or(overflow)?;
    let end = start.checked_add(width).ok_or(overflow)?;
    rel.get(start..end).ok_or(overflow)
}

/// The endpoint needs only to match the destination. Every intermediate state must still
/// simulate the source, including all its other choices. An empty path cannot discharge rank.
fn matches_path(
    start: usize,
    edges: &[(StateId, StateId)],
    source: &[bool],
    dest: &[bool],
    seen: &mut [bool],
    queue: &mut CompactVec<StateId>,
    fuel: &mut u32,
) -> Result<bool, StutterError> using alloc: Alloc<'_> {
    // The previous queue contains exactly the marked states, even on early success.
    charge(fuel, 1)?;
    let overflow = StutterError::Domain(FormalError::SizeOverflow);
    for &previous in queue.as_slice() {
        *seen.get_mut(usize::from(previous.0)).ok_or(overflow)? = false;
    }
    *seen.get_mut(start).ok_or(overflow)? = true;
    queue.clear();
    let first = u16::try_from(start).map_err(|_| StutterError::Domain(FormalError::SizeOverflow))?;
    queue.try_push(StateId(first)).map_err(|_| StutterError::Domain(FormalError::AllocFailure))?;
    let mut head = 0usize;
    while let Some(&cur) = queue.as_slice().get(head) {
        head = head.strict_add(1);
        let begin = edges.partition_point(|&(src, _)| src < cur);
        for &(src, next) in edges.get(begin..).ok_or(overflow)? {
            if src != cur {
                break;
            }
            charge(fuel, 1)?;
            let i = usize::from(next.0);
            if *dest.get(i).ok_or(overflow)? {
                return Ok(true);
            }
            let marked = seen.get_mut(i).ok_or(overflow)?;
            if *source.get(i).ok_or(overflow)? && !*marked {
                *marked = true;
                queue.try_push(next).map_err(|_| StutterError::Domain(FormalError::AllocFailure))?;
            }
        }
    }
    Ok(false)
}

fn seal_stutter_proof(
    impl_lts: &Lts<'_>,
    spec_lts: &Lts<'_>,
    relation_size: u32,
    max_stutter_rank: u32,
) -> Result<ProofDigest, StutterError> {
    let mut h = Hasher::new_derive_key(DOMAIN_STUTTER_PROOF);
    hash_lts(&mut h, impl_lts)?;
    hash_lts(&mut h, spec_lts)?;
    h.update(&relation_size.to_le_bytes());
    h.update(&max_stutter_rank.to_le_bytes());
    Ok(ProofDigest(h.finalize()))
}

fn hash_lts(h: &mut Hasher, lts: &Lts<'_>) -> Result<(), StutterError> {
    let overflow = StutterError::Domain(FormalError::SizeOverflow);
    h.update(&lts.state_count.to_le_bytes());
    h.update(&(u64::try_from(lts.initial.len()).map_err(|_| overflow)?).to_le_bytes());
    for &s in lts.initial {
        h.update(&s.0.to_le_bytes());
    }
    for &l in lts.labels {
        h.update(&l.0.to_le_bytes());
    }
    h.update(&(u64::try_from(lts.edges.len()).map_err(|_| overflow)?).to_le_bytes());
    for &(u, v) in lts.edges {
        h.update(&u.0.to_le_bytes());
        h.update(&v.0.to_le_bytes());
    }
    Ok(())
}
