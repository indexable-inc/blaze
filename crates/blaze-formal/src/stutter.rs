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
//!   1. a direct or `k`-step stuttering catch-up path in `spec_lts`, OR
//!   2. a strictly well-founded internal implementation stuttering step (`rank(s', t) < rank(s, t)`),
//!      refusing silent divergence / livelock!
//!
//! Returns either a BLAKE3-sealed [`StutteringRefinementProof`] or a minimal distinguishing
//! [`StutterCounterexample`].

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_blake3::Hasher;
use blaze_own::{BrandedAlloc, LinearGuard, UnmanagedVec};
use blaze_text::{Put, Show, Writes};

use crate::error::{FormalError, ProofDigest, alloc_vec};

const DOMAIN_STUTTER_PROOF: &str = "blaze-formal v1 stuttering-refinement-proof";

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
    /// Initial state set.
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
    /// First outgoing successor of `impl_state` (if any) involved in the mismatch.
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
pub fn verify_stuttering_simulation<'id, A: Allocator>(
    impl_lts: &Lts<'_>,
    spec_lts: &Lts<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<StutterOutcome, StutterError> {
    validate_lts(impl_lts)?;
    validate_lts(spec_lts)?;

    let n_impl = usize::from(impl_lts.state_count);
    let n_spec = usize::from(spec_lts.state_count);
    let pairs = n_impl
        .checked_mul(n_spec)
        .ok_or(StutterError::Domain(FormalError::SizeOverflow))?;

    // 1. Initialize greatest candidate relation `rel[s * n_spec + t] = (label(s) == label(t))`.
    let mut rel = LinearGuard::new(
        alloc_vec(alloc, pairs).map_err(StutterError::Domain)?,
        move |v: UnmanagedVec<'id, bool>| v.free(alloc),
    );
    let mut s = 0usize;
    while s < n_impl {
        let l_s = impl_lts.labels.get(s).copied().unwrap_or_default();
        let mut t = 0usize;
        while t < n_spec {
            let l_t = spec_lts.labels.get(t).copied().unwrap_or_default();
            rel.try_push(alloc, l_s == l_t)
                .map_err(|_| StutterError::Domain(FormalError::AllocFailure))?;
            t += 1;
        }
        s += 1;
    }

    // Scratch buffers reused across fixpoint iterations (zero per-iteration allocations).
    let mut catchup = LinearGuard::new(
        alloc_vec(alloc, n_spec).map_err(StutterError::Domain)?,
        move |v: UnmanagedVec<'id, bool>| v.free(alloc),
    );
    let mut queue = LinearGuard::new(
        alloc_vec(alloc, n_spec).map_err(StutterError::Domain)?,
        move |v: UnmanagedVec<'id, u16>| v.free(alloc),
    );
    let mut ranks = LinearGuard::new(
        alloc_vec(alloc, n_impl).map_err(StutterError::Domain)?,
        move |v: UnmanagedVec<'id, Option<u32>>| v.free(alloc),
    );
    let mut next_ranks = LinearGuard::new(
        alloc_vec(alloc, n_impl).map_err(StutterError::Domain)?,
        move |v: UnmanagedVec<'id, Option<u32>>| v.free(alloc),
    );

    let mut i = 0usize;
    while i < n_spec {
        catchup
            .try_push(alloc, false)
            .map_err(|_| StutterError::Domain(FormalError::AllocFailure))?;
        i += 1;
    }
    let mut j = 0usize;
    while j < n_impl {
        ranks
            .try_push(alloc, None)
            .map_err(|_| StutterError::Domain(FormalError::AllocFailure))?;
        next_ranks
            .try_push(alloc, None)
            .map_err(|_| StutterError::Domain(FormalError::AllocFailure))?;
        j += 1;
    }

    // 2. Greatest-fixpoint refinement loop with inner well-founded impl-stutter rank assignment.
    let mut max_stutter_rank = 0u32;
    loop {
        let mut changed = false;
        let mut round_max_rank = 0u32;

        let mut t = 0usize;
        while t < n_spec {
            let t_label = spec_lts.labels.get(t).copied().unwrap_or_default();

            // Compute `catchup`: all spec states `t_k` reachable from `t` via a non-empty path
            // `t = t_0 -> ... -> t_k` where intermediate states `t_0..t_{k-1}` share `t_label`.
            compute_spec_catchup(spec_lts, t, t_label, &mut catchup, &mut queue, alloc)?;

            // Reset ranks for this spec state `t`.
            for slot in ranks.as_mut_slice() {
                *slot = None;
            }
            for slot in next_ranks.as_mut_slice() {
                *slot = None;
            }

            // Inner well-founded rank fixpoint:
            // `rank[s] = Some(r)` iff every outgoing `s -> s'` either hits a `catchup` state
            // `(s', t_k) in rel` or stutters to `(s', t)` with strictly smaller rank `< r`.
            let mut rank_round = 0u32;
            loop {
                let mut rank_progress = false;
                let mut s_idx = 0usize;
                while s_idx < n_impl {
                    let in_rel = rel.as_slice().get(s_idx * n_spec + t).copied().unwrap_or(false);
                    let cur_rank = ranks.as_slice().get(s_idx).copied().flatten();
                    if in_rel && cur_rank.is_none() {
                        let s_id = StateId(u16::try_from(s_idx).unwrap_or(u16::MAX));
                        let mut all_matched = true;
                        for &(src, dst) in impl_lts.edges {
                            if src != s_id {
                                continue;
                            }
                            let dst_idx = usize::from(dst.0);
                            // (a) Direct or multi-step spec catch-up match?
                            let mut matched = false;
                            let mut tk = 0usize;
                            while tk < n_spec {
                                if catchup.as_slice().get(tk) == Some(&true)
                                    && rel.as_slice().get(dst_idx * n_spec + tk) == Some(&true)
                                {
                                    matched = true;
                                    break;
                                }
                                tk += 1;
                            }
                            // (b) Well-founded impl stuttering step (strictly smaller rank)?
                            if !matched
                                && rel.as_slice().get(dst_idx * n_spec + t) == Some(&true)
                                && ranks.as_slice().get(dst_idx).copied().flatten().is_some()
                            {
                                matched = true;
                            }
                            if !matched {
                                all_matched = false;
                                break;
                            }
                        }
                        if all_matched {
                            if let Some(slot) = next_ranks.as_mut_slice().get_mut(s_idx) {
                                *slot = Some(rank_round);
                            }
                            rank_progress = true;
                            if rank_round > round_max_rank {
                                round_max_rank = rank_round;
                            }
                        }
                    }
                    s_idx += 1;
                }
                if !rank_progress {
                    break;
                }
                let mut k = 0usize;
                while k < n_impl {
                    if let Some(nr) = next_ranks.as_slice().get(k).copied().flatten()
                        && let Some(slot) = ranks.as_mut_slice().get_mut(k)
                    {
                        *slot = Some(nr);
                    }
                    k += 1;
                }
                rank_round = rank_round.saturating_add(1);
            }

            // Prune any `(s, t)` still in `rel` that failed to receive a finite well-founded rank.
            let mut s_idx = 0usize;
            while s_idx < n_impl {
                let cell_idx = s_idx * n_spec + t;
                if rel.as_slice().get(cell_idx) == Some(&true)
                    && ranks.as_slice().get(s_idx).copied().flatten().is_none()
                {
                    if let Some(cell) = rel.as_mut_slice().get_mut(cell_idx) {
                        *cell = false;
                    }
                    changed = true;
                }
                s_idx += 1;
            }

            t += 1;
        }

        max_stutter_rank = round_max_rank;
        if !changed {
            break;
        }
    }

    // 3. Verify initial coverage: forall s0 in Init_impl, exists t0 in Init_spec: (s0, t0) in rel.
    for &s0 in impl_lts.initial {
        let s0_idx = usize::from(s0.0);
        let s0_label = impl_lts.labels.get(s0_idx).copied().unwrap_or_default();
        let mut covered = false;
        let mut any_same_label = false;
        for &t0 in spec_lts.initial {
            let t0_idx = usize::from(t0.0);
            if spec_lts.labels.get(t0_idx).copied() == Some(s0_label) {
                any_same_label = true;
            }
            if rel.as_slice().get(s0_idx * n_spec + t0_idx) == Some(&true) {
                covered = true;
                break;
            }
        }
        if !covered {
            let witness_succ = impl_lts
                .edges
                .iter()
                .find(|&&(src, _)| src == s0)
                .map(|&(_, dst)| dst);
            let reason = if any_same_label {
                StutterRefusalReason::UnmatchedTransitionOrDivergence
            } else {
                StutterRefusalReason::NoMatchingInitialLabel
            };
            return Ok(StutterOutcome::Refuted(StutterCounterexample {
                impl_state: s0,
                impl_label: s0_label,
                witness_succ,
                reason,
            }));
        }
    }

    let mut relation_size = 0u32;
    for &b in rel.as_slice() {
        if b {
            relation_size = relation_size.saturating_add(1);
        }
    }
    let digest = seal_stutter_proof(impl_lts, spec_lts, relation_size, max_stutter_rank);
    Ok(StutterOutcome::Refines(StutteringRefinementProof {
        relation_size,
        max_stutter_rank,
        digest,
    }))
}

/// BFS over `spec_lts` collecting all states reachable from `start` via a non-empty path whose
/// prefix states all carry `stutter_label`.
fn compute_spec_catchup<'id, A: Allocator>(
    spec_lts: &Lts<'_>,
    start: usize,
    stutter_label: ObsLabel,
    catchup: &mut UnmanagedVec<'id, bool>,
    queue: &mut UnmanagedVec<'id, u16>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), StutterError> {
    for slot in catchup.as_mut_slice() {
        *slot = false;
    }
    queue.clear();
    let start_u16 = u16::try_from(start).map_err(|_| StutterError::Domain(FormalError::SizeOverflow))?;
    queue
        .try_push(alloc, start_u16)
        .map_err(|_| StutterError::Domain(FormalError::AllocFailure))?;

    let mut head = 0usize;
    while head < queue.len() {
        let Some(&cur) = queue.as_slice().get(head) else {
            break;
        };
        head += 1;
        let cur_id = StateId(cur);
        // Only expand outgoing edges from states that stutter on `stutter_label` (which includes
        // `start`, since `label(start) == stutter_label`).
        if spec_lts.labels.get(usize::from(cur)).copied() != Some(stutter_label) {
            continue;
        }
        for &(src, dst) in spec_lts.edges {
            if src != cur_id {
                continue;
            }
            let dst_idx = usize::from(dst.0);
            if catchup.as_slice().get(dst_idx) != Some(&true) {
                if let Some(slot) = catchup.as_mut_slice().get_mut(dst_idx) {
                    *slot = true;
                }
                if spec_lts.labels.get(dst_idx).copied() == Some(stutter_label) {
                    queue
                        .try_push(alloc, dst.0)
                        .map_err(|_| StutterError::Domain(FormalError::AllocFailure))?;
                }
            }
        }
    }
    Ok(())
}

fn seal_stutter_proof(
    impl_lts: &Lts<'_>,
    spec_lts: &Lts<'_>,
    relation_size: u32,
    max_stutter_rank: u32,
) -> ProofDigest {
    let mut h = Hasher::new_derive_key(DOMAIN_STUTTER_PROOF);
    hash_lts(&mut h, impl_lts);
    hash_lts(&mut h, spec_lts);
    h.update(&relation_size.to_le_bytes());
    h.update(&max_stutter_rank.to_le_bytes());
    ProofDigest(h.finalize())
}

fn hash_lts(h: &mut Hasher, lts: &Lts<'_>) {
    h.update(&lts.state_count.to_le_bytes());
    h.update(&(u32::try_from(lts.initial.len()).unwrap_or(u32::MAX)).to_le_bytes());
    for &s in lts.initial {
        h.update(&s.0.to_le_bytes());
    }
    for &l in lts.labels {
        h.update(&l.0.to_le_bytes());
    }
    h.update(&(u32::try_from(lts.edges.len()).unwrap_or(u32::MAX)).to_le_bytes());
    for &(u, v) in lts.edges {
        h.update(&u.0.to_le_bytes());
        h.update(&v.0.to_le_bytes());
    }
}
