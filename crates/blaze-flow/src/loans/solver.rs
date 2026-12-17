//! Polonius Alpha lazy unified-graph borrow solver (`rust-lang/rust#150551`).
//!
//! Solves location-sensitive borrow checking in two lean stages without eagerly materializing
//! quadratic `(point, origin, loan)` tables:
//! 1. **Localized outlives (`LocalizedSubsets`)**: propagates only live point-local subset edges
//!    across CFG edges (projecting dead intermediate bridges via SCC condensation in `Components`),
//!    recording shared deduplicated edge slices per active point and reporting any unproven
//!    placeholder outlives at its earliest `Point`. Skips the CFG pass entirely when no kept
//!    subset edges exist.
//! 2. **Lazy unified `(Origin, Point)` graph traversal (`lazy_traverse_loans`)**: for each kept
//!    loan `L`, traverses `(origin, point)` states strictly on demand from `(L.origin, Mid(L.at))`
//!    using a sparse `O(|visited|)` open-addressed state table, feeding directly into on-demand
//!    GEN/KILL conflict checks while skipping unreachable dead `(origin, point)` pairs.
//!
//! **Opaque/escaping dead-region soundness guard:** intra-point localized outlives edges at
//! `Mid(s)` are expanded *before* any liveness check (preserving dead intermediate bridges into
//! opaque/return regions), and universal/opaque placeholder origins (`flow.placeholder[o]`) are
//! unconditionally preserved across every CFG edge even when no local mentions them.
#![blaze::sans_io]

use blaze_own::{BTreeMap, BTreeSet, Vec};
use core::{alloc::Allocator, cmp::Ordering, mem, num::NonZeroUsize};

use super::components::Components;
use super::filter::{Candidates, candidates};
use super::points::Points;
use super::{BorrowFinding, Facts, conflicts, for_each_access, kills};
use crate::ScratchVec;
use crate::bits;
use crate::flow::{Bound, Flow, Loan, Local, Origin, Point};
use crate::record::Plant;

/// Body-local work, identical on all hosts. Covers the indexed prepass, CFG visits,
/// localized subset projections, lazy `(origin, point)` traversals, and diagnostics.
/// 32 million steps leaves several complete scans of 1024 x 1024 same-local access/loan pairs.
pub(super) const LIMIT: u64 = 1 << 25;

#[derive(Debug)]
pub(super) struct Exhausted;

pub(super) struct Meter {
    limit: u64,
    left: u64,
}

impl Meter {
    pub(super) fn new(limit: u64) -> Self { Self { limit, left: limit } }

    #[cfg(test)]
    pub(super) fn used(&self) -> u64 { self.limit - self.left }

    #[inline]
    pub(super) fn charge(&mut self, count: usize) -> Result<(), Exhausted> {
        self.left = self.left.checked_sub(crate::count64(count)).ok_or(Exhausted)?;
        Ok(())
    }

    pub(super) fn sort(&mut self, count: usize) -> Result<(), Exhausted> {
        self.charge(count.saturating_mul(crate::wide(count.checked_ilog2().unwrap_or(0)) + 1))
    }
}

/// Telemetry from the Polonius Alpha lazy unified-graph traversal.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub(super) struct LazyTraversalStats {
    /// Number of unique `(origin, point)` states visited across all on-demand loan traversals.
    pub(super) visited_states: u64,
    /// Number of intra-point localized outlives edges traversed on demand during loan walks.
    pub(super) localized_edges_traversed: u64,
    /// Number of CFG edges traversed on demand during loan walks.
    pub(super) cfg_edges_traversed: u64,
    /// Number of CFG transitions preserved by the opaque/escaping placeholder region guard.
    pub(super) opaque_guard_preservations: u64,
    /// Number of kept loans explored by lazy unified-graph traversal.
    pub(super) loans_traversed: u64,
}

type Edge = (Origin, Origin);

/// Copyable half-open `[start, end)` slice span into `edge_pool`.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
struct SliceRange {
    start: usize,
    end: usize,
}

/// Linear join of sorted unique edge slices. A merge scratch is shared by all CFG edges.
/// Preserves the destination buffer on an unchanged join, important on loop backedges.
fn join_edges<A: Allocator>(
    dst: &mut ScratchVec<Edge, A>,
    src: &[Edge],
    scratch: &mut ScratchVec<Edge, A>,
    meter: &mut Meter,
) -> Result<bool, Exhausted> {
    if src.is_empty() {
        return Ok(false);
    }
    meter.charge(dst.len().saturating_add(src.len()))?;
    if dst.is_empty() {
        dst.extend_from_slice(src);
        return Ok(true);
    }
    scratch.clear();
    let (mut i, mut j) = (0, 0);
    let mut grew = false;
    while i < dst.len() && j < src.len() {
        match dst[i].cmp(&src[j]) {
            Ordering::Less => {
                scratch.push(dst[i]);
                i += 1;
            }
            Ordering::Greater => {
                scratch.push(src[j]);
                j += 1;
                grew = true;
            }
            Ordering::Equal => {
                scratch.push(dst[i]);
                i += 1;
                j += 1;
            }
        }
    }
    grew |= j < src.len();
    if grew {
        scratch.extend_from_slice(&dst[i..]);
        scratch.extend_from_slice(&src[j..]);
        mem::swap(dst, scratch);
    }
    Ok(grew)
}

/// Only a point with incoming subset edges owns a slot. Outside a backward-edge interval its
/// last predecessor has already contributed when popped in RPO; recycle buffers so straight-line
/// chains reuse one allocation and share immutable `edge_pool` slices.
struct EdgeInputs<A: Allocator> {
    slot: ScratchVec<Option<NonZeroUsize>, A>,
    rows: ScratchVec<ScratchVec<Edge, A>, A>,
    pool_range: ScratchVec<Option<SliceRange>, A>,
    free: ScratchVec<usize, A>,
}

impl<A: Allocator + Copy> EdgeInputs<A> {
    fn new(points: usize, alloc: A) -> Self {
        Self {
            slot: ScratchVec::from_elem_in(None, points, alloc),
            rows: ScratchVec::new_in(alloc),
            pool_range: ScratchVec::new_in(alloc),
            free: ScratchVec::new_in(alloc),
        }
    }

    fn alloc_slot(&mut self, p: usize) -> usize {
        let slot = *self.slot[p].get_or_insert_with(|| {
            let index = self.free.pop().unwrap_or_else(|| {
                let i = self.rows.len();
                let alloc = *self.rows.allocator();
                self.rows.push(ScratchVec::new_in(alloc));
                self.pool_range.push(None);
                i
            });
            NonZeroUsize::MIN.saturating_add(index)
        });
        slot.get() - 1
    }

    fn at_mut(&mut self, p: usize) -> &mut ScratchVec<Edge, A> {
        let idx = self.alloc_slot(p);
        &mut self.rows[idx]
    }
}

fn deliver_edges<A: Allocator + Copy>(
    p: usize,
    q: usize,
    edges: &[Edge],
    pool_range: Option<SliceRange>,
    inputs: &mut EdgeInputs<A>,
    merge: &mut ScratchVec<Edge, A>,
    in_degree: &[u8],
    has_seed: &[bool],
    closed_input: &mut [bool],
    cfg: &mut Points<A>,
    meter: &mut Meter,
) -> Result<(), Exhausted> {
    if inputs.slot[q].is_none() {
        meter.charge(edges.len())?;
        let idx = inputs.alloc_slot(q);
        inputs.rows[idx].extend_from_slice(edges);
        inputs.pool_range[idx] = pool_range;
        closed_input[q] = in_degree[q] == 1 && !has_seed[q] && p < q;
        cfg.schedule(q);
        return Ok(());
    }
    closed_input[q] = false;
    let idx = inputs.alloc_slot(q);
    let grew = join_edges(&mut inputs.rows[idx], edges, merge, meter)?;
    if grew {
        inputs.pool_range[idx] = None;
        cfg.schedule(q);
    }
    Ok(())
}

/// Sparse localized outlives relation: stores deduplicated canonical point-local subset edge
/// slices ONLY for points that actually carry active subset edges, plus earliest unproven
/// placeholder outlives findings.
struct LocalizedSubsets<A: Allocator> {
    edge_pool: ScratchVec<Edge, A>,
    point_edges: ScratchVec<SliceRange, A>,
    first_unproven: BTreeMap<Edge, Point, A>,
}

impl<A: Allocator + Copy> LocalizedSubsets<A> {
    #[inline]
    fn edges_at(&self, point: usize) -> Result<&[Edge], Exhausted> {
        // No seed means the solver elided the entire point table.
        if self.point_edges.is_empty() {
            return Ok(&[]);
        }
        let r = self.point_edges.get(point).ok_or(Exhausted)?;
        self.edge_pool.get(r.start..r.end).ok_or(Exhausted)
    }

    fn record_pool_slice(
        edge_pool: &mut ScratchVec<Edge, A>,
        edges: &[Edge],
        meter: &mut Meter,
    ) -> Result<SliceRange, Exhausted> {
        let start = edge_pool.len();
        meter.charge(edges.len())?;
        edge_pool.extend_from_slice(edges);
        Ok(SliceRange { start, end: edge_pool.len() })
    }

    /// Emits a canonical minimal generating edge set from the condensed SCC DAG `graph`
    /// (one cycle per multi-member SCC + one representative edge per DAG successor), preserving
    /// exact reachability in both forward and reversed directions.
    fn record_condensed_graph(
        graph: &Components<A>,
        canon: &mut ScratchVec<Edge, A>,
        edge_pool: &mut ScratchVec<Edge, A>,
        meter: &mut Meter,
    ) -> Result<SliceRange, Exhausted> {
        canon.clear();
        for c in 0..graph.len() {
            let members = graph.members(c);
            meter.charge(members.len())?;
            if members.len() > 1 {
                for pair in members.windows(2) {
                    canon.push((pair[0], pair[1]));
                }
                canon.push((members[members.len() - 1], members[0]));
            }
            let from = members[0];
            let succs = graph.successors(c);
            meter.charge(succs.len())?;
            for &target in succs {
                let into = graph.members(target)[0];
                canon.push((from, into));
            }
        }
        meter.sort(canon.len())?;
        canon.sort_unstable();
        canon.dedup();
        Self::record_pool_slice(edge_pool, canon, meter)
    }

    fn build(
        flow: &Flow<A>,
        facts: &Facts<A>,
        keep: &Candidates<A>,
        cfg: &mut Points<A>,
        has_kept_loans: bool,
        plant: Plant,
        alloc: A,
        meter: &mut Meter,
    ) -> Result<Self, Exhausted> {
        let mut has_subset_seed = false;
        meter.charge(flow.subsets.len())?;
        for &(_, a, b) in &flow.subsets {
            if a != b && keep.origins[a.index()] && keep.origins[b.index()] {
                has_subset_seed = true;
                break;
            }
        }
        if !has_subset_seed {
            return Ok(Self {
                edge_pool: ScratchVec::new_in(alloc),
                point_edges: ScratchVec::new_in(alloc),
                first_unproven: BTreeMap::new_in(alloc),
            });
        }

        let points = flow.stmts.len().checked_mul(2).ok_or(Exhausted)?;
        let mut in_degree = ScratchVec::from_elem_in(0u8, points, alloc);
        for p in 0..points {
            for &q in cfg.successors(p) {
                in_degree[q] = in_degree[q].saturating_add(1).min(2);
            }
        }

        let mut inputs = EdgeInputs::new(points, alloc);
        let mut has_seed = ScratchVec::from_elem_in(false, points, alloc);
        let mut closed_input = ScratchVec::from_elem_in(false, points, alloc);
        for &(s, a, b) in &flow.subsets {
            if a != b && keep.origins[a.index()] && keep.origins[b.index()] {
                let mid = Point::mid(s).index();
                has_seed[mid] = true;
                inputs.at_mut(mid).push((a, b));
            }
        }
        for row in &mut inputs.rows {
            meter.sort(row.len())?;
            row.sort_unstable();
            row.dedup();
        }

        let check_placeholders = keep.check_placeholders;
        let mut known = Components::new(alloc);
        if check_placeholders && plant != Plant::KnownIgnored && !flow.known.is_empty() {
            known.build(&flow.known, meter)?;
            let targets = ScratchVec::from_iter_in(
                flow.placeholder
                    .iter()
                    .enumerate()
                    .filter_map(|(i, &p)| p.then_some(Origin(crate::low32(i)))),
                alloc,
            );
            known.index_targets(&targets, meter)?;
        }

        let mut graph = Components::new(alloc);
        let mut placeholders = ScratchVec::new_in(alloc);
        let mut first_unproven = BTreeMap::new_in(alloc);
        let mut edge_pool = ScratchVec::new_in(alloc);
        let mut point_edges = if has_kept_loans {
            ScratchVec::from_elem_in(SliceRange::default(), points, alloc)
        } else {
            ScratchVec::new_in(alloc)
        };
        let mut source = ScratchVec::new_in(alloc);
        let mut sent = ScratchVec::new_in(alloc);
        let mut merge = ScratchVec::new_in(alloc);
        let mut canon = ScratchVec::new_in(alloc);

        while let Some(p) = cfg.pop() {
            meter.charge(1)?;
            let Some(id) = inputs.slot[p] else {
                continue;
            };
            let slot = id.get() - 1;
            mem::swap(&mut inputs.rows[slot], &mut source);
            let mut source_range = inputs.pool_range[slot].take();
            let pt = Point(crate::low32(p));
            let revisit = cfg.can_revisit(p);

            if closed_input[p] {
                if has_kept_loans && !source.is_empty() {
                    let r = match source_range {
                        Some(r) => r,
                        None => {
                            let r = Self::record_pool_slice(&mut edge_pool, &source, meter)?;
                            source_range = Some(r);
                            r
                        }
                    };
                    point_edges[p] = r;
                }
                if !pt.is_mid() {
                    // `Start(s)` with already-closed subset basis from a single earlier predecessor:
                    // its sole successor is `Mid(s) = p + 1`, and `live(Start(s)) ⊆ live(Mid(s))`.
                    let q = p + 1;
                    if !revisit && inputs.slot[q].is_none() {
                        if !source.is_empty() {
                            mem::swap(&mut inputs.rows[slot], &mut source);
                            inputs.pool_range[slot] = source_range;
                            inputs.slot[p] = None;
                            inputs.slot[q] = Some(id);
                            closed_input[q] = !has_seed[q];
                            cfg.schedule(q);
                            continue;
                        }
                    } else if !source.is_empty() {
                        deliver_edges(
                            p, q, &source, source_range,
                            &mut inputs, &mut merge, &in_degree, &has_seed,
                            &mut closed_input, cfg, meter,
                        )?;
                    }
                } else {
                    // `Mid(s)` with already-closed subset basis (no seeded edges at `Mid(s)`).
                    let succs_len = cfg.successors(p).len();
                    let mut built_graph = false;
                    let mut moved = false;
                    for edge in 0..succs_len {
                        meter.charge(1)?;
                        let Some(&q) = cfg.successors(p).get(edge) else {
                            break;
                        };
                        let qp = Point(crate::low32(q));
                        meter.charge(source.len())?;
                        let all_edges_live = source
                            .iter()
                            .all(|&(a, b)| facts.is_live(flow, qp, a) && facts.is_live(flow, qp, b));
                        if all_edges_live {
                            if succs_len == 1 && !revisit && inputs.slot[q].is_none() {
                                mem::swap(&mut inputs.rows[slot], &mut source);
                                inputs.pool_range[slot] = source_range.take();
                                inputs.slot[p] = None;
                                inputs.slot[q] = Some(id);
                                closed_input[q] = in_degree[q] == 1 && !has_seed[q] && p < q;
                                cfg.schedule(q);
                                moved = true;
                                break;
                            }
                            deliver_edges(
                                p, q, &source, source_range,
                                &mut inputs, &mut merge, &in_degree, &has_seed,
                                &mut closed_input, cfg, meter,
                            )?;
                            continue;
                        }
                        sent.clear();
                        if !built_graph {
                            graph.build(&source, meter)?;
                            built_graph = true;
                        }
                        graph.project(|o| facts.is_live(flow, qp, o), &mut sent, meter)?;
                        if sent.is_empty() {
                            continue;
                        }
                        meter.sort(sent.len())?;
                        sent.sort_unstable();
                        sent.dedup();
                        deliver_edges(
                            p, q, &sent, None,
                            &mut inputs, &mut merge, &in_degree, &has_seed,
                            &mut closed_input, cfg, meter,
                        )?;
                    }
                    if moved {
                        continue;
                    }
                }
            } else {
                graph.build(&source, meter)?;
                if check_placeholders {
                    placeholders.clear();
                    for c in 0..graph.len() {
                        let members = graph.members(c);
                        meter.charge(members.len())?;
                        placeholders.extend(
                            members.iter().copied().filter(|x| flow.placeholder[x.index()]),
                        );
                    }
                    if placeholders.len() >= 2 {
                        graph.index_targets(&placeholders, meter)?;
                        for &from in &placeholders {
                            graph.for_each_target(from, meter, |into| {
                                if !known.reaches(from, into) {
                                    let first = first_unproven.entry((from, into)).or_insert(pt);
                                    *first = (*first).min(pt);
                                }
                            })?;
                        }
                    }
                }
                if has_kept_loans && graph.len() > 0 {
                    let r = Self::record_condensed_graph(&graph, &mut canon, &mut edge_pool, meter)?;
                    point_edges[p] = r;
                    source_range = Some(r);
                }
                let is_start = !pt.is_mid();
                for edge in 0..cfg.successors(p).len() {
                    meter.charge(1)?;
                    let Some(&q) = cfg.successors(p).get(edge) else {
                        break;
                    };
                    let qp = Point(crate::low32(q));
                    sent.clear();
                    if is_start {
                        graph.project(|_| true, &mut sent, meter)?;
                    } else {
                        graph.project(|o| facts.is_live(flow, qp, o), &mut sent, meter)?;
                    }
                    if sent.is_empty() {
                        continue;
                    }
                    meter.sort(sent.len())?;
                    sent.sort_unstable();
                    sent.dedup();
                    deliver_edges(
                        p, q, &sent, None,
                        &mut inputs, &mut merge, &in_degree, &has_seed,
                        &mut closed_input, cfg, meter,
                    )?;
                }
            }

            if !revisit {
                source.clear();
                inputs.slot[p] = None;
                inputs.pool_range[slot] = None;
                inputs.free.push(slot);
            } else {
                inputs.pool_range[slot] = source_range;
            }
            mem::swap(&mut inputs.rows[slot], &mut source);
        }

        Ok(Self { edge_pool, point_edges, first_unproven })
    }
}

const EMPTY_STATE: u64 = u64::MAX;

#[inline]
fn pack_state(p: Point, o: Origin) -> u64 {
    (u64::from(p.0) << 32) | u64::from(o.0)
}

#[inline]
fn hash_state(key: u64) -> usize {
    // Deterministic SplitMix64 finalizer (zero ambient randomness, `#![no_std]`).
    let mut x = key.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    x ^= x >> 30;
    x = x.wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x ^= x >> 27;
    let [a, b, c, d, e, f, g, h] = x.to_le_bytes();
    #[cfg(target_pointer_width = "64")]
    { usize::from_le_bytes([a, b, c, d, e, f, g, h]) }
    #[cfg(target_pointer_width = "32")]
    { let _ = (e, f, g, h); usize::from_le_bytes([a, b, c, d]) }
    #[cfg(target_pointer_width = "16")]
    { let _ = (c, d, e, f, g, h); usize::from_le_bytes([a, b]) }
}

/// Sparse open-addressed visited set of `(Origin, Point)` states for Polonius Alpha lazy
/// unified-graph traversal. Allocates strictly `O(|visited|)` (never `O(P * O)`) and resets
/// between loans in `O(|visited_this_loan|)`.
struct VisitedStates<A: Allocator> {
    slots: ScratchVec<u64, A>,
    touched: ScratchVec<usize, A>,
    len: usize,
    mask: usize,
}

impl<A: Allocator + Copy> VisitedStates<A> {
    fn new(alloc: A) -> Self {
        Self {
            slots: ScratchVec::new_in(alloc),
            touched: ScratchVec::new_in(alloc),
            len: 0,
            mask: 0,
        }
    }

    fn clear(&mut self) {
        if self.len == 0 {
            return;
        }
        if self.touched.len().saturating_mul(8) < self.slots.len() {
            for &idx in &self.touched {
                self.slots[idx] = EMPTY_STATE;
            }
        } else {
            self.slots.fill(EMPTY_STATE);
        }
        self.touched.clear();
        self.len = 0;
    }

    fn grow(&mut self, meter: &mut Meter) -> Result<(), Exhausted> {
        let new_cap = if self.slots.is_empty() {
            64
        } else {
            self.slots.len().checked_mul(2).ok_or(Exhausted)?
        };
        meter.charge(1 + self.len)?;
        let alloc = *self.slots.allocator();
        let mut new_slots = ScratchVec::from_elem_in(EMPTY_STATE, new_cap, alloc);
        let new_mask = new_cap - 1;
        self.touched.clear();
        for &k in &self.slots {
            if k == EMPTY_STATE {
                continue;
            }
            let mut idx = hash_state(k) & new_mask;
            while new_slots[idx] != EMPTY_STATE {
                idx = (idx + 1) & new_mask;
            }
            new_slots[idx] = k;
            self.touched.push(idx);
        }
        self.slots = new_slots;
        self.mask = new_mask;
        Ok(())
    }

    fn insert(&mut self, p: Point, o: Origin, meter: &mut Meter) -> Result<bool, Exhausted> {
        let capacity = self.slots.len();
        if self.len + 1 >= capacity - capacity / 4 {
            self.grow(meter)?;
        }
        let key = pack_state(p, o);
        let mut idx = hash_state(key) & self.mask;
        loop {
            let cur = self.slots[idx];
            if cur == key {
                return Ok(false);
            }
            if cur == EMPTY_STATE {
                self.slots[idx] = key;
                self.touched.push(idx);
                self.len += 1;
                return Ok(true);
            }
            idx = (idx + 1) & self.mask;
        }
    }
}

/// Liveness predicate with the Polonius Alpha opaque/escaping dead-region soundness guard
/// (`rust-lang/rust#150551`): universal/opaque placeholder origins escape the body and MUST remain
/// live across every CFG edge even when no local mentions them at intermediate CFG points.
#[inline]
fn is_origin_live_at<A: Allocator>(
    flow: &Flow<A>,
    facts: &Facts<A>,
    p: Point,
    o: Origin,
    opaque_guard_hits: &mut u64,
) -> bool {
    if flow.placeholder[o.index()] {
        *opaque_guard_hits = opaque_guard_hits.saturating_add(1);
        return true;
    }
    facts.is_live(flow, p, o)
}

/// Polonius Alpha lazy unified-graph traversal for kept loans: explores reachable `(origin, point)`
/// states strictly on demand from each kept loan's issue point `(row.origin, Mid(row.at))`,
/// checking GEN/KILL conflicts at `Start(s)` and skipping unreachable dead `(origin, point)` pairs.
fn lazy_traverse_loans<A: Allocator + Copy>(
    flow: &Flow<A>,
    facts: &Facts<A>,
    keep: &Candidates<A>,
    cfg: &Points<A>,
    localized: &LocalizedSubsets<A>,
    plant: Plant,
    alloc: A,
    meter: &mut Meter,
    stats: &mut LazyTraversalStats,
) -> Result<(BTreeSet<(Point, Loan), A>, ScratchVec<u64, A>), Exhausted> {
    let words = crate::bits::words_for(flow.loans.len());
    let mut returned = ScratchVec::from_elem_in(0u64, words, alloc);
    let mut invalid = BTreeSet::new_in(alloc);

    meter.charge(flow.local_origins.len())?;
    let mut return_origin = ScratchVec::from_elem_in(false, crate::wide(flow.origins), alloc);
    for &(local, origin) in &flow.local_origins {
        if local == Local(0) {
            return_origin[origin.index()] = true;
        }
    }

    let mut visited = VisitedStates::new(alloc);
    let mut stack: ScratchVec<(Point, Origin), A> = ScratchVec::new_in(alloc);
    let mut checked_stmt_epoch = ScratchVec::from_elem_in(0u32, flow.stmts.len(), alloc);
    let reversed = plant == Plant::TierTwoReversed;
    let mut loan_epoch = 0u32;

    for (l_idx, row) in flow.loans.iter().enumerate() {
        if !keep.loans[l_idx] {
            continue;
        }
        let loan = Loan(crate::low32(l_idx));
        let loan_local = flow.place(row.place).local;
        if keep.places.row(loan_local.index()).is_empty() {
            continue;
        }
        stats.loans_traversed = stats.loans_traversed.saturating_add(1);
        loan_epoch = loan_epoch.wrapping_add(1);
        if loan_epoch == 0 {
            checked_stmt_epoch.fill(0);
            loan_epoch = 1;
        }

        visited.clear();
        stack.clear();
        let issue_pt = Point::mid(row.at);
        if visited.insert(issue_pt, row.origin, meter)? {
            stack.push((issue_pt, row.origin));
        }

        while let Some((p, o)) = stack.pop() {
            meter.charge(1)?;
            stats.visited_states = stats.visited_states.saturating_add(1);
            if return_origin[o.index()] {
                bits::put(&mut returned, l_idx, true);
            }

            // 1. At `Start(s)`: every reached `(o, Start(s))` arrived across a liveness-checked
            //    CFG edge (or localized edge between live endpoints at `Start(s)`), so `loan` is
            //    live at `Start(s)`. Perform the GEN/KILL conflict check at most once per `(s, L)`.
            if !p.is_mid() {
                let stmt = p.stmt();
                let si = stmt.index();
                if checked_stmt_epoch[si] != loan_epoch {
                    checked_stmt_epoch[si] = loan_epoch;
                    let activated = facts.is_active(flow, stmt, loan);
                    let mut hit = false;
                    for_each_access(flow, stmt, |a| {
                        if !hit
                            && flow.place(a.place).local == loan_local
                            && conflicts(flow, loan, a, activated)
                        {
                            hit = true;
                        }
                    });
                    if hit {
                        invalid.insert((p, loan));
                    }
                }
            }

            // 2. Intra-point localized outlives transitions at `p` (unfiltered by liveness so
            //    dead intermediate bridges and opaque/escaping return targets at `Mid(s)` are
            //    never dropped).
            let edges = localized.edges_at(p.index())?;
            if !edges.is_empty() {
                if !reversed {
                    let start = edges.partition_point(|&(from, _)| from < o);
                    for &(from, into) in &edges[start..] {
                        if from != o {
                            break;
                        }
                        meter.charge(1)?;
                        stats.localized_edges_traversed =
                            stats.localized_edges_traversed.saturating_add(1);
                        if visited.insert(p, into, meter)? {
                            stack.push((p, into));
                        }
                    }
                } else {
                    for &(from, into) in edges {
                        if into == o {
                            meter.charge(1)?;
                            stats.localized_edges_traversed =
                                stats.localized_edges_traversed.saturating_add(1);
                            if visited.insert(p, from, meter)? {
                                stack.push((p, from));
                            }
                        }
                    }
                }
            }

            // 3. Inter-point CFG propagation (KILL on `Start(s) -> Mid(s)`; opaque-guarded
            //    liveness filter on `Mid(s) -> Start(t)`).
            if !p.is_mid() {
                if !kills(flow, p.stmt(), loan) {
                    let mid = Point::mid(p.stmt());
                    stats.cfg_edges_traversed = stats.cfg_edges_traversed.saturating_add(1);
                    if visited.insert(mid, o, meter)? {
                        stack.push((mid, o));
                    }
                }
            } else {
                let succs = cfg.successors(p.index());
                meter.charge(succs.len())?;
                for &q in succs {
                    let qp = Point(crate::low32(q));
                    if is_origin_live_at(
                        flow,
                        facts,
                        qp,
                        o,
                        &mut stats.opaque_guard_preservations,
                    ) {
                        stats.cfg_edges_traversed = stats.cfg_edges_traversed.saturating_add(1);
                        if visited.insert(qp, o, meter)? {
                            stack.push((qp, o));
                        }
                    }
                }
            }
        }
    }

    Ok((invalid, returned))
}

pub(super) fn solve<A: Allocator + Copy, N>(
    function: N,
    flow: &Flow<A>,
    facts: &Facts<A>,
    plant: Plant,
    alloc: A,
    meter: &mut Meter,
) -> Result<Vec<BorrowFinding, A>, Bound<N>> {
    solve_with_stats(function, flow, facts, plant, alloc, meter).map(|(out, _)| out)
}

pub(super) fn solve_with_stats<A: Allocator + Copy, N>(
    function: N,
    flow: &Flow<A>,
    facts: &Facts<A>,
    plant: Plant,
    alloc: A,
    meter: &mut Meter,
) -> Result<(Vec<BorrowFinding, A>, LazyTraversalStats), Bound<N>> {
    run(flow, facts, plant, alloc, meter).map_err(|Exhausted| Bound::TierTwo {
        function,
        points: flow.stmts.len().saturating_mul(2),
        origins: crate::wide(flow.origins),
        loans: flow.loans.len(),
        budget: meter.limit,
    })
}

fn run<A: Allocator + Copy>(
    flow: &Flow<A>,
    facts: &Facts<A>,
    plant: Plant,
    alloc: A,
    meter: &mut Meter,
) -> Result<(Vec<BorrowFinding, A>, LazyTraversalStats), Exhausted> {
    let keep = candidates(flow, facts, plant, meter, alloc)?;
    let mut out = Vec::new_in(alloc);
    let mut stats = LazyTraversalStats::default();
    if !keep.origins.iter().any(|&keep| keep) {
        return Ok((out, stats));
    }

    let has_kept_loans = keep.loans.iter().any(|&k| k);
    let mut cfg = Points::new(flow, facts, meter, alloc)?;
    let localized = LocalizedSubsets::build(
        flow,
        facts,
        &keep,
        &mut cfg,
        has_kept_loans,
        plant,
        alloc,
        meter,
    )?;

    if has_kept_loans {
        let (invalid, returned) = lazy_traverse_loans(
            flow,
            facts,
            &keep,
            &cfg,
            &localized,
            plant,
            alloc,
            meter,
            &mut stats,
        )?;
        meter.charge(invalid.len())?;
        for &(at, loan) in invalid.iter() {
            out.push(BorrowFinding::Invalidated {
                at,
                loan,
                span: flow.stmt(at.stmt()).span,
                returned: bits::test(&returned, loan.index()),
            });
        }
    }

    meter.charge(localized.first_unproven.len())?;
    for (&(from, into), &at) in localized.first_unproven.iter() {
        out.push(BorrowFinding::UnprovenOutlives {
            at,
            from,
            into,
            span: flow.stmt(at.stmt()).span,
        });
    }

    meter.sort(out.len())?;
    out.sort_unstable_by_key(|f| (f.at(), *f));
    Ok((out, stats))
}
