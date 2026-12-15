#![cfg_attr(not(test), forbid(unsafe_code))]
//! Pressure capping and chordal coloring for the AArch64 register banks.
//!
//! The sweeps are linear in program points and input segments for the fixed-size
//! AArch64 banks. A segment start can encounter the same edge as another start
//! of the same value. CSR compaction removes those repeats before the linear
//! passes over vertices and distinct interference or copy edges.

use core::cmp::Reverse;

use blaze_own::{Alloc, cap::Vec};

use super::mfunc::PReg;
use super::mra::{
    AllocLoc, MRaError, MRaStats, RegBank, RegPools, SpillSlots, VRegMeta, meta_ranges,
    slice_at, slice_set, to_idx,
};
use crate::pass::scratch_vec;

#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct ChordalRaStats {
    /// One when both banks had a verified perfect elimination order.
    pub chordal_fns: u32,
    /// Sum of the clique numbers for banks with verified elimination orders.
    pub max_clique_width: u32,
    pub colors_used: u32,
    pub spills_inserted: u32,
    /// Distinct noninterfering virtual copy-affinity pairs assigned the same register.
    pub coalesced_copies: u32,
}

const NONE: usize = usize::MAX;
const MAX_COPY_EDGES_PER_VREG: usize = 16;
const MAX_HINT_PROP_ITERS: usize = 4;
// At most 29 allocatable registers plus the incoming vertex during pressure capping.
const ACTIVE_CAPACITY: usize = 30;

struct Bank<'a> {
    scratch: &'a [u8],
    callee: &'a [u8],
    mask: u32,
    shift: u32,
}

impl Bank<'_> {
    fn allowed(&self, meta: VRegMeta) -> u32 {
        let forbidden = meta.forbidden_phys.0 >> self.shift;
        // The bank is represented by the low 32 bits after shifting.
        self.mask & !u32::try_from(forbidden & u64::from(u32::MAX)).unwrap_or(0)
    }

    fn preferred(&self, available: u32, used: u32) -> Option<u8> {
        // IPRA-preserved scratch registers remain preferable across a call. Exact
        // call exclusions already remove the registers the callee actually clobbers.
        for mask in [available & used, available] {
            if let Some(hw) = self.scratch.iter().chain(self.callee).copied()
                .find(|&hw| mask & reg_bit(hw) != 0)
            {
                return Some(hw);
            }
        }
        None
    }
}

fn reg_bit(hw: u8) -> u32 {
    1u32.checked_shl(u32::from(hw)).unwrap_or(0)
}

fn reg_hw(loc: AllocLoc) -> Option<u8> {
    match loc {
        AllocLoc::Reg(PReg::Gpr(hw) | PReg::V(hw)) => Some(hw),
        AllocLoc::Unassigned | AllocLoc::Reg(_) | AllocLoc::Spill { .. } | AllocLoc::Remat { .. } => None,
    }
}

// A range owns one link in each sweep list. Bucket parity selects the link,
// so the vertex need only be stored once and both lists retain insertion order.
struct Event {
    vertex: u32,
    next_start: u32,
    next_end: u32,
}

const _: () = assert!(core::mem::size_of::<Event>() == 12);

// u32::MAX terminates a list, including on hosts with 64-bit slice indices.
#[inline]
fn list_index(i: usize) -> Result<u32, MRaError> {
    u32::try_from(i).ok().filter(|&id| id != u32::MAX).ok_or(MRaError::FunctionTooLarge)
}

struct Active {
    vertices: [usize; ACTIVE_CAPACITY],
    len: usize,
}

impl Active {
    fn vertices(&self) -> &[usize] {
        self.vertices.get(..self.len).unwrap_or_default()
    }

    fn remove(&mut self, vertex: usize) {
        if let Some(at) = self.vertices().iter().position(|&v| v == vertex) {
            self.len -= 1;
            let last = slice_at(&self.vertices, self.len, NONE);
            slice_set(&mut self.vertices, at, last);
        }
    }

    fn insert(&mut self, vertex: usize) -> Result<(), MRaError> {
        // Phase 3 merges overlapping and adjacent segments of each vertex.
        if self.vertices().contains(&vertex) {
            return Err(MRaError::FunctionTooLarge);
        }
        let slot = self.vertices.get_mut(self.len).ok_or(MRaError::FunctionTooLarge)?;
        *slot = vertex;
        self.len += 1;
        Ok(())
    }
}

fn sweep(
    heads: &[u32],
    events: &[Event],
    mut start: impl FnMut(&mut Active, usize) -> Result<(), MRaError>,
) -> Result<(), MRaError> {
    let mut active = Active { vertices: [NONE; ACTIVE_CAPACITY], len: 0 };
    for (bucket, &head) in heads.iter().enumerate() {
        let mut next = head;
        while let Some(event) = events.get(to_idx(next)) {
            if bucket.is_multiple_of(2) {
                active.remove(to_idx(event.vertex));
                next = event.next_end;
            } else {
                start(&mut active, to_idx(event.vertex))?;
                next = event.next_start;
            }
        }
    }
    Ok(())
}

/// Returns a Hall-deficient subset of active slots, or zero. A failed augmenting
/// search visits exactly the vertices whose combined register choices are already
/// matched to one another. Evicting any member restores a matching for this start
/// event, since the active set before inserting the new vertex was feasible.
fn pressure_witness(masks: &[u32]) -> u32 {
    let count = u32::try_from(masks.len()).unwrap_or(u32::MAX);
    if masks.iter().all(|mask| mask.count_ones() >= count) {
        return 0;
    }
    let union = masks.iter().fold(0, |union, mask| union | mask);
    if union.count_ones() < count && masks.iter().all(|&mask| mask == union) {
        return (1u32 << count) - 1;
    }

    let mut owner = [NONE; 32];
    let mut assigned = [NONE; ACTIVE_CAPACITY];
    for root in 0..masks.len() {
        let mut visited = 1u32 << root;
        let mut pending = visited;
        let mut seen_regs = 0u32;
        let mut parent = [NONE; 32];
        let mut free = NONE;
        while pending != 0 && free == NONE {
            let vertex = to_idx(pending.trailing_zeros());
            pending &= pending - 1;
            let mut candidates = slice_at(masks, vertex, 0) & !seen_regs;
            seen_regs |= candidates;
            while candidates != 0 {
                let reg = to_idx(candidates.trailing_zeros());
                candidates &= candidates - 1;
                slice_set(&mut parent, reg, vertex);
                let next = slice_at(&owner, reg, NONE);
                if next == NONE {
                    free = reg;
                    break;
                }
                let bit = 1u32 << next;
                pending |= bit & !visited;
                visited |= bit;
            }
        }
        if free == NONE {
            return visited;
        }
        while free != NONE {
            let vertex = slice_at(&parent, free, NONE);
            let old = slice_at(&assigned, vertex, NONE);
            slice_set(&mut owner, free, vertex);
            slice_set(&mut assigned, vertex, free);
            free = old;
        }
    }
    0
}

pub(super) fn spill(meta: VRegMeta, slot: &mut AllocLoc, spills: &mut SpillSlots) -> Result<(), MRaError> {
    *slot = if meta.has(VRegMeta::REMAT) {
        AllocLoc::Remat { def_inst: meta.def_inst }
    } else {
        let size = meta.spill_mem_size();
        AllocLoc::Spill { off: spills.alloc_slot(size)?, size }
    };
    Ok(())
}

fn spill_priority(meta: VRegMeta) -> (bool, bool, u64, Reverse<u32>) {
    (
        !meta.has(VRegMeta::REMAT),
        meta.has(VRegMeta::USED_IN_HOT) || (!meta.has(VRegMeta::REMAT) && meta.has(VRegMeta::DEF_IN_HOT)),
        meta.spill_density(),
        Reverse(meta.last_end),
    )
}

type Edge<T> = (usize, usize, T);
type Neighbor<T> = (usize, T);

struct Csr<'a, T> {
    off: &'a [usize],
    data: &'a [Neighbor<T>],
}

impl<T> Csr<'_, T> {
    fn row(&self, v: usize) -> &[Neighbor<T>] {
        self.data.get(slice_at(self.off, v, 0)..slice_at(self.off, v + 1, 0)).unwrap_or_default()
    }
}

/// Counting-sort undirected edges into CSR, then compact duplicates in place.
/// On entry offsets are zero and locations are NONE, one per vertex.
/// The combiner accumulates the weights of repeated copies before ranking them.
fn fill_csr<T: Copy>(
    edges: &[Edge<T>],
    off: &mut [usize],
    data: &mut [Neighbor<T>],
    locations: &mut [usize],
    combine: impl Fn(T, T) -> T,
) {
    let n = off.len() - 1;
    for &(u, v, _) in edges {
        for vertex in [u, v] {
            if let Some(degree) = off.get_mut(vertex + 1) {
                *degree += 1;
            }
        }
    }
    let mut prefix = 0;
    for end in off.iter_mut() {
        prefix += *end;
        *end = prefix;
    }
    // Advancing each row's start leaves its exclusive end in the same slot.
    for &(u, v, value) in edges {
        for (src, dst) in [(u, v), (v, u)] {
            if let Some(at) = off.get_mut(src) {
                slice_set(data, *at, (dst, value));
                *at += 1;
            }
        }
    }
    let mut read = 0;
    let mut write = 0;
    for v in 0..n {
        let end = slice_at(off, v, 0);
        let start = write;
        slice_set(off, v, start);
        for at in read..end {
            if let Some(&(dst, value)) = data.get(at) {
                // Earlier rows only point below start. The position doubles as a row stamp.
                let dst_at = slice_at(locations, dst, NONE);
                if dst_at != NONE && dst_at >= start {
                    if let Some((_, stored)) = data.get_mut(dst_at) {
                        *stored = combine(*stored, value);
                    }
                } else {
                    slice_set(locations, dst, write);
                    slice_set(data, write, (dst, value));
                    write += 1;
                }
            }
        }
        read = end;
    }
    slice_set(off, n, write);
}

#[derive(Clone, Copy)]
struct Link {
    prev: u32,
    next: u32,
}

const UNLINKED: Link = Link { prev: u32::MAX, next: u32::MAX };

#[derive(Clone, Copy)]
struct Vertex {
    link: Link,
    class: u32,
}

#[derive(Clone, Copy)]
struct Class {
    link: Link,
    head: u32,
    split_by: u32,
}

const EMPTY_CLASS: Class = Class { link: UNLINKED, head: u32::MAX, split_by: u32::MAX };

const _: () = {
    assert!(core::mem::size_of::<Link>() == 8);
    assert!(core::mem::size_of::<Vertex>() == 12);
    assert!(core::mem::size_of::<Class>() == 16);
};

struct Partition<'a> {
    vertices: &'a mut [Vertex],
    classes: &'a mut [Class],
    first: u32,
    free: u32,
}

impl Partition<'_> {
    fn remove(&mut self, vertex: u32, entry: Vertex) {
        let Link { prev, next } = entry.link;
        if let Some(p) = self.vertices.get_mut(to_idx(prev)) {
            p.link.next = next;
        } else if let Some(class) = self.classes.get_mut(to_idx(entry.class)) {
            class.head = next;
        }
        if let Some(n) = self.vertices.get_mut(to_idx(next)) {
            n.link.prev = prev;
        }
        let Some(&class) = self.classes.get(to_idx(entry.class)) else { return };
        if class.head == u32::MAX {
            let Link { prev, next } = class.link;
            if let Some(p) = self.classes.get_mut(to_idx(prev)) {
                p.link.next = next;
            } else {
                self.first = next;
            }
            if let Some(n) = self.classes.get_mut(to_idx(next)) {
                n.link.prev = prev;
            }
            slice_set(self.classes, to_idx(entry.class), Class {
                link: Link { prev: u32::MAX, next: self.free },
                ..EMPTY_CLASS
            });
            self.free = entry.class;
        }
        slice_set(self.vertices, to_idx(vertex), Vertex { link: UNLINKED, class: u32::MAX });
    }

    fn refine(&mut self, vertex: u32, pivot: u32) {
        let Some(&entry) = self.vertices.get(to_idx(vertex)) else { return };
        let Some(&class) = self.classes.get(to_idx(entry.class)) else { return };
        // The split is inserted immediately before the source. CSR rows are
        // unique, so none of its moved vertices can move again for this pivot.
        let split = if class.split_by == pivot {
            class.link.prev
        } else {
            let split = self.free;
            let Some(free) = self.classes.get_mut(to_idx(split)) else { return };
            self.free = free.link.next;
            *free = Class {
                link: Link { prev: class.link.prev, next: entry.class },
                ..EMPTY_CLASS
            };
            if let Some(prev) = self.classes.get_mut(to_idx(class.link.prev)) {
                prev.link.next = split;
            } else {
                self.first = split;
            }
            if let Some(old) = self.classes.get_mut(to_idx(entry.class)) {
                old.link.prev = split;
                old.split_by = pivot;
            }
            split
        };
        self.remove(vertex, entry);
        if let Some(dst) = self.classes.get_mut(to_idx(split)) {
            let next = dst.head;
            dst.head = vertex;
            if let Some(n) = self.vertices.get_mut(to_idx(next)) {
                n.link.prev = vertex;
            }
            slice_set(self.vertices, to_idx(vertex), Vertex { link: Link { prev: u32::MAX, next }, class: split });
        }
    }
}

/// Partition-refinement LexBFS. Each neighbor moves once during a refinement;
/// the source class remembers the split destination for the rest of that step.
fn lex_bfs(
    graph: &Csr<'_, ()>, vertices: &[usize], order: &mut Vec<usize>, pos: &mut [usize],
) -> Result<(), MRaError> using alloc: Alloc<'_> {
    // The sentinel must miss both slices. Removing the pivot before refining
    // leaves at most n - 1 nonempty classes, so n slots include a spare even
    // when all u32::MAX usable vertex IDs are present.
    if vertices.len() > pos.len() || pos.len() > to_idx(u32::MAX) {
        return Err(MRaError::FunctionTooLarge);
    }
    let mut links = scratch_vec(Vec::from_elem(Vertex { link: UNLINKED, class: u32::MAX }, pos.len()));
    let mut classes = scratch_vec(Vec::from_elem(EMPTY_CLASS, vertices.len()));
    let mut free = u32::MAX;
    for i in (1..classes.len()).rev() {
        slice_set(&mut classes, i, Class { link: Link { prev: u32::MAX, next: free }, ..EMPTY_CLASS });
        free = list_index(i)?;
    }
    let mut next = u32::MAX;
    for &v in vertices.iter().rev() {
        let id = list_index(v)?;
        if let Some(entry) = links.get_mut(to_idx(next)) {
            entry.link.prev = id;
        }
        slice_set(&mut links, v, Vertex { link: Link { prev: u32::MAX, next }, class: 0 });
        next = id;
    }
    slice_set(&mut classes, 0, Class { head: next, ..EMPTY_CLASS });
    let mut partition = Partition { vertices: &mut links, classes: &mut classes, first: 0, free };
    while let Some(class) = partition.classes.get(to_idx(partition.first))
        && let Some(&entry) = partition.vertices.get(to_idx(class.head))
    {
        let pivot = class.head;
        let v = to_idx(pivot);
        let step = order.len();
        partition.remove(pivot, entry);
        order.push(v);
        slice_set(pos, v, step);
        for &(u, ()) in graph.row(v) {
            partition.refine(list_index(u)?, pivot);
        }
    }
    Ok(())
}

/// Rose–Tarjan–Lueker test on the reverse of the LexBFS order. Bucket vertices
/// by their nearest later neighbor in PEO, so each parent's marks are built once.
fn verify_peo_chordal(
    graph: &Csr<'_, ()>, order: &[usize], pos: &[usize],
) -> Option<usize> using alloc: Alloc<'_> {
    let mut head = scratch_vec(Vec::from_elem(NONE, pos.len()));
    let mut next = scratch_vec(Vec::from_elem(NONE, pos.len()));
    let mut mark = scratch_vec(Vec::from_elem(NONE, pos.len()));
    let mut width = 0;
    for (step, &v) in order.iter().enumerate().rev() {
        let mut parent = NONE;
        let mut parent_pos = 0;
        let mut clique = 1;
        for &(u, ()) in graph.row(v) {
            let at = slice_at(pos, u, NONE);
            if at < step {
                clique += 1;
                if parent == NONE || at > parent_pos {
                    parent = u;
                    parent_pos = at;
                }
            }
        }
        width = width.max(clique);
        if let Some(bucket) = head.get_mut(parent) {
            slice_set(&mut next, v, *bucket);
            *bucket = v;
        }
    }
    for (step, &v) in order.iter().enumerate() {
        for &(u, ()) in graph.row(v) {
            if slice_at(pos, u, NONE) < step {
                slice_set(&mut mark, u, v);
            }
        }
        let mut child = slice_at(&head, v, NONE);
        while child != NONE {
            let child_pos = slice_at(pos, child, NONE);
            for &(u, ()) in graph.row(child) {
                if u != v && slice_at(pos, u, NONE) < child_pos && slice_at(&mark, u, NONE) != v {
                    return None;
                }
            }
            child = slice_at(&next, child, NONE);
        }
    }
    Some(width)
}

fn cap_pressure(
    heads: &[u32],
    events: &[Event],
    bank: &Bank<'_>,
    meta: &[VRegMeta],
    loc: &mut [AllocLoc],
    spills: &mut SpillSlots,
    stats: &mut ChordalRaStats,
) -> Result<(), MRaError> {
    let mut masks = [0; ACTIVE_CAPACITY];
    sweep(heads, events, |active, v| {
        if slice_at(loc, v, AllocLoc::Unassigned) != AllocLoc::Unassigned {
            return Ok(());
        }
        active.insert(v)?;
        for (&u, mask) in active.vertices().iter().zip(masks.iter_mut()) {
            *mask = bank.allowed(*meta.get(u).ok_or(MRaError::FunctionTooLarge)?);
        }
        let witness = pressure_witness(masks.get(..active.len).unwrap_or_default());
        if witness != 0 {
            let (victim, info) = active.vertices().iter().copied().enumerate()
                .filter(|&(i, _)| witness & (1u32 << i) != 0)
                .filter_map(|(_, u)| meta.get(u).map(|&m| (u, m)))
                .min_by_key(|&(u, m)| (spill_priority(m), u))
                .ok_or(MRaError::FunctionTooLarge)?;
            spill(info, loc.get_mut(victim).ok_or(MRaError::FunctionTooLarge)?, spills)?;
            active.remove(victim);
            stats.spills_inserted += 1;
        }
        Ok(())
    })
}

fn interference<const PLANT_SKIP_CONFLICT_EDGE: bool>(
    heads: &[u32], events: &[Event], loc: &[AllocLoc], out: &mut Vec<Edge<()>>, planted_any: &mut bool,
) -> Result<(), MRaError> using alloc: Alloc<'_> {
    let mut planted = None;
    sweep(heads, events, |active, v| {
        if slice_at(loc, v, AllocLoc::Unassigned) != AllocLoc::Unassigned {
            return Ok(());
        }
        active.insert(v)?;
        for &u in active.vertices().iter().take(active.len - 1) {
            let pair = (u.min(v), u.max(v));
            if PLANT_SKIP_CONFLICT_EDGE {
                if !*planted_any {
                    planted = Some(pair);
                    *planted_any = true;
                }
                if planted == Some(pair) {
                    continue;
                }
            }
            out.push((pair.0, pair.1, ()));
        }
        Ok(())
    })
}

fn affinity_row(row: &[Neighbor<u64>]) -> &[Neighbor<u64>] {
    row.get(..row.len().min(MAX_COPY_EDGES_PER_VREG)).unwrap_or_default()
}

/// Discard interfering affinities, then rank the first 16 entries of each row.
/// The rest of the deduplicated row is retained for counting eliminated copies.
fn filter_and_rank_copies(
    graph: &Csr<'_, ()>, off: &mut [usize], data: &mut [Neighbor<u64>],
    blocked: &mut [usize],
) {
    blocked.fill(NONE);
    let mut read = 0;
    let mut write = 0;
    for v in 0..blocked.len() {
        let end = slice_at(off, v + 1, 0);
        let start = write;
        slice_set(off, v, start);
        if read == end {
            continue;
        }
        for &(u, ()) in graph.row(v) {
            slice_set(blocked, u, v);
        }
        for at in read..end {
            if let Some(&(u, w)) = data.get(at)
                && slice_at(blocked, u, NONE) != v
            {
                slice_set(data, write, (u, w));
                write += 1;
            }
        }
        let top_end = write.min(start + MAX_COPY_EDGES_PER_VREG);
        for at in start..top_end {
            let mut best = at;
            let mut key = (0, Reverse(NONE));
            for (i, &(u, w)) in data.get(at..write).unwrap_or_default().iter().enumerate() {
                let candidate = (w, Reverse(u));
                if candidate > key {
                    key = candidate;
                    best = at + i;
                }
            }
            data.swap(at, best);
        }
        read = end;
    }
    slice_set(off, blocked.len(), write);
}

fn propagate_hints(meta: &mut [VRegMeta], bank: &Bank<'_>, vertices: &[usize], copies: &Csr<'_, u64>) {
    for _ in 0..MAX_HINT_PROP_ITERS {
        let mut changed = false;
        for &v in vertices {
            let Some(&m) = meta.get(v) else { continue };
            let allowed = bank.allowed(m);
            for &(u, edge_weight) in affinity_row(copies.row(v)) {
                let Some(&partner) = meta.get(u) else { continue };
                for (hw, weight) in [
                    (partner.fixed_hint_reg, partner.fixed_hint_weight),
                    (partner.fixed_hint2_reg, partner.fixed_hint2_weight),
                ] {
                    if allowed & reg_bit(hw) != 0 && let Some(dst) = meta.get_mut(v) {
                        changed |= dst.propagate_fixed_hint(hw, weight.min(edge_weight));
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
}

fn hinted_register(
    meta: VRegMeta,
    copies: &[Neighbor<u64>],
    loc: &[AllocLoc],
    available: u32,
) -> Option<u8> {
    if available == 0 || (meta.fixed_hint_weight == 0 && copies.is_empty()) {
        return None;
    }
    let mut weights = [0u64; 32];
    let mut add = |hw, weight| {
        if available & reg_bit(hw) != 0
            && let Some(score) = weights.get_mut(usize::from(hw))
        {
            *score = score.saturating_add(weight);
        }
    };
    add(meta.fixed_hint_reg, meta.fixed_hint_weight);
    add(meta.fixed_hint2_reg, meta.fixed_hint2_weight);
    for &(u, weight) in affinity_row(copies) {
        if let Some(hw) = reg_hw(slice_at(loc, u, AllocLoc::Unassigned)) {
            add(hw, weight);
        }
    }
    let mut best = None;
    let mut best_weight = 0;
    for (hw, weight) in (0u8..32).zip(weights) {
        if weight > best_weight {
            best = Some(hw);
            best_weight = weight;
        }
    }
    best
}

/// On a chordal graph with a common palette, reusing colors in reverse PEO
/// attains the clique bound when fixed hints and physical exclusions do not
/// force extra colors. A feasible matching at every program point can still
/// leave a vertex with no available register in this order; spill in that case.
fn color(
    order: &[usize],
    graph: &Csr<'_, ()>,
    copies: &Csr<'_, u64>,
    bank: &Bank<'_>,
    meta: &[VRegMeta],
    loc: &mut [AllocLoc],
    spills: &mut SpillSlots,
    stats: &mut MRaStats,
) -> Result<(), MRaError> {
    let mut used = 0;
    for &v in order {
        let m = *meta.get(v).ok_or(MRaError::FunctionTooLarge)?;
        let mut available = bank.allowed(m);
        for &(u, ()) in graph.row(v) {
            if let Some(hw) = reg_hw(slice_at(loc, u, AllocLoc::Unassigned)) {
                available &= !reg_bit(hw);
            }
        }
        let row = copies.row(v);
        let coalesced = hinted_register(m, row, loc, available);
        let slot = loc.get_mut(v).ok_or(MRaError::FunctionTooLarge)?;
        if let Some(hw) = coalesced.or_else(|| bank.preferred(available, used)) {
            let preg = if m.bank == RegBank::Gpr { PReg::Gpr(hw) } else { PReg::V(hw) };
            *slot = AllocLoc::Reg(preg);
            used |= reg_bit(hw);
            if coalesced.is_some() {
                stats.vregs_coalesced = stats.vregs_coalesced.saturating_add(1);
            }
            // Copy rows are symmetric and deduplicated. Only the second endpoint
            // colored sees an assigned partner, including copies beyond the hint cap.
            for &(u, _) in row {
                if reg_hw(slice_at(loc, u, AllocLoc::Unassigned)) == Some(hw) {
                    stats.chordal.coalesced_copies = stats.chordal.coalesced_copies.saturating_add(1);
                }
            }
        } else {
            spill(m, slot, spills)?;
            stats.chordal.spills_inserted += 1;
        }
    }
    stats.chordal.colors_used += used.count_ones();
    Ok(())
}

fn allocate_bank<const PLANT_SKIP_CONFLICT_EDGE: bool>(
    kind: RegBank,
    raw_copies: &[(u32, u32, u64)],
    meta: &mut [VRegMeta],
    ranges: &[(u32, u32)],
    points: usize,
    pools: &RegPools,
    loc: &mut [AllocLoc],
    spills: &mut SpillSlots,
    stats: &mut MRaStats,
    planted: &mut bool,
) -> Result<(), MRaError> using alloc: Alloc<'_> {
    let eligible = |m: &VRegMeta| m.bank == kind && m.range_len != 0 && !m.has(VRegMeta::COLD_SPLIT);
    if !meta.iter().any(eligible) {
        return Ok(());
    }
    let scratch = pools.scratch_slice(kind);
    let callee = pools.callee_slice(kind);
    let bank = Bank {
        scratch,
        callee,
        mask: scratch.iter().chain(callee).fold(0, |mask, &hw| mask | reg_bit(hw)),
        shift: if kind == RegBank::Gpr { 0 } else { 32 },
    };
    let n = meta.len();
    let mut edges = scratch_vec(Vec::new());
    {
        let buckets = points.checked_mul(2).and_then(|n| n.checked_add(1))
            .ok_or(MRaError::FunctionTooLarge)?;
        let mut heads = scratch_vec(Vec::from_elem(u32::MAX, buckets));
        let mut events = scratch_vec(Vec::new());
        for (v, &m) in meta.iter().enumerate().rev().filter(|(_, m)| eligible(m)) {
            let vertex = list_index(v)?;
            for &(lo, hi) in meta_ranges(ranges, m) {
                // Phase 3 stores inclusive endpoints. Convert [lo, hi] to [lo, hi + 1),
                // including a dead definition's single half-instruction point.
                let last = to_idx(hi);
                if lo > hi || last >= points {
                    return Err(MRaError::FunctionTooLarge);
                }
                let start = to_idx(lo) * 2 + 1;
                let end = (last + 1) * 2;
                let at = list_index(events.len())?;
                let next_start = core::mem::replace(heads.get_mut(start).ok_or(MRaError::FunctionTooLarge)?, at);
                let next_end = core::mem::replace(heads.get_mut(end).ok_or(MRaError::FunctionTooLarge)?, at);
                events.push(Event { vertex, next_start, next_end });
            }
        }
        cap_pressure(&heads, &events, &bank, meta, loc, spills, &mut stats.chordal)?;
        interference::<PLANT_SKIP_CONFLICT_EDGE>(&heads, &events, loc, &mut edges, planted)?;
    }
    let mut vertices = scratch_vec(Vec::new());
    for (v, m) in meta.iter().enumerate() {
        if eligible(m) && slice_at(loc, v, AllocLoc::Unassigned) == AllocLoc::Unassigned {
            vertices.push(v);
        }
    }
    if vertices.is_empty() {
        return Ok(());
    }
    let directed = edges.len().checked_mul(2).ok_or(MRaError::FunctionTooLarge)?;
    // Reuse the LexBFS positions as CSR locations and then interference marks.
    // LexBFS overwrites every surviving vertex before the PEO check reads it.
    let mut pos = scratch_vec(Vec::new());
    let mut off = scratch_vec(Vec::from_elem(0, if directed == 0 { 0 } else { n + 1 }));
    let mut adj = scratch_vec(Vec::from_elem((NONE, ()), directed));
    if directed != 0 {
        pos.resize(n, NONE);
        fill_csr(&edges, &mut off, &mut adj, &mut pos, |(), ()| ());
    }
    drop(edges);
    let graph = Csr { off: &off, data: &adj };

    let mut copy_edges = scratch_vec(Vec::new());
    for &(u, v, w) in raw_copies {
        let (u, v) = (to_idx(u), to_idx(v));
        if w != 0 && u != v && meta.get(u).is_some_and(eligible)
            && meta.get(v).is_some_and(eligible)
            && slice_at(loc, u, AllocLoc::Unassigned) == AllocLoc::Unassigned
            && slice_at(loc, v, AllocLoc::Unassigned) == AllocLoc::Unassigned
        {
            copy_edges.push((u, v, w));
        }
    }
    let directed = copy_edges.len().checked_mul(2).ok_or(MRaError::FunctionTooLarge)?;
    let mut copy_off = scratch_vec(Vec::from_elem(0, if directed == 0 { 0 } else { n + 1 }));
    let mut copy_adj = scratch_vec(Vec::from_elem((NONE, 0), directed));
    let copies = if directed == 0 {
        Csr { off: &[], data: &[] }
    } else {
        pos.clear();
        pos.resize(n, NONE);
        fill_csr(&copy_edges, &mut copy_off, &mut copy_adj, &mut pos, u64::saturating_add);
        filter_and_rank_copies(&graph, &mut copy_off, &mut copy_adj, &mut pos);
        let copies = Csr { off: &copy_off, data: &copy_adj };
        propagate_hints(meta, &bank, &vertices, &copies);
        copies
    };
    drop(copy_edges);

    // With no neighbors LexBFS leaves the nonempty vertex list in input order.
    if adj.is_empty() {
        stats.chordal.max_clique_width += 1;
        return color(&vertices, &graph, &copies, &bank, meta, loc, spills, stats);
    }
    let mut order = scratch_vec(Vec::with_capacity(vertices.len()));
    lex_bfs(&graph, &vertices, &mut order, &mut pos)?;
    if order.len() != vertices.len() {
        return Err(MRaError::FunctionTooLarge);
    }
    if let Some(width) = verify_peo_chordal(&graph, &order, &pos) {
        stats.chordal.max_clique_width += u32::try_from(width).map_err(|_| MRaError::FunctionTooLarge)?;
    } else {
        // Edge-based ParallelCopy definitions can leave machine-SSA lifetimes that
        // do not have a simplicial order. Greedy coloring still checks every edge.
        stats.chordal.chordal_fns = 0;
    }
    color(&order, &graph, &copies, &bank, meta, loc, spills, stats)
}

pub(super) fn allocate<const PLANT_SKIP_CONFLICT_EDGE: bool>(
    raw_copies: &[(u32, u32, u64)],
    meta: &mut [VRegMeta],
    ranges: &[(u32, u32)],
    points: usize,
    pools: &RegPools,
    loc: &mut [AllocLoc],
    spills: &mut SpillSlots,
    stats: &mut MRaStats,
    alloc: Alloc<'_>,
) -> Result<(), MRaError> {
    stats.chordal = ChordalRaStats { chordal_fns: 1, ..ChordalRaStats::default() };
    let mut planted = false;
    for kind in [RegBank::Gpr, RegBank::Fp] {
        with alloc = alloc {
            allocate_bank::<PLANT_SKIP_CONFLICT_EDGE>(
                kind, raw_copies, meta, ranges, points, pools, loc, spills, stats, &mut planted,
            )
        }?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use blaze_own::Alloc;
    use blaze_sim::{Broke, Config, Tape};
    use blaze_tier::{CallClobbers, Os, RegSet};

    use super::{AllocLoc, Csr, NONE, PReg, RegBank, Vec, VRegMeta, fill_csr, lex_bfs, pressure_witness};
    use super::{meta_ranges, reg_hw, scratch_vec, to_idx, verify_peo_chordal};
    use crate::opt::mfunc::{
        FpAluOp, MBlock, MFunc, MFuncOpts, MInstFlags, MOp, MReg, VRegClass, mverify,
    };
    use crate::opt::mra::{MRaOpts, MRaOut, allocate_mfunc, allocate_mfunc_with};

    fn test_alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    fn new_ssa() -> MFunc<'static> {
        MFunc::new(MFuncOpts { os: Os::MacOs, is_ssa: true, ret_live_gprs: 1, alloc: test_alloc() })
    }

    fn check_graph(n: usize, edges: &[(usize, usize, ())], want: Option<usize>) {
        with alloc = test_alloc() {
            let mut off = scratch_vec(Vec::from_elem(0, n + 1));
            let mut adj = scratch_vec(Vec::from_elem((NONE, ()), edges.len() * 2));
            let mut pos = scratch_vec(Vec::from_elem(NONE, n));
            fill_csr(edges, &mut off, &mut adj, &mut pos, |(), ()| ());
            let graph = Csr { off: &off, data: &adj };
            let mut vertices = scratch_vec(Vec::with_capacity(n));
            for v in 0..n {
                vertices.push(v);
            }
            let mut order = scratch_vec(Vec::with_capacity(n));
            lex_bfs(&graph, &vertices, &mut order, &mut pos).expect("small graph");
            assert_eq!(order.len(), n);
            assert_eq!(verify_peo_chordal(&graph, &order, &pos), want);
            if let Some(width) = want {
                let mut colors = scratch_vec(Vec::from_elem(0u32, n));
                let mut used = 0u32;
                for &v in order.iter() {
                    let conflict = graph.row(v).iter().fold(0, |mask, &(u, ())| {
                        mask | colors.get(u).copied().unwrap_or(0)
                    });
                    let bit = 1u32 << (!conflict).trailing_zeros();
                    *colors.get_mut(v).expect("LexBFS vertex") = bit;
                    used |= bit;
                }
                assert_eq!(to_idx(used.count_ones()), width);
            }
        }
    }

    #[test]
    fn sweep_uses_independent_start_and_end_chains() {
        // [0, 0], [0, 1], [1, 1], [2, 2]. Ends precede starts at each point.
        let nil = u32::MAX;
        let heads = [nil, 0, 0, 2, 1, 3, 3];
        let events = [
            super::Event { vertex: 0, next_start: 1, next_end: nil },
            super::Event { vertex: 1, next_start: nil, next_end: 2 },
            super::Event { vertex: 2, next_start: nil, next_end: nil },
            super::Event { vertex: 3, next_start: nil, next_end: nil },
        ];
        let mut seen = 0;
        super::sweep(&heads, &events, |active, v| {
            assert_eq!(v, seen);
            if v == 2 {
                assert_eq!(active.vertices(), &[1]);
            } else if v == 3 {
                assert!(active.vertices().is_empty());
            }
            seen += 1;
            active.insert(v)
        }).expect("four short ranges");
        assert_eq!(seen, 4);
        assert_eq!(super::list_index(to_idx(nil - 1)), Ok(nil - 1));
        assert_eq!(super::list_index(to_idx(nil)), Err(super::MRaError::FunctionTooLarge));
    }

    #[test]
    fn copy_rows_merge_reversed_duplicates_without_leaking_across_gaps() {
        let mut off = [0; 6];
        let mut adj = [(NONE, 0); 8];
        let mut locations = [NONE; 5];
        let edges = [(0, 2, 3), (4, 2, 11), (2, 0, 7), (2, 4, u64::MAX)];
        fill_csr(&edges, &mut off, &mut adj, &mut locations, u64::saturating_add);
        let copies = Csr { off: &off, data: &adj };
        assert_eq!(copies.row(0), &[(2, 10)]);
        assert!(copies.row(1).is_empty());
        assert_eq!(copies.row(2), &[(0, 10), (4, u64::MAX)]);
        assert!(copies.row(3).is_empty());
        assert_eq!(copies.row(4), &[(2, u64::MAX)]);
    }

    #[test]
    fn disjoint_copy_chain_counts_each_affinity_once() {
        let mut f = new_ssa();
        let block = f.new_block(false);
        f.begin_block(block);
        let a = gpr(&mut f);
        let b = gpr(&mut f);
        let c = gpr(&mut f);
        add_imm(&mut f, a, MReg::gpr(0), 1);
        f.push_parallel_copy(&[(b, a)], MInstFlags::NONE);
        f.push_parallel_copy(&[(c, b)], MInstFlags::NONE);
        finish(&mut f, block, c, false);
        let out = allocate_mfunc(&mut f, MRaOpts::default(), test_alloc()).expect("copy chain");
        assert_eq!(mverify(&f), Ok(()));
        assert_eq!(out.stats.chordal.max_clique_width, 1);
        assert_eq!(out.stats.chordal.colors_used, 1);
        assert_eq!(out.stats.chordal.coalesced_copies, 2);
    }

    #[test]
    fn clobbered_live_ranges_spill_without_collisions() {
        let shape = Shape {
            gprs: 24, fps: 20, rounds: 2, call: Some(CallClobbers::C_ABI_ARM64),
            fixed: true, ..Shape::default()
        };
        let out = check_fixture(&mut fixture(shape), shape).expect("live values across a call");
        assert!(out.stats.chordal.spills_inserted > 0);
        assert!(out.stats.spill_slots_used > 0 && out.spill_bytes > 0);
    }

    #[test]
    fn rtl_accepts_chordal_graphs_and_rejects_induced_cycles() {
        check_graph(0, &[], Some(0));
        check_graph(4, &[(0, 1, ()), (1, 2, ()), (2, 3, ()), (3, 0, ())], None);
        check_graph(5, &[(0, 1, ()), (1, 2, ()), (2, 3, ()), (3, 4, ()), (4, 0, ())], None);
        // A tree with an isolated vertex.
        check_graph(7, &[(0, 1, ()), (1, 2, ()), (0, 3, ()), (0, 4, ()), (4, 5, ())], Some(2));
        // Successive intervals of width three, including repeated raw edges.
        check_graph(5, &[
            (0, 1, ()), (1, 0, ()), (0, 2, ()), (1, 2, ()), (1, 3, ()),
            (2, 3, ()), (2, 4, ()), (3, 4, ()),
        ], Some(3));
        // A split graph with clique {0, 1, 2} and a simplicial vertex adjacent to all three.
        check_graph(6, &[
            (0, 1, ()), (0, 2, ()), (1, 2, ()), (0, 3, ()), (1, 3, ()), (2, 3, ()),
            (1, 4, ()), (2, 4, ()), (0, 5, ()),
        ], Some(4));
        check_graph(4, &[
            (0, 1, ()), (0, 2, ()), (0, 3, ()), (1, 2, ()), (1, 3, ()), (2, 3, ()),
        ], Some(4));
    }

    #[test]
    fn pressure_detects_mixed_mask_hall_deficiency() {
        // No equal-mask group exceeds its own capacity. The first three vertices
        // still share just two choices, even though the full union has four.
        assert_eq!(pressure_witness(&[0b0011, 0b0010, 0b0001, 0b1100]), 0b0111);
        assert_eq!(pressure_witness(&[0b0011, 0b0010, 0b0101, 0b1100]), 0);
        assert_eq!(pressure_witness(&[0b0011, 0]), 0b10);
    }

    fn oracle(meta: &[VRegMeta], ranges: &[(u32, u32)], loc: &[AllocLoc]) -> Result<(), &'static str> {
        if meta.len() != loc.len() {
            return Err("allocation has the wrong number of virtual registers");
        }
        for (v, (&m, &allocation)) in meta.iter().zip(loc).enumerate() {
            let AllocLoc::Reg(preg) = allocation else {
                if m.range_len != 0 && allocation == AllocLoc::Unassigned {
                    return Err("live virtual register is unassigned");
                }
                continue;
            };
            // These fixtures use the default bank options, with no leaf FP/LR allocation.
            let bit = match preg {
                PReg::Gpr(hw @ (0..=15 | 19..=28)) if m.bank == RegBank::Gpr => hw,
                PReg::V(hw @ 0..=28) if m.bank == RegBank::Fp => 32 + hw,
                _ => return Err("illegal allocated register"),
            };
            if m.forbidden_phys.0 & (1u64 << bit) != 0 {
                return Err("forbidden register");
            }
            // Compare segments directly, independently of event buckets, CSR or PEO.
            for (&other, &other_loc) in meta.iter().zip(loc).take(v) {
                if other_loc == allocation && meta_ranges(ranges, m).iter().any(|&(lo, hi)| {
                    meta_ranges(ranges, other).iter().any(|&(start, end)| lo.max(start) <= hi.min(end))
                }) {
                    return Err("overlapping live virtual registers share a physical register");
                }
            }
        }
        Ok(())
    }

    fn gpr(f: &mut MFunc<'_>) -> MReg {
        MReg::V(f.alloc_vreg(VRegClass::Gpr64))
    }

    fn add_imm(f: &mut MFunc<'_>, dst: MReg, rn: MReg, imm12: u16) {
        f.push_inst(MOp::AddImm { dst, rn, imm12, shift12: false, wide: true, sets_flags: false }, MInstFlags::NONE);
    }

    fn imm(f: &mut MFunc<'_>, dst: MReg, imm: u64) {
        f.push_inst(MOp::MovImm { dst, imm, wide: true }, MInstFlags::REMATERIALIZABLE);
    }

    fn sum(f: &mut MFunc<'_>, rn: MReg, rm: MReg) -> MReg {
        let dst = gpr(f);
        f.push_inst(MOp::AddReg { dst, rn, rm, shift: None, wide: true, sets_flags: false }, MInstFlags::NONE);
        dst
    }

    fn decrement(f: &mut MFunc<'_>, counter: MReg) -> MReg {
        let dst = gpr(f);
        f.push_inst(MOp::SubImm {
            dst, rn: counter, imm12: 1, shift12: false, wide: true, sets_flags: false,
        }, MInstFlags::NONE);
        dst
    }

    fn branch(f: &mut MFunc<'_>, target: MBlock) {
        f.push_inst(MOp::B { target }, MInstFlags::TERMINATOR);
    }

    fn finish(f: &mut MFunc<'_>, block: MBlock, result: MReg, fixed: bool) {
        let x0 = MReg::gpr(0);
        if fixed {
            f.push_parallel_copy(&[(x0, result)], MInstFlags::NONE);
        } else {
            add_imm(f, x0, result, 0);
        }
        f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        f.end_block(block);
        f.rebuild_cfg(test_alloc());
    }

    #[test]
    fn planted_edge_omission_causes_an_observable_collision() {
        fn run<const PLANT: bool>() -> Result<(), &'static str> {
            let mut f = new_ssa();
            let b = f.new_block(false);
            f.begin_block(b);
            let a = gpr(&mut f);
            let c = gpr(&mut f);
            imm(&mut f, a, 17);
            imm(&mut f, c, 31);
            let result = sum(&mut f, a, c);
            finish(&mut f, b, result, false);
            assert_eq!(mverify(&f), Ok(()));
            let mut collision = Ok(());
            allocate_mfunc_with::<PLANT>(&mut f, MRaOpts::default(), test_alloc(), |m, r, a| {
                collision = oracle(m, r, a);
            }).expect("allocation");
            assert_eq!(mverify(&f), Ok(()));
            collision
        }
        assert_eq!(run::<false>(), Ok(()));
        assert_eq!(run::<true>(), Err("overlapping live virtual registers share a physical register"));
    }

    #[derive(Clone, Copy, Default)]
    struct Shape {
        gprs: u16,
        fps: u16,
        rounds: u16,
        arms: u8,
        nested: bool,
        call: Option<CallClobbers>,
        fixed: bool,
        reserved: u32,
    }

    struct Fixture {
        func: MFunc<'static>,
        calls: Option<(u32, CallClobbers)>,
        gprs: std::vec::Vec<MReg>,
        fps: std::vec::Vec<MReg>,
    }

    fn fixture(shape: Shape) -> Fixture {
        let mut f = new_ssa();
        let entry = f.new_block(false);
        let outer = f.new_block(false);
        let exit = f.new_block(false);
        f.begin_block(entry);
        let base = gpr(&mut f);
        add_imm(&mut f, base, MReg::gpr(0), 0);
        let call_target = shape.call.map(|_| {
            let target = gpr(&mut f);
            add_imm(&mut f, target, MReg::gpr(1), 0);
            target
        });
        let mut gprs = std::vec::Vec::new();
        for i in 1..=shape.gprs {
            let v = gpr(&mut f);
            if i.is_multiple_of(4) {
                imm(&mut f, v, u64::from(i));
            } else {
                add_imm(&mut f, v, base, i);
            }
            gprs.push(v);
        }
        let mut fps = std::vec::Vec::new();
        for i in 1..=shape.fps {
            let int = gpr(&mut f);
            add_imm(&mut f, int, base, i);
            let v = MReg::V(f.alloc_vreg(VRegClass::Fp64));
            f.push_inst(MOp::FpAlu {
                op: FpAluOp::Ucvtf { int_wide: true }, dst: v, rn: int, rm: None, ra: None, double: true,
            }, MInstFlags::NONE);
            fps.push(v);
        }

        let a_init = gpr(&mut f);
        let b_init = gpr(&mut f);
        let count_init = gpr(&mut f);
        imm(&mut f, a_init, 5);
        imm(&mut f, b_init, 19);
        imm(&mut f, count_init, u64::from(shape.rounds));
        let a = gpr(&mut f);
        let b = gpr(&mut f);
        let counter = gpr(&mut f);
        f.push_parallel_copy(&[(a, a_init), (b, b_init), (counter, count_init)], MInstFlags::NONE);
        let mut dispatch = entry;
        // A chain of conditional dispatch blocks fans out to separate edges into the loop.
        for bit in 0..shape.arms {
            let arm = f.new_block(false);
            let next = f.new_block(false);
            f.push_inst(MOp::Tbz { rt: base, bit, target: arm }, MInstFlags::TERMINATOR);
            branch(&mut f, next);
            f.end_block(dispatch);
            f.begin_block(arm);
            branch(&mut f, outer);
            f.end_block(arm);
            f.begin_block(next);
            dispatch = next;
        }
        branch(&mut f, outer);
        f.end_block(dispatch);

        f.begin_block(outer);
        let latch = if shape.nested {
            let init = gpr(&mut f);
            let inner_count = gpr(&mut f);
            imm(&mut f, init, 3);
            f.push_parallel_copy(&[(inner_count, init)], MInstFlags::NONE);
            let inner = f.new_block(false);
            let latch = f.new_block(false);
            branch(&mut f, inner);
            f.end_block(outer);
            f.begin_block(inner);
            let next = decrement(&mut f, inner_count);
            f.push_parallel_copy(&[(inner_count, next)], MInstFlags::NONE);
            f.push_inst(MOp::Cbnz { rt: inner_count, target: inner, wide: true }, MInstFlags::TERMINATOR);
            branch(&mut f, latch);
            f.end_block(inner);
            f.begin_block(latch);
            latch
        } else {
            outer
        };
        if shape.fixed {
            f.push_inst(MOp::MovImm { dst: MReg::gpr(10), imm: 42, wide: true }, MInstFlags::NONE);
        }
        let calls = call_target.zip(shape.call).map(|(target, clobbers)| {
            let at = f.push_inst(MOp::Blr { target }, MInstFlags::CALL);
            (at.0, clobbers)
        });
        let next = decrement(&mut f, counter);
        f.push_parallel_copy(&[(a, b), (b, a), (counter, next)], MInstFlags::NONE);
        f.push_inst(MOp::Cbnz { rt: counter, target: outer, wide: true }, MInstFlags::TERMINATOR);
        branch(&mut f, exit);
        f.end_block(latch);

        f.begin_block(exit);
        let mut result = sum(&mut f, a, a);
        result = sum(&mut f, result, b);
        for &v in &gprs {
            result = sum(&mut f, result, v);
        }
        for &v in &fps {
            let int = gpr(&mut f);
            f.push_inst(MOp::FpAlu {
                op: FpAluOp::Fcvtzu { int_wide: true }, dst: int, rn: v, rm: None, ra: None, double: true,
            }, MInstFlags::NONE);
            result = sum(&mut f, result, int);
        }
        finish(&mut f, exit, result, shape.fixed);
        Fixture { func: f, calls, gprs, fps }
    }

    fn check_fixture(input: &mut Fixture, shape: Shape) -> Result<MRaOut, Broke> {
        assert!(input.func.is_ssa);
        mverify(&input.func).map_err(|why| Broke::Harness(format!("input verification: {why:?}")))?;
        let mut valid = Ok(());
        let opts = MRaOpts {
            call_clobbers: input.calls.as_slice(),
            reserved_gprs: shape.reserved,
            ..MRaOpts::default()
        };
        let (gprs, fps) = (&input.gprs, &input.fps);
        let out = allocate_mfunc_with::<false>(&mut input.func, opts, test_alloc(), |m, r, loc| {
            valid = oracle(m, r, loc);
            if loc.iter().any(|&a| matches!(a, AllocLoc::Reg(PReg::Gpr(hw))
                if (shape.reserved >> hw) & 1 != 0))
            {
                valid = Err("reserved GPR allocated");
            }
            for (shift, regs) in [(0, gprs), (32, fps)] {
                for &operand in regs {
                    if let MReg::V(v) = operand
                        && let Some(hw) = loc.get(to_idx(v.0)).copied().and_then(reg_hw)
                    {
                        let fixed_mask = if shape.fixed { 1 << 10 } else { 0 };
                        let excluded = shape.call.map_or(0, |call| call.clobbered.0) | fixed_mask;
                        if excluded & (1u64 << (shift + u32::from(hw))) != 0 {
                            valid = Err("live value uses a register overwritten in the loop");
                        }
                    }
                }
            }
        }).map_err(|why| Broke::Oracle(format!("allocation: {why:?}")))?;
        valid.map_err(|why| Broke::Oracle(why.into()))?;
        mverify(&input.func).map_err(|why| Broke::Oracle(format!("output verification: {why:?}")))?;
        if input.func.is_ssa || !input.func.copy_pairs.is_empty()
            || input.func.ops.iter().any(|op| matches!(op, MOp::ParallelCopy { .. }))
        {
            return Err(Broke::Oracle("allocation left unlowered machine SSA".into()));
        }
        let stats = out.stats.chordal;
        if stats.chordal_fns != 1 || stats.max_clique_width == 0 {
            return Err(Broke::Oracle(format!("expected a nonempty chordal graph: {stats:?}")));
        }
        if shape.call.is_none() && shape.reserved == 0 && !shape.fixed
            && stats.spills_inserted == 0 && stats.colors_used != stats.max_clique_width
        {
            return Err(Broke::Oracle(format!("color count exceeds clique width: {stats:?}")));
        }
        Ok(out)
    }

    #[test]
    fn live_allocator_is_optimal_on_unconstrained_machine_ssa() {
        for (arms, nested, fps) in [(0, false, 0), (1, false, 0), (8, false, 5), (3, true, 6)] {
            let shape = Shape { gprs: 9, fps, rounds: 5, arms, nested, ..Shape::default() };
            let mut input = fixture(shape);
            // Exercise the public production entry point as well as the observation seam.
            let out = allocate_mfunc(&mut input.func, MRaOpts::default(), test_alloc()).expect("allocation");
            assert_eq!(mverify(&input.func), Ok(()));
            let stats = out.stats.chordal;
            assert_eq!(stats.chordal_fns, 1);
            assert_eq!(stats.spills_inserted, 0);
            assert!(stats.max_clique_width > 0);
            assert_eq!(stats.colors_used, stats.max_clique_width);
            assert!(stats.coalesced_copies > 0);
        }

        let mut empty = new_ssa();
        let block = empty.new_block(false);
        empty.begin_block(block);
        empty.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        empty.end_block(block);
        let out = allocate_mfunc(&mut empty, MRaOpts::default(), test_alloc()).expect("empty allocation");
        assert_eq!(out.stats.chordal.chordal_fns, 1);
        assert_eq!(out.stats.chordal.max_clique_width, 0);
        assert_eq!(out.stats.chordal.colors_used, 0);
    }

    #[test]
    fn simultaneous_point_definitions_use_distinct_colors_in_each_bank() {
        let mut f = new_ssa();
        let b = f.new_block(false);
        f.begin_block(b);
        let a = gpr(&mut f);
        let c = gpr(&mut f);
        let x = MReg::V(f.alloc_vreg(VRegClass::Fp64));
        let y = MReg::V(f.alloc_vreg(VRegClass::Fp64));
        let z = MReg::V(f.alloc_vreg(VRegClass::Fp64));
        f.push_parallel_copy(&[
            (a, MReg::gpr(0)), (c, MReg::gpr(1)),
            (x, MReg::vec(0)), (y, MReg::vec(1)), (z, MReg::vec(2)),
        ], MInstFlags::NONE);
        f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        f.end_block(b);
        let out = allocate_mfunc(&mut f, MRaOpts::default(), test_alloc()).expect("allocation");
        assert_eq!(out.stats.chordal.chordal_fns, 1);
        assert_eq!(out.stats.chordal.max_clique_width, 5);
        assert_eq!(out.stats.chordal.colors_used, 5);
        assert_eq!(out.stats.chordal.spills_inserted, 0);
    }

    #[test]
    fn secondary_fixed_hint_is_used_when_primary_is_reserved() {
        let mut f = new_ssa();
        let block = f.new_block(false);
        f.begin_block(block);
        let value = gpr(&mut f);
        f.push_parallel_copy(&[(value, MReg::gpr(0))], MInstFlags::NONE);
        f.push_parallel_copy(&[(MReg::gpr(1), value)], MInstFlags::NONE);
        f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        f.end_block(block);

        let opts = MRaOpts { reserved_gprs: 1, ..MRaOpts::default() };
        let out = allocate_mfunc(&mut f, opts, test_alloc()).expect("allocation");
        assert_eq!(mverify(&f), Ok(()));
        assert_eq!(out.stats.vregs_coalesced, 1);
        assert_eq!(f.ops.len(), 2);
        assert!(matches!(
            f.ops.first(),
            Some(MOp::Mov { dst, src, wide: true })
                if *dst == MReg::gpr(1) && *src == MReg::gpr(0)
        ));
    }

    #[test]
    fn simulator_checks_assignments_across_random_pressure_and_cfgs() {
        let peak = Shape { gprs: 42, fps: 36, rounds: 2, arms: 2, ..Shape::default() };
        let out = check_fixture(&mut fixture(peak), peak).expect("high pressure in both banks");
        assert!(out.stats.vregs_rematerialized > 0);
        assert!(out.stats.spill_slots_used > 0);
        blaze_sim::check(Config::cases(160), |tape: &Tape| -> Result<(), Broke> {
            let call = match tape.int_in(0u8..=2, "call convention") {
                0 => None,
                1 => Some(CallClobbers::C_ABI_ARM64),
                _ => Some(CallClobbers { clobbered: RegSet(tape.next_u64("IPRA clobbers")) }),
            };
            let shape = Shape {
                gprs: tape.int_in(0..=42, "live GPRs"),
                fps: tape.int_in(0..=36, "live FPs"),
                rounds: tape.int_in(1..=9, "loop trips"),
                arms: tape.int_in(0..=7, "dispatch arms"),
                nested: tape.coin("nested loop"),
                call,
                fixed: tape.coin("fixed return hint"),
                reserved: if tape.coin("reserved x23") { 1 << 23 } else { 0 },
            };
            check_fixture(&mut fixture(shape), shape)?;
            Ok(())
        });
    }

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    fn native_parity(shape: Shape) -> MRaOut {
        use crate::opt::mra::tests::{compile_executable, junk_callee};

        let mut input = fixture(shape);
        let out = check_fixture(&mut input, shape).expect("verified allocation");
        let alloc = test_alloc();
        let callee = junk_callee(alloc);
        let frame = MRaOut {
            used_callee_saved_gprs: out.used_callee_saved_gprs | if shape.call.is_some() { 1 << 30 } else { 0 },
            ..out
        };
        let exec = compile_executable(&input.func, &frame, alloc);
        // SAFETY: Both mappings are live AAPCS64 functions. The caller takes X0 and X1
        // as inputs, returns X0, and the frame saves modified nonvolatile registers and LR.
        let call: extern "C" fn(u64, u64) -> u64 = unsafe { exec.as_fn() };
        for base in [0u64, 1, 42, 0x1234] {
            let swap = if shape.rounds.is_multiple_of(2) { 2 * 5 + 19 } else { 2 * 19 + 5 };
            let gprs: u64 = (1..=u64::from(shape.gprs))
                .map(|i| if i.is_multiple_of(4) { i } else { base + i })
                .sum();
            let fps: u64 = (1..=u64::from(shape.fps)).map(|i| base + i).sum();
            assert_eq!(call(base, callee.code_address()), swap + gprs + fps);
        }
        out
    }

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    #[test]
    fn apple_silicon_unspilled_loop_with_phi_swaps() {
        let out = native_parity(Shape { gprs: 18, fps: 12, rounds: 7, arms: 3, ..Shape::default() });
        assert_eq!(out.stats.chordal.spills_inserted, 0);
        assert_eq!(out.stats.chordal.colors_used, out.stats.chordal.max_clique_width);
        assert!(out.stats.chordal.coalesced_copies > 0);
    }

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    #[test]
    fn apple_silicon_spills_both_banks_across_calls() {
        let out = native_parity(Shape {
            gprs: 38, fps: 33, rounds: 4, arms: 2, call: Some(CallClobbers::C_ABI_ARM64),
            ..Shape::default()
        });
        assert!(out.stats.chordal.spills_inserted > 0 && out.spill_bytes > 0);
        assert_ne!(out.used_callee_saved_fps, 0);
    }

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    #[test]
    fn apple_silicon_nested_loop_preserves_live_values_across_calls() {
        let out = native_parity(Shape {
            gprs: 4, fps: 3, rounds: 5, arms: 4, nested: true, call: Some(CallClobbers::C_ABI_ARM64),
            ..Shape::default()
        });
        assert_ne!(out.used_callee_saved_gprs, 0);
        assert_eq!(out.stats.chordal.spills_inserted, 0);
    }
}
