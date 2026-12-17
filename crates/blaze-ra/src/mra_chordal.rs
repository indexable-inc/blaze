//! Pressure capping and chordal coloring for the AArch64 register banks.
//!
//! The sweeps are linear in program points and input segments for the fixed-size
//! AArch64 banks. A segment start can encounter the same edge as another start
//! of the same value. CSR compaction removes those repeats before the linear
//! passes over vertices and distinct interference or copy edges.

use core::cmp::Reverse;

use blaze_cfg_layout::scalar::trunc_u32;
use blaze_own::{Alloc, cap::Vec};

use super::mfunc::PReg;
use super::mra::{
    AllocLoc, MRaError, MRaStats, RegBank, RegPools, SpillSlots, VRegMeta, meta_ranges,
    slice_at, slice_set, to_idx,
};
use crate::scratch_vec;

#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct ChordalRaStats {
    /// One when both banks had a verified perfect elimination order.
    pub chordal_fns: u32,
    /// Sum of verified clique numbers after pointwise pressure capping,
    /// before additional spills for incompatible register palettes.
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

struct Bank {
    mask: u32,
    // Ascending runs preserve the caller's exact scratch preference.
    // Each run is one mask, including sparse runs with reserved holes.
    runs: [u32; ACTIVE_CAPACITY - 1],
    shift: u8,
    count: u8,
}

const _: () = assert!(core::mem::size_of::<Bank>() == 124);

impl Bank {
    fn new(pools: &RegPools, kind: RegBank) -> Self {
        let mut bank = Self {
            mask: 0,
            shift: if kind == RegBank::Gpr { 0 } else { 32 },
            runs: [0; ACTIVE_CAPACITY - 1],
            count: 0,
        };
        // At most 29 distinct registers, so even descending order fits.
        let mut regs = pools.scratch_slice(kind).iter()
            .chain(pools.callee_slice(kind)).copied().peekable();
        for run in &mut bank.runs {
            let Some(mut previous) = regs.next() else { break };
            *run = reg_bit(previous);
            while let Some(hw) = regs.next_if(|&hw| hw > previous) {
                *run |= reg_bit(hw);
                previous = hw;
            }
            bank.mask |= *run;
            bank.count += 1;
        }
        bank
    }

    fn allowed(&self, meta: VRegMeta) -> u32 {
        let forbidden = meta.forbidden_phys.0 >> self.shift;
        self.mask & !trunc_u32(forbidden)
    }

    fn preferred(&self, available: u32, used: u32) -> Option<u8> {
        let reuse = available & used;
        let candidates = if reuse != 0 { reuse } else { available };
        for &run in self.runs.iter().take(usize::from(self.count)) {
            let choices = run & candidates;
            if choices != 0 {
                let [hw, ..] = choices.trailing_zeros().to_le_bytes();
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
        AllocLoc::Unassigned | AllocLoc::Reg(PReg::Sp | PReg::Xzr | PReg::Nzcv) | AllocLoc::Spill { .. } | AllocLoc::Remat { .. } => None,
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
    len: u32,
    // Keep the event's vertex ID until indexing the graph or metadata.
    vertices: [u32; ACTIVE_CAPACITY],
}

const _: () = assert!(core::mem::size_of::<Active>() == 124);

impl Active {
    fn vertices(&self) -> &[u32] {
        self.vertices.get(..to_idx(self.len)).unwrap_or_default()
    }

    fn remove(&mut self, vertex: u32) {
        if let Some(at) = self.vertices().iter().position(|&v| v == vertex) {
            self.len -= 1;
            let last = slice_at(&self.vertices, to_idx(self.len), u32::MAX);
            slice_set(&mut self.vertices, at, last);
        }
    }

    fn insert(&mut self, vertex: u32) -> Result<(), MRaError> {
        // Phase 3 merges overlapping and adjacent segments of each vertex.
        if self.vertices().contains(&vertex) {
            return Err(MRaError::FunctionTooLarge);
        }
        let slot = self.vertices.get_mut(to_idx(self.len)).ok_or(MRaError::FunctionTooLarge)?;
        *slot = vertex;
        self.len += 1;
        Ok(())
    }
}

fn sweep(
    heads: &[u32],
    events: &[Event],
    mut start: impl FnMut(&mut Active, u32, u32) -> Result<(), MRaError>,
) -> Result<(), MRaError> {
    let mut active = Active { vertices: [u32::MAX; ACTIVE_CAPACITY], len: 0 };
    for (bucket, &head) in heads.iter().enumerate() {
        let mut next = head;
        while let Some(event) = events.get(to_idx(next)) {
            if bucket % 2 == 0 {
                active.remove(event.vertex);
                next = event.next_end;
            } else {
                start(&mut active, event.vertex, list_index(bucket / 2)?)?;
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

fn spill_priority(meta: VRegMeta, next: u32) -> (bool, bool, Reverse<u32>, u64, Reverse<u32>) {
    (
        !meta.has(VRegMeta::REMAT),
        meta.has(VRegMeta::USED_IN_HOT) || (!meta.has(VRegMeta::REMAT) && meta.has(VRegMeta::DEF_IN_HOT)),
        Reverse(next),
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
        slice_set(classes.as_mut_slice(), i, Class { link: Link { prev: u32::MAX, next: free }, ..EMPTY_CLASS });
        free = list_index(i)?;
    }
    let mut next = u32::MAX;
    for &v in vertices.iter().rev() {
        let id = list_index(v)?;
        if let Some(entry) = links.as_mut_slice().get_mut(to_idx(next)) {
            entry.link.prev = id;
        }
        slice_set(links.as_mut_slice(), v, Vertex { link: Link { prev: u32::MAX, next }, class: 0 });
        next = id;
    }
    slice_set(classes.as_mut_slice(), 0, Class { head: next, ..EMPTY_CLASS });
    let mut partition = Partition { vertices: links.as_mut_slice(), classes: classes.as_mut_slice(), first: 0, free };
    while let Some(class) = partition.classes.get(to_idx(partition.first)) {
        let &entry = partition.vertices.get(to_idx(class.head)).ok_or(MRaError::FunctionTooLarge)?;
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

/// Rose–Tarjan–Lueker test and preorder of the live definition forest.
/// In strict SSA, the last preceding neighbor is the nearest dominating
/// definition still live at this definition. Projecting out dead ancestors
/// suffices: every conflict joins an ancestor and descendant in this forest.
/// For edge-defined values verify this property before using the order.
fn verify_peo_chordal(
    graph: &Csr<'_, ()>, order: &[usize], pos: &[usize], preorder: &mut Vec<usize>,
) -> Option<usize> using alloc: Alloc<'_> {
    let mut head = scratch_vec(Vec::from_elem(NONE, pos.len()));
    let mut next = scratch_vec(Vec::from_elem(NONE, pos.len()));
    let mut mark = scratch_vec(Vec::from_elem(NONE, pos.len()));
    let mut root = NONE;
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
        if let Some(bucket) = head.as_mut_slice().get_mut(parent) {
            slice_set(next.as_mut_slice(), v, *bucket);
            *bucket = v;
        } else {
            *next.as_mut_slice().get_mut(v)? = root;
            root = v;
        }
    }
    for (step, &v) in order.iter().enumerate() {
        for &(u, ()) in graph.row(v) {
            if slice_at(pos, u, NONE) < step {
                slice_set(mark.as_mut_slice(), u, v);
            }
        }
        let mut child = slice_at(head.as_slice(), v, NONE);
        while child != NONE {
            let child_pos = slice_at(pos, child, NONE);
            for &(u, ()) in graph.row(child) {
                if u != v && slice_at(pos, u, NONE) < child_pos && slice_at(mark.as_slice(), u, NONE) != v {
                    return None;
                }
            }
            child = slice_at(next.as_slice(), child, NONE);
        }
    }
    // Reuse marks as a stack of deferred siblings. This also handles
    // a deep chain without recursion or repeated scans of ancestor rows.
    let mut depth = 0;
    let mut v = root;
    while v != NONE {
        preorder.push(v);
        let child = *head.as_slice().get(v)?;
        let sibling = *next.as_slice().get(v)?;
        if child != NONE {
            *mark.as_mut_slice().get_mut(depth)? = sibling;
            depth += 1;
            v = child;
        } else {
            v = sibling;
        }
        while v == NONE && depth != 0 {
            depth -= 1;
            v = *mark.as_slice().get(depth)?;
        }
    }
    Some(width)
}

/// Uses are stable CSR rows in dominance order. Each cursor passes each
/// operand once, including repeated operands in a single parallel copy.
/// The next use is in this static traversal, not a prediction of branch
/// outcomes. Within a spill-cost tier evict the furthest next use (MIN).
struct NextUses<'a> {
    offsets: &'a [u32],
    points: &'a [u32],
    cursors: &'a mut [u32],
}

impl NextUses<'_> {
    fn at(&mut self, v: usize, point: u32) -> u32 {
        if let (Some(&end), Some(cursor)) = (self.offsets.get(v + 1), self.cursors.get_mut(v)) {
            if let Some(row) = self.points.get(to_idx(*cursor)..to_idx(end)) {
                for &next in row {
                    if next >= point {
                        return next;
                    }
                    *cursor += 1;
                }
            }
        }
        u32::MAX
    }
}

fn cap_pressure(
    uses: &mut NextUses<'_>,
    heads: &[u32],
    events: &[Event],
    bank: &Bank,
    meta: &[VRegMeta],
    loc: &mut [AllocLoc],
    spills: &mut SpillSlots,
    stats: &mut ChordalRaStats,
) -> Result<(), MRaError> {
    let mut masks = [0; ACTIVE_CAPACITY];
    sweep(heads, events, |active, v, point| {
        if slice_at(loc, to_idx(v), AllocLoc::Unassigned) != AllocLoc::Unassigned {
            return Ok(());
        }
        active.insert(v)?;
        for (&u, mask) in active.vertices().iter().zip(masks.iter_mut()) {
            *mask = bank.allowed(*meta.get(to_idx(u)).ok_or(MRaError::FunctionTooLarge)?);
        }
        let witness = pressure_witness(masks.get(..to_idx(active.len)).unwrap_or_default());
        if witness != 0 {
            let (victim, info) = active.vertices().iter().copied().enumerate()
                .filter(|&(i, _)| witness & (1u32 << i) != 0)
                .filter_map(|(_, u)| meta.get(to_idx(u)).map(|&m| (u, m)))
                .min_by_key(|&(u, m)| (spill_priority(m, uses.at(to_idx(u), point)), u))
                .ok_or(MRaError::FunctionTooLarge)?;
            spill(info, loc.get_mut(to_idx(victim)).ok_or(MRaError::FunctionTooLarge)?, spills)?;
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
    sweep(heads, events, |active, v, _point| {
        if slice_at(loc, to_idx(v), AllocLoc::Unassigned) != AllocLoc::Unassigned {
            return Ok(());
        }
        active.insert(v)?;
        for &u in active.vertices().iter().take(to_idx(active.len) - 1) {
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
            out.push((to_idx(pair.0), to_idx(pair.1), ()));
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
            if let Some(&(u, w)) = data.get(at) {
                if slice_at(blocked, u, NONE) == v { continue; }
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

fn propagate_hints(meta: &mut [VRegMeta], bank: &Bank, vertices: &[usize], copies: &Csr<'_, u64>) {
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
                    if allowed & reg_bit(hw) != 0 {
                        if let Some(dst) = meta.get_mut(v) {
                            changed |= dst.propagate_fixed_hint(hw, weight.min(edge_weight));
                        }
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
        if available & reg_bit(hw) != 0 {
            // reg_bit returns zero for every index outside this 32-entry bank.
            if let Some(score) = weights.get_mut(usize::from(hw)) {
                *score = score.saturating_add(weight);
            }
        }
    };
    add(meta.fixed_hint_reg, meta.fixed_hint_weight);
    add(meta.fixed_hint2_reg, meta.fixed_hint2_weight);
    for &(u, weight) in affinity_row(copies) {
        if let Some(hw) = reg_hw(slice_at(loc, u, AllocLoc::Unassigned)) {
            add(hw, weight);
        }
    }
    let mut best = 0u32;
    let mut best_weight = 0;
    for (hw, weight) in (0u8..32).zip(weights) {
        if weight > best_weight {
            best = reg_bit(hw);
            best_weight = weight;
        } else if weight != 0 && weight == best_weight {
            best |= reg_bit(hw);
        }
    }
    let [hw, ..] = best.trailing_zeros().to_le_bytes();
    (best != 0).then_some(hw)
}

/// Pointwise Hall feasibility alone cannot guarantee list coloring:
/// separate calls may leave different palettes for intersecting subtrees.
/// Bound the number of earlier neighbors that can consume a color here.
/// On ordinary SSA with a common palette this removes nothing. On general
/// machine edge copies it also bounds the number of colored predecessors
/// even if the contracted graph contains an induced cycle.
fn cap_palettes(
    order: &[usize], graph: &Csr<'_, ()>, bank: &Bank, meta: &[VRegMeta],
    loc: &mut [AllocLoc], spills: &mut SpillSlots, stats: &mut ChordalRaStats,
    positions: &mut [usize],
) -> Result<(), MRaError> {
    for (i, &v) in order.iter().enumerate() {
        *positions.get_mut(v).ok_or(MRaError::FunctionTooLarge)? = i;
    }
    for (i, &v) in order.iter().enumerate() {
        let m = *meta.get(v).ok_or(MRaError::FunctionTooLarge)?;
        let palette = bank.allowed(m);
        let mut competitors = 0;
        for &(u, ()) in graph.row(v) {
            if *positions.get(u).ok_or(MRaError::FunctionTooLarge)? < i
                && *loc.get(u).ok_or(MRaError::FunctionTooLarge)? == AllocLoc::Unassigned
                && bank.allowed(*meta.get(u).ok_or(MRaError::FunctionTooLarge)?) & palette != 0
            {
                competitors += 1;
            }
        }
        if competitors >= palette.count_ones() {
            spill(m, loc.get_mut(v).ok_or(MRaError::FunctionTooLarge)?, spills)?;
            stats.spills_inserted += 1;
        }
    }
    Ok(())
}

/// Each surviving definition has a free color regardless of affinity
/// decisions. Accumulate forbidden colors once per edge, then select once.
fn color(
    order: &[usize],
    graph: &Csr<'_, ()>,
    copies: &Csr<'_, u64>,
    bank: &Bank,
    meta: &[VRegMeta],
    loc: &mut [AllocLoc],
    stats: &mut MRaStats,
) -> Result<(), MRaError> {
    let mut used = 0;
    for &v in order {
        if *loc.get(v).ok_or(MRaError::FunctionTooLarge)? != AllocLoc::Unassigned {
            continue;
        }
        let m = *meta.get(v).ok_or(MRaError::FunctionTooLarge)?;
        let mut live_colors = 0u32;
        for &(u, ()) in graph.row(v) {
            if let Some(hw) = reg_hw(slice_at(loc, u, AllocLoc::Unassigned)) {
                live_colors |= reg_bit(hw);
            }
        }
        let available = bank.allowed(m) & !live_colors;
        let row = copies.row(v);
        let coalesced = hinted_register(m, row, loc, available);
        let slot = loc.get_mut(v).ok_or(MRaError::FunctionTooLarge)?;
        let hw = coalesced.or_else(|| bank.preferred(available, used))
            .ok_or(MRaError::SpillScratchExhausted { inst: super::mfunc::MInst(m.def_inst) })?;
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
    }
    stats.chordal.colors_used += used.count_ones();
    Ok(())
}

fn allocate_bank<const PLANT_SKIP_CONFLICT_EDGE: bool>(
    kind: RegBank,
    uses: &mut NextUses<'_>,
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
    if !meta.iter().zip(loc.iter()).any(|(m, slot)| eligible(m) && *slot == AllocLoc::Unassigned) {
        return Ok(());
    }
    let bank = Bank::new(pools, kind);
    let n = meta.len();
    let mut edges = scratch_vec(Vec::new());
    let mut vertices = scratch_vec(Vec::new());
    {
        let buckets = points.checked_mul(2).and_then(|n| n.checked_add(1))
            .ok_or(MRaError::FunctionTooLarge)?;
        let mut heads = scratch_vec(Vec::from_elem(u32::MAX, buckets));
        let mut events = scratch_vec(Vec::new());
        for (v, &m) in meta.iter().enumerate().rev().filter(|(_, m)| eligible(m)) {
            // A budget-limited walk may leave a partial range row. Its home
            // is already fixed, so it must never enter either sweep.
            if *loc.get(v).ok_or(MRaError::FunctionTooLarge)? != AllocLoc::Unassigned {
                continue;
            }
            // Validate each use row once before the sweep. Its cursor only
            // advances within these bounds, so MAX denotes an exhausted row.
            let &start = uses.cursors.get(v).ok_or(MRaError::FunctionTooLarge)?;
            let &end = uses.offsets.get(v + 1).ok_or(MRaError::FunctionTooLarge)?;
            if start > end || to_idx(end) > uses.points.len() {
                return Err(MRaError::FunctionTooLarge);
            }
            let vertex = list_index(v)?;
            let segments = meta_ranges(ranges, m);
            if segments.len() != to_idx(m.range_len) {
                return Err(MRaError::FunctionTooLarge);
            }
            let mut next_start_min = 0;
            for &(lo, hi) in segments {
                // Phase 3 stores inclusive endpoints. Convert [lo, hi] to [lo, hi + 1),
                // including a dead definition's single half-instruction point.
                let last = to_idx(hi);
                if to_idx(lo) < next_start_min || lo > hi || last >= points {
                    return Err(MRaError::FunctionTooLarge);
                }
                next_start_min = last + 1;
                let start = to_idx(lo) * 2 + 1;
                let end = (last + 1) * 2;
                let at = list_index(events.len())?;
                let next_start = core::mem::replace(heads.as_mut_slice().get_mut(start).ok_or(MRaError::FunctionTooLarge)?, at);
                let next_end = core::mem::replace(heads.as_mut_slice().get_mut(end).ok_or(MRaError::FunctionTooLarge)?, at);
                events.0.push(Event { vertex, next_start, next_end });
            }
        }
        cap_pressure(uses, heads.as_slice(), events.as_slice(), &bank, meta, loc, spills, &mut stats.chordal)?;
        // The first segment of a strict SSA value starts at its
        // definition. Discovery order therefore extends dominance. Each
        // earlier interfering definition dominates this definition and
        // is live here, so those neighbors form a clique. Multi-def edge
        // copies are checked explicitly below.
        for (point, &head) in heads.as_slice().iter().skip(1).step_by(2).enumerate() {
            let mut next = head;
            while let Some(event) = events.as_slice().get(to_idx(next)) {
                let v = to_idx(event.vertex);
                if *loc.get(v).ok_or(MRaError::FunctionTooLarge)? == AllocLoc::Unassigned {
                    let m = *meta.get(v).ok_or(MRaError::FunctionTooLarge)?;
                    let &(start, _) = meta_ranges(ranges, m).first().ok_or(MRaError::FunctionTooLarge)?;
                    if to_idx(start) == point {
                        vertices.0.push(v);
                    }
                }
                next = event.next_start;
            }
        }
        interference::<PLANT_SKIP_CONFLICT_EDGE>(heads.as_slice(), events.as_slice(), loc, &mut edges.0, planted)?;
    }
    if vertices.is_empty() {
        return Ok(());
    }
    let directed = edges.len().checked_mul(2).ok_or(MRaError::FunctionTooLarge)?;
    // Reuse the CSR compaction scratch for copy filtering and order positions.
    let mut pos = scratch_vec(Vec::new());
    let mut off = scratch_vec(Vec::from_elem(0, if directed == 0 { 0 } else { n + 1 }));
    let mut adj = scratch_vec(Vec::from_elem((NONE, ()), directed));
    if directed != 0 {
        pos.0.resize(n, NONE);
        fill_csr(edges.as_slice(), off.as_mut_slice(), adj.as_mut_slice(), pos.as_mut_slice(), |(), ()| ());
    }
    drop(edges);
    let graph = Csr { off: off.as_slice(), data: adj.as_slice() };

    let mut copy_edges = scratch_vec(Vec::new());
    for &(u, v, w) in raw_copies {
        let (u, v) = (to_idx(u), to_idx(v));
        if w != 0 && u != v && meta.get(u).is_some_and(eligible)
            && meta.get(v).is_some_and(eligible)
            && slice_at(loc, u, AllocLoc::Unassigned) == AllocLoc::Unassigned
            && slice_at(loc, v, AllocLoc::Unassigned) == AllocLoc::Unassigned
        {
            copy_edges.0.push((u, v, w));
        }
    }
    let directed = copy_edges.len().checked_mul(2).ok_or(MRaError::FunctionTooLarge)?;
    let mut copy_off = scratch_vec(Vec::from_elem(0, if directed == 0 { 0 } else { n + 1 }));
    let mut copy_adj = scratch_vec(Vec::from_elem((NONE, 0), directed));
    let copies = if directed == 0 {
        Csr { off: &[], data: &[] }
    } else {
        pos.0.clear();
        pos.0.resize(n, NONE);
        fill_csr(copy_edges.as_slice(), copy_off.as_mut_slice(), copy_adj.as_mut_slice(), pos.as_mut_slice(), u64::saturating_add);
        filter_and_rank_copies(&graph, copy_off.as_mut_slice(), copy_adj.as_mut_slice(), pos.as_mut_slice());
        let copies = Csr { off: copy_off.as_slice(), data: copy_adj.as_slice() };
        propagate_hints(meta, &bank, vertices.as_slice(), &copies);
        copies
    };
    drop(copy_edges);

    if adj.is_empty() {
        stats.chordal.max_clique_width += 1;
        return color(vertices.as_slice(), &graph, &copies, &bank, meta, loc, stats);
    }
    let mut order = scratch_vec(Vec::with_capacity(vertices.len()));
    for (i, &v) in vertices.as_slice().iter().enumerate() {
        *pos.as_mut_slice().get_mut(v).ok_or(MRaError::FunctionTooLarge)? = i;
    }
    let mut width = verify_peo_chordal(&graph, vertices.as_slice(), pos.as_slice(), &mut order.0);
    if width.is_none() {
        // Edge copies can give one machine register multiple definitions.
        // LexBFS recovers a simplicial order when one exists. Both paths
        // use the same sparse graph, palette bound and single color pass.
        let mut lex = scratch_vec(Vec::with_capacity(vertices.len()));
        lex_bfs(&graph, vertices.as_slice(), &mut lex.0, pos.as_mut_slice())?;
        width = verify_peo_chordal(&graph, lex.as_slice(), pos.as_slice(), &mut order.0);
        if width.is_none() {
            stats.chordal.chordal_fns = 0;
            for &v in lex.as_slice().iter() {
                order.0.push(v);
            }
        }
    }
    if order.len() != vertices.len() {
        return Err(MRaError::FunctionTooLarge);
    }
    if let Some(width) = width {
        stats.chordal.max_clique_width += list_index(width)?;
    }
    cap_palettes(order.as_slice(), &graph, &bank, meta, loc, spills, &mut stats.chordal, pos.as_mut_slice())?;
    color(order.as_slice(), &graph, &copies, &bank, meta, loc, stats)
}

pub(super) fn allocate<const PLANT_SKIP_CONFLICT_EDGE: bool>(
    use_offsets: &[u32],
    use_points: &[u32],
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
    stats.chordal.chordal_fns = 1;
    let mut planted = false;
    with alloc = alloc {
        let mut cursors = scratch_vec(Vec::from_elem(0, use_offsets.len()));
        cursors.as_mut_slice().copy_from_slice(use_offsets);
        let mut uses = NextUses { offsets: use_offsets, points: use_points, cursors: cursors.as_mut_slice() };
        for kind in [RegBank::Gpr, RegBank::Fp] {
            allocate_bank::<PLANT_SKIP_CONFLICT_EDGE>(
                kind, &mut uses, raw_copies, meta, ranges, points, pools, loc, spills, stats, &mut planted,
            )?;
        }
    }
    Ok(())
}

#[cfg(any(test, feature = "test-support"))]
pub mod testing {
    #[cfg(test)]
    use crate::{must_ok, must_some};
    use blaze_own::Alloc;
    use blaze_tier::{CallClobbers, Os};

    #[cfg(test)]
    use blaze_sim::{Broke, Config, Tape};
    #[cfg(test)]
    use blaze_tier::RegSet;
    #[cfg(test)]
    use super::{Csr, fill_csr, lex_bfs, pressure_witness, verify_peo_chordal};
    #[cfg(test)]
    use crate::{mfunc::VecAluOp, mra::allocate_mfunc};

    use super::{AllocLoc, ChordalRaStats, NONE, PReg, RegBank, Vec, VRegMeta};
    use super::{meta_ranges, reg_hw, scratch_vec, to_idx};
    use crate::mfunc::{
        AddrMode, FpAluOp, MBlock, MFunc, MFuncOpts, MInstFlags, MOp, MReg, MVerifyError,
        MemSize, VRegClass, mverify,
    };
    use crate::mra::{MRaError, MRaOpts, MRaOut, allocate_mfunc_with, visit_op_defs, visit_op_uses};

    use crate::mra::fixtures::test_alloc;

    fn new_ssa() -> MFunc<'static> {
        MFunc::new(MFuncOpts { os: Os::MacOs, is_ssa: true, ret_live_gprs: 1, alloc: test_alloc() })
    }

    #[cfg(test)]
    fn check_graph(n: usize, edges: &[(usize, usize, ())], want: Option<usize>) {
        with alloc = test_alloc() {
            let mut off = scratch_vec(Vec::from_elem(0, n + 1));
            let mut adj = scratch_vec(Vec::from_elem((NONE, ()), edges.len() * 2));
            let mut pos = scratch_vec(Vec::from_elem(NONE, n));
            fill_csr(edges, off.as_mut_slice(), adj.as_mut_slice(), pos.as_mut_slice(), |(), ()| ());
            let graph = Csr { off: off.as_slice(), data: adj.as_slice() };
            let mut vertices = scratch_vec(Vec::with_capacity(n));
            for v in 0..n {
                vertices.0.push(v);
            }
            let mut order = scratch_vec(Vec::with_capacity(n));
            must_ok(lex_bfs(&graph, vertices.as_slice(), &mut order.0, pos.as_mut_slice()));
            assert_eq!(order.len(), n);
            let mut preorder = scratch_vec(Vec::with_capacity(n));
            assert_eq!(verify_peo_chordal(&graph, order.as_slice(), pos.as_slice(), &mut preorder.0), want);
            if let Some(width) = want {
                let mut colors = scratch_vec(Vec::from_elem(0u32, n));
                let mut used = 0u32;
                assert_eq!(preorder.len(), n);
                for &v in preorder.as_slice().iter() {
                    let conflict = graph.row(v).iter().fold(0, |mask, &(u, ())| {
                        mask | colors.as_slice().get(u).copied().unwrap_or(0)
                    });
                    let bit = 1u32 << (!conflict).trailing_zeros();
                    *must_some(colors.as_mut_slice().get_mut(v)) = bit;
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
        must_ok(super::sweep(&heads, &events, |active, v, _point| {
            assert_eq!(v, seen);
            if v == 2 {
                assert_eq!(active.vertices(), &[1]);
            } else if v == 3 {
                assert!(active.vertices().is_empty());
            }
            seen += 1;
            active.insert(v)
        }));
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
        let out = must_ok(allocate_mfunc(&mut f, MRaOpts::default(), test_alloc()));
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
        let out = must_ok(check_fixture(&mut fixture(shape), shape));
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

    fn phys_bit(reg: PReg) -> u64 {
        match reg {
            PReg::Gpr(hw) => 1u64 << hw,
            PReg::V(hw) => 1u64 << (32 + hw),
            PReg::Sp | PReg::Xzr | PReg::Nzcv => 0,
        }
    }

    // Check the range certificate directly against the original machine instructions.
    // Uses precede all definitions of a parallel copy. A segment can start only at a
    // definition or at an entry reached with this exact value on every incoming edge.
    // One mask per half-point suffices for interference, even on long functions.
    fn oracle(
        f: &MFunc<'_>, opts: MRaOpts<'_>, meta: &[VRegMeta], ranges: &[(u32, u32)], loc: &[AllocLoc],
        linear: &[(u32, u32)],
    ) -> Result<u32, &'static str> {
        if meta.len() != loc.len() || meta.len() != f.vreg_class().len() {
            return Err("allocation has the wrong number of virtual registers");
        }
        with alloc = test_alloc() {
            let mut busy = scratch_vec(Vec::from_elem(0u64, 2 * f.ops.len()));
            let mut calls = scratch_vec(Vec::from_elem(None, f.ops.len()));
            for &(inst, call) in opts.call_clobbers {
                *calls.as_mut_slice().get_mut(to_idx(inst)).ok_or("invalid call index")? = Some(call);
            }
            let mut cursor = scratch_vec(Vec::from_elem(0usize, meta.len()));
            let mut first = scratch_vec(Vec::from_elem(0usize, meta.len()));
            let mut count = 0;
            for (start, &m) in first.as_mut_slice().iter_mut().zip(meta) {
                *start = count;
                count += meta_ranges(ranges, m).len();
            }
            if count != ranges.len() {
                return Err("incorrect range count");
            }
            let mut defined = scratch_vec(Vec::from_elem(false, count));
            let mut block_at = scratch_vec(Vec::from_elem(NONE, f.ops.len()));
            let mut bounds = scratch_vec(Vec::from_elem((0usize, 0usize), f.block_order.len()));
            let mut starts = scratch_vec(Vec::from_elem(None, f.ops.len()));
            for &block in f.block_order.iter() {
                let &(lo, hi) = linear.get(to_idx(block.0)).ok_or("missing linear block")?;
                if lo >= hi || to_idx(hi - lo) != f.block_inst_range(block).len()
                    || starts.as_mut_slice().get_mut(to_idx(lo)).ok_or("bad block start")?.replace(block).is_some()
                {
                    return Err("invalid linear block range");
                }
            }
            let mut order = scratch_vec(Vec::with_capacity(f.block_order.len()));
            let mut returns = scratch_vec(Vec::new());
            let mut point = 0;
            for (ord, &block) in starts.as_slice().iter().flatten().enumerate() {
                if point / 2 != to_idx(linear.get(to_idx(block.0)).ok_or("missing block")?.0) {
                    return Err("gap or overlap in linear block ranges");
                }
                order.0.push(block);
                let start = point;
                for inst in f.block_inst_range(block) {
                    *block_at.as_mut_slice().get_mut(point / 2).ok_or("block exceeds function")? = ord;
                    let op = f.ops.get(inst).ok_or("missing operation")?;
                    let mut check = |operand: MReg, at: usize, def: bool| -> Result<(), &'static str> {
                        let v = match operand {
                            MReg::P(reg) => {
                                *busy.as_mut_slice().get_mut(at).ok_or("invalid operand point")? |= phys_bit(reg);
                                return Ok(());
                            }
                            MReg::V(id) => to_idx(id.0),
                        };
                        let spans = meta_ranges(ranges, *meta.get(v).ok_or("missing operand metadata")?);
                        let pos = cursor.as_mut_slice().get_mut(v).ok_or("missing operand cursor")?;
                        while spans.get(*pos).is_some_and(|&(_, hi)| to_idx(hi) < at) {
                            *pos += 1;
                        }
                        let &(lo, hi) = spans.get(*pos).ok_or("operand has no live range")?;
                        if to_idx(lo) > at || at > to_idx(hi) {
                            return Err("operand outside live range");
                        }
                        if def && to_idx(lo) == at {
                            let base = *first.as_slice().get(v).ok_or("missing range base")?;
                            *defined.as_mut_slice().get_mut(base + *pos).ok_or("missing definition")? = true;
                        }
                        Ok(())
                    };
                    let mut valid = Ok(());
                    visit_op_uses(op, &f.copy_pairs, |r| {
                        if valid.is_ok() { valid = check(r, point, false); }
                    });
                    let def = if matches!(op, MOp::Stxr { .. }) { point } else { point + 1 };
                    visit_op_defs(op, &f.copy_pairs, |r| {
                        if valid.is_ok() { valid = check(r, def, true); }
                    });
                    valid?;
                    let writes = busy.as_mut_slice().get_mut(point + 1).ok_or("invalid definition point")?;
                    if let MOp::Stxr { status: MReg::P(reg), .. } = *op {
                        *writes |= phys_bit(reg);
                    }
                    if let MOp::RawWord { defs_gpr, .. } = *op {
                        *writes |= u64::from(defs_gpr);
                    }
                    if matches!(op, MOp::Ret) {
                        returns.0.push((point, f.ret_live_phys()));
                    }
                    if f.flags.get(inst).ok_or("missing flags")?.contains(MInstFlags::CALL)
                        || matches!(op, MOp::Bl | MOp::Blr { .. } | MOp::BExt)
                    {
                        let call = calls.as_slice().get(inst).copied().flatten().ok_or("missing clobbers")?;
                        *writes |= call.clobbered.0 | (1 << 30);
                    }
                    point += 2;
                }
                *bounds.as_mut_slice().get_mut(ord).ok_or("missing block bounds")? = (start, point);
            }
            if point != busy.len() {
                return Err("linear order does not cover the fixture");
            }
            // Walk from each ABI use independently of forbidden_phys. An occupied
            // def point kills the incoming value or marks a path already checked.
            while let Some((at, mut live)) = returns.0.pop() {
                let ord = *block_at.as_slice().get(at / 2).ok_or("missing return block")?;
                let start = bounds.as_slice().get(ord).ok_or("missing return bounds")?.0;
                let row = busy.as_mut_slice().get_mut(start..=at + 1).ok_or("invalid return range")?;
                for pair in row.rchunks_exact_mut(2) {
                    let [read, write] = pair else { return Err("incomplete instruction") };
                    live &= !*write;
                    if live == 0 {
                        break;
                    }
                    *write |= live;
                    *read |= live;
                }
                if live != 0 {
                    for pred in f.block_preds(*order.as_slice().get(ord).ok_or("missing return order")?) {
                        let end = to_idx(linear.get(to_idx(pred.0)).ok_or("missing predecessor")?.1);
                        returns.0.push((2 * end.checked_sub(1).ok_or("empty predecessor")?, live));
                    }
                }
            }
            let mut live_out = scratch_vec(Vec::from_elem(NONE, f.block_insts.len()));
            let mut slots = scratch_vec(Vec::from_elem(false, 2 * meta.len()));
            let mut frame = 0;
            for (v, (&m, &allocation)) in meta.iter().zip(loc).enumerate() {
                // Derive the required bank and slot width from the input, independently
                // of the allocator's metadata and spill_mem_size implementation.
                let (bank, expected_size) = match f.vreg_class().get(v).ok_or("missing register class")? {
                    VRegClass::Gpr32 | VRegClass::Gpr64 => (RegBank::Gpr, MemSize::X64),
                    VRegClass::Fp32 => (RegBank::Fp, MemSize::S32),
                    VRegClass::Fp64 => (RegBank::Fp, MemSize::D64),
                    VRegClass::Vec128 => (RegBank::Fp, MemSize::Q128),
                    VRegClass::Nzcv => return Err("unexpected virtual flags"),
                };
                if bank != m.bank {
                    return Err("wrong register bank");
                }
                let bit = match allocation {
                    AllocLoc::Unassigned if m.range_len == 0 => continue,
                    AllocLoc::Unassigned => return Err("live virtual register is unassigned"),
                    AllocLoc::Remat { def_inst } => {
                        if !m.has(VRegMeta::REMAT) || def_inst != m.def_inst
                            || !matches!(f.ops.get(to_idx(def_inst)), Some(MOp::MovImm { dst: MReg::V(id), .. })
                                if to_idx(id.0) == v)
                        {
                            return Err("wrong rematerialization source");
                        }
                        0
                    }
                    AllocLoc::Spill { off, size } => {
                        let bytes = if size == MemSize::Q128 { 16 } else { 8 };
                        let rel = off.checked_sub(opts.spill_base_off).ok_or("spill before frame")?;
                        if off % bytes != 0 || size != expected_size {
                            return Err("wrong spill size or alignment");
                        }
                        let end = rel.checked_add(bytes).ok_or("spill offset overflow")?;
                        for slot in slots.as_mut_slice().get_mut(to_idx(rel / 8)..to_idx(end / 8)).ok_or("oversized frame")? {
                            if *slot {
                                return Err("overlapping spill slots");
                            }
                            *slot = true;
                        }
                        frame = frame.max(end);
                        0
                    }
                    AllocLoc::Reg(reg) => {
                        let legal = match reg {
                            PReg::Gpr(hw) => m.bank == RegBank::Gpr && matches!(hw, 0..=15 | 19..=22 | 28)
                                && opts.reserved_gprs & (1 << hw) == 0,
                            PReg::V(hw) => m.bank == RegBank::Fp && hw <= 28,
                            PReg::Sp | PReg::Xzr | PReg::Nzcv => false,
                        };
                        if !legal || m.forbidden_phys.0 & phys_bit(reg) != 0 {
                            return Err("illegal allocated register");
                        }
                        phys_bit(reg)
                    }
                };
                let spans = meta_ranges(ranges, m);
                for &(lo, hi) in spans {
                    let (lo, hi) = (to_idx(lo), to_idx(hi));
                    if bit != 0 {
                        for used in busy.as_mut_slice().get_mut(lo..=hi).ok_or("invalid segment")? {
                            if *used & bit != 0 {
                                return Err("overlapping live virtual registers share a physical register");
                            }
                            *used |= bit;
                        }
                    }
                    let start = *block_at.as_slice().get(lo / 2).ok_or("missing segment start")?;
                    let end = *block_at.as_slice().get(hi / 2).ok_or("missing segment end")?;
                    for ord in start..=end {
                        if bounds.as_slice().get(ord).ok_or("missing block bounds")?.1 <= hi + 1 {
                            let block = order.as_slice().get(ord).ok_or("missing block")?;
                            *live_out.as_mut_slice().get_mut(to_idx(block.0)).ok_or("missing live out")? = v;
                        }
                    }
                }
                for (i, &(lo, hi)) in spans.iter().enumerate() {
                    let (lo, hi) = (to_idx(lo), to_idx(hi));
                    let start = *block_at.as_slice().get(lo / 2).ok_or("missing segment start")?;
                    let end = *block_at.as_slice().get(hi / 2).ok_or("missing segment end")?;
                    let base = *first.as_slice().get(v).ok_or("missing range base")?;
                    if lo != bounds.as_slice().get(start).ok_or("missing block bounds")?.0
                        && !*defined.as_slice().get(base + i).ok_or("missing definition")?
                    {
                        return Err("live segment begins without definition");
                    }
                    for ord in start..=end {
                        if bounds.as_slice().get(ord).ok_or("missing block bounds")?.0 < lo {
                            continue;
                        }
                        let preds = f.block_preds(*order.as_slice().get(ord).ok_or("missing block")?);
                        if preds.is_empty() || preds.iter().any(|p| live_out.as_slice().get(to_idx(p.0)) != Some(&v)) {
                            return Err("missing value on incoming edge");
                        }
                    }
                }
            }
            Ok(frame.checked_add(15).ok_or("frame size overflow")? & !15)
        }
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

    #[cfg(feature = "test-support")]
    pub fn allocate_passthrough(f: &mut MFunc<'static>, opts: MRaOpts<'static>) -> Result<MRaOut, FixtureError> {
        let mut valid = Err("allocation bypassed observation");
        let out = allocate_mfunc_with::<false>(f, opts, test_alloc(), |input, m, r, loc, linear| {
            valid = oracle(input, opts, m, r, loc, linear).and_then(|frame| {
                if frame != 0 { return Err("unexpected passthrough spill"); }
                // Reproduce the original omission in the certificate too. The
                // oracle must catch the overwrite without relying on the mask.
                with alloc = test_alloc() {
                    let mut broken = scratch_vec(Vec::from_elem(*m.first().ok_or("missing passthrough")?, m.len()));
                    broken.as_mut_slice().copy_from_slice(m);
                    broken.as_mut_slice().first_mut().ok_or("missing passthrough")?.forbidden_phys.0 &= !1;
                    let mut assigned = scratch_vec(Vec::from_elem(AllocLoc::Unassigned, loc.len()));
                    assigned.as_mut_slice().copy_from_slice(loc);
                    *assigned.as_mut_slice().first_mut().ok_or("missing assignment")? = AllocLoc::Reg(PReg::Gpr(0));
                    match oracle(input, opts, broken.as_slice(), r, assigned.as_slice(), linear) {
                        Err("overlapping live virtual registers share a physical register") => Ok(()),
                        Err(why) => Err(why),
                        Ok(_) => Err("missed passthrough collision"),
                    }
                }
            });
        }).map_err(FixtureError::Allocation)?;
        valid.map_err(FixtureError::Violation)?;
        if out.stats.chordal.chordal_fns != 1 { return Err(FixtureError::EmptyGraph(out.stats.chordal)); }
        Ok(out)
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
            must_ok(allocate_mfunc_with::<PLANT>(&mut f, MRaOpts::default(), test_alloc(), |input, m, r, a, linear| {
                collision = oracle(input, MRaOpts::default(), m, r, a, linear).map(|_| ());
            }));
            assert_eq!(mverify(&f), Ok(()));
            collision
        }
        assert_eq!(run::<false>(), Ok(()));
        assert_eq!(run::<true>(), Err("overlapping live virtual registers share a physical register"));
    }

    #[derive(Clone, Copy, Default)]
    pub struct Shape {
        pub gprs: u16,
        pub fps: u16,
        pub rounds: u16,
        pub arms: u8,
        pub nested: bool,
        pub call: Option<CallClobbers>,
        pub fixed: bool,
        pub reserved: u32,
    }

    struct Fixture {
        func: MFunc<'static>,
        calls: Option<(u32, CallClobbers)>,
        gprs: crate::ScratchVecGuard<'static, MReg>,
        fps: crate::ScratchVecGuard<'static, MReg>,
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
        let mut gprs = with alloc = test_alloc() { scratch_vec(Vec::with_capacity(usize::from(shape.gprs))) };
        for i in 1..=shape.gprs {
            let v = gpr(&mut f);
            if i % 4 == 0 {
                imm(&mut f, v, u64::from(i));
            } else {
                add_imm(&mut f, v, base, i);
            }
            with alloc = test_alloc() { gprs.0.push(v); }
        }
        let mut fps = with alloc = test_alloc() { scratch_vec(Vec::with_capacity(usize::from(shape.fps))) };
        for i in 1..=shape.fps {
            let int = gpr(&mut f);
            add_imm(&mut f, int, base, i);
            let v = MReg::V(f.alloc_vreg(VRegClass::Fp64));
            f.push_inst(MOp::FpAlu {
                op: FpAluOp::Ucvtf { int_wide: true }, dst: v, rn: int, rm: None, ra: None, double: true,
            }, MInstFlags::NONE);
            with alloc = test_alloc() { fps.0.push(v); }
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
        for &v in gprs.as_slice().iter() {
            result = sum(&mut f, result, v);
        }
        for &v in fps.as_slice().iter() {
            let int = gpr(&mut f);
            f.push_inst(MOp::FpAlu {
                op: FpAluOp::Fcvtzu { int_wide: true }, dst: int, rn: v, rm: None, ra: None, double: true,
            }, MInstFlags::NONE);
            result = sum(&mut f, result, int);
        }
        finish(&mut f, exit, result, shape.fixed);
        Fixture { func: f, calls, gprs, fps }
    }

    // These fixtures have no memory operations before allocation. Every access
    // therefore belongs to a spill slot in a small, directly addressed SP frame.
    fn check_rewrite(
        f: &MFunc<'_>, out: &MRaOut, frame: u32, call: Option<CallClobbers>,
    ) -> Result<(), FixtureError> {
        use FixtureError::Violation;
        if out.stats.fast_ra_hits != 0 { return Err(Violation("unexpected fast allocation")); }
        if out.spill_bytes != frame { return Err(Violation("incorrect frame size")); }
        let mut writes = 0u64;
        let mut stores = with alloc = test_alloc() { scratch_vec(Vec::from_elem(None, to_idx(frame / 8))) };
        for op in f.ops.iter() {
            let mut valid = Ok(());
            visit_op_uses(op, &f.copy_pairs, |r| {
                if matches!(r, MReg::V(_)) { valid = Err(Violation("unallocated use")); }
            });
            visit_op_defs(op, &f.copy_pairs, |r| {
                match r {
                    MReg::P(reg) => writes |= phys_bit(reg),
                    MReg::V(_) => valid = Err(Violation("unallocated definition")),
                }
            });
            valid?;
            if let MOp::Ldr { addr, size, .. } | MOp::Str { addr, size, .. } = *op {
                let AddrMode::BaseOff { base: MReg::SP, off } = addr else {
                    return Err(Violation("unexpected spill base"));
                };
                let Ok(offset) = u32::try_from(off) else { return Err(Violation("negative spill offset")); };
                if offset % size.byte_size() != 0 || offset + size.byte_size() > frame {
                    return Err(Violation("invalid spill offset"));
                }
                let slot = stores.as_mut_slice().get_mut(to_idx(offset / 8)).ok_or(Violation("unknown spill slot"))?;
                if matches!(op, MOp::Str { .. }) {
                    if slot.replace(size).is_some_and(|previous| previous != size) {
                        return Err(Violation("inconsistent store width"));
                    }
                } else if *slot != Some(size) {
                    return Err(Violation("reload without matching store"));
                }
            }
        }
        writes |= call.map_or(0, |c| c.clobbered.0 | (1 << 30));
        if u64::from(out.used_callee_saved_gprs) != writes & 0x3ff8_0000
            || u64::from(out.used_callee_saved_fps) != (writes >> 32) & 0xff00
            || out.clobbers.clobbered.0 != writes
        {
            return Err(Violation("incorrect clobber mask"));
        }
        Ok(())
    }

    pub enum FixtureError {
        Input(MVerifyError),
        Allocation(MRaError),
        Output(MVerifyError),
        Violation(&'static str),
        EmptyGraph(ChordalRaStats),
        ExcessColors(ChordalRaStats),
    }

    impl core::fmt::Debug for FixtureError {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            match self {
                Self::Input(why) => write!(f, "input verification: {why:?}"),
                Self::Allocation(why) => write!(f, "allocation: {why:?}"),
                Self::Output(why) => write!(f, "output verification: {why:?}"),
                Self::Violation(why) => f.write_str(why),
                Self::EmptyGraph(stats) => write!(f, "expected a nonempty chordal graph: {stats:?}"),
                Self::ExcessColors(stats) => write!(f, "color count exceeds clique width: {stats:?}"),
            }
        }
    }

    #[cfg(test)]
    impl From<FixtureError> for Broke {
        fn from(error: FixtureError) -> Self {
            let message = alloc::format!("{error:?}");
            if matches!(error, FixtureError::Input(_)) {
                Broke::Harness(message)
            } else {
                Broke::Oracle(message)
            }
        }
    }

    #[cfg(feature = "test-support")]
    pub fn allocated_loop(shape: Shape) -> Result<(MFunc<'static>, MRaOut), FixtureError> {
        let mut input = fixture(shape);
        let out = check_fixture(&mut input, shape)?;
        Ok((input.func, out))
    }

    fn check_fixture(input: &mut Fixture, shape: Shape) -> Result<MRaOut, FixtureError> {
        if !input.func.is_ssa { return Err(FixtureError::Violation("expected SSA input")); }
        mverify(&input.func).map_err(FixtureError::Input)?;
        let mut valid = Err("allocation bypassed observation");
        let opts = MRaOpts {
            call_clobbers: input.calls.as_slice(),
            reserved_gprs: shape.reserved,
            ..MRaOpts::default()
        };
        let (gprs, fps) = (input.gprs.as_slice(), input.fps.as_slice());
        let out = allocate_mfunc_with::<false>(&mut input.func, opts, test_alloc(), |f, m, r, loc, linear| {
            valid = oracle(f, opts, m, r, loc, linear);
            if valid.is_err() { return; }
            if loc.iter().any(|&a| matches!(a, AllocLoc::Reg(PReg::Gpr(hw))
                if (shape.reserved >> hw) & 1 != 0))
            {
                valid = Err("reserved GPR allocated");
            }
            for (shift, regs) in [(0, gprs), (32, fps)] {
                for &operand in regs.iter() {
                    let MReg::V(v) = operand else {
                        valid = Err("expected a virtual register");
                        return;
                    };
                    if let Some(hw) = loc.get(to_idx(v.0)).copied().and_then(reg_hw) {
                        let fixed_mask = if shape.fixed { 1 << 10 } else { 0 };
                        let excluded = shape.call.map_or(0, |call| call.clobbered.0) | fixed_mask;
                        if excluded & (1u64 << (shift + u32::from(hw))) != 0 {
                            valid = Err("live value uses a register overwritten in the loop");
                        }
                    }
                }
            }
        }).map_err(FixtureError::Allocation)?;
        let frame = valid.map_err(FixtureError::Violation)?;
        mverify(&input.func).map_err(FixtureError::Output)?;
        check_rewrite(&input.func, &out, frame, shape.call)?;
        if input.func.is_ssa || !input.func.copy_pairs.is_empty()
            || input.func.ops.iter().any(|op| matches!(op, MOp::ParallelCopy { .. }))
        {
            return Err(FixtureError::Violation("allocation left unlowered machine SSA"));
        }
        let stats = out.stats.chordal;
        if stats.chordal_fns != 1 || stats.max_clique_width == 0 {
            return Err(FixtureError::EmptyGraph(stats));
        }
        if shape.call.is_none() && shape.reserved == 0 && !shape.fixed
            && stats.spills_inserted == 0 && stats.colors_used != stats.max_clique_width
        {
            return Err(FixtureError::ExcessColors(stats));
        }
        Ok(out)
    }

    #[test]
    fn live_allocator_is_optimal_on_unconstrained_machine_ssa() {
        for (arms, nested, fps) in [(0, false, 0), (1, false, 0), (8, false, 5), (3, true, 6)] {
            let shape = Shape { gprs: 9, fps, rounds: 5, arms, nested, ..Shape::default() };
            let mut input = fixture(shape);
            // Exercise the public production entry point as well as the observation seam.
            let out = must_ok(allocate_mfunc(&mut input.func, MRaOpts::default(), test_alloc()));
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
        let out = must_ok(allocate_mfunc(&mut empty, MRaOpts::default(), test_alloc()));
        assert_eq!(out.stats.chordal.chordal_fns, 1);
        assert_eq!(out.stats.chordal.max_clique_width, 0);
        assert_eq!(out.stats.chordal.colors_used, 0);
    }

    #[test]
    fn simultaneous_point_definitions_use_distinct_colors_in_each_bank() {
        let mut f = new_ssa();
        f.ret_live_gprs = 0;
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
        let out = must_ok(allocate_mfunc(&mut f, MRaOpts::default(), test_alloc()));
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
        let out = must_ok(allocate_mfunc(&mut f, opts, test_alloc()));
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
    fn evicts_furthest_next_use_even_when_another_value_dies_later() {
        let mut f = new_ssa();
        let entry = f.new_block(false);
        f.begin_block(entry);
        let a = gpr(&mut f);
        let b = gpr(&mut f);
        let c = gpr(&mut f);
        add_imm(&mut f, a, MReg::gpr(0), 1);
        add_imm(&mut f, b, MReg::gpr(0), 2);
        add_imm(&mut f, c, MReg::gpr(0), 3);
        // At c's definition a and c are needed immediately. b dies before a
        // but is the only one that can be evicted without an immediate reload.
        f.push_inst(MOp::AddReg {
            dst: MReg::gpr(0), rn: a, rm: c, shift: None, wide: true, sets_flags: false,
        }, MInstFlags::NONE);
        add_imm(&mut f, MReg::gpr(1), b, 1);
        finish(&mut f, entry, a, false);
        let opts = MRaOpts { reserved_gprs: 0x1ff8_ffff & !(3 << 8), ..MRaOpts::default() };
        let out = must_ok(allocate_mfunc_with::<false>(&mut f, opts, test_alloc(), |input, m, r, loc, linear| {
            assert_eq!(oracle(input, opts, m, r, loc, linear), Ok(16));
            assert!(matches!(loc, [AllocLoc::Reg(_), AllocLoc::Spill { .. }, AllocLoc::Reg(_)]));
        }));
        assert_eq!(out.stats.spill_slots_used, 1);
        must_ok(check_rewrite(&f, &out, 16, None));
    }

    #[test]
    fn high_pressure_in_both_banks_across_nested_loop_call() {
        let shape = Shape {
            gprs: 42, fps: 36, rounds: 5, arms: 3, nested: true, fixed: true,
            call: Some(CallClobbers::C_ABI_ARM64), reserved: 1 << 22,
        };
        let mut input = fixture(shape);
        let out = must_ok(check_fixture(&mut input, shape));
        // Thirty-two nonconstant GPR inputs and 36 doubles survive the call.
        // Four nonvolatile GPRs remain after reserving X22, plus eight D regs.
        assert!(out.stats.spill_slots_used >= (32 - 4) + (36 - 8));
        for size in [MemSize::X64, MemSize::D64] {
            assert!(input.func.ops.iter().any(|op| matches!(op, MOp::Str { size: s, .. } if *s == size)));
            assert!(input.func.ops.iter().any(|op| matches!(op, MOp::Ldr { size: s, .. } if *s == size)));
        }
    }

    #[test]
    fn full_vectors_cannot_survive_a_call_in_the_preserved_low_halves() {
        let mut f = new_ssa();
        f.ret_live_gprs = 0;
        let entry = f.new_block(false);
        f.begin_block(entry);
        let value = MReg::V(f.alloc_vreg(VRegClass::Vec128));
        f.push_parallel_copy(&[(value, MReg::vec(0))], MInstFlags::NONE);
        let call = f.push_inst(MOp::Blr { target: MReg::gpr(0) }, MInstFlags::CALL);
        f.push_parallel_copy(&[(MReg::vec(0), value)], MInstFlags::NONE);
        f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        f.end_block(entry);
        f.rebuild_cfg(test_alloc());
        let calls = [(call.0, CallClobbers::C_ABI_ARM64)];
        let opts = MRaOpts { call_clobbers: &calls, ..MRaOpts::default() };
        let out = must_ok(allocate_mfunc_with::<false>(&mut f, opts, test_alloc(), |input, m, r, loc, linear| {
            assert_eq!(oracle(input, opts, m, r, loc, linear), Ok(16));
            assert_eq!(loc, &[AllocLoc::Spill { off: 0, size: MemSize::Q128 }]);
        }));
        must_ok(check_rewrite(&f, &out, 16, Some(CallClobbers::C_ABI_ARM64)));
        assert!(f.ops.iter().any(|op| matches!(op, MOp::Ldr { size: MemSize::Q128, .. })));
        assert_eq!(mverify(&f), Ok(()));
    }

    #[test]
    fn abi_swaps_rotations_chains_and_identities_preserve_simultaneous_sources() {
        // Exercise both the small scheduler and the indexed (>16 pairs) path.
        for (len, rotate) in [(2usize, true), (3, true), (3, false), (10, true), (10, false)] {
            let mut f = new_ssa();
            let entry = f.new_block(false);
            f.begin_block(entry);
            let mut pairs = [(MReg::XZR, MReg::XZR); 20];
            for i in 0..len {
                let dst = must_ok(u8::try_from(i));
                // A chain leaves its first register untouched with a self-copy.
                let src = if i == 0 && !rotate { 0 } else {
                    must_ok(u8::try_from((i + len - 1) % len))
                };
                pairs[i] = (MReg::gpr(dst), MReg::gpr(src));
                pairs[len + i] = (MReg::vec(dst), MReg::vec(src));
            }
            f.push_parallel_copy(&pairs[..2 * len], MInstFlags::NONE);
            f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
            f.end_block(entry);
            f.rebuild_cfg(test_alloc());
            let out = must_ok(allocate_mfunc(&mut f, MRaOpts::default(), test_alloc()));
            must_ok(check_rewrite(&f, &out, 0, None));
            assert_eq!(mverify(&f), Ok(()));
            let mut values: [usize; 64] = core::array::from_fn(|i| i);
            for &op in f.ops.iter() {
                if matches!(op, MOp::Ret) {
                    continue;
                }
                let (dst, src) = if let MOp::Mov { dst, src, wide: true }
                    | MOp::VecAlu { op: VecAluOp::Mov, dst, rn: src, .. } = op
                {
                    (dst, src)
                } else {
                    panic!("non-move in cycle resolution: {op:?}");
                };
                let (MReg::P(dst), MReg::P(src)) = (dst, src) else { panic!("unallocated cycle") };
                let d = to_idx(phys_bit(dst).trailing_zeros());
                let s = to_idx(phys_bit(src).trailing_zeros());
                assert!(d % 32 < len || matches!(d, 16 | 17 | 61..=63));
                assert_ne!(d, s, "identity must be elided");
                values[d] = values[s];
            }
            for bank in [0, 32] {
                assert_eq!(values[bank], if rotate { bank + len - 1 } else { bank });
                for i in 1..len {
                    assert_eq!(values[bank + i], bank + i - 1);
                }
            }
        }
    }

    #[test]
    fn many_globals_crossing_a_long_chain_keep_exact_spill_values() {
        // Without bounded predecessor expansion this shape visits the
        // Cartesian product of the input values and the intervening blocks.
        let mut f = new_ssa();
        let mut block = f.new_block(false);
        f.begin_block(block);
        let mut values = [MReg::XZR; 512];
        for (i, v) in values.iter_mut().enumerate() {
            *v = gpr(&mut f);
            add_imm(&mut f, *v, MReg::gpr(0), must_ok(u16::try_from(i + 1)));
        }
        for _ in 0..1024 {
            let next = f.new_block(false);
            branch(&mut f, next);
            f.end_block(block);
            block = next;
            f.begin_block(block);
        }
        let mut result = values[0];
        for &v in &values[1..] {
            result = sum(&mut f, result, v);
        }
        finish(&mut f, block, result, false);
        let out = must_ok(allocate_mfunc(&mut f, MRaOpts::default(), test_alloc()));
        assert_eq!(mverify(&f), Ok(()));
        assert_eq!(out.stats.fast_ra_hits, 0);
        assert!(out.stats.spill_slots_used >= 512 - 21);
        assert_eq!(out.stats.chordal.spills_inserted, out.stats.spill_slots_used);

        // Replay the emitted straight-line machine code independently of
        // the range certificate, including homes chosen before the sweep.
        let reg = |r| {
            let MReg::P(PReg::Gpr(hw)) = r else { panic!("expected physical GPR") };
            usize::from(hw)
        };
        let mut regs = [None; 31];
        let mut slots = [None; 512];
        regs[0] = Some(17u64);
        for &op in f.ops.iter() {
            if let MOp::AddImm { dst, rn, imm12, shift12: false, wide: true, .. } = op {
                regs[reg(dst)] = Some(must_some(regs[reg(rn)]) + u64::from(imm12));
            } else if let MOp::AddReg { dst, rn, rm, shift: None, wide: true, .. } = op {
                regs[reg(dst)] = Some(must_some(regs[reg(rn)]) + must_some(regs[reg(rm)]));
            } else if let MOp::Str { src, addr: AddrMode::BaseOff { base: MReg::SP, off }, size: MemSize::X64 } = op {
                slots[must_ok(usize::try_from(off)) / 8] = Some(must_some(regs[reg(src)]));
            } else if let MOp::Ldr { dst, addr: AddrMode::BaseOff { base: MReg::SP, off }, size: MemSize::X64, signed: false } = op {
                regs[reg(dst)] = Some(must_some(slots[must_ok(usize::try_from(off)) / 8]));
            } else {
                assert!(matches!(op, MOp::B { .. } | MOp::Ret), "unexpected instruction {op:?}");
            }
        }
        assert_eq!(regs[0], Some(512 * 17 + 512 * 513 / 2));
    }

    #[cfg(feature = "test-support")]
    pub fn sparse_chain(n: usize, alloc: Alloc<'_>, traffic: &core::cell::Cell<usize>) -> Result<usize, FixtureError> {
        if n < 3 { return Err(FixtureError::Violation("chain too short")); }
        let mut f = MFunc::new(MFuncOpts { os: Os::MacOs, is_ssa: true, ret_live_gprs: 1, alloc });
        let entry = f.new_block(false);
        f.begin_block(entry);
        let base = gpr(&mut f);
        add_imm(&mut f, base, MReg::gpr(0), 1);
        let mut last = base;
        for _ in 0..n - 3 {
            last = sum(&mut f, last, base);
        }
        finish(&mut f, entry, last, false);
        if f.ops.len() != n { return Err(FixtureError::Violation("wrong chain length")); }
        let opts = MRaOpts::default();
        traffic.set(0);
        let mut valid = Err("allocation bypassed observation");
        let out = allocate_mfunc_with::<false>(&mut f, opts, alloc, |input, m, r, loc, linear| {
            valid = if m.len() != n - 2 || r.len() != m.len() {
                Err("incorrect chain range count")
            } else {
                oracle(input, opts, m, r, loc, linear)
            };
        }).map_err(FixtureError::Allocation)?;
        let bytes = traffic.get();
        if valid.map_err(FixtureError::Violation)? != 0 { return Err(FixtureError::Violation("unexpected chain spill")); }
        check_rewrite(&f, &out, 0, None)?;
        if f.ops.len() != n || to_idx(out.stats.vregs_allocated) != n - 2 {
            return Err(FixtureError::Violation("wrong rewritten chain length"));
        }
        let stats = out.stats.chordal;
        if stats.chordal_fns != 1 || stats.max_clique_width != 2 || stats.colors_used != 2 {
            return Err(FixtureError::Violation("expected a two-color chain"));
        }
        mverify(&f).map_err(FixtureError::Output)?;
        Ok(bytes)
    }

    #[test]
    fn simulator_checks_assignments_across_random_pressure_and_cfgs() {
        let peak = Shape { gprs: 42, fps: 36, rounds: 2, arms: 2, ..Shape::default() };
        let out = must_ok(check_fixture(&mut fixture(peak), peak));
        assert!(out.stats.vregs_rematerialized > 0);
        assert!(out.stats.spill_slots_used > 0);
        blaze_sim::check(Config::cases(160), |tape: &Tape| -> Result<(), Broke> {
            let call = match tape.int_in(0u8..=2, "call convention") {
                0 => None,
                1 => Some(CallClobbers::C_ABI_ARM64),
                _ => Some(CallClobbers {
                    clobbered: RegSet(tape.next_u64("IPRA clobbers") & !(1u64 << 31)),
                }),
            };
            let shape = Shape {
                gprs: tape.int_in(0..=42, "live GPRs"),
                fps: tape.int_in(0..=36, "live FPs"),
                rounds: tape.int_in(1..=9, "loop trips"),
                arms: tape.int_in(0..=7, "dispatch arms"),
                nested: tape.coin("nested loop"),
                call,
                fixed: tape.coin("fixed return hint"),
                reserved: if tape.coin("reserved x22") { 1 << 22 } else { 0 },
            };
            check_fixture(&mut fixture(shape), shape)?;
            Ok(())
        });
    }
}
