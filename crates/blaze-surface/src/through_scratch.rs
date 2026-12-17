//! A lookup through glob edges ([`through_in`]) with its working memory owned by the caller
//! ([`ThroughScratch`]): the same walk and the same least fixpoint as [`crate::through`], with
//! reusable storage and a frontier of importers whose inputs changed.
//!
//! - Slots, not searches. A source reached is numbered (its slot) once, when the walk first
//!   meets it; each edge is resolved to its target's slot once, when its node is walked; the
//!   fixpoint reads `vals[slot]`. The old walk searched the reached keys linearly for every
//!   edge in the walk and again for every edge in every round (O(nodes x edges x rounds)):
//!   10.5% of a hello world's `blaze run` (port27/hello-1116 TABLES-NOTES, GLOB-THROUGH-1).
//! - A scratch reused. The vectors live in the caller's [`ThroughScratch`] (one per pass, held
//!   by blaze-scope's `Sink`), cleared per call with their capacity kept: the old walk grew two
//!   vectors from empty on every call and freed them at return (1.8% of the same run).
//!
//! - Borrowed, not copied. A reached node's glob edges and chain stay where the world holds
//!   them (a record's rows read in place, or the working form's slices) for the length of one
//!   walk: the walk keeps the [`Node`] the world handed it, never a copy of its edges or its
//!   chain (the walk before copied every node's edges and chain into the scratch: 0 bytes per
//!   node now). The node list borrows the world for one walk ([`ThroughScratch::walk`] lends
//!   its buffer as a [`Walk`] of that world's lifetime and takes it back, cleared, when the walk
//!   ends), so a scratch is kept across walks, sources and worlds with no lifetime of a world
//!   in its type.
//!
//! Sources are read breadth first, each once by key. Each importer still merges edges in
//! declaration order. A map's order never reaches an answer: the key index is a
//! lookup only. The memo lives for one call; the scratch holds no answer between calls.

use crate::column::wide;

use blaze_id::ItemKey;
use blaze_own::{Alloc, Int, cap::Vec, swap_linear};

use crate::scratch::{ScratchMap, ScratchVec, scratch_map};

use crate::kind::{AmbiguityKind, Def, Visibility};
use crate::through::{Asker, MAX_REACHED, Node, Passed, SeenFrom, Sources, Through, merge};

/// Up to this many reached sources a key is found by a linear scan of them (a few cache lines,
/// no hashing); past it the index map is filled once and used from then on.
const LINEAR: usize = 16;

/// A reached source as one walk holds it: the node the world handed (a known value, or its
/// edges and chain, borrowed), and where its edges' slots begin in the scratch's `edge_slots`.
#[derive(Clone, Copy, Debug)]
struct Reached<'w> {
    node: Node<'w>,
    first_edge: u32,
    /// Reverse CSR row start, initially the count, then the end during filling.
    first_importer: u32,
    queued: bool,
    /// One cell of the FIFO ring, indexed by queue position independently of node identity.
    queue_slot: u32,
}

/// The working memory of [`through_in`], owned by its caller and passed in by `&mut`: cleared
/// at the start of every call, its capacity kept, so a pass that looks up many names through
/// globs allocates only while its largest walk grows. Holds nothing between calls that an
/// answer depends on, and no borrow of any world: its node list is lent to one walk at a time.
pub struct ThroughScratch<'a> {
    /// The allocator every buffer is in: the caller's, handed to [`ThroughScratch::new_in`].
    alloc: Alloc<'a>,
    /// Slot -> the source's key, in the order the walk reached them (slot 0: the asked source).
    keys: ScratchVec<'a, ItemKey>,
    /// Key -> slot, filled only once more than [`LINEAR`] sources are reached; a lookup only.
    index: ScratchMap<'a, ItemKey, u32>,
    /// Slot -> the node the world handed: EMPTY between walks. Its block is lent to each walk
    /// as the node list of that walk's world ([`Walk`]) and given back empty, so the lifetime
    /// here is never a world's (`'static` names no borrow: the vector holds no value).
    reached: ScratchVec<'a, Reached<'static>>,
    /// The slot of each walked edge's source, node after node, resolved once when its node is
    /// walked (node `i`'s edges from `reached[i].first_edge`).
    edge_slots: ScratchVec<'a, u32>,
    /// Target -> importers, one importer slot per forward edge.
    rev_edges: ScratchVec<'a, u32>,
    #[cfg(test)]
    pops: usize,
    /// Slot -> its value so far in the fixpoint.
    vals: ScratchVec<'a, Option<Passed>>,
    /// How many times a key was looked up among the reached sources, over the scratch's life:
    /// once per edge walked, never in the fixpoint (the counter test reads it).
    finds: u64,
    /// How many walks used this scratch (lookups answered before any walk do not count).
    walks: u64,
    /// PLANTED BUG ([`ThroughScratch::plant_stale_values`]): the values are not cleared between
    /// walks.
    stale_values: bool,
}

impl<'a> ThroughScratch<'a> {
    /// An empty scratch in `alloc`. It allocates nothing until its first walk.
    pub fn new_in(alloc: Alloc<'a>) -> ThroughScratch<'a> {
        ThroughScratch {
            alloc,
            keys: ScratchVec::new_in(alloc),
            index: scratch_map(alloc),
            reached: ScratchVec::new_in(alloc),
            edge_slots: ScratchVec::new_in(alloc),
            rev_edges: ScratchVec::new_in(alloc),
            #[cfg(test)]
            pops: 0,
            vals: ScratchVec::new_in(alloc),
            finds: 0,
            walks: 0,
            stale_values: false,
        }
    }

    /// How many key lookups among reached sources this scratch has served: one per edge of
    /// every node walked, whatever the number of fixpoint rounds.
    pub fn finds(&self) -> u64 {
        self.finds
    }

    /// How many walks through globs this scratch served (a lookup answered by its first node,
    /// a value or a node with no edge, walks nothing and is not counted).
    pub fn walks(&self) -> u64 {
        self.walks
    }

    /// PLANTED BUG, for the tests of a held scratch only: from now on the fixpoint's values are
    /// not cleared between walks, so a walk reads, at a slot, the value an earlier walk left
    /// there. A scratch kept across lookups must then give answers a fresh scratch per lookup
    /// does not: the control that the clear is what keeps a held scratch's answers equal.
    #[doc(hidden)]
    pub fn plant_stale_values(&mut self) {
        self.stale_values = true;
    }

    fn clear(&mut self) {
        self.keys.clear();
        self.index.0.clear();
        self.edge_slots.clear();
        self.rev_edges.clear();
        #[cfg(test)]
        {
            self.pops = 0;
        }
        if !self.stale_values {
            self.vals.clear();
        }
    }

    /// The node list lent to one walk of a world `'w`, the rest cleared: the walk borrows the
    /// world's edges and chains through it, and gives the block back, empty, when it ends.
    fn walk<'s, 'w>(&'s mut self) -> Walk<'s, 'a, 'w> {
        self.clear();
        self.walks = self.walks.saturating_add(1);
        let mut walk = Walk { reached: ScratchVec::new_in(self.alloc), edges: 0, scratch: self };
        walk.swap_empty_nodes();
        walk
    }

    /// Capacities by role. Edge slots include both directions of the graph.
    pub fn capacities(&self) -> [usize; 5] {
        [
            self.keys.capacity(),
            self.index.0.capacity(),
            self.reached.capacity(),
            self.edge_slots.capacity() + self.rev_edges.capacity(),
            self.vals.capacity(),
        ]
    }
}

/// One walk's view of a [`ThroughScratch`]: the scratch's buffers, and its node list as the
/// nodes of the world `'w`, borrowed for this walk alone. Dropped (at the walk's end, or on an
/// early return), it gives the node list back to the scratch, empty.
struct Walk<'s, 'a, 'w> {
    scratch: &'s mut ThroughScratch<'a>,
    reached: ScratchVec<'a, Reached<'w>>,
    /// The edges of the nodes reached so far: where the next node's edge slots begin.
    edges: u32,
}

impl Drop for Walk<'_, '_, '_> {
    fn drop(&mut self) {
        self.swap_empty_nodes();
    }
}

impl<'w> Walk<'_, '_, 'w> {
    /// Lend or return only the empty backing block. Each guard keeps its typed cleanup.
    fn swap_empty_nodes(&mut self) {
        self.reached.clear();
        debug_assert!(self.scratch.reached.is_empty());
        let stored = with alloc = self.scratch.alloc {
            core::ptr::addr_of_mut!(*self.scratch.reached).cast::<Vec<Reached<'w>>>()
        };
        // SAFETY: the cast preserves the exclusive borrow of the disjoint stored
        // vector and changes only a lifetime. Both vectors use scratch.alloc.
        // Storage starts empty and only receives empty vectors here. Even on
        // unwind, clear removes all Reached values (Copy, no destructors) before
        // the non-panicking mem::swap, so no world borrow becomes 'static.
        unsafe { swap_linear(&mut *stored, &mut *self.reached) };
    }

    /// The slot of `key`, if the walk has reached it.
    fn find(&mut self, key: ItemKey) -> Option<u32> {
        let scratch = &mut *self.scratch;
        scratch.finds = scratch.finds.saturating_add(1);
        if scratch.keys.len() <= LINEAR {
            let at = scratch.keys.iter().position(|k| *k == key)?;
            // Below MAX_REACHED, so it fits.
            return u32::try_from(at).ok();
        }
        scratch.index.0.get(&key).copied()
    }

    /// Numbers `key` as the next slot and keeps its node as the world handed it (nothing of it
    /// copied); `None` past u32 (never reached: the walk stops at MAX_REACHED first).
    fn add(&mut self, key: ItemKey, node: Node<'w>) -> Option<u32> using alloc: Alloc<'_> {
        let scratch = &mut *self.scratch;
        let slot = u32::try_from(scratch.keys.len()).ok()?;
        scratch.keys.push(key);
        if scratch.keys.len() == LINEAR + 1 {
            // Past the linear scan's reach: index every key reached so far, once.
            scratch.index.0.reserve(scratch.keys.len());
            for (i, k) in scratch.keys.iter().enumerate() {
                scratch.index.0.insert(*k, u32::try_from(i).ok()?);
            }
        } else if scratch.keys.len() > LINEAR + 1 {
            scratch.index.0.insert(key, slot);
        }
        let first_edge = self.edges;
        match node {
            Node::Value(v) => scratch.vals.push(v),
            Node::Edges { edges, .. } => {
                self.edges = self.edges.checked_add(u32::try_from(edges.len()).ok()?)?;
                scratch.vals.push(None);
            }
        }
        self.reached.push(Reached { node, first_edge, first_importer: 0, queued: false, queue_slot: 0 });
        Some(slot)
    }
}

/// `source`'s value for the name `sources` reads, through its glob edges, walked in `scratch`.
/// The same answer as [`crate::through`] (which makes a scratch and calls this), from the same
/// reads in the same order.
pub fn through_in<'w, W: Sources<'w>>(
    sources: &mut W,
    source: Def,
    scratch: &mut ThroughScratch<'_>,
) -> Result<Option<Passed>, Through<W::Stop>> {
    with alloc = scratch.alloc {
        walk_sources(sources, source, scratch)
    }
}

fn walk_sources<'w, W: Sources<'w>>(
    sources: &mut W,
    source: Def,
    scratch: &mut ThroughScratch<'_>,
) -> Result<Option<Passed>, Through<W::Stop>> using alloc: Alloc<'_> {
    let first = sources.node(source).map_err(Through::Stop)?;
    if let Node::Value(v) = first {
        return Ok(v);
    }
    // A source with no binding and no glob edge holds nothing under the name: the walk below
    // would read no other node and answer `None`. Answered here, the scratch is not touched, so a
    // miss in a glob-free module (a lexical layer passed through) allocates nothing (D114 rule 1).
    if matches!(first, Node::Edges { edges, .. } if edges.is_empty()) {
        return Ok(None);
    }
    let mut walk: Walk<'_, '_, 'w> = scratch.walk();
    walk.add(source.key, first).ok_or(Through::Unbounded)?;
    // The first source that could not be read, when open nodes are allowed.
    let mut open: Option<W::Stop> = None;
    // Breadth first, as the old walk: node `at`'s edges are resolved to slots in order, a
    // source not reached before is read and numbered now (its edge slots after the others').
    let mut at = 0;
    while at < walk.reached.len() {
        if let Node::Edges { edges, .. } = walk.reached[at].node {
            for e in edges.iter() {
                if let Some(slot) = walk.find(e.source.key) {
                    walk.scratch.edge_slots.push(slot);
                    continue;
                }
                if walk.scratch.keys.len() >= MAX_REACHED {
                    return Err(Through::Unbounded);
                }
                let node = match sources.node(e.source) {
                    Ok(node) => node,
                    Err(stop) if W::open(&stop) => {
                        if open.is_none() {
                            open = Some(stop);
                        }
                        Node::Value(None)
                    }
                    Err(stop) => return Err(Through::Stop(stop)),
                };
                let slot = walk.add(e.source.key, node).ok_or(Through::Unbounded)?;
                walk.scratch.edge_slots.push(slot);
            }
        }
        at += 1;
    }
    // Every edge was walked once, in the order the nodes and their edges were reached:
    // `edge_slots[reached[i].first_edge + j]` is node i's edge j's.
    debug_assert_eq!(walk.scratch.edge_slots.len(), wide(walk.edges));
    let reached = &mut walk.reached;
    let scratch = &mut *walk.scratch;
    let ThroughScratch { edge_slots, rev_edges, vals, .. } = scratch;
    let n = reached.len();

    // Prefix sums give exclusive row ends. Fill backwards so the cursors finish
    // at row starts, without a second array of offsets. The total fits walk.edges.
    rev_edges.resize(edge_slots.len(), 0);
    for &target in edge_slots.iter() {
        reached[wide(target)].first_importer += 1;
    }
    let bound = 4 * n + 2;
    let mut end = 0;
    // Each importer has at most chain.len() + 2 visibility levels (its
    // ancestors including itself, its crate and Public). Count acquisition
    // in those levels, then budget separately for each possible decrease
    // in definition key (at most one per terminal) and ambiguity tag.
    let mut terminals = 0u64;
    let mut updates = 0u64;
    for row in reached.iter_mut() {
        end += row.first_importer;
        row.first_importer = end;
        match row.node {
            Node::Value(Some(_)) => terminals += 1,
            Node::Value(None) => {}
            Node::Edges { chain, .. } => {
                // A slot is popped at most once per wave, even for a longer chain.
                updates += (chain.len().min(bound) + 2 + AmbiguityKind::ALL.len()).widen_to::<u64>();
            }
        }
    }
    updates += terminals * n.widen_to::<u64>();
    let mut head = 0;
    let mut pending = 0;
    for i in 0..n {
        let importer = u32::try_from(i).map_err(|_| Through::Unbounded)?;
        let start = wide(reached[i].first_edge);
        let stop = wide(reached.get(i + 1).map_or(walk.edges, |r| r.first_edge));
        let mut seeded = false;
        for &target in &edge_slots[start..stop] {
            let row = &mut reached[wide(target)];
            row.first_importer -= 1;
            rev_edges[wide(row.first_importer)] = importer;
            seeded |= matches!(row.node, Node::Value(Some(_)));
        }
        if seeded {
            reached[i].queued = true;
            reached[pending].queue_slot = importer;
            pending += 1;
        }
    }

    // One frontier per propagation step. Each slot occurs at most once per
    // frontier. Keep the original round limit even for inconsistent sources.
    for _ in 0..bound {
        if pending == 0 {
            return match (vals[0], open) {
                (None, Some(stop)) => Err(Through::Stop(stop)),
                (v, _) => Ok(v),
            };
        }
        for _ in 0..pending {
            let i = wide(reached[head].queue_slot);
            head = (head + 1) % n;
            pending -= 1;
            // Clear before recomputing so even a self-loop can requeue.
            reached[i].queued = false;
            #[cfg(test)]
            {
                scratch.pops += 1;
            }
            let row = &reached[i];
            let Node::Edges { edges, krate, chain } = row.node else {
                return Err(Through::Unbounded);
            };
            let asker = Asker { krate, chain };
            let mut acc = None;
            for (j, e) in edges.iter().enumerate() {
                let Some(p) = vals[wide(edge_slots[wide(row.first_edge) + j])] else { continue };
                // A re-export must be visible to its own importer. Keeping both
                // scopes on the importer's ancestor chain (or crate or Public)
                // makes narrowing and joining monotone on a module tree, so
                // the least fixpoint is independent of the worklist order.
                if e.vis.visible_from(asker) && p.vis.visible_from(asker) {
                    let p = Passed { vis: Visibility::narrower(e.vis, p.vis, asker), ..p };
                    acc = Some(merge(acc, p, asker));
                }
            }
            if acc != vals[i] {
                updates = updates.checked_sub(1).ok_or(Through::Unbounded)?;
                vals[i] = acc;
                let stop = wide(reached.get(i + 1).map_or(walk.edges, |r| r.first_importer));
                for &importer in &rev_edges[wide(row.first_importer)..stop] {
                    if !reached[wide(importer)].queued {
                        reached[wide(importer)].queued = true;
                        reached[(head + pending) % n].queue_slot = importer;
                        pending += 1;
                    }
                }
            }
        }
    }
    Err(Through::Unbounded)
}

#[cfg(test)]
mod tests;
#[cfg(test)]
mod borrow_tests;
