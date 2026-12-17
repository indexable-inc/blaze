//! Canonical flat deduplicated CSR control-flow graph, Lengauer-Tarjan dominator tree,
//! post-dominator tree, and loop analysis (`blaze_lir::cfg`, rule 30: one concept, one home).
//!
//! All storage is flat Compressed Sparse Row (CSR) in the caller's explicit allocator, with zero
//! per-block heap allocations, zero recursion, zero unchecked casts, and 100% deterministic
//! iteration order.

use core::alloc::Allocator;

use blaze_own::{Alloc, Erased, Vec, cap};

use crate::{
    Block, GuardedVec, Ty, View,
    func::NONE,
    op::{Field, Layout, Word, walk},
};

/// Block-count cap for exact stamped backward-BFS natural-loop depth; mega-functions above this
/// bound fall back to the O(V + E) RPO-interval prefix-sum depth estimate.
const EXACT_LOOP_MAX_BLOCKS: usize = 4096;

#[inline]
fn u32_ix(v: u32) -> usize {
    usize::try_from(v).unwrap_or(usize::MAX)
}

#[inline]
fn usize_u32(v: usize) -> u32 {
    u32::try_from(v).unwrap_or(u32::MAX)
}

#[inline]
fn get_u32(slice: &[u32], idx: usize) -> u32 {
    slice.get(idx).copied().unwrap_or(NONE)
}

#[inline]
fn set_at<T>(slice: &mut [T], idx: usize, val: T) {
    if let Some(slot) = slice.get_mut(idx) {
        *slot = val;
    }
}

#[inline]
fn csr_slice<'a>(off: &[u32], data: &'a [u32], idx: usize) -> &'a [u32] {
    let start = off.get(idx).copied().map(u32_ix).unwrap_or(0);
    let end = off.get(idx.saturating_add(1)).copied().map(u32_ix).unwrap_or(start);
    data.get(start..end).unwrap_or(&[])
}

/// Calls `f` with every raw in-bounds CFG successor block of `block`'s terminator in operand
/// order (preserving duplicates).
#[inline]
pub fn for_each_succ(view: &View<'_>, block: u32, mut f: impl FnMut(u32)) {
    let blocks = view.blocks();
    let bi = u32_ix(block);
    if bi >= blocks {
        return;
    }
    let range = view.block(Block(block));
    if range.is_empty() {
        return;
    }
    let term = range.end.saturating_sub(1);
    let Some(&op_raw) = view.ops.get(term) else {
        return;
    };
    let Some(op) = crate::Op::from_byte(op_raw) else {
        return;
    };
    match op.info().layout {
        Layout::None => {}
        Layout::Data(Field::Block) => {
            if let Some(&to) = view.data.get(term) {
                if u32_ix(to) < blocks {
                    f(to);
                }
            }
        }
        Layout::Data(
            Field::Value | Field::Imm | Field::Offset | Field::IntCond | Field::FloatCond
            | Field::Rmw | Field::Ref | Field::Sig | Field::Slot | Field::Intrinsic | Field::Asm
            | Field::Target | Field::Values | Field::Blocks | Field::Mask | Field::Const | Field::Cases,
        ) => {}
        Layout::Extra(fields) => {
            let Some(&start) = view.data.get(term) else {
                return;
            };
            let Some(words) = view.extra.get(u32_ix(start)..) else {
                return;
            };
            let Some(&ty_raw) = view.tys.get(term) else {
                return;
            };
            if walk::<()>(words, fields, Ty(ty_raw), view.tys, &mut |word| {
                if let Word::Block(to) = word {
                    if u32_ix(to) < blocks {
                        f(to);
                    }
                }
                Ok(())
            }).is_err() {
                // A malformed suffix has no further verified successors.
                return;
            }
        }
    }
}

const LOOP_HEADER: u8 = 1 << 0;
const LOOP_IRREDUCIBLE: u8 = 1 << 1;

/// Loop header, irreducibility, and nesting-depth analysis derived from [`CfgAnalysis`].
pub struct LoopAnalysis<A: Allocator> {
    /// Bit-packed per-block loop flags ([`LOOP_HEADER`] | [`LOOP_IRREDUCIBLE`]).
    flags: cap::Vec<u8>,
    storage: A,
    /// Loop nesting depth of each block (`0` outside loops).
    pub depth: Vec<u32, A>,
}

impl<A: Allocator> Drop for LoopAnalysis<A> {
    fn drop(&mut self) {
        let owner = Erased::new(&self.storage);
        with alloc = owner.handle() { self.flags.clear_and_free() }
    }
}

impl<A: Allocator> LoopAnalysis<A> {
    /// Whether `b` is a reducible natural-loop header.
    #[inline]
    pub fn is_header(&self, b: u32) -> bool {
        (self.flags.get(u32_ix(b)).copied().unwrap_or(0) & LOOP_HEADER) != 0
    }

    /// Whether `b` is an irreducible loop entry header.
    #[inline]
    pub fn is_irreducible(&self, b: u32) -> bool {
        (self.flags.get(u32_ix(b)).copied().unwrap_or(0) & LOOP_IRREDUCIBLE) != 0
    }

    /// Whether any block in the function has an irreducible retreating edge.
    #[inline]
    pub fn has_irreducible(&self) -> bool {
        self.flags.iter().any(|&flag| (flag & LOOP_IRREDUCIBLE) != 0)
    }

    /// Loop nesting depth of block `b` (`0` outside all loops).
    #[inline]
    pub fn depth(&self, b: u32) -> u32 {
        self.depth.get(u32_ix(b)).copied().unwrap_or(0)
    }
}

/// Flat deduplicated CSR CFG and Lengauer-Tarjan dominator tree with O(1) DFS-timestamp
/// dominance queries (`dom_tin`/`dom_tout`), dominator-tree depth (`dom_level`), LCA, and
/// post-dominator construction.
pub struct CfgAnalysis<A: Allocator> {
    /// Total number of blocks in the graph (`view.blocks()` for forward CFG, `view.blocks() + 1`
    /// for post-dominators where node `view.blocks()` is the virtual exit root).
    pub blocks: usize,
    /// Reachable blocks in Reverse Post-Order from the root.
    pub rpo: Vec<u32, A>,
    /// Per-block `rpo_num`, `dom_level`, `dom_tin`, and `dom_tout` packed as 4 contiguous
    /// `blocks`-length slices in one flat single-slab allocation.
    dom_slab: cap::Vec<u32>,
    /// Flat deduplicated CSR successor offsets (`succ_off.len() == blocks + 1`).
    succ_off: cap::Vec<u32>,
    /// Flat deduplicated CSR successor block indices.
    succ_data: cap::Vec<u32>,
    /// Flat deduplicated CSR reachable predecessor offsets (`pred_off.len() == blocks + 1`).
    pred_off: cap::Vec<u32>,
    /// Flat deduplicated CSR reachable predecessor block indices.
    pub(crate) pred_data: cap::Vec<u32>,
    /// Immediate dominator of each block (`idom[root] = root` when reachable, [`NONE`] if
    /// unreachable).
    pub(crate) idom: cap::Vec<u32>,
    /// Flat CSR dominator-tree child offsets (`dom_child_off.len() == blocks + 1`).
    dom_child_off: cap::Vec<u32>,
    /// Flat CSR dominator-tree children in RPO order.
    dom_child_data: cap::Vec<u32>,
    storage: A,
    /// False for an unrepresentable graph or an invalid internal dominator link.
    pub dom_settled: bool,
}

impl<A: Allocator> Drop for CfgAnalysis<A> {
    fn drop(&mut self) {
        let owner = Erased::new(&self.storage);
        with alloc = owner.handle() {
            self.dom_slab.clear_and_free();
            self.succ_off.clear_and_free();
            self.succ_data.clear_and_free();
            self.pred_off.clear_and_free();
            self.pred_data.clear_and_free();
            self.idom.clear_and_free();
            self.dom_child_off.clear_and_free();
            self.dom_child_data.clear_and_free();
        }
    }
}

/// Replay the same ordered rows twice. A row's count at offset i+1 becomes its
/// write cursor, then its end offset, so filling needs no extra cursor array.
/// The caller resizes its own storage (including capability-backed columns).
/// Returns false if the rows exceed the offset or allocation range.
pub(crate) fn build_csr<T, #[blaze::linear] V: AsMut<[T]>>(
    offsets: &mut [u32],
    data: &mut V,
    mut resize: impl FnMut(&mut V, usize),
    mut visit: impl FnMut(&mut dyn FnMut(usize, T)),
) -> bool {
    offsets.fill(0);
    let mut overflow = false;
    visit(&mut |row, _| {
        if let Some(n) = offsets.get_mut(row.saturating_add(1)) {
            match n.checked_add(1) {
                Some(next) => *n = next,
                None => overflow = true,
            }
        }
    });
    let mut total = 0u32;
    for cursor in offsets.iter_mut() {
        let count = *cursor;
        *cursor = total;
        let Some(next) = total.checked_add(count) else {
            overflow = true;
            break;
        };
        total = next;
    }
    if overflow || core::alloc::Layout::array::<T>(u32_ix(total)).is_err() {
        offsets.fill(0);
        resize(data, 0);
        return false;
    }
    resize(data, u32_ix(total));
    let Some(entries) = data.as_mut().get_mut(..u32_ix(total)) else {
        offsets.fill(0);
        resize(data, 0);
        return false;
    };
    let mut remaining = total;
    visit(&mut |row, entry| {
        if let Some(cursor) = offsets.get_mut(row.saturating_add(1)) {
            let Some(next) = remaining.checked_sub(1) else {
                overflow = true;
                return;
            };
            remaining = next;
            if let Some(slot) = entries.get_mut(u32_ix(*cursor)) {
                *slot = entry;
                *cursor += 1; // The slot index is strictly below total, a u32.
            } else {
                overflow = true;
            }
        }
    });
    if overflow || remaining != 0 {
        offsets.fill(0);
        resize(data, 0);
        return false;
    }
    true
}

fn block_csr<'a>(
    blocks: usize,
    grant: Alloc<'a>,
    visit: impl FnMut(&mut dyn FnMut(usize, u32)),
) -> (GuardedVec<'a, u32>, GuardedVec<'a, u32>) {
    let mut offsets = crate::guard_filled(blocks.saturating_add(1), 0u32, grant);
    let mut data = crate::scratch_vec(0, grant);
    if !build_csr(&mut offsets, &mut *data, |v, n| with alloc = grant { v.resize(n, NONE) }, visit) {
        // Valid CSR offsets always include the initial zero, even for an empty graph.
        offsets.clear();
    }
    (offsets, data)
}

#[derive(Clone, Copy)]
enum EdgeOrder {
    Forward,
    Reverse,
    ReverseWithExit,
}

/// Stamp once per source, preserving the first occurrence of parallel edges.
/// Reversing here visits even unreachable sources, in block-number order.
fn distinct_edges<'a>(
    blocks: usize,
    order: EdgeOrder,
    mut successors: impl FnMut(u32, &mut dyn FnMut(u32)),
    grant: Alloc<'a>,
) -> (GuardedVec<'a, u32>, GuardedVec<'a, u32>) {
    let nodes = if matches!(order, EdgeOrder::ReverseWithExit) { blocks.saturating_add(1) } else { blocks };
    let mut last_seen = crate::guard_filled(blocks, NONE, grant);
    block_csr(nodes, grant, |emit| {
        last_seen.fill(NONE);
        for b in 0..blocks {
            let source = usize_u32(b);
            let mut has_succ = false;
            successors(source, &mut |target| {
                let to = u32_ix(target);
                if to < blocks && get_u32(&last_seen, to) != source {
                    set_at(&mut last_seen, to, source);
                    has_succ = true;
                    match order {
                        EdgeOrder::Forward => emit(b, target),
                        EdgeOrder::Reverse | EdgeOrder::ReverseWithExit => emit(to, source),
                    }
                }
            });
            if !has_succ && matches!(order, EdgeOrder::ReverseWithExit) {
                emit(blocks, source);
            }
        }
    })
}

/// Distinct predecessors from all blocks, in block order. Unlike
/// [`CfgAnalysis::preds`], includes predecessors unreachable from entry.
pub(crate) struct AllPreds<A: Allocator> {
    offsets: blaze_own::cap::Vec<u32>,
    data: blaze_own::cap::Vec<u32>,
    storage: blaze_own::Erased<A>,
}

impl<A: Allocator> Drop for AllPreds<A> {
    fn drop(&mut self) {
        with alloc = self.storage.handle() {
            self.offsets.clear_and_free();
            self.data.clear_and_free();
        }
    }
}

impl<A: Allocator + Copy> AllPreds<A> {
    /// Reuse the deduplicated successor rows if dominance is already available.
    pub(crate) fn from_cfg(cfg: &CfgAnalysis<A>, alloc: A) -> Self {
        let storage = Erased::new(alloc);
        let (offsets, data) = block_csr(cfg.blocks, storage.handle(), |emit| {
            for b in 0..cfg.blocks {
                let source = usize_u32(b);
                for &target in cfg.succs(source) {
                    emit(u32_ix(target), source);
                }
            }
        });
        Self { offsets: offsets.into_inner(), data: data.into_inner(), storage }
    }

    pub(crate) fn build(view: &View<'_>, alloc: A) -> Self {
        let storage = Erased::new(alloc);
        let (offsets, data) = distinct_edges(
            view.blocks(),
            EdgeOrder::Reverse,
            |b, emit| for_each_succ(view, b, emit),
            storage.handle(),
        );
        Self { offsets: offsets.into_inner(), data: data.into_inner(), storage }
    }
}

impl<A: Allocator> AllPreds<A> {
    pub(crate) fn get(&self, block: usize) -> Option<&[u32]> {
        self.offsets.get(block.saturating_add(1))?;
        Some(csr_slice(&self.offsets, &self.data, block))
    }
}

/// LINK attaches a processed vertex to its DFS parent. The label minimizes
/// the semidominator rank on the compressed path, excluding its endpoint.
#[derive(Clone, Copy)]
struct DomNode {
    semi: u32,
    label: u32,
    ancestor: u32,
}

const _: () = assert!(core::mem::size_of::<DomNode>() == 12);

impl DomNode {
    fn discovered(block: u32, rank: usize) -> Self {
        Self { semi: usize_u32(rank), label: block, ancestor: NONE }
    }

    /// Iterative EVAL. Stop one edge below the unlinked tree root, then
    /// propagate labels from the top down before bypassing each ancestor.
    fn eval(nodes: &mut [Self], block: u32, path: &mut [u32]) -> Option<u32> {
        let mut cursor: u32 = block;
        let mut len: usize = 0;
        loop {
            let parent: u32 = nodes.get(u32_ix(cursor))?.ancestor;
            if parent == NONE || nodes.get(u32_ix(parent))?.ancestor == NONE {
                break;
            }
            *path.get_mut(len)? = cursor;
            len += 1;
            cursor = parent;
        }
        while len > 0 {
            len -= 1;
            let i: usize = u32_ix(*path.get(len)?);
            let node = *nodes.get(i)?;
            let parent = *nodes.get(u32_ix(node.ancestor))?;
            if nodes.get(u32_ix(parent.label))?.semi < nodes.get(u32_ix(node.label))?.semi {
                nodes.get_mut(i)?.label = parent.label;
            }
            nodes.get_mut(i)?.ancestor = parent.ancestor;
        }
        Some(nodes.get(u32_ix(block))?.label)
    }
}

impl<A: Allocator + Copy> CfgAnalysis<A> {
    // The final Euler exit time is the reachable block count. NONE denotes unreachable.
    fn fits(blocks: usize) -> bool {
        blocks < u32_ix(NONE) && core::alloc::Layout::array::<[u32; 4]>(blocks).is_ok()
    }

    fn unsettled(alloc: A) -> Self {
        let storage = Erased::new(alloc);
        let grant = storage.handle();
        let succ_off = crate::guard_filled(1, 0, grant);
        let pred_off = crate::guard_filled(1, 0, grant);
        let dom_child_off = crate::guard_filled(1, 0, grant);
        Self {
            blocks: 0,
            rpo: Vec::new_in(alloc),
            dom_slab: cap::Vec::new(),
            succ_off: succ_off.into_inner(),
            succ_data: cap::Vec::new(),
            pred_off: pred_off.into_inner(),
            pred_data: cap::Vec::new(),
            idom: cap::Vec::new(),
            dom_child_off: dom_child_off.into_inner(),
            dom_child_data: cap::Vec::new(),
            storage: alloc,
            dom_settled: false,
        }
    }

    /// Builds the forward CFG and dominator tree for `view` rooted at entry block `0`.
    pub fn build(view: &View<'_>, alloc: A) -> Self {
        Self::forward::<false>(
            view.blocks(),
            0,
            |b, emit| for_each_succ(view, b, emit),
            alloc,
        )
    }

    /// Builds a CFG and dominator tree over `0..blocks` rooted at `root` from a caller-supplied
    /// successor generator `for_each_succ(b, emit)`.
    ///
    /// Out-of-bounds targets are ignored, and parallel edges from one source block to the same
    /// target are deduplicated in O(1) via a stamp table while preserving first-seen operand order.
    /// A bare count must fit a 32-bit byte extent for the four-column dominator slab.
    /// Larger requests return an empty analysis with `dom_settled == false`.
    /// The generator runs twice and must replay the same successors per source.
    pub fn build_from_edges<F>(blocks: usize, root: u32, for_each_succ: F, alloc: A) -> Self
    where
        F: FnMut(u32, &mut dyn FnMut(u32)),
    {
        if blocks > u32_ix(u32::MAX) / core::mem::size_of::<[u32; 4]>() {
            return Self::unsettled(alloc);
        }
        Self::forward::<true>(blocks, root, for_each_succ, alloc)
    }

    fn forward<const CHECK_REPLAY: bool>(
        blocks: usize,
        root: u32,
        for_each_succ: impl FnMut(u32, &mut dyn FnMut(u32)),
        alloc: A,
    ) -> Self {
        if !Self::fits(blocks) {
            return Self::unsettled(alloc);
        }
        let owner = Erased::new(alloc);
        let (succ_off, succ_data) = distinct_edges(blocks, EdgeOrder::Forward, for_each_succ, owner.handle());
        // A stateful caller can move edges between rows without changing the total.
        // Overlapping writes then leave at least one untouched sentinel in the slab.
        if CHECK_REPLAY && (!succ_off.is_sorted() || succ_data.contains(&NONE)) {
            return Self::unsettled(alloc);
        }
        Self::finish_from_succ_csr(blocks, root, succ_off, succ_data, alloc)
    }

    /// Builds the post-dominator tree of `view` by reversing all in-bounds CFG edges and adding a
    /// virtual exit root at block index `view.blocks()` connected to every exit block (blocks with
    /// zero outgoing CFG edges).
    ///
    /// For any two real blocks `a, b < view.blocks()`, `postdom.dominates(a, b)` is `true` iff
    /// `a` post-dominates `b` on all paths to function exit.
    pub fn build_postdom(view: &View<'_>, alloc: A) -> Self {
        let orig_blocks = view.blocks();
        let owner = Erased::new(alloc);
        if orig_blocks == 0 {
            return Self::finish_from_succ_csr(
                0,
                0,
                crate::guard_filled(1, 0, owner.handle()),
                crate::scratch_vec(0, owner.handle()),
                alloc,
            );
        }
        let total_nodes = orig_blocks.saturating_add(1);
        if !Self::fits(total_nodes) {
            return Self::unsettled(alloc);
        }
        let virtual_exit = usize_u32(orig_blocks);

        let (succ_off, succ_data) = distinct_edges(
            orig_blocks,
            EdgeOrder::ReverseWithExit,
            |b, emit| for_each_succ(view, b, emit),
            owner.handle(),
        );
        Self::finish_from_succ_csr(total_nodes, virtual_exit, succ_off, succ_data, alloc)
    }

    /// Completes RPO, reachable predecessor CSR, exact dominators, dominator-tree children, and
    /// O(1) Euler-tour timestamps from a deduplicated successor CSR.
    fn finish_from_succ_csr(
        blocks: usize,
        root: u32,
        succ_off: GuardedVec<'_, u32>,
        succ_data: GuardedVec<'_, u32>,
        alloc: A,
    ) -> Self {
        match Self::try_finish(blocks, root, succ_off, succ_data, alloc) {
            Some(graph) => graph,
            None => Self::unsettled(alloc),
        }
    }

    fn try_finish(
        blocks: usize,
        root: u32,
        succ_off: GuardedVec<'_, u32>,
        succ_data: GuardedVec<'_, u32>,
        alloc: A,
    ) -> Option<Self> {
        succ_off.first()?;
        let wave_allocator = blaze_own::Erased::new(alloc);
        let wave_alloc = wave_allocator.handle();
        let root_ix = u32_ix(root);

        // Borrow the output slab until the dominator tree is resolved.
        let mut dom_slab = crate::guard_filled(blocks.checked_mul(4)?, NONE, wave_alloc);
        let (vertex, rest) = dom_slab.split_at_mut(blocks);
        let (parent, rest) = rest.split_at_mut(blocks);
        let (bucket, path) = rest.split_at_mut(blocks);
        let unseen: DomNode = DomNode { semi: NONE, label: NONE, ancestor: NONE };
        let mut nodes = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::from_elem(unseen, blocks) },
            move |v: blaze_own::cap::Vec<_>| with alloc = wave_alloc { v.free() },
        );
        let mut rpo: Vec<u32, A> = Vec::with_capacity_in(blocks, alloc);
        let mut stack = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(blocks) },
            move |v: blaze_own::cap::Vec<(u32, usize)>| with alloc = wave_alloc { v.free() },
        );
        if root_ix < blocks {
            *nodes.get_mut(root_ix)? = DomNode::discovered(root, 0);
            *vertex.get_mut(0)? = root;
            let mut count: usize = 1;
            with alloc = wave_alloc { stack.push((root, 0)) };
            while let Some((b, next_i)) = stack.pop() {
                let succs = csr_slice(&succ_off, &succ_data, u32_ix(b));
                if let Some(&s) = succs.get(next_i) {
                    with alloc = wave_alloc { stack.push((b, next_i.saturating_add(1))) };
                    let si = u32_ix(s);
                    if si < blocks && nodes.get(si)?.semi == NONE {
                        *nodes.get_mut(si)? = DomNode::discovered(s, count);
                        *vertex.get_mut(count)? = s;
                        count += 1;
                        *parent.get_mut(si)? = b;
                        with alloc = wave_alloc { stack.push((s, 0)) };
                    }
                } else {
                    rpo.push(b);
                }
            }
        }
        rpo.reverse();

        // Build flat deduplicated CSR of reachable predecessors in deterministic RPO order.
        // Because `succs(b)` is already deduplicated per `b` and `rpo` visits each reachable `b`
        // once, each edge `(b, s)` appears at most once with zero sorting.
        let (pred_off, pred_data) = block_csr(blocks, wave_alloc, |emit| {
            for &b in &rpo {
                for &s in csr_slice(&succ_off, &succ_data, u32_ix(b)) {
                    emit(u32_ix(s), b);
                }
            }
        });

        pred_off.first()?;
        // Simple Lengauer-Tarjan, O((V + E) log V). Only semi uses DFS
        // ranks. All forest, bucket and predecessor links are block IDs.
        let mut idom = crate::guard_filled(blocks, NONE, wave_alloc);
        if !rpo.is_empty() {
            *idom.get_mut(root_ix)? = root;
        }
        let preorder = vertex.get(..rpo.len())?;
        for &w in preorder.iter().skip(1).rev() {
            let wi: usize = u32_ix(w);
            let mut semi: u32 = nodes.get(wi)?.semi;
            for &pred in csr_slice(&pred_off, &pred_data, wi) {
                let best: u32 = DomNode::eval(&mut nodes, pred, path)?;
                semi = semi.min(nodes.get(u32_ix(best))?.semi);
            }
            nodes.get_mut(wi)?.semi = semi;

            // Use the pending idom slot as the next link until bucket removal.
            let si: usize = u32_ix(*vertex.get(u32_ix(semi))?);
            *idom.get_mut(wi)? = *bucket.get(si)?;
            *bucket.get_mut(si)? = w;
            let p: u32 = *parent.get(wi)?;
            nodes.get_mut(wi)?.ancestor = p;
            let mut v: u32 = core::mem::replace(bucket.get_mut(u32_ix(p))?, NONE);
            while v != NONE {
                let vi: usize = u32_ix(v);
                let next: u32 = *idom.get(vi)?;
                let best: u32 = DomNode::eval(&mut nodes, v, path)?;
                *idom.get_mut(vi)? = if nodes.get(u32_ix(best))?.semi < nodes.get(vi)?.semi { best } else { p };
                v = next;
            }
        }
        // A non-semidominator candidate shares its idom with w and is
        // earlier in preorder, so one forward pass resolves all candidates.
        for &w in preorder.iter().skip(1) {
            let wi: usize = u32_ix(w);
            let candidate: u32 = *idom.get(wi)?;
            if candidate != *vertex.get(u32_ix(nodes.get(wi)?.semi))? {
                *idom.get_mut(wi)? = *idom.get(u32_ix(candidate))?;
            }
        }

        vertex.fill(NONE);
        parent.fill(0);
        bucket.fill(NONE);
        path.fill(NONE);
        for (rank, &b) in rpo.iter().enumerate() {
            *vertex.get_mut(u32_ix(b))? = usize_u32(rank);
        }

        // Build flat CSR dominator-tree children in RPO order.
        let (dom_child_off, dom_child_data) = block_csr(blocks, wave_alloc, |emit| {
            for &b in rpo.iter().skip(1) {
                let d = get_u32(&idom, u32_ix(b));
                if d != NONE && d != b {
                    emit(u32_ix(d), b);
                }
            }
        });

        dom_child_off.first()?;
        // Iterative dominator-tree DFS for `dom_level`, `dom_tin`, `dom_tout` -> O(1) `dominates`.
        if !rpo.is_empty() {
            let (_, rest) = dom_slab.split_at_mut(blocks);
            let (dom_level, rest) = rest.split_at_mut(blocks);
            let (dom_tin, dom_tout) = rest.split_at_mut(blocks);
            let mut timer: u32 = 0;
            stack.clear();
            set_at(dom_level, root_ix, 0);
            set_at(dom_tin, root_ix, timer);
            timer = timer.saturating_add(1);
            with alloc = wave_alloc { stack.push((root, 0)) };
            while let Some((u, next_i)) = stack.pop() {
                let ui = u32_ix(u);
                let children = csr_slice(&dom_child_off, &dom_child_data, ui);
                if let Some(&c) = children.get(next_i) {
                    with alloc = wave_alloc { stack.push((u, next_i.saturating_add(1))) };
                    let ci = u32_ix(c);
                    let u_lvl = dom_level.get(ui).copied().unwrap_or(0);
                    set_at(dom_level, ci, u_lvl.saturating_add(1));
                    set_at(dom_tin, ci, timer);
                    timer = timer.saturating_add(1);
                    with alloc = wave_alloc { stack.push((c, 0)) };
                } else {
                    set_at(dom_tout, ui, timer);
                }
            }
        }

        Some(Self {
            blocks,
            rpo,
            dom_slab: dom_slab.into_inner(),
            succ_off: succ_off.into_inner(),
            succ_data: succ_data.into_inner(),
            pred_off: pred_off.into_inner(),
            pred_data: pred_data.into_inner(),
            idom: idom.into_inner(),
            dom_child_off: dom_child_off.into_inner(),
            dom_child_data: dom_child_data.into_inner(),
            storage: alloc,
            dom_settled: true,
        })
    }

    /// Computes loop headers, irreducibility flags, and per-block loop nesting depth in `alloc`.
    pub fn loops(&self, alloc: A) -> LoopAnalysis<A> {
        let wave_allocator = Erased::new(alloc);
        let wave_alloc = wave_allocator.handle();
        let mut flags = crate::guard_filled(self.blocks, 0u8, wave_alloc);
        let mut depth = Vec::from_elem_in(0u32, self.blocks, alloc);

        for &b in &self.rpo {
            let bi = u32_ix(b);
            let b_rpo = self.rpo_num(b);
            for &p in self.preds(b) {
                if self.dominates(b, p) {
                    if let Some(slot) = flags.get_mut(bi) {
                        *slot |= LOOP_HEADER;
                    }
                } else {
                    let p_rpo = self.rpo_num(p);
                    if p_rpo != NONE && p_rpo >= b_rpo {
                        if let Some(slot) = flags.get_mut(bi) {
                            *slot |= LOOP_IRREDUCIBLE;
                        }
                    }
                }
            }
        }

        if self.blocks <= EXACT_LOOP_MAX_BLOCKS {
            let mut stamp = blaze_own::LinearGuard::new(
                with alloc = wave_alloc { blaze_own::cap::Vec::from_elem(0u32, self.blocks) },
                move |v: blaze_own::cap::Vec<_>| with alloc = wave_alloc { v.free() },
            );
            let mut work = blaze_own::LinearGuard::new(
                with alloc = wave_alloc { blaze_own::cap::Vec::new() },
                move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
            );
            let mut cur_stamp = 0u32;

            for &hdr in &self.rpo {
                let hi = u32_ix(hdr);
                let flag = flags.get(hi).copied().unwrap_or(0);
                let reducible = (flag & LOOP_HEADER) != 0;
                let irreducible = (flag & LOOP_IRREDUCIBLE) != 0;
                if !reducible && !irreducible {
                    continue;
                }
                let hdr_rpo = self.rpo_num(hdr);
                cur_stamp = cur_stamp.wrapping_add(1);
                if cur_stamp == 0 {
                    stamp.fill(0);
                    cur_stamp = 1;
                }
                work.clear();
                set_at(&mut stamp, hi, cur_stamp);
                if let Some(d) = depth.get_mut(hi) {
                    *d = d.saturating_add(1);
                }
                for &p in self.preds(hdr) {
                    let is_latch = self.dominates(hdr, p)
                        || (irreducible && {
                            let pr = self.rpo_num(p);
                            pr != NONE && pr >= hdr_rpo
                        });
                    if is_latch {
                        let pi = u32_ix(p);
                        if stamp.get(pi).copied().unwrap_or(0) != cur_stamp {
                            set_at(&mut stamp, pi, cur_stamp);
                            if let Some(d) = depth.get_mut(pi) {
                                *d = d.saturating_add(1);
                            }
                            with alloc = wave_alloc { work.push(p) };
                        }
                    }
                }
                while let Some(u) = work.pop() {
                    for &p in self.preds(u) {
                        let pi = u32_ix(p);
                        if stamp.get(pi).copied().unwrap_or(0) == cur_stamp {
                            continue;
                        }
                        let in_scope = if reducible && !irreducible {
                            self.dominates(hdr, p)
                        } else {
                            let pr = self.rpo_num(p);
                            pr != NONE && pr >= hdr_rpo
                        };
                        if in_scope {
                            set_at(&mut stamp, pi, cur_stamp);
                            if let Some(d) = depth.get_mut(pi) {
                                *d = d.saturating_add(1);
                            }
                            with alloc = wave_alloc { work.push(p) };
                        }
                    }
                }
            }
        } else {
            // O(V + E) RPO-interval prefix-sum fallback for mega-functions (`blocks > 4096`).
            let rpo_len = self.rpo.len();
            let mut max_latch_rank = blaze_own::LinearGuard::new(
                with alloc = wave_alloc { blaze_own::cap::Vec::from_elem(NONE, rpo_len) },
                move |v: blaze_own::cap::Vec<_>| with alloc = wave_alloc { v.free() },
            );
            for (rank, &b) in self.rpo.iter().enumerate() {
                let rank_u32 = usize_u32(rank);
                for &s in self.succs(b) {
                    let sr = self.rpo_num(s);
                    if sr != NONE && sr <= rank_u32 {
                        let sri = u32_ix(sr);
                        let cur = get_u32(&max_latch_rank, sri);
                        if cur == NONE || rank_u32 > cur {
                            set_at(&mut max_latch_rank, sri, rank_u32);
                        }
                    }
                }
            }
            let mut depth_diff = blaze_own::LinearGuard::new(
                with alloc = wave_alloc { blaze_own::cap::Vec::from_elem(0i32, rpo_len.saturating_add(1)) },
                move |v: blaze_own::cap::Vec<_>| with alloc = wave_alloc { v.free() },
            );
            for (sr, &latch) in max_latch_rank.iter().enumerate() {
                if latch != NONE {
                    if let Some(s) = depth_diff.get_mut(sr) {
                        *s = s.saturating_add(1);
                    }
                    if let Some(e) = depth_diff.get_mut(u32_ix(latch).saturating_add(1)) {
                        *e = e.saturating_sub(1);
                    }
                }
            }
            let mut cur_depth = 0i32;
            for (rank, &b) in self.rpo.iter().enumerate() {
                cur_depth = cur_depth.saturating_add(depth_diff.get(rank).copied().unwrap_or(0));
                let d = u32::try_from(cur_depth.max(0)).unwrap_or(u32::MAX);
                set_at(&mut depth, u32_ix(b), d);
            }
        }

        LoopAnalysis { flags: flags.into_inner(), storage: alloc, depth }
    }
}

impl<A: Allocator> CfgAnalysis<A> {
    #[inline]
    fn rpo_nums(&self) -> &[u32] {
        self.dom_slab.get(0..self.blocks).unwrap_or(&[])
    }

    #[inline]
    fn dom_levels(&self) -> &[u32] {
        let start = self.blocks;
        let end = start.saturating_add(self.blocks);
        self.dom_slab.get(start..end).unwrap_or(&[])
    }

    /// Returns `true` iff block `b` is reachable from the root.
    #[inline]
    pub fn is_reachable(&self, b: u32) -> bool {
        get_u32(self.rpo_nums(), u32_ix(b)) != NONE
    }

    /// Deduplicated CFG successors of block `b` in terminator operand order.
    #[inline]
    pub fn succs(&self, b: u32) -> &[u32] {
        csr_slice(&self.succ_off, &self.succ_data, u32_ix(b))
    }

    /// Deduplicated reachable CFG predecessors of block `b` in RPO order.
    #[inline]
    pub fn preds(&self, b: u32) -> &[u32] {
        csr_slice(&self.pred_off, &self.pred_data, u32_ix(b))
    }

    /// Direct children of block `b` in the dominator tree (in RPO order).
    #[inline]
    pub fn dom_children(&self, b: u32) -> &[u32] {
        csr_slice(&self.dom_child_off, &self.dom_child_data, u32_ix(b))
    }

    /// Immediate dominator of `b` (`root` for the root itself, [`NONE`] if unreachable).
    #[inline]
    pub fn idom(&self, b: u32) -> u32 {
        get_u32(&self.idom, u32_ix(b))
    }

    /// Depth of `b` in the dominator tree (`0` for the root).
    #[inline]
    pub fn dom_level(&self, b: u32) -> u32 {
        self.dom_levels().get(u32_ix(b)).copied().unwrap_or(0)
    }

    /// Reverse Post-Order index of `b`, or [`NONE`] if unreachable.
    #[inline]
    pub fn rpo_num(&self, b: u32) -> u32 {
        get_u32(self.rpo_nums(), u32_ix(b))
    }

    /// Dominator-tree DFS entry timestamp of `b` ([`NONE`] if unreachable).
    #[inline]
    pub fn dom_tin(&self, b: u32) -> u32 {
        get_u32(self.dom_tins(), u32_ix(b))
    }

    /// Dominator-tree DFS exit timestamp of `b` ([`NONE`] if unreachable).
    #[inline]
    pub fn dom_tout(&self, b: u32) -> u32 {
        get_u32(self.dom_touts(), u32_ix(b))
    }

    /// Slice of per-block dominator-tree DFS entry timestamps.
    #[inline]
    pub fn dom_tins(&self) -> &[u32] {
        let start = self.blocks.saturating_mul(2);
        let end = start.saturating_add(self.blocks);
        self.dom_slab.get(start..end).unwrap_or(&[])
    }

    /// Slice of per-block dominator-tree DFS exit timestamps.
    #[inline]
    pub fn dom_touts(&self) -> &[u32] {
        let start = self.blocks.saturating_mul(3);
        let end = start.saturating_add(self.blocks);
        self.dom_slab.get(start..end).unwrap_or(&[])
    }

    /// O(1) dominance query: returns `true` iff reachable block `a` dominates reachable block `b`.
    #[inline]
    pub fn dominates(&self, a: u32, b: u32) -> bool {
        let ai = u32_ix(a);
        let bi = u32_ix(b);
        let tins = self.dom_tins();
        let touts = self.dom_touts();
        let ta = get_u32(tins, ai);
        let tb = get_u32(tins, bi);
        if ta == NONE || tb == NONE {
            return false;
        }
        let oa = touts.get(ai).copied().unwrap_or(0);
        let ob = get_u32(touts, bi);
        ta <= tb && ob <= oa
    }

    /// O(1) strict dominance query: returns `true` iff `a != b` and `a` dominates `b`.
    #[inline]
    pub fn strictly_dominates(&self, a: u32, b: u32) -> bool {
        a != b && self.dominates(a, b)
    }

    /// Lowest common ancestor of reachable blocks `a` and `b` in the dominator tree, or `None` if
    /// either block is unreachable.
    pub fn lca(&self, mut a: u32, mut b: u32) -> Option<u32> {
        if !self.is_reachable(a) || !self.is_reachable(b) {
            return None;
        }
        if self.dominates(a, b) {
            return Some(a);
        }
        if self.dominates(b, a) {
            return Some(b);
        }
        let mut la = self.dom_level(a);
        let mut lb = self.dom_level(b);
        let mut steps = 0usize;
        let bound = self.blocks.saturating_mul(2).saturating_add(2);
        while la > lb && steps < bound {
            steps = steps.saturating_add(1);
            let next = self.idom(a);
            if next == NONE || next == a {
                return None;
            }
            a = next;
            la = self.dom_level(a);
        }
        while lb > la && steps < bound {
            steps = steps.saturating_add(1);
            let next = self.idom(b);
            if next == NONE || next == b {
                return None;
            }
            b = next;
            lb = self.dom_level(b);
        }
        while a != b && steps < bound {
            steps = steps.saturating_add(1);
            let na = self.idom(a);
            let nb = self.idom(b);
            if na == NONE || nb == NONE || (na == a && nb == b) {
                return None;
            }
            a = na;
            b = nb;
        }
        (a == b).then_some(a)
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;

    use super::{AllPreds, Block, CfgAnalysis, NONE, Ty, u32_ix, usize_u32};
    use crate::{
        Flags, IntCond, Op,
        builder::{Builder, Full, Param, Variadic},
        func::{BlockKind, Conv},
    };

    #[test]
    fn diamond_cfg_dom_tree_and_lca() {
        let alloc = TestHeap;
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I1)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);

        let entry = b.create_block(BlockKind::Normal);
        let left = b.create_block(BlockKind::Normal);
        let right = b.create_block(BlockKind::Normal);
        let join = b.create_block(BlockKind::Normal);
        let dead = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let cond = b.param(Ty::I1);
        b.br(Flags::NONE, cond, (left, &[]), (right, &[]));

        b.begin(left);
        let c1 = b.iconst(Ty::I64, 1);
        b.jump((join, &[c1]));

        b.begin(right);
        let c2 = b.iconst(Ty::I64, 2);
        b.jump((join, &[c2]));

        b.begin(join);
        let res = b.param(Ty::I64);
        b.ret(&[res]);

        b.begin(dead);
        let c0 = b.iconst(Ty::I64, 0);
        let flag = b.iconst(Ty::I1, 1);
        b.br(Flags::NONE, flag, (join, &[c0]), (join, &[c0]));

        let func = match b.finish_checked() {
            Ok(f) => f,
            Err(err) => panic!("diamond build failed: {err}"),
        };
        let cfg = CfgAnalysis::build(&func.view(), alloc);

        assert!(cfg.dom_settled);
        assert_eq!(cfg.blocks, 5);
        assert_eq!(cfg.rpo.len(), 4);
        assert!(cfg.is_reachable(entry.0));
        assert!(cfg.is_reachable(left.0));
        assert!(cfg.is_reachable(right.0));
        assert!(cfg.is_reachable(join.0));
        assert!(!cfg.is_reachable(dead.0));

        assert_eq!(cfg.succs(entry.0), &[left.0, right.0]);
        // DFS finishes left before right. Only the block-order view includes
        // dead, and its two arms contribute just one distinct predecessor.
        assert_eq!(cfg.preds(join.0), &[right.0, left.0]);
        let all = AllPreds::build(&func.view(), alloc);
        let reused = AllPreds::from_cfg(&cfg, alloc);
        let expected = [left.0, right.0, dead.0];
        assert_eq!(all.get(u32_ix(join.0)), Some(expected.as_slice()));
        assert_eq!(reused.get(u32_ix(join.0)), Some(expected.as_slice()));
        assert_eq!(cfg.idom(entry.0), entry.0);
        assert_eq!(cfg.idom(left.0), entry.0);
        assert_eq!(cfg.idom(right.0), entry.0);
        assert_eq!(cfg.idom(join.0), entry.0);
        assert_eq!(cfg.idom(dead.0), NONE);
        assert_eq!(cfg.dom_level(entry.0), 0);
        assert_eq!(cfg.dom_level(join.0), 1);
        assert_eq!(cfg.dom_children(entry.0), &[right.0, left.0, join.0]);
        assert_eq!(cfg.dom_tin(dead.0), NONE);
        assert_eq!(cfg.dom_tout(dead.0), NONE);
        assert_eq!(cfg.rpo_num(dead.0), NONE);
        assert!(!cfg.dominates(dead.0, dead.0));

        assert!(cfg.dominates(entry.0, join.0));
        assert!(cfg.strictly_dominates(entry.0, left.0));
        assert!(!cfg.strictly_dominates(entry.0, entry.0));
        assert!(!cfg.dominates(left.0, join.0));
        assert!(!cfg.dominates(right.0, join.0));
        assert!(!cfg.dominates(entry.0, dead.0));

        assert_eq!(cfg.lca(left.0, right.0), Some(entry.0));
        assert_eq!(cfg.lca(left.0, join.0), Some(entry.0));
        assert_eq!(cfg.lca(entry.0, join.0), Some(entry.0));
        assert_eq!(cfg.lca(left.0, left.0), Some(left.0));
        assert_eq!(cfg.lca(left.0, dead.0), None);
    }

    #[test]
    fn switch_256_way_deduplicates_csr_edges() {
        let alloc = TestHeap;
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);

        let entry = b.create_block(BlockKind::Normal);
        let even = b.create_block(BlockKind::Normal);
        let odd = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let x = b.param(Ty::I64);
        let scratch = blaze_own::Erased::new(alloc);
        let grant = scratch.handle();
        let mut cases: crate::GuardedVec<'_, (u128, (Block, &[crate::Value]))> =
            crate::scratch_vec(256, grant);
        for c in 0u128..256u128 {
            let tgt = if c % 2 == 0 { even } else { odd };
            cases.push((c, (tgt, &[])));
        }
        b.switch(x, (even, &[]), cases.as_slice());

        b.begin(even);
        let z = b.iconst(Ty::I64, 0);
        b.ret(&[z]);

        b.begin(odd);
        let one = b.iconst(Ty::I64, 1);
        b.ret(&[one]);

        let func = match b.finish_checked() {
            Ok(f) => f,
            Err(err) => panic!("switch build failed: {err}"),
        };
        let cfg = CfgAnalysis::build(&func.view(), alloc);

        assert_eq!(cfg.succs(entry.0), &[even.0, odd.0]);
        assert_eq!(cfg.preds(even.0), &[entry.0]);
        assert_eq!(cfg.preds(odd.0), &[entry.0]);
        assert_eq!(cfg.succ_data.len(), 2);
        assert_eq!(cfg.pred_data.len(), 2);
    }

    #[test]
    fn nested_loop_depth_and_irreducible_detection() {
        let alloc = TestHeap;
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);

        let entry = b.create_block(BlockKind::Normal);
        let outer = b.create_block(BlockKind::Normal);
        let inner = b.create_block(BlockKind::Normal);
        let outer_latch = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let n = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        b.jump((outer, &[zero]));

        b.begin(outer);
        let i = b.param(Ty::I64);
        b.jump((inner, &[zero]));

        b.begin(inner);
        let j = b.param(Ty::I64);
        let j1 = b.binary(Op::Add, Flags::NONE, j, one);
        let inner_cond = b.icmp(IntCond::Ult, j1, n);
        b.br(Flags::NONE, inner_cond, (inner, &[j1]), (outer_latch, &[]));

        b.begin(outer_latch);
        let i1 = b.binary(Op::Add, Flags::NONE, i, one);
        let outer_cond = b.icmp(IntCond::Ult, i1, n);
        b.br(Flags::NONE, outer_cond, (outer, &[i1]), (exit, &[i1]));

        b.begin(exit);
        let out = b.param(Ty::I64);
        b.ret(&[out]);

        let func = match b.finish_checked() {
            Ok(f) => f,
            Err(err) => panic!("nested loop build failed: {err}"),
        };
        let cfg = CfgAnalysis::build(&func.view(), alloc);
        let loops = cfg.loops(alloc);

        assert_eq!(cfg.idom.as_slice(), &[entry.0, entry.0, outer.0, inner.0, outer_latch.0]);
        assert!(cfg.dominates(outer.0, exit.0));
        assert!(cfg.dominates(inner.0, outer_latch.0));
        assert!(!cfg.dominates(inner.0, outer.0));
        assert!(!loops.has_irreducible());
        assert!(!loops.is_header(entry.0));
        assert!(loops.is_header(outer.0));
        assert!(loops.is_header(inner.0));
        assert!(!loops.is_header(outer_latch.0));
        assert!(!loops.is_header(exit.0));

        assert_eq!(loops.depth(entry.0), 0);
        assert_eq!(loops.depth(outer.0), 1);
        assert_eq!(loops.depth(inner.0), 2);
        assert_eq!(loops.depth(outer_latch.0), 1);
        assert_eq!(loops.depth(exit.0), 0);

        // Irreducible 2-entry loop: 0 -> {1, 2}, 1 -> 2, 2 -> {1, 3}.
        let irr = CfgAnalysis::build_from_edges(
            4,
            0,
            |u, emit| match u {
                0 => {
                    emit(1);
                    emit(2);
                }
                1 => emit(2),
                2 => {
                    emit(1);
                    emit(3);
                }
                _ => {}
            },
            alloc,
        );
        let irr_loops = irr.loops(alloc);
        assert_eq!(irr.idom.as_slice(), &[0, 0, 0, 2]);
        assert!(!irr.dominates(1, 2));
        assert!(!irr.dominates(2, 1));
        assert!(irr.dominates(2, 3));
        assert!(!irr.dominates(1, 3));
        assert!(irr_loops.has_irreducible());
        assert!(irr_loops.depth(1) >= 1);
        assert!(irr_loops.depth(2) >= 1);
        assert_eq!(irr_loops.depth(0), 0);
        assert_eq!(irr_loops.depth(3), 0);
    }

    #[test]
    fn inconsistent_edge_replay_is_unsettled() {
        for move_edge in [false, true] {
            let mut pass = 0;
            let cfg = CfgAnalysis::build_from_edges(3, 0, |source, emit| {
                if source == 0 {
                    pass += 1;
                    if pass == 2 && move_edge {
                        emit(1);
                    }
                }
                if source == 1 {
                    emit(0);
                }
                if source == 2 && pass == 1 {
                    emit(2);
                }
            }, TestHeap);
            assert!(!cfg.dom_settled);
        }
    }

    #[test]
    fn single_block_and_self_loop() {
        for self_edge in [false, true] {
            let cfg: CfgAnalysis<TestHeap> = CfgAnalysis::build_from_edges(
                1,
                0,
                |u, emit| {
                    if self_edge {
                        emit(u);
                    }
                },
                TestHeap,
            );
            assert_eq!(cfg.idom(0), 0);
            assert!(cfg.dominates(0, 0));
            assert!(cfg.dom_children(0).is_empty());
            assert_eq!(cfg.dom_level(0), 0);
        }
    }

    #[test]
    fn resolve_indirect_dominator() {
        // DFS visits 0, 1, 2, 3. Vertex 3 has semi 1 but shares 2's idom.
        let cfg: CfgAnalysis<TestHeap> = CfgAnalysis::build_from_edges(
            4,
            0,
            |u, emit| {
                if u < 3 {
                    emit(u + 1);
                }
                if u < 2 {
                    emit(u + 2);
                }
            },
            TestHeap,
        );
        assert_eq!(cfg.idom.as_slice(), &[0, 0, 0, 0]);
        assert!(!cfg.dominates(1, 3));
        assert!(!cfg.dominates(2, 3));
    }

    #[test]
    fn deep_ladder_with_cross_and_back_edges() {
        // Each rung has two mutually reachable arms and a common join.
        // Each join starts the next rung and jumps back to the first arm.
        // Intersecting those predecessors by climbing idoms costs the sum
        // of all rung depths, while the joins still dominate later rungs.
        let cfg: CfgAnalysis<TestHeap> = CfgAnalysis::build_from_edges(
            2000,
            0,
            |u, emit| {
                if u < 1999 {
                    emit(u + 1);
                }
                if u < 1998 {
                    emit(if u % 3 == 2 { u - 1 } else { u + 2 });
                }
                if u > 0 && u % 3 == 0 {
                    emit(1);
                }
            },
            TestHeap,
        );
        assert_eq!(cfg.idom(0), 0);
        for u in 1u32..2000 {
            let entry: u32 = ((u - 1) / 3) * 3;
            assert_eq!(cfg.idom(u), entry);
            assert_eq!(cfg.dom_level(u), entry / 3 + 1);
            assert!(cfg.dominates(entry, u));
            assert!(cfg.dominates(u, u));
            assert_eq!(cfg.dominates(u, 1999), u % 3 == 0 || u == 1999);
        }
    }

    #[test]
    fn deep_chain_with_back_edge_uses_iterative_eval() {
        const LAST: u32 = 65_535;
        let cfg: CfgAnalysis<TestHeap> = CfgAnalysis::build_from_edges(
            u32_ix(LAST) + 1,
            0,
            |u, emit| emit(if u == LAST { 1 } else { u + 1 }),
            TestHeap,
        );
        assert_eq!(cfg.idom(0), 0);
        for u in 1u32..=LAST {
            assert_eq!(cfg.idom(u), u - 1);
            assert_eq!(cfg.dom_level(u), u);
            assert!(cfg.dominates(u, LAST));
            assert!(!cfg.dominates(u, u - 1));
        }
    }

    #[test]
    fn postdom_diamond_and_multi_exit() {
        let alloc = TestHeap;
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I1)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);

        let entry = b.create_block(BlockKind::Normal);
        let left = b.create_block(BlockKind::Normal);
        let right = b.create_block(BlockKind::Normal);
        let join = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let cond = b.param(Ty::I1);
        b.br(Flags::NONE, cond, (left, &[]), (right, &[]));

        b.begin(left);
        let c1 = b.iconst(Ty::I64, 1);
        b.jump((join, &[c1]));

        b.begin(right);
        let c2 = b.iconst(Ty::I64, 2);
        b.jump((join, &[c2]));

        b.begin(join);
        let res = b.param(Ty::I64);
        b.ret(&[res]);

        let func = match b.finish_checked() {
            Ok(f) => f,
            Err(err) => panic!("postdom diamond build failed: {err}"),
        };
        let v = func.view();
        let pdom = CfgAnalysis::build_postdom(&v, alloc);
        let vexit = usize_u32(v.blocks());

        assert!(pdom.dom_settled);
        assert_eq!(pdom.blocks, 5);
        assert_eq!(pdom.idom(join.0), vexit);
        assert_eq!(pdom.idom(left.0), join.0);
        assert_eq!(pdom.idom(right.0), join.0);
        assert_eq!(pdom.idom(entry.0), join.0);
        assert!(pdom.dominates(join.0, entry.0));
        assert!(pdom.dominates(join.0, left.0));
        assert!(pdom.dominates(join.0, right.0));
        assert!(!pdom.dominates(left.0, entry.0));
        assert!(!pdom.dominates(right.0, entry.0));
        assert_eq!(pdom.lca(left.0, right.0), Some(join.0));

        // Multi-exit split: entry -> {ret_a, ret_b} -> virtual exit.
        let mut b2 = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig2 = b2.sig(Conv::C, Variadic::No, &[Param::of(Ty::I1)], &[Param::of(Ty::I64)]);
        b2.set_signature(sig2);
        let e2 = b2.create_block(BlockKind::Normal);
        let a2 = b2.create_block(BlockKind::Normal);
        let c2 = b2.create_block(BlockKind::Normal);
        b2.begin(e2);
        let p2 = b2.param(Ty::I1);
        b2.br(Flags::NONE, p2, (a2, &[]), (c2, &[]));
        b2.begin(a2);
        let va = b2.iconst(Ty::I64, 10);
        b2.ret(&[va]);
        b2.begin(c2);
        let vc = b2.iconst(Ty::I64, 20);
        b2.ret(&[vc]);
        let func2 = match b2.finish_checked() {
            Ok(f) => f,
            Err(err) => panic!("postdom multi-exit build failed: {err}"),
        };
        let v2 = func2.view();
        let pdom2 = CfgAnalysis::build_postdom(&v2, alloc);
        let vexit2 = usize_u32(v2.blocks());
        assert_eq!(pdom2.idom(e2.0), vexit2);
        assert!(!pdom2.dominates(a2.0, e2.0));
        assert!(!pdom2.dominates(c2.0, e2.0));
        assert_eq!(pdom2.lca(a2.0, c2.0), Some(vexit2));
    }

    #[test]
    fn lca_unequal_depths_in_branching_tree() {
        let alloc = TestHeap;
        // 0 -> {1, 2}, 1 -> 3 -> 4, 2 -> 5, 3 -> 6
        let cfg = CfgAnalysis::build_from_edges(
            7,
            0,
            |u, emit| match u {
                0 => {
                    emit(1);
                    emit(2);
                }
                1 => emit(3),
                2 => emit(5),
                3 => {
                    emit(4);
                    emit(6);
                }
                _ => {}
            },
            alloc,
        );
        assert_eq!(cfg.dom_level(4), 3);
        assert_eq!(cfg.dom_level(6), 3);
        assert_eq!(cfg.dom_level(5), 2);
        assert_eq!(cfg.lca(4, 6), Some(3));
        assert_eq!(cfg.lca(4, 1), Some(1));
        assert_eq!(cfg.lca(4, 5), Some(0));
        assert_eq!(cfg.lca(6, 2), Some(0));
    }
}
