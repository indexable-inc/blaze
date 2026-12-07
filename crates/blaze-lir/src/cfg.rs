//! Canonical flat deduplicated CSR control-flow graph, Cooper-Harvey-Kennedy dominator tree,
//! post-dominator tree, and loop analysis (`blaze_lir::cfg`, rule 30: one concept, one home).
//!
//! All storage is flat Compressed Sparse Row (CSR) in the caller's explicit allocator, with zero
//! per-block heap allocations, zero recursion, zero unchecked casts, and 100% deterministic
//! iteration order.

use core::alloc::Allocator;

use blaze_own::{BrandedAlloc, LinearGuard, UnmanagedSoa, Vec, with_brand};

use crate::{
    Block, Ty, View,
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
            if let Some(&to) = view.data.get(term)
                && u32_ix(to) < blocks
            {
                f(to);
            }
        }
        Layout::Data(_) => {}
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
            let _ = walk::<()>(words, fields, Ty(ty_raw), view.tys, &mut |word| {
                if let Word::Block(to) = word
                    && u32_ix(to) < blocks
                {
                    f(to);
                }
                Ok(())
            });
        }
    }
}

const LOOP_HEADER: u8 = 1 << 0;
const LOOP_IRREDUCIBLE: u8 = 1 << 1;

/// Loop header, irreducibility, and nesting-depth analysis derived from [`CfgAnalysis`].
pub struct LoopAnalysis<A: Allocator> {
    /// Bit-packed per-block loop flags ([`LOOP_HEADER`] | [`LOOP_IRREDUCIBLE`]).
    flags: Vec<u8, A>,
    /// Loop nesting depth of each block (`0` outside loops).
    pub depth: Vec<u32, A>,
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

/// Flat deduplicated CSR CFG and Cooper-Harvey-Kennedy dominator tree with O(1) DFS-timestamp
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
    dom_slab: Vec<u32, A>,
    /// Flat deduplicated CSR successor offsets (`succ_off.len() == blocks + 1`).
    pub succ_off: Vec<u32, A>,
    /// Flat deduplicated CSR successor block indices.
    pub succ_data: Vec<u32, A>,
    /// Flat deduplicated CSR reachable predecessor offsets (`pred_off.len() == blocks + 1`).
    pub pred_off: Vec<u32, A>,
    /// Flat deduplicated CSR reachable predecessor block indices.
    pub pred_data: Vec<u32, A>,
    /// Immediate dominator of each block (`idom[root] = root` when reachable, [`NONE`] if
    /// unreachable).
    pub idom: Vec<u32, A>,
    /// Flat CSR dominator-tree child offsets (`dom_child_off.len() == blocks + 1`).
    pub dom_child_off: Vec<u32, A>,
    /// Flat CSR dominator-tree children in RPO order.
    pub dom_child_data: Vec<u32, A>,
    /// `true` iff Cooper-Harvey-Kennedy fixed-point iteration converged within its iteration bound.
    pub dom_settled: bool,
}

impl<A: Allocator + Copy> CfgAnalysis<A> {
    /// Builds the forward CFG and dominator tree for `view` rooted at entry block `0`.
    pub fn build(view: &View<'_>, alloc: A) -> Self {
        Self::build_from_edges(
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
    pub fn build_from_edges<F>(blocks: usize, root: u32, mut for_each_succ: F, alloc: A) -> Self
    where
        F: FnMut(u32, &mut dyn FnMut(u32)),
    {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
        let (succ_off, succ_data) = with_brand(|_brand| {
            // Pass 1: count deduplicated outgoing edges per block via O(1) per-block stamp.
            let mut scratch = LinearGuard::new(
                with alloc = wave_alloc { blaze_own::cap::Soa::<(u32, u32)>::from_elem((NONE, 0u32), blocks) },
                move |s: blaze_own::cap::Soa<_>| with alloc = wave_alloc { s.free() },
            );
            let (last_seen, succ_deg) = scratch.columns_mut();
            let mut total_succ_edges: usize = 0;

            for b in 0..blocks {
                let b_u32 = usize_u32(b);
                for_each_succ(b_u32, &mut |to_u32| {
                    let to = u32_ix(to_u32);
                    if to < blocks && get_u32(last_seen, to) != b_u32 {
                        set_at(last_seen, to, b_u32);
                        if let Some(d) = succ_deg.get_mut(b) {
                            *d = d.saturating_add(1);
                        }
                        total_succ_edges = total_succ_edges.saturating_add(1);
                    }
                });
            }

            // Prefix sums for flat CSR `succs`, turning `succ_deg` into in-place `succ_cur`.
            let mut succ_off: Vec<u32, A> = Vec::with_capacity_in(blocks.saturating_add(1), alloc);
            let mut s_acc = 0u32;
            succ_off.push(0);
            for d in succ_deg.iter_mut() {
                let deg = *d;
                *d = s_acc;
                s_acc = s_acc.saturating_add(deg);
                succ_off.push(s_acc);
            }
            let succ_cur = succ_deg;

            // Pass 2: populate flat deduplicated CSR `succ_data`.
            last_seen.fill(NONE);
            let mut succ_data = Vec::from_elem_in(NONE, total_succ_edges, alloc);
            for b in 0..blocks {
                let b_u32 = usize_u32(b);
                for_each_succ(b_u32, &mut |to_u32| {
                    let to = u32_ix(to_u32);
                    if to < blocks && get_u32(last_seen, to) != b_u32 {
                        set_at(last_seen, to, b_u32);
                        if let Some(sc) = succ_cur.get_mut(b) {
                            let pos = u32_ix(*sc);
                            *sc = sc.saturating_add(1);
                            set_at(&mut succ_data, pos, to_u32);
                        }
                    }
                });
            }
            (succ_off, succ_data)
        });

        Self::finish_from_succ_csr(blocks, root, succ_off, succ_data, alloc)
    }

    /// Builds the post-dominator tree of `view` by reversing all in-bounds CFG edges and adding a
    /// virtual exit root at block index `view.blocks()` connected to every exit block (blocks with
    /// zero outgoing CFG edges).
    ///
    /// For any two real blocks `a, b < view.blocks()`, `postdom.dominates(a, b)` is `true` iff
    /// `a` post-dominates `b` on all paths to function exit.
    pub fn build_postdom(view: &View<'_>, alloc: A) -> Self {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
        let orig_blocks = view.blocks();
        if orig_blocks == 0 {
            return Self::finish_from_succ_csr(
                0,
                0,
                Vec::from_elem_in(0u32, 1, alloc),
                Vec::new_in(alloc),
                alloc,
            );
        }
        let total_nodes = orig_blocks.saturating_add(1);
        let virtual_exit = usize_u32(orig_blocks);

        let (succ_off, succ_data) = with_brand(|_brand| {
            // Pass 1: count reversed deduplicated edges per target node and count exits.
            let mut scratch = LinearGuard::new(
                with alloc = wave_alloc { blaze_own::cap::Soa::<(u32, u32)>::from_elem((NONE, 0u32), total_nodes) },
                move |s: blaze_own::cap::Soa<_>| with alloc = wave_alloc { s.free() },
            );
            let (last_seen, rev_deg) = scratch.columns_mut();
            let mut total_rev_edges: usize = 0;

            for b in 0..orig_blocks {
                let b_u32 = usize_u32(b);
                let mut has_succ = false;
                for_each_succ(view, b_u32, |to_u32| {
                    let to = u32_ix(to_u32);
                    if to < orig_blocks {
                        has_succ = true;
                        if get_u32(last_seen, to) != b_u32 {
                            set_at(last_seen, to, b_u32);
                            if let Some(d) = rev_deg.get_mut(to) {
                                *d = d.saturating_add(1);
                            }
                            total_rev_edges = total_rev_edges.saturating_add(1);
                        }
                    }
                });
                if !has_succ {
                    if let Some(d) = rev_deg.get_mut(orig_blocks) {
                        *d = d.saturating_add(1);
                    }
                    total_rev_edges = total_rev_edges.saturating_add(1);
                }
            }

            let mut succ_off: Vec<u32, A> =
                Vec::with_capacity_in(total_nodes.saturating_add(1), alloc);
            let mut acc = 0u32;
            succ_off.push(0);
            for d in rev_deg.iter_mut() {
                let deg = *d;
                *d = acc;
                acc = acc.saturating_add(deg);
                succ_off.push(acc);
            }
            let succ_cur = rev_deg;

            // Pass 2: fill reversed CSR edges (`to -> b` and `virtual_exit -> exit_b`).
            last_seen.fill(NONE);
            let mut succ_data = Vec::from_elem_in(NONE, total_rev_edges, alloc);
            for b in 0..orig_blocks {
                let b_u32 = usize_u32(b);
                let mut has_succ = false;
                for_each_succ(view, b_u32, |to_u32| {
                    let to = u32_ix(to_u32);
                    if to < orig_blocks {
                        has_succ = true;
                        if get_u32(last_seen, to) != b_u32 {
                            set_at(last_seen, to, b_u32);
                            if let Some(sc) = succ_cur.get_mut(to) {
                                let pos = u32_ix(*sc);
                                *sc = sc.saturating_add(1);
                                set_at(&mut succ_data, pos, b_u32);
                            }
                        }
                    }
                });
                if !has_succ
                    && let Some(sc) = succ_cur.get_mut(orig_blocks)
                {
                    let pos = u32_ix(*sc);
                    *sc = sc.saturating_add(1);
                    set_at(&mut succ_data, pos, b_u32);
                }
            }
            (succ_off, succ_data)
        });

        Self::finish_from_succ_csr(total_nodes, virtual_exit, succ_off, succ_data, alloc)
    }

    /// Completes RPO, reachable predecessor CSR, CHK dominators, dominator-tree children, and
    /// O(1) Euler-tour timestamps from a deduplicated successor CSR.
    fn finish_from_succ_csr(
        blocks: usize,
        root: u32,
        succ_off: Vec<u32, A>,
        succ_data: Vec<u32, A>,
        alloc: A,
    ) -> Self {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
        let root_ix = u32_ix(root);

        // Reusable per-block scratch buffer (RPO visited -> pred CSR deg/cur -> dom-child deg/cur).
        let mut scratch = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::from_elem(0u32, blocks) },
            move |v: blaze_own::cap::Vec<_>| with alloc = wave_alloc { v.free() },
        );
        let mut rpo: Vec<u32, A> = Vec::with_capacity_in(blocks, alloc);
        let mut stack = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(blocks) },
            move |v: blaze_own::cap::Vec<(u32, usize)>| with alloc = wave_alloc { v.free() },
        );
        if root_ix < blocks {
            set_at(&mut scratch, root_ix, 1);
            with alloc = wave_alloc { stack.push((root, 0)) };
            while let Some((b, next_i)) = stack.pop() {
                let succs = csr_slice(&succ_off, &succ_data, u32_ix(b));
                if let Some(&s) = succs.get(next_i) {
                    with alloc = wave_alloc { stack.push((b, next_i.saturating_add(1))) };
                    let si = u32_ix(s);
                    if si < blocks && scratch.get(si).copied().unwrap_or(0) == 0 {
                        set_at(&mut scratch, si, 1);
                        with alloc = wave_alloc { stack.push((s, 0)) };
                    }
                } else {
                    rpo.push(b);
                }
            }
        }
        rpo.reverse();

        let mut dom_slab = Vec::from_elem_in(NONE, blocks.saturating_mul(4), alloc);
        if let Some(dom_levels) = dom_slab.get_mut(blocks..blocks.saturating_mul(2)) {
            dom_levels.fill(0);
        }
        if let Some(rpo_nums) = dom_slab.get_mut(0..blocks) {
            for (rank, &b) in rpo.iter().enumerate() {
                set_at(rpo_nums, u32_ix(b), usize_u32(rank));
            }
        }

        // Build flat deduplicated CSR of reachable predecessors in deterministic RPO order.
        // Because `succs(b)` is already deduplicated per `b` and `rpo` visits each reachable `b`
        // once, each edge `(b, s)` appears at most once with zero sorting.
        scratch.fill(0);
        let mut total_pred_edges: usize = 0;
        for &b in &rpo {
            for &s in csr_slice(&succ_off, &succ_data, u32_ix(b)) {
                let si = u32_ix(s);
                if let Some(d) = scratch.get_mut(si) {
                    *d = d.saturating_add(1);
                    total_pred_edges = total_pred_edges.saturating_add(1);
                }
            }
        }
        let mut pred_off: Vec<u32, A> = Vec::with_capacity_in(blocks.saturating_add(1), alloc);
        let mut p_acc = 0u32;
        pred_off.push(0);
        for d in scratch.iter_mut() {
            let deg = *d;
            *d = p_acc;
            p_acc = p_acc.saturating_add(deg);
            pred_off.push(p_acc);
        }
        let mut pred_data = Vec::from_elem_in(NONE, total_pred_edges, alloc);
        for &b in &rpo {
            for &s in csr_slice(&succ_off, &succ_data, u32_ix(b)) {
                let si = u32_ix(s);
                if let Some(pc) = scratch.get_mut(si) {
                    let pos = u32_ix(*pc);
                    *pc = pc.saturating_add(1);
                    set_at(&mut pred_data, pos, b);
                }
            }
        }

        // Bounded Cooper-Harvey-Kennedy immediate dominators.
        let mut idom = Vec::from_elem_in(NONE, blocks, alloc);
        if !rpo.is_empty() {
            set_at(&mut idom, root_ix, root);
        }

        let max_intersect_steps = blocks.saturating_mul(2).saturating_add(2);
        let intersect = |mut a: u32, mut b: u32, idom: &[u32], rpo_num: &[u32]| -> u32 {
            let mut steps = 0usize;
            while a != b && steps < max_intersect_steps {
                steps = steps.saturating_add(1);
                let ra = get_u32(rpo_num, u32_ix(a));
                let rb = get_u32(rpo_num, u32_ix(b));
                if ra > rb {
                    let next = get_u32(idom, u32_ix(a));
                    if next == NONE || next == a {
                        return root;
                    }
                    a = next;
                } else if rb > ra {
                    let next = get_u32(idom, u32_ix(b));
                    if next == NONE || next == b {
                        return root;
                    }
                    b = next;
                } else {
                    break;
                }
            }
            if a == b { a } else { root }
        };

        let max_iters = blocks.saturating_mul(2).saturating_add(4);
        let mut dom_settled = false;
        let rpo_nums = dom_slab.get(0..blocks).unwrap_or(&[]);
        for _ in 0..max_iters {
            let mut changed = false;
            for &b in rpo.iter().skip(1) {
                let bi = u32_ix(b);
                let mut new_idom = NONE;
                for &p in csr_slice(&pred_off, &pred_data, bi) {
                    if get_u32(&idom, u32_ix(p)) != NONE {
                        new_idom = if new_idom == NONE {
                            p
                        } else {
                            intersect(p, new_idom, &idom, rpo_nums)
                        };
                    }
                }
                if new_idom != NONE && get_u32(&idom, bi) != new_idom {
                    set_at(&mut idom, bi, new_idom);
                    changed = true;
                }
            }
            if !changed {
                dom_settled = true;
                break;
            }
        }
        if !dom_settled {
            for &b in rpo.iter().skip(1) {
                set_at(&mut idom, u32_ix(b), root);
            }
        }

        // Build flat CSR dominator-tree children in RPO order.
        scratch.fill(0);
        let mut total_children: usize = 0;
        for &b in rpo.iter().skip(1) {
            let d = get_u32(&idom, u32_ix(b));
            if d != NONE && d != b {
                let di = u32_ix(d);
                if let Some(cnt) = scratch.get_mut(di) {
                    *cnt = cnt.saturating_add(1);
                    total_children = total_children.saturating_add(1);
                }
            }
        }
        let mut dom_child_off: Vec<u32, A> =
            Vec::with_capacity_in(blocks.saturating_add(1), alloc);
        let mut c_acc = 0u32;
        dom_child_off.push(0);
        for d in scratch.iter_mut() {
            let deg = *d;
            *d = c_acc;
            c_acc = c_acc.saturating_add(deg);
            dom_child_off.push(c_acc);
        }
        let mut dom_child_data = Vec::from_elem_in(NONE, total_children, alloc);
        for &b in rpo.iter().skip(1) {
            let d = get_u32(&idom, u32_ix(b));
            if d != NONE && d != b {
                let di = u32_ix(d);
                if let Some(cc) = scratch.get_mut(di) {
                    let pos = u32_ix(*cc);
                    *cc = cc.saturating_add(1);
                    set_at(&mut dom_child_data, pos, b);
                }
            }
        }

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

        Self {
            blocks,
            rpo,
            dom_slab,
            succ_off,
            succ_data,
            pred_off,
            pred_data,
            idom,
            dom_child_off,
            dom_child_data,
            dom_settled,
        }
    }

    /// Computes loop headers, irreducibility flags, and per-block loop nesting depth in `alloc`.
    pub fn loops(&self, alloc: A) -> LoopAnalysis<A> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
        let mut flags = Vec::from_elem_in(0u8, self.blocks, alloc);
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
                    if p_rpo != NONE && p_rpo >= b_rpo
                        && let Some(slot) = flags.get_mut(bi)
                    {
                        *slot |= LOOP_IRREDUCIBLE;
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

        LoopAnalysis { flags, depth }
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

    use super::*;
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
        b.ret(&[c0]);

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
        assert_eq!(cfg.preds(join.0).len(), 2);
        assert_eq!(cfg.idom(entry.0), entry.0);
        assert_eq!(cfg.idom(left.0), entry.0);
        assert_eq!(cfg.idom(right.0), entry.0);
        assert_eq!(cfg.idom(join.0), entry.0);
        assert_eq!(cfg.idom(dead.0), NONE);
        assert_eq!(cfg.dom_level(entry.0), 0);
        assert_eq!(cfg.dom_level(join.0), 1);
        assert_eq!(cfg.dom_children(entry.0).len(), 3);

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
        let mut cases: Vec<(u128, (Block, &[crate::Value])), TestHeap> =
            Vec::with_capacity_in(256, alloc);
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
        assert!(irr_loops.has_irreducible());
        assert!(irr_loops.depth(1) >= 1);
        assert!(irr_loops.depth(2) >= 1);
        assert_eq!(irr_loops.depth(0), 0);
        assert_eq!(irr_loops.depth(3), 0);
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
