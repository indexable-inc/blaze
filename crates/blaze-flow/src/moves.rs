//! The move check (flow.md section 2): maybe-initialized and maybe-uninitialized as forward
//! bitset dataflows over the places, the three findings, and the drop kind drop elaboration reads.
//!
//! The rule (the Reference, "Moved and copied types"): "After moving out of a place expression
//! that evaluates to a local variable, the location is deinitialized and cannot be read from
//! again until it is reinitialized", and "Only the following place expressions may be moved out
//! of: ... Fields of a place expression which can be moved out of and don't implement `Drop`.
//! The result of dereferencing an expression with type `Box<T>` ...".
#![blaze::sans_io]

use blaze_own::{DropWith, Erased, LinearGuard, Vec, cap::Soa};
use core::alloc::Allocator;

use crate::bits::{self, BitWorklist, BlockBits};
use crate::flow::{Block, BorrowKind, Bound, Flow, Local, Operand, Place, Point, Proj, Span, Stmt, StmtKind, Value};
use crate::record::Plant;

/// Why a place may not be moved out of.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum MoveOut {
    /// Through a reference or raw pointer: a borrow.
    Deref,
    Index,
    /// A field of a type that implements `Drop`.
    DropField,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum MoveFindingKind {
    /// A read, move or borrow of a place that may be (partly) uninitialized.
    UseOfMoved,
    MoveOut(MoveOut),
    /// An assignment to a part of a place that may be uninitialized.
    AssignToMovedPart,
}

/// A move finding: what, which place, where (an item-relative range).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct MoveFinding {
    pub at: Point,
    pub place: Place,
    pub kind: MoveFindingKind,
    pub span: Span,
}

/// What drop elaboration does at a `Drop p` (flow.md section 2).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DropKind {
    /// Initialized on every path: drop it.
    Static,
    /// Initialized on no path: nothing.
    Nothing,
    /// Initialized on some paths: a drop behind a flag.
    Flag,
    /// Initialized but a part moved out: drop the initialized parts.
    Open,
}

/// Compact DFS Euler-tour index of the place forest, built once in `O(P)`:
/// `order[enter[p]..exit[p]]` is `p` followed by all strict descendants of `p`.
pub(crate) struct PlaceSubtrees<A: Allocator> {
    enter: Vec<u32, A>,
    exit: Vec<u32, A>,
    order: Vec<u32, A>,
}

impl<A: Allocator + Copy> PlaceSubtrees<A> {
    pub(crate) fn new_in<B: Allocator>(flow: &Flow<B>, alloc: A) -> Self {
        let m = flow.places.len();
        let mut enter = Vec::with_capacity_in(m, alloc);
        enter.resize(m, 0u32);
        let mut exit = Vec::with_capacity_in(m, alloc);
        exit.resize(m, 0u32);
        let mut order = Vec::with_capacity_in(m, alloc);
        if m == 0 {
            return Self { enter, exit, order };
        }
        // Build CSR of direct children for each place.
        let mut child_off = Vec::with_capacity_in(m + 1, alloc);
        child_off.resize(m + 1, 0u32);
        for row in flow.places.iter() {
            if let Some(par) = row.parent {
                child_off[par.index()] += 1;
            }
        }
        let mut end = 0u32;
        for c in child_off[..m].iter_mut() {
            end += *c;
            *c = end;
        }
        child_off[m] = end;
        let mut children = Vec::with_capacity_in(end as usize, alloc);
        children.resize(end as usize, 0u32);
        for q in (0..m).rev() {
            if let Some(par) = flow.places[q].parent {
                let p = par.index();
                child_off[p] -= 1;
                children[child_off[p] as usize] = q as u32;
            }
        }
        // Iterative DFS over all roots (`parent == None`).
        let mut stack = Vec::with_capacity_in(m, alloc);
        for root in 0..m {
            if flow.places[root].parent.is_some() {
                continue;
            }
            enter[root] = order.len() as u32;
            order.push(root as u32);
            stack.push((root as u32, child_off[root]));
            while let Some((node, next)) = stack.last_mut() {
                let u = *node as usize;
                if *next < child_off[u + 1] {
                    let c = children[*next as usize] as usize;
                    *next += 1;
                    enter[c] = order.len() as u32;
                    order.push(c as u32);
                    stack.push((c as u32, child_off[c]));
                } else {
                    exit[u] = order.len() as u32;
                    stack.pop();
                }
            }
        }
        Self { enter, exit, order }
    }
}

impl<A: Allocator> PlaceSubtrees<A> {
    #[inline]
    pub(crate) fn subtree(&self, p: Place) -> &[u32] {
        let i = p.index();
        &self.order[self.enter[i] as usize..self.exit[i] as usize]
    }

    #[inline]
    pub(crate) fn descendants(&self, p: Place) -> &[u32] {
        let i = p.index();
        &self.order[self.enter[i] as usize + 1..self.exit[i] as usize]
    }

    /// Whether `a` is `b` or an ancestor of `b` in the place forest, in `O(1)`.
    #[inline]
    pub(crate) fn is_prefix(&self, a: Place, b: Place) -> bool {
        let ea = self.enter[a.index()];
        let eb = self.enter[b.index()];
        ea <= eb && eb < self.exit[a.index()]
    }
}

/// Per-local `&out` borrow target place: if a local holds an `&out place` borrow (directly or
/// through a local-to-local move/copy), passing that local to a call initializes `place` upon
/// normal return.
pub(crate) struct OutTargets<A: Allocator> {
    targets: Vec<u32, A>,
}

const OUT_NONE: u32 = u32::MAX;
const OUT_AMBIG: u32 = u32::MAX - 1;

impl<A: Allocator + Copy> OutTargets<A> {
    pub(crate) fn new_in<B: Allocator>(flow: &Flow<B>, alloc: A) -> Self {
        let locals = usize::try_from(flow.locals).unwrap_or(0);
        let mut targets = Vec::with_capacity_in(locals, alloc);
        targets.resize(locals, OUT_NONE);
        for arg in 1..=flow.args {
            if let Some(slot) = targets.get_mut(arg as usize) {
                *slot = OUT_AMBIG;
            }
        }
        let has_out = flow.loans.iter().any(|l| l.kind == BorrowKind::Out);
        if !has_out {
            return Self { targets };
        }
        let merge = |slot: &mut u32, place: Place| {
            if *slot == OUT_NONE {
                *slot = place.0;
            } else if *slot != place.0 {
                *slot = OUT_AMBIG;
            }
        };
        let mut edges: Vec<(Local, Local), A> = Vec::new_in(alloc);
        let mut offsets = Vec::with_capacity_in(locals + 1, alloc);
        offsets.resize(locals + 1, 0usize);
        for row in flow.stmts.iter() {
            match row.kind {
                StmtKind::Assign { dest, value } => {
                    if let Value::Borrow {
                        kind: BorrowKind::Mut | BorrowKind::TwoPhase | BorrowKind::Out,
                        place,
                        ..
                    } = value
                    {
                        // A write through this borrow can replace the local's reference.
                        let borrowed = flow.place(place);
                        if borrowed.parent.is_none() {
                            if let Some(slot) = targets.get_mut(borrowed.local.index()) {
                                *slot = OUT_AMBIG;
                            }
                        }
                    }
                    let d = flow.place(dest);
                    if d.parent.is_none() {
                        let d_idx = d.local.index();
                        if d_idx < locals {
                            let slot = &mut targets[d_idx];
                            match value {
                                Value::Borrow { kind: BorrowKind::Out, place, .. } => merge(slot, place),
                                Value::Use(Operand::Move(src) | Operand::Copy(src)) => {
                                    let s = flow.place(src);
                                    let s_idx = s.local.index();
                                    if s.parent.is_none() && s_idx < locals {
                                        edges.push((s.local, d.local));
                                        offsets[s_idx] += 1;
                                    } else {
                                        *slot = OUT_AMBIG;
                                    }
                                }
                                Value::Use(Operand::Const) | Value::Aggregate(_) | Value::Borrow { .. } => {
                                    *slot = OUT_AMBIG;
                                }
                            }
                        }
                    }
                }
                StmtKind::Call { dest, .. } => {
                    let d = flow.place(dest);
                    if d.parent.is_none() {
                        if let Some(slot) = targets.get_mut(d.local.index()) {
                            *slot = OUT_AMBIG;
                        }
                    }
                }
                StmtKind::StorageLive(_)
                | StmtKind::StorageDead(_)
                | StmtKind::Drop(_)
                | StmtKind::Activate(_)
                | StmtKind::Mention(_)
                | StmtKind::Goto(_)
                | StmtKind::Switch { .. }
                | StmtKind::Return
                | StmtKind::Unreachable
                | StmtKind::Suspend { .. } => {}
            }
        }
        // Count to row ends, then fill backwards to recover the CSR starts.
        let mut queue = Vec::with_capacity_in(locals, alloc);
        let mut end = 0usize;
        for l in 0..locals {
            end += offsets[l];
            offsets[l] = end;
            if targets[l] != OUT_NONE {
                queue.push(l);
            }
        }
        offsets[locals] = end;
        let mut readers = Vec::with_capacity_in(end, alloc);
        readers.resize(end, Local(0));
        for &(src, dst) in edges.iter().rev() {
            offsets[src.index()] -= 1;
            readers[offsets[src.index()]] = dst;
        }
        // Each local enters the FIFO at most twice: NONE -> unique -> AMBIG.
        let mut head = 0usize;
        while head < queue.len() {
            let src = queue[head];
            head += 1;
            let target = targets[src];
            for dst in &readers[offsets[src]..offsets[src + 1]] {
                let slot = &mut targets[dst.index()];
                let prev = *slot;
                if target == OUT_AMBIG {
                    *slot = OUT_AMBIG;
                } else {
                    merge(slot, Place(target));
                }
                if *slot != prev {
                    queue.push(dst.index());
                }
            }
        }
        Self { targets }
    }
}

impl<A: Allocator> OutTargets<A> {
    #[inline]
    pub(crate) fn for_operand<B: Allocator>(&self, flow: &Flow<B>, o: Operand) -> Option<Place> {
        let p = match o {
            Operand::Move(p) | Operand::Copy(p) => p,
            Operand::Const => return None,
        };
        let row = flow.place(p);
        if row.parent.is_some() {
            return None;
        }
        let t = self.targets.get(row.local.index()).copied().unwrap_or(OUT_NONE);
        (t < OUT_AMBIG).then_some(Place(t))
    }
}

/// Calls `f` on each local whose initialization state statement `s` may modify.
#[inline]
fn for_each_mod_local<B: Allocator, C: Allocator>(
    flow: &Flow<B>,
    out_targets: &OutTargets<C>,
    s: Stmt,
    mut f: impl FnMut(Local),
) {
    match flow.stmt(s).kind {
        StmtKind::Assign { dest, value } => {
            f(flow.place(dest).local);
            for_each_operand(flow, value, |o| {
                if let Operand::Move(p) = o {
                    f(flow.place(p).local);
                }
            });
        }
        StmtKind::Call { args, dest } => {
            f(flow.place(dest).local);
            for &o in flow.ops(args) {
                if let Operand::Move(p) = o {
                    f(flow.place(p).local);
                }
                if let Some(target) = out_targets.for_operand(flow, o) {
                    f(flow.place(target).local);
                }
            }
        }
        StmtKind::StorageLive(l) | StmtKind::StorageDead(l) => f(l),
        StmtKind::Drop(p) => f(flow.place(p).local),
        _ => {}
    }
}

/// Calls `f` on each local whose initialization state statement `s` observes (reads, borrows,
/// switches on, drops, or assigns into a proper part of).
#[inline]
fn for_each_observed_local<B: Allocator>(flow: &Flow<B>, s: Stmt, mut f: impl FnMut(Local)) {
    match flow.stmt(s).kind {
        StmtKind::Assign { dest, value } => {
            for_each_operand(flow, value, |o| {
                if let Operand::Copy(p) | Operand::Move(p) = o {
                    f(flow.place(p).local);
                }
            });
            if let Value::Borrow { place, .. } = value {
                f(flow.place(place).local);
            }
            if flow.place(dest).depth > 0 {
                f(flow.place(dest).local);
            }
        }
        StmtKind::Call { args, dest } => {
            for &o in flow.ops(args) {
                if let Operand::Copy(p) | Operand::Move(p) = o {
                    f(flow.place(p).local);
                }
            }
            if flow.place(dest).depth > 0 {
                f(flow.place(dest).local);
            }
        }
        StmtKind::Drop(p) => f(flow.place(p).local),
        StmtKind::Switch { on, .. } => f(flow.place(on).local),
        StmtKind::Return => f(Local(0)),
        _ => {}
    }
}

/// Compact CSR mapping each `Local` to the sorted (non-decreasing) `Stmt` indices in the body
/// that initialize or deinitialize any place of that local. Built once in `O(S + ops)`.
pub(crate) struct LocalMods<A: Allocator> {
    offsets: Vec<u32, A>,
    stmts: Vec<Stmt, A>,
}

impl<A: Allocator + Copy> LocalMods<A> {
    fn new_in<B: Allocator, C: Allocator>(flow: &Flow<B>, out_targets: &OutTargets<C>, alloc: A) -> Self {
        let locals = usize::try_from(flow.locals).unwrap_or(0);
        let n = flow.stmts.len();
        let mut offsets = Vec::with_capacity_in(locals + 1, alloc);
        offsets.resize(locals + 1, 0u32);
        if locals == 0 || n == 0 {
            return Self { offsets, stmts: Vec::new_in(alloc) };
        }
        for s in 0..n {
            for_each_mod_local(flow, out_targets, Stmt(s as u32), |l| {
                offsets[l.index()] += 1;
            });
        }
        let mut total = 0u32;
        for c in offsets[..locals].iter_mut() {
            total += *c;
            *c = total;
        }
        offsets[locals] = total;
        let mut stmts = Vec::with_capacity_in(total as usize, alloc);
        stmts.resize(total as usize, Stmt(0));
        // Iterate statements in reverse so decrementing CSR cursors leaves each row sorted ascending.
        for s in (0..n).rev() {
            let stmt = Stmt(s as u32);
            for_each_mod_local(flow, out_targets, stmt, |l| {
                let li = l.index();
                offsets[li] -= 1;
                stmts[offsets[li] as usize] = stmt;
            });
        }
        Self { offsets, stmts }
    }
}

impl<A: Allocator> LocalMods<A> {
    #[inline]
    fn row(&self, l: Local) -> &[Stmt] {
        let i = l.index();
        &self.stmts[self.offsets[i] as usize..self.offsets[i + 1] as usize]
    }
}

/// Encoded per-place tracking class in [`Inits::place_slot`]:
/// - `SLOT_DEFAULT`: place never exits any reachable block (with successors) in a non-default
///   state, so its entry state at every reachable block is `(is_arg, !is_arg)`.
/// - `slot < SLOT_SINGLE_BASE`: cross-block tracked place at column `slot` in `alt` / `killed`.
/// - `SLOT_SINGLE_BASE <= slot < SLOT_DEFAULT`: single-block escape place modified only in
///   `Block(slot - SLOT_SINGLE_BASE)` and never observed outside that block.
const SLOT_DEFAULT: u32 = u32::MAX;
const SLOT_SINGLE_BASE: u32 = 1u32 << 31;

/// The two dataflows' entry states, one row per basic block, stored in compact delta-from-default
/// coordinates `(alt, killed)` over only genuinely cross-block places:
/// - For non-args (`default = (init=0, uninit=1)`): `init = alt`, `uninit = !killed`.
/// - For args (`default = (init=1, uninit=0)`): `init = !killed`, `uninit = alt`.
///
/// Every place in its entry-default state has `(alt, killed) = (0, 0)`, so both tables stay
/// sparse when `blocks * tracked_words` exceeds [`crate::bits::DENSE_WORD_LIMIT`].
pub struct Inits<A: Allocator> {
    alt: BlockBits<A>,
    killed: BlockBits<A>,
    place_slot: Vec<u32, A>,
    pub reached: Vec<bool, A>,
    in_cycle: Vec<bool, A>,
    eb_blk: Block,
    pub(crate) subtrees: PlaceSubtrees<A>,
    pub(crate) local_mods: LocalMods<A>,
    pub(crate) out_targets: OutTargets<A>,
}

impl<A: Allocator> Inits<A> {
    #[cfg(test)]
    pub(crate) fn is_sparse(&self) -> bool {
        self.alt.is_sparse() || self.killed.is_sparse()
    }

    #[cfg(test)]
    pub(crate) fn tracked_places(&self) -> usize {
        self.place_slot.iter().filter(|&&s| s < SLOT_SINGLE_BASE).count()
    }

    /// Returns `(maybe_init, maybe_uninit)` for place `q` on entry to basic block `b`.
    #[inline]
    pub fn block_entry_state<B: Allocator>(&self, flow: &Flow<B>, b: Block, q: Place) -> (bool, bool) {
        if !self.reached.get(b.index()).copied().unwrap_or(false) {
            return (false, false);
        }
        let is_arg = flow.is_entry_initialized(q);
        let slot = self.place_slot.get(q.index()).copied().unwrap_or(SLOT_DEFAULT);
        if slot == SLOT_DEFAULT {
            return (is_arg, !is_arg);
        }
        if slot < SLOT_SINGLE_BASE {
            let col = slot as usize;
            let alt = self.alt.get(b, col);
            let killed = self.killed.get(b, col);
            return if is_arg { (!killed, alt) } else { (alt, !killed) };
        }
        let b0 = Block(slot - SLOT_SINGLE_BASE);
        if b == b0 {
            let cyc = self.in_cycle.get(b0.index()).copied().unwrap_or(false);
            return if cyc { (true, true) } else { (is_arg, !is_arg) };
        }
        self.single_block_entry_state(flow, b0, b, is_arg)
    }

    /// Exact off-block entry state for a Class-1 place whose sole modifying block (with outgoing
    /// edges) is `b0` under union (`Plant::None`). Only reached if a caller queries `q` in a block
    /// `b != b0` that never observes `q`.
    #[cold]
    fn single_block_entry_state<B: Allocator>(
        &self,
        flow: &Flow<B>,
        b0: Block,
        b: Block,
        is_arg: bool,
    ) -> (bool, bool) {
        let nb = flow.blocks.len();
        let alloc = self.reached.allocator();
        let mut seen = Vec::with_capacity_in(nb, alloc);
        seen.resize(nb, false);
        let mut stack = Vec::new_in(alloc);

        // `alt`: exists a path of length >= 1 from `b0` to `b`.
        let mut alt = false;
        flow.for_each_block_succ(b0, |s| {
            let si = s.index();
            if !seen[si] {
                seen[si] = true;
                stack.push(s);
            }
        });
        while let Some(u) = stack.pop() {
            if u == b {
                alt = true;
                break;
            }
            flow.for_each_block_succ(u, |v| {
                let vi = v.index();
                if !seen[vi] {
                    seen[vi] = true;
                    stack.push(v);
                }
            });
        }

        // `default_present`: exists a path from `self.eb_blk` to `b` that traverses no outgoing
        // edge of `b0`.
        seen.fill(false);
        stack.clear();
        let mut default_present = false;
        if self.eb_blk == b {
            default_present = true;
        } else if self.eb_blk != b0 {
            seen[self.eb_blk.index()] = true;
            stack.push(self.eb_blk);
            while let Some(u) = stack.pop() {
                if u == b {
                    default_present = true;
                    break;
                }
                if u == b0 {
                    continue;
                }
                flow.for_each_block_succ(u, |v| {
                    let vi = v.index();
                    if !seen[vi] {
                        seen[vi] = true;
                        stack.push(v);
                    }
                });
            }
        }

        if is_arg { (default_present, alt) } else { (alt, default_present) }
    }

    /// Materializes block `b`'s full `(init, uninit)` bit vectors across `0..flow.places.len()`.
    pub fn copy_block_entry<B: Allocator>(
        &self,
        flow: &Flow<B>,
        b: Block,
        init_out: &mut [u64],
        uninit_out: &mut [u64],
    ) {
        init_out.fill(0);
        uninit_out.fill(0);
        if !self.reached.get(b.index()).copied().unwrap_or(false) {
            return;
        }
        for q in 0..flow.places.len() {
            let (i, u) = self.block_entry_state(flow, b, Place(q as u32));
            if i {
                bits::put(init_out, q, true);
            }
            if u {
                bits::put(uninit_out, q, true);
            }
        }
    }

    /// Returns `(maybe_init, maybe_uninit)` for place `q` on entry to statement `s` inside
    /// reachable basic block `b`.
    ///
    /// Because intra-block transfer only overwrites each place independently with `(true, false)`
    /// or `(false, true)`, the latest statement in `block.start..s` whose target or moved operand
    /// is a prefix of `q` determines `q`'s state; if none does, block `b`'s entry state holds.
    pub fn place_state_at<B: Allocator>(&self, flow: &Flow<B>, b: Block, s: Stmt, q: Place) -> (bool, bool) {
        let start = flow.blocks[b.index()].start;
        if s.0 > start {
            let mods = self.local_mods.row(flow.place(q).local);
            let end = mods.partition_point(|&t| t < s);
            let mut prev = u32::MAX;
            for &t in mods[..end].iter().rev() {
                if t.0 < start {
                    break;
                }
                if t.0 == prev {
                    continue;
                }
                prev = t.0;
                match flow.stmt(t).kind {
                    StmtKind::Assign { dest, value } => {
                        if self.subtrees.is_prefix(dest, q) {
                            return (true, false);
                        }
                        let mut moved = false;
                        for_each_operand(flow, value, |o| {
                            moved = moved || matches!(o, Operand::Move(mp) if self.subtrees.is_prefix(mp, q));
                        });
                        if moved {
                            return (false, true);
                        }
                    }
                    StmtKind::Call { args, dest } => {
                        if self.subtrees.is_prefix(dest, q) {
                            return (true, false);
                        }
                        for &o in flow.ops(args) {
                            let target = self.out_targets.for_operand(flow, o);
                            if target.is_some_and(|p| self.subtrees.is_prefix(p, q)) {
                                return (true, false);
                            }
                        }
                        for &o in flow.ops(args) {
                            if matches!(o, Operand::Move(mp) if self.subtrees.is_prefix(mp, q)) {
                                return (false, true);
                            }
                        }
                    }
                    StmtKind::StorageLive(l) | StmtKind::StorageDead(l) => {
                        if self.subtrees.is_prefix(flow.local_place(l), q) {
                            return (false, true);
                        }
                    }
                    StmtKind::Drop(dp) => {
                        if self.subtrees.is_prefix(dp, q) {
                            return (false, true);
                        }
                    }
                    _ => {}
                }
            }
        }
        self.block_entry_state(flow, b, q)
    }

    /// `drop p` at `s` may run a destructor: `s` is reached and some part of `p` (itself or a
    /// place below it) may be initialized on entry to it. A drop of a place moved out on every
    /// path is no use of it (drop elaboration removes it; RFC 2094, "liveness": a variable is
    /// drop-live only where it may be initialized).
    pub fn drop_may_run<B: Allocator>(&self, flow: &Flow<B>, s: Stmt, p: Place) -> bool {
        let b = flow.stmt_block[s.index()];
        if !self.reached[b.index()] {
            return false;
        }
        self.subtrees.subtree(p).iter().any(|&q| self.place_state_at(flow, b, s, Place(q)).0)
    }
}

/// Calls `f` on each operand a value reads.
pub fn for_each_operand<A: Allocator>(flow: &Flow<A>, value: Value, mut f: impl FnMut(Operand)) {
    match value {
        Value::Use(o) => f(o),
        Value::Borrow { .. } => {}
        Value::Aggregate(ops) => {
            for o in flow.ops(ops) {
                f(*o);
            }
        }
    }
}

fn deinit<A: Allocator>(flow: &Flow<A>, p: Place, init: &mut [u64], uninit: &mut [u64]) {
    for q in 0..flow.places.len() {
        if flow.is_prefix(p, Place(q as u32)) {
            bits::put(uninit, q, true);
            bits::put(init, q, false);
        }
    }
}

fn initialize<A: Allocator>(flow: &Flow<A>, p: Place, init: &mut [u64], uninit: &mut [u64]) {
    for q in 0..flow.places.len() {
        if flow.is_prefix(p, Place(q as u32)) {
            bits::put(init, q, true);
            bits::put(uninit, q, false);
        }
    }
}

/// The transfer of one statement on (init, uninit).
pub fn transfer<A: Allocator>(flow: &Flow<A>, s: Stmt, init: &mut [u64], uninit: &mut [u64]) {
    let moved = |init: &mut [u64], uninit: &mut [u64], o: Operand| {
        if let Operand::Move(p) = o {
            deinit(flow, p, init, uninit);
        }
    };
    match flow.stmt(s).kind {
        StmtKind::Assign { dest, value } => {
            for_each_operand(flow, value, |o| moved(init, uninit, o));
            initialize(flow, dest, init, uninit);
        }
        StmtKind::Call { args, dest } => {
            for o in flow.ops(args) {
                moved(init, uninit, *o);
            }
            initialize(flow, dest, init, uninit);
        }
        StmtKind::StorageLive(l) | StmtKind::StorageDead(l) => {
            deinit(flow, flow.local_place(l), init, uninit);
        }
        StmtKind::Drop(p) => deinit(flow, p, init, uninit),
        _ => {}
    }
}

/// Computes the exact net exit effect (`1 = GenInit`, `2 = GenDeinit`) of block `blk` for every
/// place it modifies, recording each distinct modified place once in `touched`.
fn summarize_block_mods<A: Allocator, B: Allocator>(
    flow: &Flow<A>,
    subtrees: &PlaceSubtrees<B>,
    out_targets: &OutTargets<B>,
    blk: Block,
    last_eff: &mut [u8],
    touched: &mut Vec<u32, B>,
) {
    let range = flow.blocks[blk.index()];
    let mut mark = |p: Place, eff: u8| {
        for &q in subtrees.subtree(p) {
            let qi = q as usize;
            if last_eff[qi] == 0 {
                touched.push(q);
            }
            last_eff[qi] = eff;
        }
    };
    for s in range.start..range.end {
        match flow.stmt(Stmt(s)).kind {
            StmtKind::Assign { dest, value } => {
                for_each_operand(flow, value, |o| {
                    if let Operand::Move(p) = o {
                        mark(p, 2);
                    }
                });
                mark(dest, 1);
            }
            StmtKind::Call { args, dest } => {
                for &o in flow.ops(args) {
                    if let Operand::Move(p) = o {
                        mark(p, 2);
                    }
                }
                for &o in flow.ops(args) {
                    if let Some(target) = out_targets.for_operand(flow, o) {
                        mark(target, 1);
                    }
                }
                mark(dest, 1);
            }
            StmtKind::StorageLive(l) | StmtKind::StorageDead(l) => {
                mark(flow.local_place(l), 2);
            }
            StmtKind::Drop(p) => mark(p, 2),
            _ => {}
        }
    }
}

/// Iterative Tarjan SCC over reachable blocks `rpo`, returning `in_cycle[b] == true` iff block `b`
/// can reach itself in `>= 1` CFG edges (self-loop or SCC of size `>= 2`).
fn compute_in_cycle<A: Allocator + Copy>(
    flow: &Flow<A>,
    rpo: &[u32],
    alloc: A,
) -> Vec<bool, A> {
    let nb = flow.blocks.len();
    let mut in_cycle = Vec::with_capacity_in(nb, alloc);
    in_cycle.resize(nb, false);
    let mut index_of = Vec::with_capacity_in(nb, alloc);
    index_of.resize(nb, u32::MAX);
    let mut lowlink = Vec::with_capacity_in(nb, alloc);
    lowlink.resize(nb, 0u32);
    let mut on_stack = Vec::with_capacity_in(nb, alloc);
    on_stack.resize(nb, false);
    let mut tarjan_stack: Vec<u32, A> = Vec::with_capacity_in(rpo.len(), alloc);
    let mut dfs: Vec<(u32, u32), A> = Vec::with_capacity_in(rpo.len(), alloc);
    let mut next_index = 0u32;

    for &start in rpo {
        if index_of[start as usize] != u32::MAX {
            continue;
        }
        index_of[start as usize] = next_index;
        lowlink[start as usize] = next_index;
        next_index += 1;
        tarjan_stack.push(start);
        on_stack[start as usize] = true;
        dfs.push((start, 0));

        while let Some(&(u, succ_idx)) = dfs.last() {
            if let Some(v_blk) = flow.nth_block_succ(Block(u), succ_idx) {
                if let Some(top) = dfs.last_mut() {
                    top.1 += 1;
                }
                let v = v_blk.0;
                let vi = v as usize;
                let ui = u as usize;
                if v == u {
                    in_cycle[ui] = true;
                }
                if index_of[vi] == u32::MAX {
                    index_of[vi] = next_index;
                    lowlink[vi] = next_index;
                    next_index += 1;
                    tarjan_stack.push(v);
                    on_stack[vi] = true;
                    dfs.push((v, 0));
                } else if on_stack[vi] && index_of[vi] < lowlink[ui] {
                    lowlink[ui] = index_of[vi];
                }
            } else {
                dfs.pop();
                let ui = u as usize;
                if let Some(&(parent, _)) = dfs.last() {
                    let pi = parent as usize;
                    if lowlink[ui] < lowlink[pi] {
                        lowlink[pi] = lowlink[ui];
                    }
                }
                if lowlink[ui] == index_of[ui] {
                    if tarjan_stack.last() == Some(&u) {
                        tarjan_stack.pop();
                        on_stack[ui] = false;
                    } else {
                        while let Some(w) = tarjan_stack.pop() {
                            on_stack[w as usize] = false;
                            in_cycle[w as usize] = true;
                            if w == u {
                                break;
                            }
                        }
                    }
                }
            }
        }
    }
    in_cycle
}

/// Applies sorted distinct block effects (`(col << 1) | to_non_default`) to a sorted non-zero
/// sparse row `(cur_idx, cur_val)`, writing the normalized result into `(next_idx, next_val)` in
/// `O(cur_idx.len() + effects.len())`.
fn apply_sorted_effects_sparse<A: Allocator>(
    cur_idx: &[u32],
    cur_val: &[u64],
    effects: &[u32],
    next_idx: &mut Vec<u32, A>,
    next_val: &mut Vec<u64, A>,
) {
    next_idx.clear();
    next_val.clear();
    let (mut i, mut e) = (0usize, 0usize);
    while e < effects.len() {
        let ew = (effects[e] >> 1) / 64;
        let (mut set_m, mut clr_m) = (0u64, 0u64);
        while e < effects.len() {
            let entry = effects[e];
            let col = entry >> 1;
            if col / 64 != ew {
                break;
            }
            let bit = 1u64 << (col % 64);
            if (entry & 1) != 0 {
                set_m |= bit;
            } else {
                clr_m |= bit;
            }
            e += 1;
        }
        while i < cur_idx.len() && cur_idx[i] < ew {
            next_idx.push(cur_idx[i]);
            next_val.push(cur_val[i]);
            i += 1;
        }
        let base = if i < cur_idx.len() && cur_idx[i] == ew {
            let v = cur_val[i];
            i += 1;
            v
        } else {
            0u64
        };
        let out = (base & !clr_m) | set_m;
        if out != 0 {
            next_idx.push(ew);
            next_val.push(out);
        }
    }
    while i < cur_idx.len() {
        next_idx.push(cur_idx[i]);
        next_val.push(cur_val[i]);
        i += 1;
    }
}

/// The two forward dataflows, join = union, solved at basic-block grain with an RPO worklist over
/// reachable blocks. Bound: every pop corresponds to initial reach or at least one monotone bit
/// change in a block's entry row, so pops are at most `2 * blocks * tracked + blocks + 1`.
pub fn inits<A: Allocator + Copy>(flow: &Flow<A>, plant: Plant, alloc: A) -> Result<Inits<A>, Bound> {
    inits_with_sparse(flow, plant, false, alloc)
}

pub(crate) fn inits_with_sparse<A: Allocator + Copy>(
    flow: &Flow<A>,
    plant: Plant,
    force_sparse: bool,
    alloc: A,
) -> Result<Inits<A>, Bound> {
    let (nb, n, m) = (flow.blocks.len(), flow.stmts.len(), flow.places.len());
    let subtrees = PlaceSubtrees::new_in(flow, alloc);
    let out_targets = OutTargets::new_in(flow, alloc);
    let local_mods = LocalMods::new_in(flow, &out_targets, alloc);
    let mut reached = Vec::with_capacity_in(nb, alloc);
    reached.resize(nb, false);
    let mut place_slot = Vec::with_capacity_in(m, alloc);
    place_slot.resize(m, SLOT_DEFAULT);
    if n == 0 || nb == 0 || flow.blocks[0].end <= flow.blocks[0].start {
        return Ok(Inits {
            alt: BlockBits::empty_in(alloc),
            killed: BlockBits::empty_in(alloc),
            place_slot,
            reached,
            in_cycle: Vec::new_in(alloc),
            eb_blk: Block(0),
            subtrees,
            local_mods,
            out_targets,
        });
    }
    let eb_blk = flow.stmt_block[flow.entry().index()];
    let eb = eb_blk.index();
    // Compute RPO of basic blocks reachable from `eb` via iterative DFS before allocating any
    // dataflow bitsets.
    // Single SoA slab holds `(rpo_buf, rank, seen)` for all `nb` blocks.
    let erased = Erased::new(alloc);
    let cap = erased.handle();
    let mut block_rpo = LinearGuard::new(
        with alloc = cap { Soa::from_elem((0u32, u32::MAX, 0u8), nb) },
        move |s| s.drop_with(cap),
    );
    let (rpo_buf, rank, seen) = block_rpo.columns_mut();
    let mut k = 0usize;
    let mut dfs = Vec::with_capacity_in(nb, alloc);
    seen[eb] = 1;
    dfs.push((eb as u32, 0u32));
    while let Some((node, next)) = dfs.last_mut() {
        let b = Block(*node);
        if let Some(t) = flow.nth_block_succ(b, *next) {
            *next += 1;
            let ti = t.index();
            if seen[ti] == 0 {
                seen[ti] = 1;
                dfs.push((t.0, 0u32));
            }
        } else {
            if let Some(slot) = rpo_buf.get_mut(k) {
                *slot = *node;
                k += 1;
            }
            dfs.pop();
        }
    }
    drop(dfs);
    let rpo = match rpo_buf.get_mut(..k) {
        Some(s) => s,
        None => &mut [],
    };
    rpo.reverse();
    for (r, &b) in rpo.iter().enumerate() {
        rank[b as usize] = r as u32;
    }

    // Pass 1 (O(S + ops + P)): classify each place by its net exit effects across reachable blocks
    // with successors, and record which block(s) observe each local.
    const MOD_NONE: u32 = u32::MAX;
    const MOD_MULTI: u32 = u32::MAX - 1;
    const MOD_DEFAULT_ONLY: u32 = u32::MAX - 2;
    const OBS_NONE: u32 = u32::MAX;
    const OBS_MULTI: u32 = u32::MAX - 1;

    let locals = usize::try_from(flow.locals).unwrap_or(0);
    let mut local_obs_block = Vec::with_capacity_in(locals, alloc);
    local_obs_block.resize(locals, OBS_NONE);
    if locals > 0 {
        local_obs_block[0] = OBS_MULTI;
    }
    // Any local that carries an origin AND has a reachable `Drop` is queried across every block
    // by `loans::init_tracked_block`: keep it out of Class-1 (`SLOT_SINGLE_BASE`) so
    // `block_entry_state` answers in O(1) via `BlockBits` instead of triggering O(B + E)
    // `single_block_entry_state` DFS traversals per `(block, place)` pair (`O(B^2 * |dl|)`).
    let mut has_origin_words: Vec<u64, A> = Vec::new_in(alloc);
    if !flow.local_origins.is_empty() && locals > 0 {
        has_origin_words.resize(locals.div_ceil(64), 0u64);
        for &(l, _) in &flow.local_origins {
            let li = l.index();
            if li < locals {
                bits::put(&mut has_origin_words, li, true);
            }
        }
    }
    let mut mod_state = Vec::with_capacity_in(m, alloc);
    mod_state.resize(m, MOD_NONE);
    let mut last_eff = Vec::with_capacity_in(m, alloc);
    last_eff.resize(m, 0u8);
    let mut touched: Vec<u32, A> = Vec::new_in(alloc);

    for &b_u32 in rpo.iter() {
        let blk = Block(b_u32);
        let range = flow.blocks[blk.index()];
        for s in range.start..range.end {
            let stmt = Stmt(s);
            if !has_origin_words.is_empty() {
                if let StmtKind::Drop(p) = flow.stmt(stmt).kind {
                    let li = flow.place(p).local.index();
                    if li < locals && bits::test(&has_origin_words, li) {
                        local_obs_block[li] = OBS_MULTI;
                    }
                }
            }
            for_each_observed_local(flow, stmt, |l| {
                let li = l.index();
                if let Some(obs) = local_obs_block.get_mut(li) {
                    if *obs == OBS_NONE {
                        *obs = b_u32;
                    } else if *obs != b_u32 {
                        *obs = OBS_MULTI;
                    }
                }
            });
        }
        if flow.nth_block_succ(blk, 0).is_none() {
            continue;
        }
        summarize_block_mods(flow, &subtrees, &out_targets, blk, &mut last_eff, &mut touched);
        for &q in &touched {
            let qi = q as usize;
            let eff = last_eff[qi];
            last_eff[qi] = 0;
            let is_arg = flow.is_entry_initialized(Place(q));
            let to_non_default = (eff == 1) != is_arg;
            let ms = &mut mod_state[qi];
            if *ms == MOD_NONE {
                *ms = if to_non_default { b_u32 } else { MOD_DEFAULT_ONLY };
            } else if *ms == MOD_DEFAULT_ONLY {
                if to_non_default {
                    *ms = MOD_MULTI;
                }
            } else {
                *ms = MOD_MULTI;
            }
        }
        touched.clear();
    }

    let mut tracked_count = 0usize;
    let mut has_class1 = false;
    for q in 0..m {
        let ms = mod_state[q];
        if ms == MOD_NONE || ms == MOD_DEFAULT_ONLY {
            place_slot[q] = SLOT_DEFAULT;
        } else if ms < MOD_DEFAULT_ONLY
            && plant == Plant::None
            && {
                let li = flow.places[q].local.index();
                let obs = local_obs_block.get(li).copied().unwrap_or(OBS_MULTI);
                obs == OBS_NONE || obs == ms
            }
        {
            place_slot[q] = SLOT_SINGLE_BASE + ms;
            has_class1 = true;
        } else {
            place_slot[q] = tracked_count as u32;
            tracked_count += 1;
        }
    }
    drop(mod_state);
    drop(local_obs_block);

    let in_cycle = if has_class1 {
        compute_in_cycle(flow, rpo, alloc)
    } else {
        Vec::new_in(alloc)
    };

    if tracked_count == 0 {
        for &b_u32 in rpo.iter() {
            reached[b_u32 as usize] = true;
        }
        return Ok(Inits {
            alt: BlockBits::empty_in(alloc),
            killed: BlockBits::empty_in(alloc),
            place_slot,
            reached,
            in_cycle,
            eb_blk,
            subtrees,
            local_mods,
            out_targets,
        });
    }

    #[cfg(test)]
    let (mut alt, mut killed) = if force_sparse {
        (
            BlockBits::new_sparse_in(flow, tracked_count, alloc),
            BlockBits::new_sparse_in(flow, tracked_count, alloc),
        )
    } else {
        (
            BlockBits::new_in(flow, tracked_count, alloc),
            BlockBits::new_in(flow, tracked_count, alloc),
        )
    };
    #[cfg(not(test))]
    let (mut alt, mut killed) = {
        let _ = force_sparse;
        (
            BlockBits::new_in(flow, tracked_count, alloc),
            BlockBits::new_in(flow, tracked_count, alloc),
        )
    };

    reached[eb] = true;
    let mut worklist = BitWorklist::new_in(k, alloc);
    if flow.nth_block_succ(eb_blk, 0).is_some() {
        worklist.push(rank[eb] as usize);
    }

    let limit = (nb as u64)
        .saturating_mul(tracked_count as u64)
        .saturating_mul(2)
        .saturating_add(nb as u64)
        .saturating_add(1);
    let mut pops = 0u64;
    if !alt.is_sparse() {
        drop(last_eff);
        drop(touched);
        let w = alt.words();
        let mut cur = LinearGuard::new(
            with alloc = cap { Soa::from_elem((0u64, 0u64), w) },
            move |s| s.drop_with(cap),
        );
        let (cur_alt, cur_killed) = cur.columns_mut();
        while let Some(r) = worklist.pop_min() {
            pops += 1;
            if pops > limit {
                return Err(Bound::Passes { what: "move dataflow passes", limit });
            }
            let blk = Block(rpo[r]);
            let range = flow.blocks[blk.index()];
            cur_alt.copy_from_slice(alt.dense_row(blk));
            cur_killed.copy_from_slice(killed.dense_row(blk));
            let mut apply_sub = |p: Place, is_init: bool| {
                for &q in subtrees.subtree(p) {
                    let qi = q as usize;
                    let slot = place_slot[qi];
                    if slot < SLOT_SINGLE_BASE {
                        let is_arg = flow.is_entry_initialized(Place(q));
                        let on = is_init != is_arg;
                        bits::put(cur_alt, slot as usize, on);
                        bits::put(cur_killed, slot as usize, on);
                    }
                }
            };
            for s in range.start..range.end {
                match flow.stmt(Stmt(s)).kind {
                    StmtKind::Assign { dest, value } => {
                        for_each_operand(flow, value, |o| {
                            if let Operand::Move(p) = o {
                                apply_sub(p, false);
                            }
                        });
                        apply_sub(dest, true);
                    }
                    StmtKind::Call { args, dest } => {
                        for &o in flow.ops(args) {
                            if let Operand::Move(p) = o {
                                apply_sub(p, false);
                            }
                        }
                        for &o in flow.ops(args) {
                            if let Some(target) = out_targets.for_operand(flow, o) {
                                apply_sub(target, true);
                            }
                        }
                        apply_sub(dest, true);
                    }
                    StmtKind::StorageLive(l) | StmtKind::StorageDead(l) => {
                        apply_sub(flow.local_place(l), false);
                    }
                    StmtKind::Drop(p) => apply_sub(p, false),
                    _ => {}
                }
            }
            flow.for_each_block_succ(blk, |tb| {
                let t = tb.index();
                let changed = if !reached[t] {
                    reached[t] = true;
                    alt.write_row_from(tb, &*cur_alt);
                    killed.write_row_from(tb, &*cur_killed);
                    true
                } else if plant == Plant::MovesIntersect {
                    alt.intersect_row_from(tb, &*cur_alt)
                        | killed.union_row_from(tb, &*cur_killed)
                } else {
                    alt.union_row_from(tb, &*cur_alt)
                        | killed.intersect_row_from(tb, &*cur_killed)
                };
                if changed && flow.nth_block_succ(tb, 0).is_some() {
                    worklist.push(rank[t] as usize);
                }
            });
        }
    } else {
        // Sparse mode: pre-count per-block tracked effects to allocate the CSR once (zero bump
        // growth waste), then solve directly over sorted sparse rows.
        let mut eff_off = Vec::with_capacity_in(nb + 1, alloc);
        eff_off.resize(nb + 1, 0u32);
        let mut total_eff = 0usize;
        for b in 0..nb {
            eff_off[b] = total_eff as u32;
            if rank[b] == u32::MAX {
                continue;
            }
            let blk = Block(b as u32);
            if flow.nth_block_succ(blk, 0).is_none() {
                continue;
            }
            summarize_block_mods(flow, &subtrees, &out_targets, blk, &mut last_eff, &mut touched);
            for &q in &touched {
                let qi = q as usize;
                last_eff[qi] = 0;
                if place_slot[qi] < SLOT_SINGLE_BASE {
                    total_eff += 1;
                }
            }
            touched.clear();
        }
        eff_off[nb] = total_eff as u32;

        let mut eff_entries: Vec<u32, A> = Vec::with_capacity_in(total_eff, alloc);
        for b in 0..nb {
            if eff_off[b] == eff_off[b + 1] {
                continue;
            }
            let blk = Block(b as u32);
            summarize_block_mods(flow, &subtrees, &out_targets, blk, &mut last_eff, &mut touched);
            let start = eff_entries.len();
            for &q in &touched {
                let qi = q as usize;
                let eff = last_eff[qi];
                last_eff[qi] = 0;
                let slot = place_slot[qi];
                if slot < SLOT_SINGLE_BASE {
                    let is_arg = flow.is_entry_initialized(Place(q));
                    let to_non_default = (eff == 1) != is_arg;
                    eff_entries.push((slot << 1) | u32::from(to_non_default));
                }
            }
            touched.clear();
            if eff_entries.len() - start > 1 {
                eff_entries[start..].sort_unstable();
            }
        }
        drop(last_eff);
        drop(touched);

        let mut cur_alt_idx: Vec<u32, A> = Vec::new_in(alloc);
        let mut cur_alt_val: Vec<u64, A> = Vec::new_in(alloc);
        let mut cur_kill_idx: Vec<u32, A> = Vec::new_in(alloc);
        let mut cur_kill_val: Vec<u64, A> = Vec::new_in(alloc);
        let mut next_idx: Vec<u32, A> = Vec::new_in(alloc);
        let mut next_val: Vec<u64, A> = Vec::new_in(alloc);

        while let Some(r) = worklist.pop_min() {
            pops += 1;
            if pops > limit {
                return Err(Bound::Passes { what: "move dataflow passes", limit });
            }
            let blk = Block(rpo[r]);
            let bi = blk.index();
            let effects = &eff_entries[eff_off[bi] as usize..eff_off[bi + 1] as usize];

            cur_alt_idx.clear();
            cur_alt_val.clear();
            {
                let (ai, av) = alt.sparse_row(blk);
                cur_alt_idx.extend_from_slice(ai);
                cur_alt_val.extend_from_slice(av);
            }
            cur_kill_idx.clear();
            cur_kill_val.clear();
            {
                let (ki, kv) = killed.sparse_row(blk);
                cur_kill_idx.extend_from_slice(ki);
                cur_kill_val.extend_from_slice(kv);
            }
            if !effects.is_empty() {
                apply_sorted_effects_sparse(
                    &cur_alt_idx,
                    &cur_alt_val,
                    effects,
                    &mut next_idx,
                    &mut next_val,
                );
                core::mem::swap(&mut cur_alt_idx, &mut next_idx);
                core::mem::swap(&mut cur_alt_val, &mut next_val);

                apply_sorted_effects_sparse(
                    &cur_kill_idx,
                    &cur_kill_val,
                    effects,
                    &mut next_idx,
                    &mut next_val,
                );
                core::mem::swap(&mut cur_kill_idx, &mut next_idx);
                core::mem::swap(&mut cur_kill_val, &mut next_val);
            }

            flow.for_each_block_succ(blk, |tb| {
                let t = tb.index();
                let changed = if !reached[t] {
                    reached[t] = true;
                    alt.write_sparse_row(tb, &cur_alt_idx, &cur_alt_val);
                    killed.write_sparse_row(tb, &cur_kill_idx, &cur_kill_val);
                    true
                } else if plant == Plant::MovesIntersect {
                    alt.intersect_sparse_slice(tb, &cur_alt_idx, &cur_alt_val)
                        | killed.union_sparse_slice(tb, &cur_kill_idx, &cur_kill_val)
                } else {
                    alt.union_sparse_slice(tb, &cur_alt_idx, &cur_alt_val)
                        | killed.intersect_sparse_slice(tb, &cur_kill_idx, &cur_kill_val)
                };
                if changed && flow.nth_block_succ(tb, 0).is_some() {
                    worklist.push(rank[t] as usize);
                }
            });
        }
    }
    Ok(Inits { alt, killed, place_slot, reached, in_cycle, eb_blk, subtrees, local_mods, out_targets })
}

#[inline]
fn is_index_or_slice_proj(proj: Option<Proj>) -> bool {
    matches!(proj, Some(Proj::Index | Proj::ConstantIndex { .. } | Proj::Subslice { .. }))
}

fn has_index_or_slice_proj<A: Allocator>(flow: &Flow<A>, mut q: Place) -> bool {
    loop {
        let row = flow.place(q);
        if is_index_or_slice_proj(row.proj) {
            return true;
        }
        let Some(parent) = row.parent else {
            return false;
        };
        q = parent;
    }
}

/// True when `a` and `b` are non-prefix sibling places of the same local whose first diverging
/// projection is an index/slice projection (`Index` / `ConstantIndex` / `Subslice`) on both sides
/// and [`crate::loans::overlap`] reports they may overlap (e.g. `ConstantIndex` moved out by
/// `let [row] = arr;` vs `Index` in `&mut arr[0]`).
fn index_slice_sibling_overlap<A: Allocator>(flow: &Flow<A>, a: Place, b: Place) -> bool {
    let (ra, rb) = (flow.place(a), flow.place(b));
    if ra.local != rb.local {
        return false;
    }
    for d in 1..=ra.depth.min(rb.depth) {
        let (pa, pb) = (flow.ancestor(a, d), flow.ancestor(b, d));
        if pa == pb {
            continue;
        }
        return is_index_or_slice_proj(flow.place(pa).proj)
            && is_index_or_slice_proj(flow.place(pb).proj)
            && crate::loans::overlap(flow, a, false, b, false);
    }
    false
}

/// `q`, a prefix of `q`, a part of `q`, or an overlapping index/slice sibling of `q`
/// (e.g., `ConstantIndex` moved out by `let [row] = arr;` vs `Index` in `&mut arr[0]`)
/// may be uninitialized in `uninit`.
pub fn maybe_uninit<A: Allocator>(flow: &Flow<A>, uninit: &[u64], q: Place) -> bool {
    (0..flow.places.len()).any(|r| {
        let r = Place(r as u32);
        bits::test(uninit, r.index())
            && (flow.is_prefix(r, q)
                || flow.is_prefix(q, r)
                || index_slice_sibling_overlap(flow, r, q))
    })
}

/// Why `p` may not be moved out of, nearest projection first; `None` if it may.
pub fn move_out<A: Allocator>(flow: &Flow<A>, mut p: Place) -> Option<MoveOut> {
    loop {
        let row = flow.place(p);
        match row.proj {
            Some(Proj::Deref) => return Some(MoveOut::Deref),
            Some(Proj::Index) => return Some(MoveOut::Index),
            // An element or a subslice of an unsized `[T]` (the lowering marks the row
            // `of_slice`; an array's is moved out of freely): E0508.
            Some(Proj::ConstantIndex { .. } | Proj::Subslice { .. }) if row.of_slice => return Some(MoveOut::Index),
            Some(Proj::Field(_)) if row.of_drop_type => return Some(MoveOut::DropField),
            _ => {}
        }
        p = row.parent?;
    }
}

/// The move check's findings, in statement order, then operand order, then the destination.
pub fn check_moves<A: Allocator + Copy>(flow: &Flow<A>, alloc: A) -> Result<Vec<MoveFinding, A>, Bound> {
    check_moves_planted(flow, Plant::None, alloc)
}

/// Whether `p`, a descendant of `p`, an ancestor of `p`, or an overlapping index/slice sibling of
/// `p` (e.g. `ConstantIndex` moved out by `let [row] = arr;` vs `Index` in `&mut arr[0]`) may be
/// uninitialized on entry to statement `stmt` in reachable block `blk`.
#[inline]
fn maybe_uninit_at<A: Allocator>(flow: &Flow<A>, st: &Inits<A>, blk: Block, stmt: Stmt, p: Place) -> bool {
    for &r in st.subtrees.subtree(p) {
        if st.place_state_at(flow, blk, stmt, Place(r)).1 {
            return true;
        }
    }
    let mut cur = p;
    while let Some(parent) = flow.place(cur).parent {
        if st.place_state_at(flow, blk, stmt, parent).1 {
            return true;
        }
        cur = parent;
    }
    // Guard against overlapping sibling projections (`ConstantIndex` / `Subslice` vs `Index`,
    // e.g. `let [row] = arr; &mut arr[0][...]`): check all uninitialized places of the same local
    // using `loans::overlap` so a moved-out array/slice element cannot be accessed via `Index`.
    if has_index_or_slice_proj(flow, p) {
        let root = flow.local_place(flow.place(p).local);
        for &r in st.subtrees.subtree(root) {
            let rp = Place(r);
            if st.place_state_at(flow, blk, stmt, rp).1 && index_slice_sibling_overlap(flow, rp, p)
            {
                return true;
            }
        }
    }
    false
}

/// Checks one statement `stmt` in reachable block `blk` against `st` and appends any findings to
/// `out`, tracking intra-statement moved operands without copying full-place bitsets.
fn check_stmt<A: Allocator>(
    flow: &Flow<A>,
    st: &Inits<A>,
    blk: Block,
    stmt: Stmt,
    plant: Plant,
    moved_in_stmt: &mut Vec<Place, A>,
    moved_epoch: &mut Vec<u32, A>,
    epoch: &mut u32,
    out: &mut Vec<MoveFinding, A>,
) {
    const INLINE_MOVE_CAP: usize = 16;
    let (at, span) = (Point::start(stmt), flow.stmt(stmt).span);
    moved_in_stmt.clear();
    let mut use_epoch = false;

    let mut found =
        |place: Place, kind: MoveFindingKind| out.push(MoveFinding { at, place, kind, span });

    let mut operand = |o: Operand, found: &mut dyn FnMut(Place, MoveFindingKind)| match o {
        Operand::Copy(p) | Operand::Move(p) => {
            let moved_earlier = if plant == Plant::OperandsAtEntry {
                false
            } else if !use_epoch {
                moved_in_stmt.iter().any(|&mp| {
                    st.subtrees.is_prefix(mp, p)
                        || st.subtrees.is_prefix(p, mp)
                        || index_slice_sibling_overlap(flow, mp, p)
                })
            } else {
                let ep = *epoch;
                let mut hit = st.subtrees.subtree(p).iter().any(|&r| moved_epoch[r as usize] == ep);
                if !hit {
                    let mut cur = p;
                    while let Some(parent) = flow.place(cur).parent {
                        if moved_epoch[parent.index()] == ep {
                            hit = true;
                            break;
                        }
                        cur = parent;
                    }
                }
                if !hit && has_index_or_slice_proj(flow, p) {
                    let root = flow.local_place(flow.place(p).local);
                    hit = st.subtrees.subtree(root).iter().any(|&r| {
                        moved_epoch[r as usize] == ep
                            && index_slice_sibling_overlap(flow, Place(r), p)
                    });
                }
                hit
            };
            if moved_earlier || maybe_uninit_at(flow, st, blk, stmt, p) {
                found(p, MoveFindingKind::UseOfMoved);
            }
            if let (Operand::Move(_), Some(why)) = (o, move_out(flow, p)) {
                found(p, MoveFindingKind::MoveOut(why));
            }
            if matches!(o, Operand::Move(_)) && plant != Plant::OperandsAtEntry {
                if !use_epoch && moved_in_stmt.len() < INLINE_MOVE_CAP {
                    moved_in_stmt.push(p);
                } else {
                    if !use_epoch {
                        if moved_epoch.is_empty() {
                            moved_epoch.resize(flow.places.len(), 0);
                        }
                        *epoch = epoch.wrapping_add(1);
                        if *epoch == 0 {
                            moved_epoch.fill(0);
                            *epoch = 1;
                        }
                        let ep = *epoch;
                        for &mp in moved_in_stmt.iter() {
                            for &r in st.subtrees.subtree(mp) {
                                moved_epoch[r as usize] = ep;
                            }
                        }
                        use_epoch = true;
                    }
                    let ep = *epoch;
                    for &r in st.subtrees.subtree(p) {
                        moved_epoch[r as usize] = ep;
                    }
                }
            }
        }
        Operand::Const => {}
    };

    let dest = match flow.stmt(stmt).kind {
        StmtKind::Assign { dest, value } => {
            for_each_operand(flow, value, |o| operand(o, &mut found));
            if let Value::Borrow { kind, place, .. } = value {
                if kind != BorrowKind::Out && maybe_uninit_at(flow, st, blk, stmt, place) {
                    found(place, MoveFindingKind::UseOfMoved);
                }
            }
            Some(dest)
        }
        StmtKind::Call { args, dest } => {
            for o in flow.ops(args) {
                operand(*o, &mut found);
            }
            Some(dest)
        }
        StmtKind::Switch { on, .. } => {
            if maybe_uninit_at(flow, st, blk, stmt, on) {
                found(on, MoveFindingKind::UseOfMoved);
            }
            None
        }
        StmtKind::Return => {
            if maybe_uninit_at(flow, st, blk, stmt, Place(0)) {
                found(Place(0), MoveFindingKind::UseOfMoved);
            }
            None
        }
        _ => None,
    };

    // An assignment into a part: each proper prefix that may be uninitialized is a finding,
    // a use of the moved pointer when a deref lies between it and the destination, else one
    // assignment to a moved-from part. Each is "on some path", so none hides another.
    if let Some(dest) = dest {
        let (mut cur, mut through, mut part) = (dest, false, false);
        while let Some(parent) = flow.place(cur).parent {
            through |= matches!(flow.place(cur).proj, Some(Proj::Deref | Proj::DerefBox));
            cur = parent;
            let cur_uninit = st.place_state_at(flow, blk, stmt, cur).1
                || (through && has_index_or_slice_proj(flow, cur) && {
                    let root = flow.local_place(flow.place(cur).local);
                    st.subtrees.subtree(root).iter().any(|&r| {
                        let rp = Place(r);
                        st.place_state_at(flow, blk, stmt, rp).1
                            && index_slice_sibling_overlap(flow, rp, cur)
                    })
                });
            if cur_uninit {
                if through {
                    found(cur, MoveFindingKind::UseOfMoved);
                } else {
                    part = true;
                }
            }
        }
        if part {
            found(dest, MoveFindingKind::AssignToMovedPart);
        }
    }
}

/// The move check's findings from a precomputed [`Inits`], in statement order, then operand order,
/// then the destination.
pub(crate) fn check_moves_with_inits<A: Allocator + Copy>(
    flow: &Flow<A>,
    st: &Inits<A>,
    plant: Plant,
    alloc: A,
) -> Vec<MoveFinding, A> {
    // A statement's operands are read in order, each after the moves of those before it (the
    // Reference, "Evaluation order of operands": left to right; MIR borrowck checks `(move p,
    // move p)` operand by operand, E0382). Checked all against the statement's entry state,
    // `(p, p)` and `h(p, p)` of a non-`Copy` `p` were clean (lane B11's `twice_p`).
    let mut moved_in_stmt: Vec<Place, A> = Vec::new_in(alloc);
    let mut moved_epoch: Vec<u32, A> = Vec::new_in(alloc);
    let mut epoch = 0u32;
    let mut out = Vec::new_in(alloc);
    // Walk blocks in statement order (`flow.stmts` is partitioned into contiguous block ranges).
    let mut s = 0usize;
    while s < flow.stmts.len() {
        let blk = flow.stmt_block[s];
        let b = blk.index();
        let range = flow.blocks[b];
        if st.reached[b] && range.start < range.end {
            for stmt_idx in range.start..range.end {
                let stmt = Stmt(stmt_idx);
                check_stmt(
                    flow,
                    st,
                    blk,
                    stmt,
                    plant,
                    &mut moved_in_stmt,
                    &mut moved_epoch,
                    &mut epoch,
                    &mut out,
                );
            }
        }
        s = (range.end as usize).max(s + 1);
    }
    out
}

#[doc(hidden)]
pub fn check_moves_planted<A: Allocator + Copy>(
    flow: &Flow<A>,
    plant: Plant,
    alloc: A,
) -> Result<Vec<MoveFinding, A>, Bound> {
    let st = inits(flow, plant, alloc)?;
    Ok(check_moves_with_inits(flow, &st, plant, alloc))
}

/// What drop elaboration does at statement `s` for `p`, from the same dataflows.
pub fn drop_kind<A: Allocator>(flow: &Flow<A>, st: &Inits<A>, s: Stmt, p: Place) -> DropKind {
    let b = flow.stmt_block[s.index()];
    if !st.reached[b.index()] {
        return DropKind::Nothing;
    }
    let (i, u) = st.place_state_at(flow, b, s, p);
    match (i, u) {
        (false, _) => DropKind::Nothing,
        (true, true) => DropKind::Flag,
        (true, false) => {
            if st.subtrees.descendants(p).iter().any(|&q| st.place_state_at(flow, b, s, Place(q)).1) {
                DropKind::Open
            } else {
                DropKind::Static
            }
        }
    }
}
