//! Which locals a coroutine body saves across its suspensions (port27/tempo-run/ASYNC.md D-A1,
//! prompt P1): the flow-form half of the coroutine layout, known per BODY before any instance.
//!
//! The Reference, "Async blocks": "The future type that rustc generates is roughly equivalent to
//! an enum with one variant per await point, where each variant stores the data needed to resume
//! from its corresponding point." And "Await expressions": "If the call to poll returns
//! Poll::Pending, then the future returns Poll::Pending, suspending its state so that, when the
//! surrounding async context is re-polled, execution returns to step 3". `Future::poll` takes
//! `self: Pin<&mut Self>` (core/src/future/future.rs:113), so the state never moves once polled
//! and a loan of a saved local stays valid across the suspension: a local borrowed before a
//! suspension is saved even when no later statement names it, because the borrow may still be
//! read through.
//!
//! The rule (D-A1): a local is saved when, at some `Suspend`, it is maybe storage-live AND (live
//! by use on its resume or cancel path, OR maybe borrowed since its `StorageLive`). Local 0, the
//! return place, is never saved.
//!
//! Three bit problems over the flow, solved at block grain (one row per block entry, a block's
//! statements walked in order), each joined by union:
//! - maybe storage-live, forward: `StorageLive` gens, `StorageDead` kills; the arguments, and a
//!   local with no `StorageLive` anywhere in the body, are live from entry;
//! - maybe borrowed, forward: a loan or raw address of a place whose base is local `l` and whose
//!   projections hold no `Deref` gens `l` (a borrow through a pointer borrows memory outside the
//!   local's storage); `StorageDead(l)` kills;
//! - live by use, backward: a read gens (an operand, a borrowed place, a partly written
//!   destination, an activation, a switch, a return's place), a whole write and a storage
//!   statement kill; a `Drop(p)` reads `p` only where some part of `p` may be initialized (the
//!   Reference, "Destructors": "When an initialized variable or temporary goes out of scope, its
//!   destructor is run or it is dropped", so the flow's unconditional scope-end `Drop` of a
//!   moved-out local reads nothing). A `Suspend` joins its resume and cancel successors.
//!
//! Each fixed point counts its passes against `blocks * locals + 1` (rule 18): every pass but the
//! last adds at least one bit to some block's row, and there are `blocks * locals` bits.
#![blaze::sans_io]

use blaze_own::Vec;
use core::alloc::Allocator;

use crate::ScratchVec;
use crate::bits::{self, BitWorklist, BlockBits};
use crate::flow::{Block, Bound, Flow, Local, Operand, Place, Stmt, StmtKind};
use crate::moves::{Inits, for_each_operand, inits};
use crate::record::Plant;

/// The locals a coroutine body saves (coroutines.md D-A1 of port27/tempo-run/ASYNC.md):
/// at some `Suspend`, maybe storage-live and (live by use on its resume or cancel path, or
/// maybe borrowed since its `StorageLive`).
pub struct Saved<A: Allocator> {
    /// One bit per local of the flow (`ceil(flow.locals / 64)` words): bit `l` is set when
    /// local `l` is saved at some `Suspend`. Bit 0 is never set.
    pub bits: Vec<u64, A>,
    /// The number of `Suspend` statements in the body.
    pub suspends: u32,
}

impl<A: Allocator> Saved<A> {
    /// Whether local `l` is saved at some suspension; a local the flow does not have is not.
    pub fn is_saved(&self, l: Local) -> bool {
        l.index() / 64 < self.bits.len() && bits::test(&self.bits, l.index())
    }
}

/// A planted bug for the tests' controls.
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum SavedPlant {
    None,
    /// The maybe-borrowed rule is left out: a borrowed local is saved only if used later.
    NoBorrows,
}

/// Maximum number of saved locals for which [`saved_plan`] builds a quadratic storage-conflict
/// bit matrix (4096 locals -> 2 MiB max); larger bodies fall back to empty conflicts (no overlap).
const MAX_CONFLICT_LOCALS: usize = 4096;

/// Saved locals together with their pairwise storage-conflict bit matrix (row `i`, bit `j` set
/// iff saved locals `locals[i]` and `locals[j]` may be storage-live simultaneously at some point
/// in the flow). An empty `conflicts` slice when `locals` is non-empty means the body exceeded
/// [`MAX_CONFLICT_LOCALS`] and callers must not overlap its saved locals.
pub struct SavedPlan<A: Allocator> {
    pub saved: Saved<A>,
    pub locals: ScratchVec<Local, A>,
    pub conflicts: ScratchVec<u64, A>,
}

/// The saved locals of `flow`, the union over its `Suspend` statements.
pub fn saved<A: Allocator + Copy>(flow: &Flow<A>, alloc: A) -> Result<Saved<A>, Bound> {
    saved_with(flow, true, false, alloc).map(|p| p.saved)
}

/// The saved locals of `flow` plus their pairwise storage-conflict matrix for overlapping
/// coroutine state layout.
pub fn saved_plan<A: Allocator + Copy>(flow: &Flow<A>, alloc: A) -> Result<SavedPlan<A>, Bound> {
    saved_with(flow, true, true, alloc)
}

#[cfg(test)]
pub(crate) fn saved_planted<A: Allocator + Copy>(
    flow: &Flow<A>,
    plant: SavedPlant,
    alloc: A,
) -> Result<Saved<A>, Bound> {
    saved_with(flow, plant != SavedPlant::NoBorrows, false, alloc).map(|p| p.saved)
}

fn saved_with<A: Allocator + Copy>(flow: &Flow<A>, borrows: bool, want_conflicts: bool, alloc: A) -> Result<SavedPlan<A>, Bound> {
    flow.validate()?;
    let locals = usize::try_from(flow.locals).unwrap_or(usize::MAX);
    let words = crate::bits::words_for(locals);
    let mut out = Vec::from_elem_in(0u64, words, alloc);
    let suspends =
        u32::try_from(flow.stmts.iter().filter(|row| matches!(row.kind, StmtKind::Suspend { .. })).count()).unwrap_or(u32::MAX);
    if suspends == 0 {
        return Ok(SavedPlan {
            saved: Saved { bits: out, suspends },
            locals: ScratchVec::new_in(alloc),
            conflicts: ScratchVec::new_in(alloc),
        });
    }
    let blocks_u64 = u64::try_from(flow.blocks.len()).unwrap_or(u64::MAX);
    let limit = blocks_u64.saturating_mul(u64::from(flow.locals)).saturating_add(1);

    // A lone StorageDead ends an implicit entry lifetime, even on a cancel edge.
    let mut named = ScratchVec::from_elem_in(0u64, words, alloc);
    for row in flow.stmts.iter() {
        if let StmtKind::StorageLive(l) = row.kind {
            bits::put(&mut named, l.index(), true);
        }
    }
    let mut entry = ScratchVec::from_elem_in(0u64, words, alloc);
    let args = usize::try_from(flow.args).unwrap_or(usize::MAX);
    for l in 1..locals {
        if l <= args || !bits::test(&named, l) {
            bits::put(&mut entry, l, true);
        }
    }
    let storage = forward(flow, &entry, storage_step, limit, "maybe storage-live passes", alloc)?;
    let none = ScratchVec::from_elem_in(0u64, words, alloc);
    let borrowed = forward(flow, &none, borrow_step, limit, "maybe borrowed passes", alloc)?;
    let init = inits(flow, Plant::None, alloc)?;
    let live = live_by_use(flow, &init, limit, alloc)?;

    let mut st = ScratchVec::from_elem_in(0u64, words, alloc);
    let mut bo = ScratchVec::from_elem_in(0u64, words, alloc);
    let mut keep = ScratchVec::from_elem_in(0u64, words, alloc);
    for (s, row) in flow.stmts.iter().enumerate() {
        let StmtKind::Suspend { resume, cancel } = row.kind else {
            continue;
        };
        // A `Suspend` is its block's terminator: the statements before it in the block are
        // `range.start..s`.
        let b = flow.stmt_block[s];
        let range = flow.blocks[b.index()];
        storage.copy_row_into(b, &mut st);
        borrowed.copy_row_into(b, &mut bo);
        let s_u32 = u32::try_from(s).unwrap_or(u32::MAX);
        for t in range.start..s_u32 {
            storage_step(flow, Stmt(t), &mut st);
            borrow_step(flow, Stmt(t), &mut bo);
        }
        live.copy_row_into(resume, &mut keep);
        live.or_row_into(cancel, &mut keep);
        if borrows {
            bits::union_into(&mut keep, &bo);
        }
        bits::intersect_into(&mut keep, &st);
        bits::union_into(&mut out, &keep);
    }
    if locals > 0 {
        bits::put(&mut out, 0, false);
    }
    let saved = Saved { bits: out, suspends };
    if !want_conflicts {
        return Ok(SavedPlan { saved, locals: ScratchVec::new_in(alloc), conflicts: ScratchVec::new_in(alloc) });
    }
    let mut saved_locals = ScratchVec::new_in(alloc);
    for l in flow.args.saturating_add(1)..flow.locals {
        let local = Local(l);
        if saved.is_saved(local) {
            saved_locals.push(local);
        }
    }
    let conflicts = compute_conflicts(flow, &storage, &saved_locals, alloc);
    Ok(SavedPlan { saved, locals: saved_locals, conflicts })
}

fn each_bit(words: &[u64], mut f: impl FnMut(usize)) {
    for (w, &word) in words.iter().enumerate() {
        let mut rest = word;
        while rest != 0 {
            f(w * 64 + crate::wide(rest.trailing_zeros()));
            rest &= rest - 1;
        }
    }
}

/// Pairwise storage-conflict bit matrix over `saved_locals`: row `i` holds bit `j` when some
/// point of `flow` has both `saved_locals[i]` and `saved_locals[j]` maybe storage-live (or
/// accesses one while the other is storage-live).
fn compute_conflicts<A: Allocator + Copy>(
    flow: &Flow<A>,
    storage: &BlockBits<A>,
    saved_locals: &[Local],
    alloc: A,
) -> ScratchVec<u64, A> {
    let n = saved_locals.len();
    if n == 0 || n > MAX_CONFLICT_LOCALS {
        return ScratchVec::new_in(alloc);
    }
    let locals = usize::try_from(flow.locals).unwrap_or(usize::MAX);
    let mut ordinal = ScratchVec::from_elem_in(u32::MAX, locals, alloc);
    for (i, &local) in saved_locals.iter().enumerate() {
        if local.index() < locals {
            ordinal[local.index()] = crate::low32(i);
        }
    }
    let rw = crate::bits::words_for(n);
    let mut matrix = ScratchVec::from_elem_in(0u64, n * rw, alloc);
    let mut cur = ScratchVec::from_elem_in(0u64, rw, alloc);
    let mark_live = |local: Local, ordinal: &[u32], cur: &mut [u64], matrix: &mut [u64]| {
        let ord = ordinal.get(local.index()).copied().unwrap_or(u32::MAX);
        if ord == u32::MAX {
            return;
        }
        let i = crate::wide(ord);
        let (word, bit) = (i / 64, 1u64 << (i % 64));
        if cur[word] & bit != 0 {
            return;
        }
        cur[word] |= bit;
        let row = i * rw;
        for w in 0..rw {
            matrix[row + w] |= cur[w];
        }
        each_bit(cur, |j| matrix[j * rw + word] |= bit);
    };
    for b in 0..flow.blocks.len() {
        cur.fill(0);
        let blk = Block(crate::low32(b));
        for (i, &local) in saved_locals.iter().enumerate() {
            if storage.get(blk, local.index()) {
                cur[i / 64] |= 1u64 << (i % 64);
            }
        }
        each_bit(&cur, |i| {
            let row = i * rw;
            for w in 0..rw {
                matrix[row + w] |= cur[w];
            }
        });
        let range = flow.blocks[b];
        for s in range.start..range.end {
            match flow.stmt(Stmt(s)).kind {
                StmtKind::StorageLive(l) => mark_live(l, &ordinal, &mut cur, &mut matrix),
                StmtKind::StorageDead(l) => {
                    let ord = ordinal.get(l.index()).copied().unwrap_or(u32::MAX);
                    if ord != u32::MAX {
                        let i = crate::wide(ord);
                        cur[i / 64] &= !(1u64 << (i % 64));
                    }
                }
                StmtKind::Assign { dest, value } => {
                    mark_live(flow.place(dest).local, &ordinal, &mut cur, &mut matrix);
                    if let Some(place) = flow.addressed_place(Stmt(s)) {
                        mark_live(flow.place(place).local, &ordinal, &mut cur, &mut matrix);
                    } else {
                        for_each_operand(flow, value, |o| {
                            if let Operand::Copy(p) | Operand::Move(p) = o {
                                mark_live(flow.place(p).local, &ordinal, &mut cur, &mut matrix);
                            }
                        });
                    }
                }
                StmtKind::Call { args, dest } => {
                    mark_live(flow.place(dest).local, &ordinal, &mut cur, &mut matrix);
                    for o in flow.ops(args) {
                        if let Operand::Copy(p) | Operand::Move(p) = *o {
                            mark_live(flow.place(p).local, &ordinal, &mut cur, &mut matrix);
                        }
                    }
                }
                StmtKind::Drop(p) => mark_live(flow.place(p).local, &ordinal, &mut cur, &mut matrix),
                StmtKind::Activate(l) => mark_live(flow.place(flow.loan(l).place).local, &ordinal, &mut cur, &mut matrix),
                StmtKind::Switch { on, .. } => mark_live(flow.place(on).local, &ordinal, &mut cur, &mut matrix),
                StmtKind::Mention(_) | StmtKind::Goto(_) | StmtKind::Return
                | StmtKind::Unreachable | StmtKind::Suspend { .. } => {}
            }
        }
    }
    matrix
}

fn storage_step<A: Allocator>(flow: &Flow<A>, s: Stmt, row: &mut [u64]) {
    match flow.stmt(s).kind {
        StmtKind::StorageLive(l) => bits::put(row, l.index(), true),
        StmtKind::StorageDead(l) => bits::put(row, l.index(), false),
        StmtKind::Assign { .. } | StmtKind::Call { .. } | StmtKind::Drop(_)
        | StmtKind::Activate(_) | StmtKind::Mention(_) | StmtKind::Goto(_)
        | StmtKind::Switch { .. } | StmtKind::Return | StmtKind::Unreachable
        | StmtKind::Suspend { .. } => {}
    }
}

fn borrow_step<A: Allocator>(flow: &Flow<A>, s: Stmt, row: &mut [u64]) {
    match flow.stmt(s).kind {
        StmtKind::Assign { .. } => {
            if let Some(place) = flow.addressed_place(s) {
                if !flow.deref_below(place, 0) {
                    bits::put(row, flow.place(place).local.index(), true);
                }
            }
        }
        StmtKind::StorageLive(l) | StmtKind::StorageDead(l) => bits::put(row, l.index(), false),
        StmtKind::Call { .. } | StmtKind::Drop(_) | StmtKind::Activate(_) | StmtKind::Mention(_)
        | StmtKind::Goto(_) | StmtKind::Switch { .. } | StmtKind::Return | StmtKind::Unreachable
        | StmtKind::Suspend { .. } => {}
    }
}

/// Iterative DFS postorder over `0..blocks` (starting from `Block(0)` then any remaining
/// blocks), returning `(postorder, post_rank)` in `O(B + E)`.
fn cfg_postorder<A: Allocator + Copy>(flow: &Flow<A>, alloc: A) -> (ScratchVec<u32, A>, ScratchVec<u32, A>) {
    let nb = flow.blocks.len();
    let mut postorder = ScratchVec::with_capacity_in(nb, alloc);
    let mut post_rank = ScratchVec::from_elem_in(0u32, nb, alloc);
    let mut visited = ScratchVec::from_elem_in(0u8, nb, alloc);
    let mut dfs: ScratchVec<(u32, u32), A> = ScratchVec::with_capacity_in(nb, alloc);
    for root in 0..nb {
        if visited[root] != 0 {
            continue;
        }
        visited[root] = 1;
        dfs.push((crate::low32(root), 0));
        while let Some((node, next)) = dfs.last_mut() {
            let b = Block(*node);
            if let Some(t) = flow.nth_block_succ(b, *next) {
                *next += 1;
                let ti = t.index();
                if visited[ti] == 0 {
                    visited[ti] = 1;
                    dfs.push((t.0, 0));
                }
            } else {
                visited[b.index()] = 2;
                postorder.push(*node);
                dfs.pop();
            }
        }
    }
    for (r, &b) in postorder.iter().enumerate() {
        post_rank[crate::wide(b)] = crate::low32(r);
    }
    (postorder, post_rank)
}

/// A forward union problem at block grain: row `b` is the state on entry to block `b`.
/// Precomputes per-block 64-bit word `(gen, keep)` bitsets once in `O(stmts)` and solves via an
/// RPO `BitWorklist` using 64-local word-parallel `union_and_from` (`out = (in & keep) | gen`).
fn forward<A: Allocator + Copy>(
    flow: &Flow<A>,
    entry: &[u64],
    step: fn(&Flow<A>, Stmt, &mut [u64]),
    limit: u64,
    what: &'static str,
    alloc: A,
) -> Result<BlockBits<A>, Bound> {
    let blocks = flow.blocks.len();
    let cols = usize::try_from(flow.locals).unwrap_or(usize::MAX);
    let mut rows = BlockBits::new_in(flow, cols, alloc);
    if blocks == 0 {
        return Ok(rows);
    }
    rows.write_row_from(Block(0), entry);
    let words = rows.words();
    if words == 0 {
        return Ok(rows);
    }
    let last_mask = if cols % 64 == 0 { u64::MAX } else { (1u64 << (cols % 64)) - 1 };
    let mut block_out = BlockBits::new_in(flow, cols, alloc);
    let mut block_keep = BlockBits::new_ones_in(flow, cols, alloc);
    let mut gen_row = ScratchVec::from_elem_in(0u64, words, alloc);
    let mut keep = ScratchVec::from_elem_in(0u64, words, alloc);

    for b in 0..blocks {
        let blk = Block(crate::low32(b));
        let range = flow.blocks[b];
        if range.end <= range.start {
            continue;
        }
        gen_row.fill(0);
        keep.fill(u64::MAX);
        if let Some(last) = keep.last_mut() {
            *last = last_mask;
        }
        for s in range.start..range.end {
            let stmt = Stmt(s);
            step(flow, stmt, &mut gen_row);
            step(flow, stmt, &mut keep);
        }
        block_out.write_row_from(blk, &gen_row);
        block_keep.write_row_from(blk, &keep);
    }
    if flow.blocks[0].end > flow.blocks[0].start {
        block_out.union_and_from(Block(0), &rows, Block(0), &block_keep, Block(0));
    }

    let (postorder, post_rank) = cfg_postorder(flow, alloc);
    let mut worklist = BitWorklist::new_in(blocks, alloc);
    for b in 0..blocks {
        if flow.blocks[b].end > flow.blocks[b].start && block_out.row_is_nonempty(Block(crate::low32(b))) {
            let rpo_rank = (blocks - 1) - crate::wide(post_rank[b]);
            worklist.push(rpo_rank);
        }
    }

    let pop_limit = limit.saturating_mul(crate::count64(blocks)).saturating_add(crate::count64(blocks) + 1);
    let mut pops = 0u64;
    while let Some(rpo_rank) = worklist.pop_min() {
        if pops >= pop_limit {
            return Err(Bound::Passes { what, limit });
        }
        pops += 1;
        let b = crate::wide(postorder[(blocks - 1) - rpo_rank]);
        let blk = Block(crate::low32(b));
        let range = flow.blocks[b];
        if range.end <= range.start {
            continue;
        }
        flow.for_each_succ(Stmt(range.end - 1), |t| {
            let to = flow.stmt_block[t.index()];
            if rows.union_from_other(to, &block_out, blk)
                && flow.blocks[to.index()].end > flow.blocks[to.index()].start
                && block_out.union_and_from(to, &rows, to, &block_keep, to)
            {
                let to_rpo = (blocks - 1) - crate::wide(post_rank[to.index()]);
                worklist.push(to_rpo);
            }
        });
    }
    Ok(rows)
}

/// Live by use, backward through statement `s`: `row` is live after `s` on entry, before on exit.
fn live_step<A: Allocator>(flow: &Flow<A>, init: &Inits<A>, s: Stmt, row: &mut [u64]) {
    let local = |p: Place| flow.place(p).local.index();
    let read = |o: Operand, row: &mut [u64]| {
        if let Operand::Copy(p) | Operand::Move(p) = o {
            bits::put(row, local(p), true);
        }
    };
    // A write to the whole local kills; a write to a part reads the rest of it.
    let write = |dest: Place, row: &mut [u64]| {
        if flow.place(dest).depth == 0 {
            bits::put(row, local(dest), false);
        }
    };
    let partly = |dest: Place, row: &mut [u64]| {
        if flow.place(dest).depth > 0 {
            bits::put(row, local(dest), true);
        }
    };
    match flow.stmt(s).kind {
        StmtKind::Assign { dest, value } => {
            write(dest, row);
            if let Some(place) = flow.addressed_place(s) {
                bits::put(row, local(place), true);
            } else {
                for_each_operand(flow, value, |o| read(o, row));
            }
            partly(dest, row);
        }
        StmtKind::Call { args, dest } => {
            write(dest, row);
            for o in flow.ops(args) {
                read(*o, row);
            }
            partly(dest, row);
        }
        StmtKind::StorageLive(l) | StmtKind::StorageDead(l) => bits::put(row, l.index(), false),
        StmtKind::Drop(p) => {
            if init.drop_may_run(flow, s, p) {
                bits::put(row, local(p), true);
            }
        }
        StmtKind::Activate(l) => {
            let loan = flow.loan(l);
            bits::put(row, local(loan.place), true);
            // Activation uses the reserved reference as well as its referent (loans.rs).
            if let StmtKind::Assign { dest, .. } = flow.stmt(loan.at).kind {
                bits::put(row, local(dest), true);
            }
        }
        StmtKind::Switch { on, .. } => bits::put(row, local(on), true),
        // Live across a suspension where the mention dereferences it (loans.rs `uses_and_def`).
        StmtKind::Mention(p) => {
            if let Some(l) = flow.mention_use(p) {
                bits::put(row, l.index(), true);
            }
        }
        StmtKind::Return => bits::put(row, 0, true),
        StmtKind::Goto(_) | StmtKind::Suspend { .. } | StmtKind::Unreachable => {}
    }
}

/// Live by use on entry to each block, backward. Precomputes per-block 64-bit word `(gen, keep)`
/// bitsets once in `O(stmts)` and solves via a postorder `BitWorklist` using 64-local word-parallel
/// `union_and_from` (`in = (out & keep) | gen`).
fn live_by_use<A: Allocator + Copy>(
    flow: &Flow<A>,
    init: &Inits<A>,
    limit: u64,
    alloc: A,
) -> Result<BlockBits<A>, Bound> {
    let blocks = flow.blocks.len();
    let cols = usize::try_from(flow.locals).unwrap_or(usize::MAX);
    let mut rows = BlockBits::new_in(flow, cols, alloc);
    if blocks == 0 {
        return Ok(rows);
    }
    let words = rows.words();
    if words == 0 {
        return Ok(rows);
    }
    let last_mask = if cols % 64 == 0 { u64::MAX } else { (1u64 << (cols % 64)) - 1 };
    let mut block_live_out = BlockBits::new_in(flow, cols, alloc);
    let mut block_keep = BlockBits::new_ones_in(flow, cols, alloc);
    let mut gen_row = ScratchVec::from_elem_in(0u64, words, alloc);
    let mut keep = ScratchVec::from_elem_in(0u64, words, alloc);

    // Build reverse CFG CSR once in `O(B + E)` so backward worklist propagation never scans all blocks.
    let mut pred_off = ScratchVec::from_elem_in(0usize, blocks + 1, alloc);
    for b in 0..blocks {
        let range = flow.blocks[b];
        if range.end <= range.start {
            continue;
        }
        flow.for_each_succ(Stmt(range.end - 1), |t| {
            let count = &mut pred_off[flow.stmt_block[t.index()].index()];
            *count = count.saturating_add(1);
        });
    }
    let mut total_preds = 0usize;
    for c in pred_off[..blocks].iter_mut() {
        let max_edges = (usize::MAX / 2) / core::mem::size_of::<u32>();
        total_preds = total_preds.checked_add(*c).filter(|&n| n <= max_edges).ok_or(Bound::Passes {
            what: "suspend predecessor edges",
            limit: crate::count64(max_edges),
        })?;
        *c = total_preds;
    }
    pred_off[blocks] = total_preds;
    let mut pred_entries = ScratchVec::from_elem_in(0u32, total_preds, alloc);
    for b in 0..blocks {
        let range = flow.blocks[b];
        if range.end <= range.start {
            continue;
        }
        flow.for_each_succ(Stmt(range.end - 1), |t| {
            let ti = flow.stmt_block[t.index()].index();
            pred_off[ti] -= 1;
            pred_entries[pred_off[ti]] = crate::low32(b);
        });
    }

    for b in 0..blocks {
        let blk = Block(crate::low32(b));
        let range = flow.blocks[b];
        if range.end <= range.start {
            continue;
        }
        gen_row.fill(0);
        keep.fill(u64::MAX);
        if let Some(last) = keep.last_mut() {
            *last = last_mask;
        }
        for s in (range.start..range.end).rev() {
            let stmt = Stmt(s);
            live_step(flow, init, stmt, &mut gen_row);
            live_step(flow, init, stmt, &mut keep);
        }
        rows.write_row_from(blk, &gen_row);
        block_keep.write_row_from(blk, &keep);
    }

    let (postorder, post_rank) = cfg_postorder(flow, alloc);
    let mut worklist = BitWorklist::new_in(blocks, alloc);
    for b in 0..blocks {
        let blk = Block(crate::low32(b));
        if !rows.row_is_nonempty(blk) {
            continue;
        }
        let p_lo = pred_off[b];
        let p_hi = pred_off[b + 1];
        for &pred in &pred_entries[p_lo..p_hi] {
            let pb = Block(pred);
            if block_live_out.union_from_other(pb, &rows, blk) {
                worklist.push(crate::wide(post_rank[pb.index()]));
            }
        }
    }

    let pop_limit = limit.saturating_mul(crate::count64(blocks)).saturating_add(crate::count64(blocks) + 1);
    let mut pops = 0u64;
    while let Some(rank) = worklist.pop_min() {
        if pops >= pop_limit {
            return Err(Bound::Passes { what: "live-by-use passes", limit });
        }
        pops += 1;
        let b = crate::wide(postorder[rank]);
        let blk = Block(crate::low32(b));
        if rows.union_and_from(blk, &block_live_out, blk, &block_keep, blk) {
            let p_lo = pred_off[b];
            let p_hi = pred_off[b + 1];
            for &pred in &pred_entries[p_lo..p_hi] {
                let pb = Block(pred);
                if block_live_out.union_from_other(pb, &rows, blk) {
                    worklist.push(crate::wide(post_rank[pb.index()]));
                }
            }
        }
    }
    Ok(rows)
}
