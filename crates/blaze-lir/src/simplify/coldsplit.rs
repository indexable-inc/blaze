//! Hot/Cold Basic-Block Partitioning and Cold-Block Outlining (`blaze_lir::coldsplit`).
//!
//! Identifies cold basic blocks (traps, unreachables, unwind landing pads, cold/panic callees,
//! unlikely branch targets, blocks post-dominated by cold paths, and blocks reachable only from
//! cold paths). Packs hot blocks before cold blocks when compatible with dominance and keeping
//! all reachable blocks before the unreachable tail.
//!
//! Packing hot blocks together maximizes L1 instruction-cache density and branch-predictor
//! locality, while placing all cold blocks in a single trailing region makes `.text.cold`
//! section splitting straightforward in downstream codegen.
//!
//! Pure sans-IO, `#![forbid(unsafe_code)]`, deterministic (Rule 25), explicit allocator only.

use core::alloc::Allocator;

use blaze_own::cap;

use super::{
    SimplifyError,
    dce::{NONE, copy_remapped_checked},
    set_at, to_idx,
};
use crate::{
    Block, BlockKind, Flags, Func, Op, View,
    cfg::{AllPreds, CfgAnalysis},
};

/// Telemetry returned by [`partition_cold_blocks`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct ColdSplitStats {
    pub cold_blocks_identified: u32,
    pub blocks_sunk: u32,
}

/// Output of [`partition_cold_blocks`].
#[derive(Debug)]
pub struct ColdSplitOutput<A: Allocator> {
    /// Non-entry cold blocks have a non-normal kind in the reordered function.
    pub func: Func<A>,
    pub stats: ColdSplitStats,
}

/// Output of [`reorder_blocks_rpo`] when the input CFG was not already dominator-ordered.
#[derive(Debug)]
pub struct RpoOrderOutput<A: Allocator> {
    func: Func<A>,
    old_inst_of_new: cap::Vec<usize>,
}

impl<A: Allocator> RpoOrderOutput<A> {
    pub fn func(&self) -> &Func<A> {
        &self.func
    }

    /// Maps each reordered instruction to its index in the input view.
    pub fn old_inst_of_new(&self) -> &[usize] {
        self.old_inst_of_new.as_slice()
    }

    pub fn into_func(mut self) -> Func<A>
    where
        A: Copy,
    {
        {
            let arena = blaze_own::Erased::new(self.func.allocator());
            with alloc = arena.handle() { self.old_inst_of_new.clear_and_free() }
        }
        let empty = Func::new_in(self.func.head, *self.func.allocator());
        core::mem::replace(&mut self.func, empty)
    }
}

impl<A: Allocator> Drop for RpoOrderOutput<A> {
    fn drop(&mut self) {
        let arena = blaze_own::Erased::new(self.func.allocator());
        with alloc = arena.handle() { self.old_inst_of_new.clear_and_free() }
    }
}

#[inline]
fn u32_of(v: usize) -> u32 {
    u32::try_from(v).unwrap_or(u32::MAX)
}

#[inline]
fn at<T: Copy>(s: &[T], i: usize, default: T) -> T {
    s.get(i).copied().unwrap_or(default)
}

/// Stably partitions hot blocks before cold blocks when that order respects dominance
/// and reachability. Otherwise uses hot-first RPO with unreachable blocks at the tail.
///
/// A changed layout is verified with [`crate::verify_in`] before being returned.
pub fn partition_cold_blocks<A: Allocator + Copy>(
    view: View<'_>,
    is_cold_callee: impl Fn(u32) -> bool,
    alloc: A,
) -> Result<ColdSplitOutput<A>, SimplifyError> {
    let blocks = view.blocks();
    let len = view.len();
    if blocks <= 1 {
        return Ok(ColdSplitOutput {
            func: view.to_func_in(alloc),
            stats: ColdSplitStats::default(),
        });
    }

    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    // Backward propagation also needs edges from unreachable blocks.
    let cfg = CfgAnalysis::build(&view, alloc);
    let all_preds = AllPreds::from_cfg(&cfg, alloc);

    // Step 1: Seed cold blocks (entry block `0` is never cold).
    let mut cold = super::scratch_filled(blocks, false, wave_alloc);
    for b in 1..blocks {
        let blk = Block(u32_of(b));
        let kind = view.block_kind(blk);
        if matches!(kind, BlockKind::Cold | BlockKind::Catch | BlockKind::Cleanup | BlockKind::Terminate) {
            set_at(&mut cold, b, true);
            continue;
        }
        let term = view.terminator(blk);
        if matches!(view.op(term), Op::Trap | Op::Unreachable | Op::Resume | Op::Cancelled) {
            set_at(&mut cold, b, true);
            continue;
        }
        for inst in view.block(blk) {
            let op = view.op(inst);
            match op {
                Op::Call | Op::Invoke | Op::TailCall => {
                    let ref_id = at(view.extra, to_idx(at(view.data, inst, 0)), 0);
                    if is_cold_callee(ref_id) || view.flags(inst).contains(Flags::COLD) {
                        set_at(&mut cold, b, true);
                        break;
                    }
                }
                Op::CallIndirect | Op::InvokeIndirect | Op::TailCallIndirect => {
                    if view.flags(inst).contains(Flags::COLD) {
                        set_at(&mut cold, b, true);
                        break;
                    }
                }
                Op::Param | Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst
                | Op::Null | Op::Uninit | Op::Add | Op::Sub | Op::Mul | Op::Neg | Op::Udiv | Op::Sdiv
                | Op::Urem | Op::Srem | Op::And | Op::Or | Op::Xor | Op::Not | Op::Shl | Op::Lshr
                | Op::Ashr | Op::Rotl | Op::Rotr | Op::Umulhi | Op::Smulhi | Op::UaddSat | Op::SaddSat
                | Op::UsubSat | Op::SsubSat | Op::Umin | Op::Umax | Op::Smin | Op::Smax | Op::UaddOverflow
                | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow | Op::UmulOverflow
                | Op::SmulOverflow | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev | Op::Icmp
                | Op::Fcmp | Op::Select | Op::Zext | Op::Sext | Op::Trunc | Op::Fpext | Op::Fptrunc
                | Op::FptoUi | Op::FptoSi | Op::UitoFp | Op::SitoFp | Op::Bitcast | Op::Fadd | Op::Fsub
                | Op::Fmul | Op::Fdiv | Op::Frem | Op::FminNum | Op::FmaxNum | Op::Fminimum | Op::Fmaximum
                | Op::Fcopysign | Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil | Op::Ftrunc
                | Op::Nearest | Op::Fround | Op::Fma | Op::Fmuladd | Op::Freeze | Op::Assume | Op::PtrAdd
                | Op::PtrAddr | Op::Expose | Op::FromExposed | Op::PtrWithAddr | Op::FuncAddr
                | Op::DataAddr | Op::TlsAddr | Op::SlotAddr | Op::SlotLive | Op::SlotDead | Op::Load
                | Op::Store | Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp | Op::AtomicLoad
                | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::Fence | Op::Splat | Op::Extract
                | Op::Insert | Op::Shuffle | Op::Swizzle | Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd
                | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin | Op::ReduceUmax | Op::ReduceSmin
                | Op::ReduceSmax | Op::ReduceFadd | Op::ReduceFmul | Op::ReduceFmin | Op::ReduceFmax
                | Op::Bitmask | Op::MaskedLoad | Op::MaskedStore | Op::Gather | Op::Scatter
                | Op::TargetIntrinsic | Op::Asm | Op::Project | Op::FrameAddress | Op::ReturnAddress
                | Op::StackPointer | Op::Jump | Op::Br | Op::Switch | Op::Return | Op::Unreachable
                | Op::Trap | Op::Resume | Op::AsmBr | Op::Suspend | Op::Cancelled | Op::AddrSpaceCast
                | Op::GpuBarrier | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv
                | Op::TexSample | Op::RayQuery | Op::DynAlloca | Op::StackSave | Op::StackRestore => {}
            }
        }
        if at(&cold, b, false) {
            continue;
        }
        // Check unlikely branch hint (`Flags::EXPECT_FALSE` on `then`, `Flags::EXPECT_TRUE` on
        // `otherwise`) when this block has only a single incoming branch edge.
        if !cfg.is_reachable(u32_of(b)) {
            continue;
        }
        if let Some(&[pred0]) = all_preds.get(b) {
            let pred_term = view.terminator(Block(pred0));
            if view.op(pred_term) == Op::Br {
                let flags = view.flags(pred_term);
                let mut o = view.operands(pred_term);
                let _cond = o.value();
                let then_b = to_idx(o.target().block.0);
                let else_b = to_idx(o.target().block.0);
                if then_b != else_b {
                    let expect_false = flags.contains(Flags::EXPECT_FALSE) && !flags.contains(Flags::EXPECT_TRUE);
                    let expect_true = flags.contains(Flags::EXPECT_TRUE) && !flags.contains(Flags::EXPECT_FALSE);
                    if (expect_false && then_b == b) || (expect_true && else_b == b) {
                        set_at(&mut cold, b, true);
                    }
                }
            }
        }
    }

    // Step 2: Retire each cold block once. A nonempty row becomes entirely cold
    // exactly when its last neighbor retires. Forward propagation, like cfg.preds,
    // counts only reachable predecessors. Backward propagation counts every successor.
    let mut remaining_preds = super::scratch_filled(blocks, 0usize, wave_alloc);
    let mut remaining_succs = super::scratch_filled(blocks, 0usize, wave_alloc);
    let mut pending = super::scratch_vec(blocks, wave_alloc);
    for b in 1..blocks {
        set_at(&mut remaining_preds, b, cfg.preds(u32_of(b)).len());
        set_at(&mut remaining_succs, b, cfg.succs(u32_of(b)).len());
        if at(&cold, b, false) {
            pending.push(b);
        }
    }
    while let Some(b) = pending.pop() {
        let mut retire = |neighbor: u32, remaining: &mut [usize]| {
            let i = to_idx(neighbor);
            if i != 0 && !at(&cold, i, true) {
                if let Some(count) = remaining.get_mut(i) {
                    *count -= 1;
                    if *count == 0 {
                        set_at(&mut cold, i, true);
                        pending.push(i);
                    }
                }
            }
        };
        for &pred in all_preds.get(b).unwrap_or(&[]) {
            retire(pred, &mut remaining_succs);
        }
        if cfg.is_reachable(u32_of(b)) {
            for &succ in cfg.succs(u32_of(b)) {
                retire(succ, &mut remaining_preds);
            }
        }
    }

    // Step 3: Build partitioned layout order: all hot blocks in original relative order
    // (entry block `0` always first), followed by all cold blocks in original relative order.
    // If that order is not dominator-respecting (every reachable non-entry block must have at
    // least one reachable predecessor placed strictly earlier), fall back to hot-first DFS RPO
    // so downstream linear-interval register allocation and back-edge analyses remain sound.
    let mut order = super::scratch_vec(blocks, wave_alloc);
    for b in 0..blocks {
        if !at(&cold, b, false) {
            order.push(b);
        }
    }
    let mut cold_count = 0u32;
    for b in 0..blocks {
        if at(&cold, b, false) {
            order.push(b);
            cold_count += 1;
        }
    }
    if !is_order_dominator_valid(&cfg, &order, alloc) {
        order = compute_hot_first_rpo(&cfg, &cold, wave_alloc);
    }
    let mut new_block = super::scratch_filled(blocks, NONE, wave_alloc);
    let mut new_inst = super::scratch_filled(len, NONE, wave_alloc);
    let mut next_inst = 0u32;
    let mut blocks_sunk = 0u32;
    let mut any_change = false;
    for (new_b, &old_b) in order.iter().enumerate() {
        set_at(&mut new_block, old_b, u32_of(new_b));
        if new_b != old_b {
            any_change = true;
        }
        let old_cold = at(&cold, old_b, false);
        let old_blk = Block(u32_of(old_b));
        if old_cold && new_b > old_b {
            blocks_sunk += 1;
        }
        if old_cold && view.block_kind(old_blk) == BlockKind::Normal {
            any_change = true;
        }
        for inst in view.block(old_blk) {
            set_at(&mut new_inst, inst, next_inst);
            next_inst += 1;
        }
    }

    let stats = ColdSplitStats {
        cold_blocks_identified: cold_count,
        blocks_sunk,
    };

    if !any_change {
        return Ok(ColdSplitOutput {
            func: view.to_func_in(alloc),
            stats,
        });
    }

    // Step 4: Emit reordered blocks with remapped value and block indices.
    let mut func = view.to_func_in(alloc);
    func.ops.clear();
    func.flags.clear();
    func.tys.clear();
    func.data.clear();
    func.extra.clear();
    func.attrs.clear();
    func.locs.clear();
    func.block_starts.clear();
    func.block_kinds.clear();

    for &old_b in order.iter() {
        func.block_starts.push(u32_of(func.ops.len()));
        let old_blk = Block(u32_of(old_b));
        let old_kind = view.block_kind(old_blk);
        let kind = if at(&cold, old_b, false) && old_kind == BlockKind::Normal {
            BlockKind::Cold
        } else {
            old_kind
        };
        func.block_kinds.push(kind.to_byte());
        for inst in view.block(old_blk) {
            copy_remapped_checked(&view, inst, &new_inst, Some(&new_block), &mut func)?;
        }
    }

    if u32::try_from(func.ops.len()).is_err() || u32::try_from(func.extra.len()).is_err() {
        return Err(SimplifyError::Refused { inst: 0, what: "an output past LIR's columns" });
    }
    crate::verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    Ok(ColdSplitOutput { func, stats })
}

/// Checks whether `order` (a permutation of `0..blocks` with `order[0] == 0`) is dominator-ordered:
/// every reachable block `b != 0` has at least one reachable predecessor placed strictly earlier
/// in `order`, and every reachable block precedes any unreachable block.
///
/// Proof: if `u` strictly dominates reachable `v` with `pos[v] < pos[u]`, let `w` be the block
/// strictly dominated by `u` with minimum `pos[w]`; its reachable predecessor `p` with
/// `pos[p] < pos[w]` must also be dominated by `u` (and `p != u` since `pos[p] < pos[w] < pos[u]`),
/// contradicting minimality of `w`.
fn is_order_dominator_valid<A: Allocator + Copy>(
    cfg: &CfgAnalysis<A>,
    order: &[usize],
    alloc: A,
) -> bool {
    let blocks = cfg.blocks;
    if blocks <= 1 {
        return true;
    }
    if order.first().copied() != Some(0) || order.len() != blocks {
        return false;
    }
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let mut seen = super::scratch_filled(blocks, false, wave_alloc);
    for (p, &b) in order.iter().enumerate() {
        if at(&seen, b, true) || cfg.is_reachable(u32_of(b)) != (p < cfg.rpo.len()) {
            return false;
        }
        if p != 0 && p < cfg.rpo.len()
            && !cfg.preds(u32_of(b)).iter().any(|&pred| at(&seen, to_idx(pred), false))
        {
            return false;
        }
        set_at(&mut seen, b, true);
    }
    true
}

/// Computes a deterministic, iterative hot-first Reverse Post-Order (RPO) over `0..blocks`.
///
/// Cold successors are explored first in post-order so they land last in RPO while strictly
/// preserving dominator-before-dominated ordering for all reachable blocks (and any unreachable
/// components appended at the tail).
fn compute_hot_first_rpo<'a, A: Allocator + Copy>(
    cfg: &CfgAnalysis<A>,
    is_cold: &[bool],
    wave_alloc: blaze_own::Alloc<'a>,
) -> crate::GuardedVec<'a, usize> {
    let blocks = cfg.blocks;
    let mut visited = super::scratch_filled(blocks, false, wave_alloc);
    let mut post = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(blocks) },
        move |v: blaze_own::cap::Vec<usize>| with alloc = wave_alloc { v.free() },
    );
    let mut stack = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(blocks) },
        move |v: blaze_own::cap::Vec<(usize, usize, bool)>| with alloc = wave_alloc { v.free() },
    );
    let mut rpo = super::scratch_vec(blocks, wave_alloc);

    for root in 0..blocks {
        if at(&visited, root, true) {
            continue;
        }
        post.clear();
        set_at(&mut visited, root, true);
        // Each frame resumes its reverse edge scan after the child finishes.
        // A pending sibling may itself be reachable through that child.
        let end = cfg.succs(u32_of(root)).len();
        with alloc = wave_alloc { stack.push((root, end, true)) };
        while let Some((b, end, cold_pass)) = stack.pop() {
            let succs = cfg.succs(u32_of(b));
            if let Some((&s, rest)) = succs.get(..end).and_then(|row| row.split_last()) {
                with alloc = wave_alloc { stack.push((b, rest.len(), cold_pass)) };
                let si = to_idx(s);
                if !at(&visited, si, true) && at(is_cold, si, false) == cold_pass {
                    set_at(&mut visited, si, true);
                    with alloc = wave_alloc { stack.push((si, cfg.succs(s).len(), true)) };
                }
            } else if cold_pass {
                with alloc = wave_alloc { stack.push((b, succs.len(), false)) };
            } else {
                with alloc = wave_alloc { post.push(b) };
            }
        }
        for &b in post.iter().rev() {
            rpo.push(b);
        }
    }
    rpo
}

/// Ensures basic blocks are in dominator-respecting order (`def_block <= use_block` for every
/// reachable block and `target <= src` for every natural loop back-edge).
///
/// Fast-paths to `Ok(None)` in O(V+E) with zero function copying when `view` is already
/// dominator-ordered; otherwise rewrites `view` into deterministic hot-first DFS RPO.
pub fn reorder_blocks_rpo<A: Allocator + Copy>(
    view: View<'_>,
    alloc: A,
) -> Result<Option<RpoOrderOutput<A>>, SimplifyError> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let blocks = view.blocks();
    let len = view.len();
    if blocks <= 1 {
        return Ok(None);
    }

    let cfg = CfgAnalysis::build(&view, alloc);
    let mut is_cold = super::scratch_filled(blocks, false, wave_alloc);
    let mut identity = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(blocks) },
        move |v: blaze_own::cap::Vec<usize>| with alloc = wave_alloc { v.free() },
    );
    for b in 0..blocks {
        with alloc = wave_alloc { identity.push(b) };
        let blk = Block(u32_of(b));
        if b > 0 && view.block_kind(blk) != BlockKind::Normal {
            set_at(&mut is_cold, b, true);
        }
    }

    if is_order_dominator_valid(&cfg, &identity, alloc) {
        return Ok(None);
    }

    let order = compute_hot_first_rpo(&cfg, &is_cold, wave_alloc);
    let mut new_block = super::scratch_filled(blocks, NONE, wave_alloc);
    let mut new_inst = super::scratch_filled(len, NONE, wave_alloc);
    let mut next_inst = 0u32;
    for (new_b, &old_b) in order.iter().enumerate() {
        set_at(&mut new_block, old_b, u32_of(new_b));
        for inst in view.block(Block(u32_of(old_b))) {
            set_at(&mut new_inst, inst, next_inst);
            next_inst += 1;
        }
    }

    let mut func = view.to_func_in(alloc);
    func.ops.clear();
    func.flags.clear();
    func.tys.clear();
    func.data.clear();
    func.extra.clear();
    func.attrs.clear();
    func.locs.clear();
    func.block_starts.clear();
    func.block_kinds.clear();

    for &old_b in order.iter() {
        func.block_starts.push(u32_of(func.ops.len()));
        let old_blk = Block(u32_of(old_b));
        func.block_kinds.push(view.block_kind(old_blk).to_byte());
        for inst in view.block(old_blk) {
            copy_remapped_checked(&view, inst, &new_inst, Some(&new_block), &mut func)?;
        }
    }

    if u32::try_from(func.ops.len()).is_err() || u32::try_from(func.extra.len()).is_err() {
        return Err(SimplifyError::Refused { inst: 0, what: "an output past LIR's columns" });
    }
    crate::verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    let old_inst_of_new = {
        let out_arena = blaze_own::Erased::new(func.allocator());
        let mut old_inst_of_new = crate::scratch_vec(len, out_arena.handle());
        for &old_b in order.iter() {
            for inst in view.block(Block(u32_of(old_b))) {
                old_inst_of_new.push(inst);
            }
        }
        old_inst_of_new.into_inner()
    };
    Ok(Some(RpoOrderOutput { func, old_inst_of_new }))
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;

    use super::{
        Block, BlockKind, CfgAnalysis, Flags, Op, View, compute_hot_first_rpo, is_order_dominator_valid,
        partition_cold_blocks, reorder_blocks_rpo,
    };
    use crate::{
        tests::{must_ok, must_ok_msg},
        IntCond, Ty, verify,
        body::{Bodies, BodyId},
        builder::{Builder, Full, Param, Variadic},
        eval::{self, Outcome, Trap, Val},
        func::{Conv, RefId, RefKind},
    };

    struct PanicBody<'a> {
        panic_ref: RefId,
        panic_view: View<'a>,
    }

    impl Bodies for PanicBody<'_> {
        fn callee(&self, _from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
            if reference == self.panic_ref {
                Some((BodyId([1; 32]), self.panic_view))
            } else {
                None
            }
        }
    }

    #[test]
    fn partition_cold_blocks_sinks_panic_and_trap_out_of_hot_loop() {
        // Callee `cold_panic(i64) -> ()` that returns cleanly so `cold_trap`'s `trap(1)` runs.
        let mut pb = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let panic_sig = pb.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[]);
        pb.set_signature(panic_sig);
        let p_entry = pb.create_block(BlockKind::Normal);
        pb.begin(p_entry);
        let _code = pb.param(Ty::I64);
        pb.ret(&[]);
        let panic_fn = must_ok(pb.finish_checked());

        // Hot loop with inline cold `if i == fail_at { call cold_panic(i); trap(1); }` blocks
        // laid out right in the middle of the loop:
        //   0: entry -> loop_hdr(0, 0)
        //   1: loop_hdr(i, acc) -> br (i == n) ? exit(acc) : body
        //   2: body -> br (i == fail_at) ? cold_panic(i) : latch
        //   3: cold_panic(bad_i) -> call cold_panic_ref(bad_i); jump cold_trap
        //   4: cold_trap -> trap(1)
        //   5: latch -> jump loop_hdr(i + 1, acc + i)
        //   6: exit(res) -> return res
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let call_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[]);
        let cold_panic_ref = b.reference(RefKind::Func, 0);

        let [entry, loop_hdr, body, cold_panic, cold_trap, latch, exit] =
            [(); 7].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let n = b.param(Ty::I64);
        let fail_at = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        b.jump((loop_hdr, &[zero, zero]));

        b.begin(loop_hdr);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let done = b.icmp(IntCond::Eq, i, n);
        b.br(Flags::NONE, done, (exit, &[acc]), (body, &[]));

        b.begin(body);
        let is_err = b.icmp(IntCond::Eq, i, fail_at);
        b.br(Flags::NONE, is_err, (cold_panic, &[i]), (latch, &[]));

        b.begin(cold_panic);
        let bad_i = b.param(Ty::I64);
        let _ = b.call(Flags::NONE, cold_panic_ref, call_sig, &[bad_i]);
        b.jump((cold_trap, &[]));

        b.begin(cold_trap);
        b.trap(1);

        b.begin(latch);
        let i2 = b.binary(Op::Add, Flags::NONE, i, one);
        let acc2 = b.binary(Op::Add, Flags::NONE, acc, i);
        b.jump((loop_hdr, &[i2, acc2]));

        b.begin(exit);
        let res = b.param(Ty::I64);
        b.ret(&[res]);

        let func = must_ok(b.finish_checked());

        let split = must_ok(partition_cold_blocks(func.view(), |r| r == cold_panic_ref.0, TestHeap));
        assert_eq!(split.stats.cold_blocks_identified, 2);
        assert_eq!(split.stats.blocks_sunk, 2);
        assert_eq!(split.func.view().blocks(), 7);
        for b in 0..5 {
            assert_eq!(split.func.view().block_kind(Block(b)), BlockKind::Normal);
        }
        assert_eq!(split.func.view().block_kind(Block(5)), BlockKind::Cold);
        assert_eq!(split.func.view().block_kind(Block(6)), BlockKind::Cold);

        let bodies = PanicBody { panic_ref: cold_panic_ref, panic_view: panic_fn.view() };
        let root = BodyId([0; 32]);

        // Hot path: never triggers the cold error branch.
        for &(limit, fail) in &[(0u128, 99u128), (1, 99), (10, 99), (25, 100)] {
            let orig = must_ok(eval::run_calls_in(func.view(), root, &[Val::Int(limit), Val::Int(fail)], 50_000, &bodies, TestHeap));
            let part = must_ok(eval::run_calls_in(split.func.view(), root, &[Val::Int(limit), Val::Int(fail)], 50_000, &bodies, TestHeap));
            assert_eq!(orig, part, "hot path mismatch at limit={limit}");
            let expected = limit * limit.saturating_sub(1) / 2;
            assert!(matches!(part, Outcome::Returned(ref v) if v.as_slice() == [Val::Int(expected)]));
        }

        // Cold path: hits `cold_panic` -> `cold_trap` -> `Trap::Code(1)`.
        for &(limit, fail) in &[(10u128, 0u128), (10, 4), (10, 9)] {
            let orig = must_ok(eval::run_calls_in(func.view(), root, &[Val::Int(limit), Val::Int(fail)], 50_000, &bodies, TestHeap));
            let part = must_ok(eval::run_calls_in(split.func.view(), root, &[Val::Int(limit), Val::Int(fail)], 50_000, &bodies, TestHeap));
            assert_eq!(orig, part, "cold path mismatch at fail={fail}");
            assert!(matches!(part, Outcome::Trapped(Trap::Code(1))));
        }
    }

    #[test]
    fn partition_cold_blocks_propagates_expect_false_and_invoke_cleanup() {
        // Exercises:
        // - `Flags::EXPECT_FALSE` on a `Br` (sole-pred `then` block becomes cold + forward-propagates)
        // - `Op::Invoke` with `BlockKind::Cleanup` landing pad remapped cleanly
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I1)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let callee_sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
        let callee_ref = b.reference(RefKind::Func, 0);

        let entry = b.create_block(BlockKind::Normal);
        let unlikely_head = b.create_block(BlockKind::Normal);
        let unlikely_tail = b.create_block(BlockKind::Normal);
        let cleanup = b.create_block(BlockKind::Cleanup);
        let hot_invoke = b.create_block(BlockKind::Normal);
        let hot_done = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let cond = b.param(Ty::I1);
        b.br(Flags::EXPECT_FALSE, cond, (unlikely_head, &[]), (hot_invoke, &[]));

        b.begin(unlikely_head);
        b.jump((unlikely_tail, &[]));

        b.begin(unlikely_tail);
        let k99 = b.iconst(Ty::I64, 99);
        b.ret(&[k99]);

        b.begin(cleanup);
        let exc = b.param(Ty::PTR);
        b.resume(exc);

        b.begin(hot_invoke);
        let rv = b.invoke(Flags::NONE, callee_ref, callee_sig, &[], hot_done, cleanup);

        b.begin(hot_done);
        b.ret(&[rv]);

        let func = must_ok(b.finish_checked());

        let split = must_ok(partition_cold_blocks(func.view(), |_| false, TestHeap));
        // `unlikely_head`, `unlikely_tail` (forward-propagated), and `cleanup` are all cold and sunk!
        assert_eq!(split.stats.cold_blocks_identified, 3);
        assert_eq!(split.stats.blocks_sunk, 3);
        assert_eq!(split.func.view().blocks(), 6);
        for b in 0..3 {
            assert_eq!(split.func.view().block_kind(Block(b)), BlockKind::Normal);
        }
        for b in 3..5 {
            assert_eq!(split.func.view().block_kind(Block(b)), BlockKind::Cold);
        }
        assert_eq!(split.func.view().block_kind(Block(5)), BlockKind::Cleanup);
    }

    #[test]
    fn partition_cold_blocks_backward_propagates_from_trap_and_unreachable() {
        // `err_dispatch` has no `Trap`/`Unreachable` or cold callee itself, but BOTH of its
        // successors (`trap_a` and `unreach_b`) are cold, so backward propagation marks it cold
        // and sinks all three past `hot_ret`.
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I1), Param::of(Ty::I1)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);

        let [entry, err_dispatch, trap_a, unreach_b, hot_ret] =
            [(); 5].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let is_err = b.param(Ty::I1);
        let kind = b.param(Ty::I1);
        b.br(Flags::NONE, is_err, (err_dispatch, &[]), (hot_ret, &[]));

        b.begin(err_dispatch);
        b.br(Flags::NONE, kind, (trap_a, &[]), (unreach_b, &[]));

        b.begin(trap_a);
        b.trap(7);

        b.begin(unreach_b);
        b.unreachable();

        b.begin(hot_ret);
        let ok = b.iconst(Ty::I64, 42);
        b.ret(&[ok]);

        let func = must_ok(b.finish_checked());
        let split = must_ok(partition_cold_blocks(func.view(), |_| false, TestHeap));

        assert_eq!(split.stats.cold_blocks_identified, 3);
        assert_eq!(split.stats.blocks_sunk, 3);
        assert_eq!(split.func.view().blocks(), 5);
        for b in 0..2 {
            assert_eq!(split.func.view().block_kind(Block(b)), BlockKind::Normal);
        }
        for b in 2..5 {
            assert_eq!(split.func.view().block_kind(Block(b)), BlockKind::Cold);
        }

        let orig = must_ok(eval::run_in(func.view(), &[Val::Int(0), Val::Int(0)], 10_000, TestHeap));
        let part = must_ok(eval::run_in(split.func.view(), &[Val::Int(0), Val::Int(0)], 10_000, TestHeap));
        assert_eq!(orig, part);
        assert!(matches!(part, Outcome::Returned(ref v) if v.as_slice() == [Val::Int(42)]));

        let orig_t = must_ok(eval::run_in(func.view(), &[Val::Int(1), Val::Int(1)], 10_000, TestHeap));
        let part_t = must_ok(eval::run_in(split.func.view(), &[Val::Int(1), Val::Int(1)], 10_000, TestHeap));
        assert_eq!(orig_t, part_t);
        assert!(matches!(part_t, Outcome::Trapped(Trap::Code(7))));
    }

    #[test]
    fn rpo_descends_through_pending_siblings_and_places_dead_blocks_last() {
        // Entry has edges to 2 and 3. The edge 3 -> 2 forces 3 before 2 in RPO.
        let cfg = CfgAnalysis::build_from_edges(4, 0, |b, emit| {
            if b == 0 {
                emit(2);
                emit(3);
            } else if b == 3 {
                emit(2);
            }
        }, TestHeap);
        assert!(!is_order_dominator_valid(&cfg, &[0, 1, 2, 3], TestHeap));
        let scratch = blaze_own::Erased::new(TestHeap);
        let order = compute_hot_first_rpo(&cfg, &[false; 4], scratch.handle());
        assert_eq!(order.as_slice(), &[0, 3, 2, 1]);
        assert!(is_order_dominator_valid(&cfg, &order, TestHeap));
    }

    #[test]
    fn reorder_blocks_rpo_canonicalizes_inverted_loop_and_fast_paths_valid_cfg() {
        // Non-RPO CFG produced when jump-threading folds a loop entry directly into the body:
        //   block0 -> block2(0)
        //   block1 (latch, BEFORE header!): cmp(v7 < 4) ? block2(v7) : block4
        //   block2 (header, AFTER latch!):  param v5; uadd_overflow(v5, 1) -> v7; br ovf ? block3 : block1
        //   block3: trap 1
        //   block4: ret v5
        let src = "\
func ptr64 sig s0 attrs [] features \"\"
type t0 = {i64, i1}
sig s0 = c () -> (i64)
block0 normal:
  v0 = iconst i64 0
  v1 = iconst i64 4
  v2 = iconst i64 1
  jump block2(v0)
block1 normal:
  v4 = icmp i1 ult, v8, v1
  br v4, block2(v8), block4()
block2 normal:
  v6 = param i64
  v7 = uadd_overflow t0 v6, v2
  v8 = project i64 v7, 0
  v9 = project i1 v7, 1
  br v9, block3(), block1()
block3 normal:
  trap 1
block4 normal:
  return (v6)
";
        let func = must_ok_msg(crate::parse::parse_in(src, TestHeap), "parses non-RPO LIR");
        must_ok_msg(verify(func.view()), "valid SSA CFG despite non-RPO block order");
        assert!(matches!(
            must_ok(eval::run_in(func.view(), &[], 10_000, TestHeap)),
            Outcome::Returned(ref v) if v.as_slice() == [Val::Int(3)]
        ));

        let Some(reordered) = must_ok_msg(reorder_blocks_rpo(func.view(), TestHeap), "reorder succeeds") else {
            panic!("non-RPO CFG must be reordered");
        };
        assert!(matches!(
            must_ok(eval::run_in(reordered.func().view(), &[], 10_000, TestHeap)),
            Outcome::Returned(ref v) if v.as_slice() == [Val::Int(3)]
        ));
        // Once canonicalized into RPO, a second call fast-paths to `Ok(None)`.
        assert!(
            must_ok(reorder_blocks_rpo(reordered.func().view(), TestHeap)).is_none(),
            "already dominator-ordered CFG must fast-path to Ok(None)"
        );
        // Also verify `partition_cold_blocks` on the non-RPO input produces dominator-ordered output.
        let split = must_ok(partition_cold_blocks(func.view(), |_| false, TestHeap));
        assert!(
            must_ok(reorder_blocks_rpo(split.func.view(), TestHeap)).is_none(),
            "partition_cold_blocks must preserve dominator-first block order"
        );
        assert!(matches!(
            must_ok(eval::run_in(split.func.view(), &[], 10_000, TestHeap)),
            Outcome::Returned(ref v) if v.as_slice() == [Val::Int(3)]
        ));
    }
}
