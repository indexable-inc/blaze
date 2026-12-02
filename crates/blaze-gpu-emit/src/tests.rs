//! Comprehensive test suite and `blaze-sim` differential DSTs for `blaze-gpu-emit`:
//! - `blaze-sim` differential CFG structurizer DST (256 randomized reducible CFGs: diamonds,
//!   nested loops, multi-level breaks, switches, early returns, parallel block-param copies),
//!   proving exact block-trace + return-value equivalence against `blaze_lir::eval` and direct
//!   CFG tracing, WITH planted-bug controls (`WrongBreakDepth`, `DropLoopLatch`) proven to trip
//!   the oracle (Rule 43).
//! - Irreducible CFG loud refusal naming block + retreating predecessor (Rule 3).
//! - Zero-stored-allocator leak proofs via `blaze_own::testing::Counting::assert_empty()` on
//!   structurization, Metal 4 / MSL 4.1, SPIR-V 1.6 (+ validator), and WGSL emission.
//! - End-to-end Vertex, Fragment (`GpuDeriv` + `TexSample` + `GpuDiscard`), Compute
//!   (`WorkgroupShared` + `GpuBarrier` + `SubgroupOp` + loops), and Ray-Query (`TLAS` + `RayQuery`)
//!   emission to Metal 4 / MSL 4.1, SPIR-V 1.6 (validated structurally + dominance), and WGSL.
//! - On macOS (when the Metal 4 Toolchain cryptex is accessible), live syntax + type verification
//!   of generated MSL 4.1 via `metal -std=metal4.1`.

use std::vec::Vec as StdVec;

use blaze_fixed::planted::{NoPlant, Plant, Planted};
use blaze_lir::{
    AddrSpace, Block, BlockKind, Builder, Flags, Func, GpuBuiltinKind, GpuDerivKind, IntCond, Op,
    RayQueryKind, Scalar, SubgroupKind, TexSampleKind, Ty, View,
    builder::{Full, MemAttrs, Param, Variadic},
    eval::{self, Outcome, Val},
    flags::Ordering,
    func::{Conv, FnAttrs, SlotKind},
    gpu_barrier, verify_in,
};
use blaze_own::{
    BrandedAlloc,
    testing::{Counting, TestHeap},
    with_brand,
};
use blaze_sim::{Broke, Config, Tape};

use crate::{
    EmitError, MslOpts, SPIRV_MAGIC, SPIRV_VERSION_1_6, SpirvOpts, SpirvValidationError, Stmt,
    StmtId, StructurizeError, StructurizePlant, StructuredCfg, WgslOpts, emit_msl, emit_spirv,
    emit_wgsl, structurize, structurize_planted, validate_spirv,
};

// =================================================================================================
// 1. Differential Reference CFG Tracer & Structured AST Evaluator (for `blaze-sim` DST).
// =================================================================================================

#[derive(Clone, PartialEq, Eq, Debug)]
struct TraceResult {
    blocks: StdVec<u32>,
    ret: i32,
}

fn eval_inst_i32(view: View<'_>, inst: usize, vals: &mut [i32]) {
    let op = view.op(inst);
    let mut o = view.operands(inst);
    let res = match op {
        Op::Param => return,
        Op::Iconst => o.imm() as i32,
        Op::Add => vals[o.value().index()].wrapping_add(vals[o.value().index()]),
        Op::Sub => vals[o.value().index()].wrapping_sub(vals[o.value().index()]),
        Op::Mul => vals[o.value().index()].wrapping_mul(vals[o.value().index()]),
        Op::Xor => vals[o.value().index()] ^ vals[o.value().index()],
        Op::And => vals[o.value().index()] & vals[o.value().index()],
        Op::Or => vals[o.value().index()] | vals[o.value().index()],
        Op::Icmp => {
            let cond = o.int_cond();
            let a = vals[o.value().index()];
            let b = vals[o.value().index()];
            let ok = match cond {
                IntCond::Eq => a == b,
                IntCond::Ne => a != b,
                IntCond::Slt => a < b,
                IntCond::Sle => a <= b,
                IntCond::Sgt => a > b,
                IntCond::Sge => a >= b,
                IntCond::Ult => (a as u32) < (b as u32),
                IntCond::Ule => (a as u32) <= (b as u32),
                IntCond::Ugt => (a as u32) > (b as u32),
                IntCond::Uge => (a as u32) >= (b as u32),
            };
            i32::from(ok)
        }
        Op::Select => {
            let c = vals[o.value().index()];
            let t = vals[o.value().index()];
            let f = vals[o.value().index()];
            if c != 0 { t } else { f }
        }
        other => panic!("unexpected op in DST generator: {other:?}"),
    };
    vals[inst] = res;
}

/// Executes a LIR function directly block-by-block, recording the exact sequence of visited blocks
/// and the final `i32` return value.
fn trace_raw_cfg(view: View<'_>, args: &[i32], fuel: u32) -> Result<TraceResult, &'static str> {
    let mut vals = std::vec![0i32; view.len()];
    let entry_params = view.params(Block(0));
    for (p_inst, &arg) in entry_params.zip(args.iter()) {
        vals[p_inst] = arg;
    }

    let mut blocks = StdVec::new();
    let mut cur = Block(0);
    let mut steps = 0u32;

    loop {
        if steps >= fuel {
            return Err("raw cfg out of fuel");
        }
        steps += 1;
        blocks.push(cur.0);

        let range = view.block(cur);
        let params_end = view.params(cur).end;
        let term = range.end - 1;
        for inst in params_end..term {
            eval_inst_i32(view, inst, &mut vals);
        }

        let mut o = view.operands(term);
        match view.op(term) {
            Op::Jump => {
                let t = o.target();
                let copied: StdVec<i32> = t.args.iter().map(|v| vals[v.index()]).collect();
                for (p, v) in view.params(t.block).zip(copied) {
                    vals[p] = v;
                }
                cur = t.block;
            }
            Op::Br => {
                let cond = vals[o.value().index()] != 0;
                let t = o.target();
                let f = o.target();
                let chosen = if cond { t } else { f };
                let copied: StdVec<i32> = chosen.args.iter().map(|v| vals[v.index()]).collect();
                for (p, v) in view.params(chosen.block).zip(copied) {
                    vals[p] = v;
                }
                cur = chosen.block;
            }
            Op::Switch => {
                let scr_val = o.value();
                let scr = vals[scr_val.index()] as u32 as u128;
                let def = o.target();
                let cases = o.cases(scr_val);
                let mut chosen = def;
                for (val_words, t) in cases {
                    let mut val = 0u128;
                    for (wi, &w) in val_words.iter().take(4).enumerate() {
                        val |= u128::from(w) << (32 * wi);
                    }
                    if val == scr {
                        chosen = t;
                        break;
                    }
                }
                let copied: StdVec<i32> = chosen.args.iter().map(|v| vals[v.index()]).collect();
                for (p, v) in view.params(chosen.block).zip(copied) {
                    vals[p] = v;
                }
                cur = chosen.block;
            }
            Op::Return => {
                let rets = o.values();
                let ret = rets.iter().next().map(|v| vals[v.index()]).unwrap_or(0);
                return Ok(TraceResult { blocks, ret });
            }
            _ => return Err("unexpected terminator"),
        }
    }
}

/// Control-flow signal returned by the structured AST interpreter.
#[derive(Clone, Copy, Debug)]
enum Flow {
    Normal,
    Jump { kind: crate::JumpKind, remaining_depth: u32 },
    Return(i32),
}

fn eval_structured_stmt(
    view: View<'_>,
    cfg: &StructuredCfg<'_>,
    id: StmtId,
    vals: &mut [i32],
    blocks: &mut StdVec<u32>,
    fuel: &mut u32,
) -> Result<Flow, &'static str> {
    if *fuel == 0 {
        return Err("structured ast out of fuel");
    }
    *fuel -= 1;

    match cfg.stmt(id) {
        Stmt::Nop => Ok(Flow::Normal),
        Stmt::Seq(range) => {
            for &child in cfg.seq(range) {
                match eval_structured_stmt(view, cfg, child, vals, blocks, fuel)? {
                    Flow::Normal => {}
                    other => return Ok(other),
                }
            }
            Ok(Flow::Normal)
        }
        Stmt::BasicBlock(block) => {
            blocks.push(block.0);
            let range = view.block(block);
            let params_end = view.params(block).end;
            let term = range.end - 1;
            for inst in params_end..term {
                eval_inst_i32(view, inst, vals);
            }
            Ok(Flow::Normal)
        }
        Stmt::AssignParams(range) => {
            let moves = cfg.edge_moves(range);
            let tmp: StdVec<i32> = moves.iter().map(|m| vals[m.arg.index()]).collect();
            for (m, v) in moves.iter().zip(tmp) {
                vals[m.param.index()] = v;
            }
            Ok(Flow::Normal)
        }
        Stmt::Block { body, after, .. } => match eval_structured_stmt(view, cfg, body, vals, blocks, fuel)? {
            Flow::Normal => eval_structured_stmt(view, cfg, after, vals, blocks, fuel),
            Flow::Jump { kind: crate::JumpKind::Break, remaining_depth: 0 } => {
                eval_structured_stmt(view, cfg, after, vals, blocks, fuel)
            }
            Flow::Jump { kind, remaining_depth } => {
                if remaining_depth == 0 {
                    return Err("continue targeted Block scope");
                }
                Ok(Flow::Jump { kind, remaining_depth: remaining_depth - 1 })
            }
            Flow::Return(v) => Ok(Flow::Return(v)),
        },
        Stmt::Loop { body, .. } => loop {
            match eval_structured_stmt(view, cfg, body, vals, blocks, fuel)? {
                Flow::Normal => return Ok(Flow::Normal),
                Flow::Jump { kind: crate::JumpKind::Continue, remaining_depth: 0 } => continue,
                Flow::Jump { kind, remaining_depth } => {
                    if remaining_depth == 0 {
                        return Err("break targeted Loop scope");
                    }
                    return Ok(Flow::Jump { kind, remaining_depth: remaining_depth - 1 });
                }
                Flow::Return(v) => return Ok(Flow::Return(v)),
            }
        },
        Stmt::If { cond, then_body, else_body } => {
            let chosen = if vals[cond.index()] != 0 { then_body } else { else_body };
            eval_structured_stmt(view, cfg, chosen, vals, blocks, fuel)
        }
        Stmt::Switch { scrutinee, arms, default_body } => {
            let scr = vals[scrutinee.index()] as u32 as u128;
            for arm in cfg.arms(arms) {
                if arm.value == scr {
                    return eval_structured_stmt(view, cfg, arm.body, vals, blocks, fuel);
                }
            }
            eval_structured_stmt(view, cfg, default_body, vals, blocks, fuel)
        }
        Stmt::Jump { kind, depth, moves, .. } => {
            let mv = cfg.edge_moves(moves);
            let tmp: StdVec<i32> = mv.iter().map(|m| vals[m.arg.index()]).collect();
            for (m, v) in mv.iter().zip(tmp) {
                vals[m.param.index()] = v;
            }
            Ok(Flow::Jump { kind, remaining_depth: depth })
        }
        Stmt::Return(range) => {
            let ret = cfg.returns(range).first().map(|v| vals[v.index()]).unwrap_or(0);
            Ok(Flow::Return(ret))
        }
        Stmt::Discard | Stmt::Trap(_) | Stmt::Unreachable => Err("unexpected non-return exit"),
    }
}

fn trace_structured_ast(
    view: View<'_>,
    cfg: &StructuredCfg<'_>,
    args: &[i32],
    mut fuel: u32,
) -> Result<TraceResult, &'static str> {
    let mut vals = std::vec![0i32; view.len()];
    let entry_params = view.params(Block(0));
    for (p_inst, &arg) in entry_params.zip(args.iter()) {
        vals[p_inst] = arg;
    }
    let mut blocks = StdVec::new();
    match eval_structured_stmt(view, cfg, cfg.root, &mut vals, &mut blocks, &mut fuel)? {
        Flow::Return(ret) => Ok(TraceResult { blocks, ret }),
        Flow::Normal => Err("structured AST fell off end without returning"),
        Flow::Jump { .. } => Err("structured AST escaped root scope"),
    }
}

/// Generates a rich random reducible LIR function from `tape`:
/// exercises multi-level breaks (outer + inner merge blocks), nested loops with parallel
/// phi-swapping block parameters, multi-way `Switch`, early returns, and arbitrary branch-choice
/// combinations!
fn gen_random_reducible_cfg(tape: &Tape) -> (Func<TestHeap>, [i32; 3]) {
    let shape = tape.range(0..4, "cfg_shape");
    let seed_a = tape.range(0..64, "arg_a") as i32;
    let seed_b = tape.range(0..16, "arg_b") as i32;
    let seed_c = tape.range(1..6, "arg_c") as i32; // bounded loop trip count

    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I32), Param::of(Ty::I32), Param::of(Ty::I32)],
        &[Param::of(Ty::I32)],
    );
    b.set_signature(sig);

    match shape {
        // Shape 0: Multi-level forward merge cascade (`m0`, `m1`, `m2`) with skipping edges
        // (`b0` can skip directly to `m1` or `m2`, exercising `depth = 0, 1, 2` breaks!)
        0 => {
            let b0 = b.create_block(BlockKind::Normal);
            let b_left = b.create_block(BlockKind::Normal);
            let b_right = b.create_block(BlockKind::Normal);
            let b_m0 = b.create_block(BlockKind::Normal);
            let b_m1 = b.create_block(BlockKind::Normal);
            let b_m2 = b.create_block(BlockKind::Normal);

            b.begin(b0);
            let a = b.param(Ty::I32);
            let x = b.param(Ty::I32);
            let _c = b.param(Ty::I32);
            let m1_mask = b.iconst(Ty::I32, 1);
            let bit0 = b.binary(Op::And, Flags::NONE, a, m1_mask);
            let zero = b.iconst(Ty::I32, 0);
            let c0 = b.icmp(IntCond::Ne, bit0, zero);
            b.br(Flags::NONE, c0, (b_left, &[]), (b_right, &[]));

            b.begin(b_left);
            let m2 = b.iconst(Ty::I32, 2);
            let bit1 = b.binary(Op::And, Flags::NONE, a, m2);
            let c1 = b.icmp(IntCond::Ne, bit1, zero);
            let k11 = b.iconst(Ty::I32, 11);
            let v_l = b.binary(Op::Add, Flags::NONE, x, k11);
            // True -> m0, False -> skip straight to m2 (multi-level break!)
            b.br(Flags::NONE, c1, (b_m0, &[v_l]), (b_m2, &[v_l]));

            b.begin(b_right);
            let m4 = b.iconst(Ty::I32, 4);
            let bit2 = b.binary(Op::And, Flags::NONE, a, m4);
            let c2 = b.icmp(IntCond::Ne, bit2, zero);
            let k23 = b.iconst(Ty::I32, 23);
            let v_r = b.binary(Op::Add, Flags::NONE, x, k23);
            // True -> m0, False -> skip to m1 (multi-level break!)
            b.br(Flags::NONE, c2, (b_m0, &[v_r]), (b_m1, &[v_r]));

            b.begin(b_m0);
            let p0 = b.param(Ty::I32);
            let k7 = b.iconst(Ty::I32, 7);
            let v0 = b.binary(Op::Mul, Flags::NONE, p0, k7);
            let m8 = b.iconst(Ty::I32, 8);
            let bit3 = b.binary(Op::And, Flags::NONE, a, m8);
            let c3 = b.icmp(IntCond::Ne, bit3, zero);
            b.br(Flags::NONE, c3, (b_m1, &[v0]), (b_m2, &[v0]));

            b.begin(b_m1);
            let p1 = b.param(Ty::I32);
            let k3 = b.iconst(Ty::I32, 3);
            let v1 = b.binary(Op::Xor, Flags::NONE, p1, k3);
            b.jump((b_m2, &[v1]));

            b.begin(b_m2);
            let p2 = b.param(Ty::I32);
            b.ret(&[p2]);
        }

        // Shape 1: Nested loops with parallel-copy phi swap `(acc, prev) = (prev + i, acc)`,
        // in-loop merge block, and multi-level break to outer exit!
        1 => {
            let b_entry = b.create_block(BlockKind::Normal);
            let b_outer = b.create_block(BlockKind::Normal);
            let b_inner = b.create_block(BlockKind::Normal);
            let b_inner_even = b.create_block(BlockKind::Normal);
            let b_inner_odd = b.create_block(BlockKind::Normal);
            let b_inner_merge = b.create_block(BlockKind::Normal);
            let b_outer_latch = b.create_block(BlockKind::Normal);
            let b_exit = b.create_block(BlockKind::Normal);

            let early_thresh = tape.range(10..80, "early_thresh") as u128;

            b.begin(b_entry);
            let a = b.param(Ty::I32);
            let x = b.param(Ty::I32);
            let n = b.param(Ty::I32);
            let zero = b.iconst(Ty::I32, 0);
            let one = b.iconst(Ty::I32, 1);
            let thresh = b.iconst(Ty::I32, early_thresh);
            b.jump((b_outer, &[zero, a, x]));

            // Outer loop: params (i, acc, prev)
            b.begin(b_outer);
            let i = b.param(Ty::I32);
            let acc = b.param(Ty::I32);
            let prev = b.param(Ty::I32);
            let cond_outer = b.icmp(IntCond::Slt, i, n);
            b.br(Flags::NONE, cond_outer, (b_inner, &[zero, acc, prev]), (b_exit, &[acc]));

            // Inner loop: params (j, iacc, iprev)
            b.begin(b_inner);
            let j = b.param(Ty::I32);
            let iacc = b.param(Ty::I32);
            let iprev = b.param(Ty::I32);
            let too_big = b.icmp(IntCond::Sgt, iacc, thresh);
            // Multi-level break straight from inner loop to outer exit!
            b.br(Flags::NONE, too_big, (b_exit, &[iacc]), (b_inner_even, &[]));

            b.begin(b_inner_even);
            let sum_ij = b.binary(Op::Add, Flags::NONE, i, j);
            let bit = b.binary(Op::And, Flags::NONE, sum_ij, one);
            let is_odd = b.icmp(IntCond::Ne, bit, zero);
            let step_even = b.binary(Op::Add, Flags::NONE, iprev, sum_ij);
            b.br(Flags::NONE, is_odd, (b_inner_odd, &[]), (b_inner_merge, &[step_even, iacc]));

            b.begin(b_inner_odd);
            let k5 = b.iconst(Ty::I32, 5);
            let step_odd = b.binary(Op::Add, Flags::NONE, iacc, k5);
            b.jump((b_inner_merge, &[step_odd, iprev]));

            // In-loop merge block: feeds inner backedge OR exits to outer latch!
            b.begin(b_inner_merge);
            let m_acc = b.param(Ty::I32);
            let m_prev = b.param(Ty::I32);
            let j_next = b.binary(Op::Add, Flags::NONE, j, one);
            let keep_inner = b.icmp(IntCond::Slt, j_next, n);
            // Parallel swap on backedge: (j_next, m_prev, m_acc)!
            b.br(Flags::NONE, keep_inner, (b_inner, &[j_next, m_prev, m_acc]), (b_outer_latch, &[m_acc, m_prev]));

            b.begin(b_outer_latch);
            let l_acc = b.param(Ty::I32);
            let l_prev = b.param(Ty::I32);
            let i_next = b.binary(Op::Add, Flags::NONE, i, one);
            b.jump((b_outer, &[i_next, l_acc, l_prev]));

            b.begin(b_exit);
            let out_val = b.param(Ty::I32);
            b.ret(&[out_val]);
        }

        // Shape 2: Multi-way `Switch` inside a loop with arms breaking to different merge levels
        // + an early return arm!
        2 => {
            let b_entry = b.create_block(BlockKind::Normal);
            let b_hdr = b.create_block(BlockKind::Normal);
            let b_arm0 = b.create_block(BlockKind::Normal);
            let b_arm1 = b.create_block(BlockKind::Normal);
            let b_arm2 = b.create_block(BlockKind::Normal);
            let b_def = b.create_block(BlockKind::Normal);
            let b_latch = b.create_block(BlockKind::Normal);
            let b_done = b.create_block(BlockKind::Normal);

            b.begin(b_entry);
            let a = b.param(Ty::I32);
            let x = b.param(Ty::I32);
            let n = b.param(Ty::I32);
            let zero = b.iconst(Ty::I32, 0);
            let one = b.iconst(Ty::I32, 1);
            let three = b.iconst(Ty::I32, 3);
            b.jump((b_hdr, &[zero, x]));

            b.begin(b_hdr);
            let idx = b.param(Ty::I32);
            let acc = b.param(Ty::I32);
            let sum = b.binary(Op::Add, Flags::NONE, a, idx);
            let tag = b.binary(Op::And, Flags::NONE, sum, three);
            b.switch(tag, (b_def, &[]), &[(0, (b_arm0, &[])), (1, (b_arm1, &[])), (2, (b_arm2, &[]))]);

            b.begin(b_arm0);
            let k10 = b.iconst(Ty::I32, 10);
            let v0 = b.binary(Op::Add, Flags::NONE, acc, k10);
            b.jump((b_latch, &[v0]));

            b.begin(b_arm1);
            let k20 = b.iconst(Ty::I32, 20);
            let v1 = b.binary(Op::Xor, Flags::NONE, acc, k20);
            b.jump((b_done, &[v1])); // Break straight out of loop!

            b.begin(b_arm2);
            let k30 = b.iconst(Ty::I32, 30);
            let v2 = b.binary(Op::Add, Flags::NONE, acc, k30);
            b.ret(&[v2]); // Direct early return!

            b.begin(b_def);
            let k1 = b.iconst(Ty::I32, 1);
            let vd = b.binary(Op::Sub, Flags::NONE, acc, k1);
            b.jump((b_latch, &[vd]));

            b.begin(b_latch);
            let next_acc = b.param(Ty::I32);
            let next_idx = b.binary(Op::Add, Flags::NONE, idx, one);
            let more = b.icmp(IntCond::Slt, next_idx, n);
            b.br(Flags::NONE, more, (b_hdr, &[next_idx, next_acc]), (b_done, &[next_acc]));

            b.begin(b_done);
            let fin = b.param(Ty::I32);
            let k100 = b.iconst(Ty::I32, 100);
            let res = b.binary(Op::Add, Flags::NONE, fin, k100);
            b.ret(&[res]);
        }

        // Shape 3: Chained diamonds + loop with conditional continue vs break!
        _ => {
            let b_entry = b.create_block(BlockKind::Normal);
            let b_d1_t = b.create_block(BlockKind::Normal);
            let b_d1_f = b.create_block(BlockKind::Normal);
            let b_loop = b.create_block(BlockKind::Normal);
            let b_skip = b.create_block(BlockKind::Normal);
            let b_work = b.create_block(BlockKind::Normal);
            let b_exit = b.create_block(BlockKind::Normal);

            b.begin(b_entry);
            let a = b.param(Ty::I32);
            let x = b.param(Ty::I32);
            let n = b.param(Ty::I32);
            let zero = b.iconst(Ty::I32, 0);
            let one = b.iconst(Ty::I32, 1);
            let bit = b.binary(Op::And, Flags::NONE, a, one);
            let c = b.icmp(IntCond::Ne, bit, zero);
            b.br(Flags::NONE, c, (b_d1_t, &[]), (b_d1_f, &[]));

            b.begin(b_d1_t);
            let k2 = b.iconst(Ty::I32, 2);
            let vt = b.binary(Op::Mul, Flags::NONE, x, k2);
            b.jump((b_loop, &[zero, vt]));

            b.begin(b_d1_f);
            let k9 = b.iconst(Ty::I32, 9);
            let vf = b.binary(Op::Add, Flags::NONE, x, k9);
            b.jump((b_loop, &[zero, vf]));

            b.begin(b_loop);
            let i = b.param(Ty::I32);
            let acc = b.param(Ty::I32);
            let done_c = b.icmp(IntCond::Sge, i, n);
            b.br(Flags::NONE, done_c, (b_exit, &[acc]), (b_skip, &[]));

            b.begin(b_skip);
            let i1 = b.binary(Op::Add, Flags::NONE, i, one);
            let ibit = b.binary(Op::And, Flags::NONE, i, one);
            let is_even = b.icmp(IntCond::Eq, ibit, zero);
            // Direct continue from inner branch vs fall through to work!
            b.br(Flags::NONE, is_even, (b_loop, &[i1, acc]), (b_work, &[]));

            b.begin(b_work);
            let acc2 = b.binary(Op::Add, Flags::NONE, acc, i1);
            b.jump((b_loop, &[i1, acc2]));

            b.begin(b_exit);
            let ret_v = b.param(Ty::I32);
            b.ret(&[ret_v]);
        }
    }

    let func = b.finish().expect("generated reducible CFG builds cleanly");
    (func, [seed_a, seed_b, seed_c])
}

fn structurizer_differential_property<P: Planted<StructurizePlant>>(
    tape: &Tape,
    plant: P,
) -> Result<(), Broke> {
    let (func, args) = gen_random_reducible_cfg(tape);
    let view = func.view();
    let verified = verify_in(view, TestHeap)
        .map_err(|e| Broke::Oracle(std::format!("generated LIR failed verify_in: {e:?}")))?;

    // 1. Reference execution via `blaze_lir::eval::run_in`.
    let eval_args = [Val::Int(args[0] as u32 as u128), Val::Int(args[1] as u32 as u128), Val::Int(args[2] as u32 as u128)];
    let lir_outcome = eval::run_in(view, &eval_args, 10_000, TestHeap)
        .map_err(|e| Broke::Oracle(std::format!("blaze_lir::eval failed: {e:?}")))?;
    let lir_eval_ret = match lir_outcome {
        Outcome::Returned(ref vs) => vs[0],
        _ => return Err(Broke::Oracle(std::format!("blaze_lir::eval did not return: {lir_outcome:?}"))),
    };

    // 2. Direct CFG block-trace execution.
    let raw_trace = trace_raw_cfg(view, &args, 10_000).map_err(|m| Broke::Oracle(std::format!("{m}")))?;
    if lir_eval_ret != Val::Int(raw_trace.ret as u32 as u128) {
        return Err(Broke::Oracle(std::format!(
            "raw tracer disagreed with blaze_lir::eval: {raw_trace:?} vs {lir_eval_ret:?}"
        )));
    }

    // 3. Structurize with a leak-counting branded allocator and evaluate structured AST!
    let counting = Counting::new(TestHeap);
    let ast_trace_res = with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let structured = structurize_planted(verified, plant, &alloc).map_err(|_| "structurize failed")?;
        let res = trace_structured_ast(view, &structured, &args, 10_000);
        structured.free(&alloc);
        res
    });
    counting.assert_empty();

    let ast_trace = ast_trace_res.map_err(|m| Broke::Oracle(std::format!("structured AST error: {m}")))?;
    if ast_trace.ret != raw_trace.ret {
        return Err(Broke::Oracle(std::format!(
            "structured AST return value differs: got {}, want {}",
            ast_trace.ret, raw_trace.ret
        )));
    }
    if ast_trace.blocks != raw_trace.blocks {
        return Err(Broke::Oracle(std::format!(
            "structured AST block trace differs: got {:?}, want {:?}",
            ast_trace.blocks, raw_trace.blocks
        )));
    }
    Ok(())
}

#[test]
fn dst_structurizer_differential_equivalence_and_planted_controls() {
    // 1. Main differential proof: 256 randomized reducible CFGs (all 4 shapes) prove exact
    //    block-trace AND return-value equivalence against `blaze_lir::eval`, with zero heap leaks!
    blaze_sim::check(Config::cases(256), |tape| structurizer_differential_property(tape, NoPlant));

    // 2. Mandatory planted-bug control #1: `WrongBreakDepth` MUST fail the oracle (Rule 43).
    blaze_sim::control(
        Config::cases(128),
        None::<StructurizePlant>,
        Some(StructurizePlant::WrongBreakDepth),
        "structured AST",
        |tape, plant| match plant {
            None => structurizer_differential_property(tape, NoPlant),
            Some(p) => structurizer_differential_property(tape, Plant(p)),
        },
    );

    // 3. Mandatory planted-bug control #2: `DropLoopLatch` MUST fail the oracle (Rule 43).
    blaze_sim::control(
        Config::cases(128),
        None::<StructurizePlant>,
        Some(StructurizePlant::DropLoopLatch),
        "structured AST",
        |tape, plant| match plant {
            None => structurizer_differential_property(tape, NoPlant),
            Some(p) => structurizer_differential_property(tape, Plant(p)),
        },
    );
}

// =================================================================================================
// 2. Irreducible CFG loud refusal + zero-leak proof (Rule 3).
// =================================================================================================

#[test]
fn irreducible_cfg_is_refused_loudly_with_zero_leaks() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::GpuKernel, Variadic::No, &[Param::of(Ty::I1)], &[]);
    b.set_signature(sig);

    let b0 = b.create_block(BlockKind::Normal);
    let b1 = b.create_block(BlockKind::Normal);
    let b2 = b.create_block(BlockKind::Normal);
    let b3 = b.create_block(BlockKind::Normal);

    b.begin(b0);
    let c = b.param(Ty::I1);
    b.br(Flags::NONE, c, (b1, &[]), (b2, &[]));

    b.begin(b1);
    b.br(Flags::NONE, c, (b2, &[]), (b3, &[]));

    b.begin(b2);
    b.br(Flags::NONE, c, (b1, &[]), (b3, &[]));

    b.begin(b3);
    b.ret(&[]);

    let func = b.finish().expect("build irreducible CFG");
    let verified = verify_in(func.view(), TestHeap).expect("verify irreducible CFG");

    let counting = Counting::new(TestHeap);
    let err = with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let res = structurize(verified, &alloc);
        match res {
            Ok(s) => {
                s.free(&alloc);
                None
            }
            Err(e) => Some(e),
        }
    });
    counting.assert_empty();

    assert!(
        matches!(err, Some(StructurizeError::IrreducibleCfg { .. })),
        "expected IrreducibleCfg error, got {err:?}"
    );
}

// =================================================================================================
// 3. End-to-End Shader Emission Tests (Vertex, Fragment, Compute, RayQuery) -> MSL 4.1, SPIR-V 1.6, WGSL
// =================================================================================================

fn maybe_metal_syntax_check(msl: &str, label: &str) {
    #[cfg(target_os = "macos")]
    {
        use std::io::Write;
        use std::path::PathBuf;
        use std::process::{Command, Stdio};

        // Locate Apple's Metal 4 Toolchain directly inside the cryptex mount instead of spawning
        // `xcrun` (which stalls on mobileassetd XPC under sandboxed `blaze test`), and pass
        // `-fno-modules` so Clang never attempts to write `.pcm` files into read-only
        // `~/.cache/clang/ModuleCache` inside the test sandbox.
        let Ok(entries) = std::fs::read_dir("/var/run/com.apple.security.cryptexd/mnt") else {
            return;
        };
        let mut metal_bin: Option<PathBuf> = None;
        for entry in entries.flatten() {
            let name = entry.file_name();
            if name.to_string_lossy().starts_with("com.apple.MobileAsset.MetalToolchain") {
                let candidate = entry.path().join("Metal.xctoolchain/usr/bin/metal");
                if candidate.is_file() {
                    metal_bin = Some(candidate);
                    break;
                }
            }
        }
        let Some(metal_bin) = metal_bin else {
            return;
        };

        let mut child = match Command::new(&metal_bin)
            .args([crate::MSL_STD_FLAG, "-fno-modules", "-x", "metal", "-c", "-", "-o", "/dev/null"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
        {
            Ok(c) => c,
            Err(_) => return,
        };
        if let Some(mut stdin) = child.stdin.take() {
            let _ = stdin.write_all(msl.as_bytes());
        }
        if let Ok(output) = child.wait_with_output() {
            assert!(
                output.status.success(),
                "metal {} failed on {label}:\n{}\n--- MSL ---\n{msl}",
                crate::MSL_STD_FLAG,
                std::string::String::from_utf8_lossy(&output.stderr)
            );
        }
    }
    #[cfg(not(target_os = "macos"))]
    {
        let _ = (msl, label);
    }
}

#[test]
fn emit_vertex_shader_to_msl_spirv_and_wgsl_zero_leaks() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let vec4_f32 = Ty::vector(Scalar::F32, 4).unwrap();
    let sig = b.sig(Conv::GpuVertex, Variadic::No, &[], &[Param::of(vec4_f32)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let vid = b.gpu_builtin(Ty::I32, GpuBuiltinKind::VertexId);
    let iid = b.gpu_builtin(Ty::I32, GpuBuiltinKind::InstanceId);
    let sum = b.binary(Op::Add, Flags::NONE, vid, iid);
    let fx = b.convert(Op::SitoFp, Flags::NONE, Ty::F32, sum);
    let pos0 = b.convert(Op::Splat, Flags::NONE, vec4_f32, fx);
    let one = b.fconst(Ty::F32, u128::from(1.0f32.to_bits()));
    let pos = b.insert(pos0, one, 3);
    b.ret(&[pos]);
    let func = b.finish().expect("build vertex shader");
    let verified = verify_in(func.view(), TestHeap).expect("verify vertex shader");

    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);

        let msl = emit_msl(verified, MslOpts::new("vs_main"), &alloc).expect("emit vertex MSL");
        assert!(msl.as_str().contains("vertex _bz_vs_out vs_main("), "{}", msl.as_str());
        assert!(msl.as_str().contains("[[vertex_id]]"), "{}", msl.as_str());
        assert!(msl.as_str().contains("[[instance_id]]"), "{}", msl.as_str());
        assert!(msl.as_str().contains("[[position]]"), "{}", msl.as_str());
        maybe_metal_syntax_check(msl.as_str(), "vertex_shader");
        msl.free(&alloc);

        let spv = emit_spirv(verified, SpirvOpts::new("vs_main"), &alloc).expect("emit vertex SPIR-V");
        assert_eq!(spv.as_words()[0], SPIRV_MAGIC);
        assert_eq!(spv.as_words()[1], SPIRV_VERSION_1_6);
        let stats = validate_spirv(spv.as_words(), &alloc).expect("vertex SPIR-V validates");
        assert_eq!(stats.function_count, 1);
        assert!(stats.block_count >= 1);
        spv.free(&alloc);

        let wgsl = emit_wgsl(verified, WgslOpts::new("vs_main"), &alloc).expect("emit vertex WGSL");
        assert!(wgsl.as_str().contains("@vertex"), "{}", wgsl.as_str());
        assert!(wgsl.as_str().contains("@builtin(vertex_index)"), "{}", wgsl.as_str());
        assert!(wgsl.as_str().contains("@builtin(position)"), "{}", wgsl.as_str());
        wgsl.free(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn emit_fragment_shader_deriv_tex_discard_to_msl_spirv_and_wgsl_zero_leaks() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let vec4_f32 = Ty::vector(Scalar::F32, 4).unwrap();
    let vec2_f32 = Ty::vector(Scalar::F32, 2).unwrap();
    let vec2_i32 = Ty::vector(Scalar::I32, 2).unwrap();
    let sig = b.sig(
        Conv::GpuFragment,
        Variadic::No,
        &[Param::of(Ty::TEX2D), Param::of(Ty::SAMPLER), Param::of(vec2_f32), Param::of(vec2_i32)],
        &[Param::of(vec4_f32)],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    let discard_bb = b.create_block(BlockKind::Normal);
    let ret_bb = b.create_block(BlockKind::Normal);

    b.begin(entry);
    let tex = b.param(Ty::TEX2D);
    let samp = b.param(Ty::SAMPLER);
    let uv = b.param(vec2_f32);
    let icoord = b.param(vec2_i32);

    let fc = b.gpu_builtin(vec4_f32, GpuBuiltinKind::FragCoord);
    let ff = b.gpu_builtin(Ty::I1, GpuBuiltinKind::FrontFacing);
    let dx = b.gpu_deriv(Flags::NONE, vec2_f32, GpuDerivKind::Dpdx, uv);
    let dy = b.gpu_deriv(Flags::NONE, vec2_f32, GpuDerivKind::DpdyFine, uv);
    let _fw = b.gpu_deriv(Flags::NONE, vec2_f32, GpuDerivKind::Fwidth, uv);
    let lod = b.fconst(Ty::F32, u128::from(0.0f32.to_bits()));

    let c_imp = b.tex_sample(vec4_f32, TexSampleKind::Implicit, tex, samp, &[uv]);
    let c_lod = b.tex_sample(vec4_f32, TexSampleKind::Lod, tex, samp, &[uv, lod]);
    let c_grad = b.tex_sample(vec4_f32, TexSampleKind::Grad, tex, samp, &[uv, dx, dy]);
    let _c_load = b.tex_sample(vec4_f32, TexSampleKind::Load, tex, samp, &[icoord]);
    let sum0 = b.binary(Op::Fadd, Flags::NONE, c_imp, c_lod);
    let sum1 = b.binary(Op::Fadd, Flags::NONE, sum0, c_grad);
    let color = b.binary(Op::Fadd, Flags::NONE, sum1, fc);

    b.br(Flags::NONE, ff, (ret_bb, &[]), (discard_bb, &[]));

    b.begin(discard_bb);
    b.gpu_discard();

    b.begin(ret_bb);
    b.ret(&[color]);

    let func = b.finish().expect("build fragment shader");
    let verified = verify_in(func.view(), TestHeap).expect("verify fragment shader");

    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);

        let msl = emit_msl(verified, MslOpts::new("fs_main"), &alloc).expect("emit fragment MSL");
        assert!(msl.as_str().contains("fragment float4 fs_main("), "{}", msl.as_str());
        assert!(msl.as_str().contains("dfdx("), "{}", msl.as_str());
        assert!(msl.as_str().contains("dfdy("), "{}", msl.as_str());
        assert!(msl.as_str().contains("fwidth("), "{}", msl.as_str());
        assert!(msl.as_str().contains(".sample("), "{}", msl.as_str());
        assert!(msl.as_str().contains("discard_fragment();"), "{}", msl.as_str());
        maybe_metal_syntax_check(msl.as_str(), "fragment_shader");
        msl.free(&alloc);

        let spv = emit_spirv(verified, SpirvOpts::new("fs_main"), &alloc).expect("emit fragment SPIR-V");
        let stats = validate_spirv(spv.as_words(), &alloc).expect("fragment SPIR-V validates");
        assert!(stats.selection_merges >= 1, "expected OpSelectionMerge in fragment SPIR-V");
        spv.free(&alloc);

        let wgsl = emit_wgsl(verified, WgslOpts::new("fs_main"), &alloc).expect("emit fragment WGSL");
        assert!(wgsl.as_str().contains("@fragment"), "{}", wgsl.as_str());
        assert!(wgsl.as_str().contains("dpdx("), "{}", wgsl.as_str());
        assert!(wgsl.as_str().contains("dpdyFine("), "{}", wgsl.as_str());
        assert!(wgsl.as_str().contains("fwidth("), "{}", wgsl.as_str());
        assert!(wgsl.as_str().contains("textureSample("), "{}", wgsl.as_str());
        assert!(wgsl.as_str().contains("discard;"), "{}", wgsl.as_str());
        wgsl.free(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn emit_compute_kernel_shared_barrier_subgroup_loop_to_msl_spirv_and_wgsl_zero_leaks() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(
        Conv::GpuKernel,
        Variadic::No,
        &[Param::of(Ty::ptr_in(AddrSpace::Global)), Param::of(Ty::ptr_in(AddrSpace::Constant))],
        &[],
    );
    b.set_signature(sig);
    b.set_attrs(FnAttrs(FnAttrs::NOUNWIND | FnAttrs::GPU_CONVERGENT));
    let shared_slot = b.slot(256, 4, SlotKind::WorkgroupShared);
    let local_slot = b.slot(16, 2, SlotKind::Temp);

    let entry = b.create_block(BlockKind::Normal);
    let loop_hdr = b.create_block(BlockKind::Normal);
    let loop_body = b.create_block(BlockKind::Normal);
    let exit_bb = b.create_block(BlockKind::Normal);

    b.begin(entry);
    let p_global = b.param(Ty::ptr_in(AddrSpace::Global));
    let p_const = b.param(Ty::ptr_in(AddrSpace::Constant));
    let p_shared = b.slot_addr_in(shared_slot, AddrSpace::Shared);
    let p_local = b.slot_addr_in(local_slot, AddrSpace::Local);

    let gid = b.gpu_builtin(Ty::vector(Scalar::I32, 4).unwrap(), GpuBuiltinKind::GlobalId);
    let lane = b.gpu_builtin(Ty::I32, GpuBuiltinKind::SubgroupLane);
    let gx = b.extract(gid, 0);
    let zero = b.iconst(Ty::I32, 0);
    let one = b.iconst(Ty::I32, 1);
    let four = b.iconst(Ty::I32, 4);

    let cval = b.load(Ty::I32, Flags::NONE, p_const, 0, MemAttrs::default());
    let init = b.binary(Op::Add, Flags::NONE, gx, cval);
    let cmp = b.icmp(IntCond::Ne, init, zero);
    let _bal = b.subgroup_op(Ty::I64, SubgroupKind::Ballot, &[cmp]);
    let shuf = b.subgroup_op(Ty::I32, SubgroupKind::Shuffle, &[init, lane]);
    let red = b.subgroup_op(Ty::I32, SubgroupKind::ReduceAdd, &[shuf]);
    let _pref = b.subgroup_op(Ty::I32, SubgroupKind::PrefixAdd, &[red]);
    let _bcast = b.subgroup_op(Ty::I32, SubgroupKind::BroadcastFirst, &[red]);
    let _elect = b.subgroup_op(Ty::I1, SubgroupKind::Elect, &[]);

    b.store(Flags::NONE, red, p_shared, 0, MemAttrs::default());
    b.store(Flags::NONE, red, p_local, 0, MemAttrs::default());
    b.gpu_barrier(
        Flags::NONE.with_ordering(Ordering::AcqRel),
        gpu_barrier::SCOPE_WORKGROUP | gpu_barrier::MEM_SHARED | gpu_barrier::MEM_GLOBAL,
    );
    let from_shared = b.load(Ty::I32, Flags::NONE, p_shared, 0, MemAttrs::default());
    b.jump((loop_hdr, &[zero, from_shared]));

    b.begin(loop_hdr);
    let i = b.param(Ty::I32);
    let acc = b.param(Ty::I32);
    let keep = b.icmp(IntCond::Slt, i, four);
    b.br(Flags::NONE, keep, (loop_body, &[]), (exit_bb, &[acc]));

    b.begin(loop_body);
    let acc2 = b.binary(Op::Add, Flags::NONE, acc, i);
    let i2 = b.binary(Op::Add, Flags::NONE, i, one);
    b.jump((loop_hdr, &[i2, acc2]));

    b.begin(exit_bb);
    let fin = b.param(Ty::I32);
    b.store(Flags::NONE, fin, p_global, 0, MemAttrs::default());
    b.ret(&[]);

    let func = b.finish().expect("build compute kernel");
    let verified = verify_in(func.view(), TestHeap).expect("verify compute kernel");

    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);

        let msl = emit_msl(verified, MslOpts::new("cs_main"), &alloc).expect("emit compute MSL");
        assert!(msl.as_str().contains("kernel void cs_main("), "{}", msl.as_str());
        assert!(msl.as_str().contains("device uchar*"), "{}", msl.as_str());
        assert!(msl.as_str().contains("constant uchar*"), "{}", msl.as_str());
        assert!(msl.as_str().contains("threadgroup uchar ss0[256];"), "{}", msl.as_str());
        assert!(msl.as_str().contains("threadgroup_barrier(mem_flags::mem_device | mem_flags::mem_threadgroup);"), "{}", msl.as_str());
        assert!(msl.as_str().contains("simd_ballot("), "{}", msl.as_str());
        assert!(msl.as_str().contains("simd_shuffle("), "{}", msl.as_str());
        assert!(msl.as_str().contains("simd_sum("), "{}", msl.as_str());
        assert!(msl.as_str().contains("simd_is_first()"), "{}", msl.as_str());
        maybe_metal_syntax_check(msl.as_str(), "compute_kernel");
        msl.free(&alloc);

        let spv = emit_spirv(verified, SpirvOpts::new("cs_main").with_workgroup_size(32, 1, 1), &alloc)
            .expect("emit compute SPIR-V");
        let stats = validate_spirv(spv.as_words(), &alloc).expect("compute SPIR-V validates");
        assert!(stats.loop_merges >= 1, "expected OpLoopMerge in compute SPIR-V");
        spv.free(&alloc);

        let wgsl = emit_wgsl(verified, WgslOpts::new("cs_main").with_workgroup_size(32, 1, 1), &alloc)
            .expect("emit compute WGSL");
        assert!(wgsl.as_str().contains("@compute @workgroup_size(32, 1, 1)"), "{}", wgsl.as_str());
        assert!(wgsl.as_str().contains("var<storage, read_write>"), "{}", wgsl.as_str());
        assert!(wgsl.as_str().contains("var<uniform>"), "{}", wgsl.as_str());
        assert!(wgsl.as_str().contains("var<workgroup> ss0:"), "{}", wgsl.as_str());
        assert!(wgsl.as_str().contains("workgroupBarrier();"), "{}", wgsl.as_str());
        assert!(wgsl.as_str().contains("subgroupAdd("), "{}", wgsl.as_str());
        wgsl.free(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn emit_ray_query_kernel_to_msl_and_spirv_and_wgsl_refusal_zero_leaks() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(
        Conv::GpuKernel,
        Variadic::No,
        &[Param::of(Ty::TLAS), Param::of(Ty::ptr_in(AddrSpace::Global))],
        &[],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let tlas = b.param(Ty::TLAS);
    let out_buf = b.param(Ty::ptr_in(AddrSpace::Global));
    let gid = b.gpu_builtin(Ty::I32, GpuBuiltinKind::GlobalId);
    let hit = b.ray_query(Ty::I1, RayQueryKind::Occluded, &[tlas, gid]);
    let dist = b.ray_query(Ty::F32, RayQueryKind::Trace, &[tlas, hit]);
    let zero_f = b.fconst(Ty::F32, u128::from(0.0f32.to_bits()));
    let out_f = b.select(Flags::NONE, hit, dist, zero_f);
    b.store(Flags::NONE, out_f, out_buf, 0, MemAttrs::default());
    b.ret(&[]);

    let func = b.finish().expect("build ray query kernel");
    let verified = verify_in(func.view(), TestHeap).expect("verify ray query kernel");

    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);

        let msl = emit_msl(verified, MslOpts::new("rq_main"), &alloc).expect("emit ray-query MSL");
        assert!(msl.as_str().contains("#include <metal_raytracing>"), "{}", msl.as_str());
        assert!(msl.as_str().contains("intersector<triangle_data, instancing>"), "{}", msl.as_str());
        assert!(msl.as_str().contains("instance_acceleration_structure"), "{}", msl.as_str());
        maybe_metal_syntax_check(msl.as_str(), "ray_query_kernel");
        msl.free(&alloc);

        let spv = emit_spirv(verified, SpirvOpts::new("rq_main"), &alloc).expect("emit ray-query SPIR-V");
        let _stats = validate_spirv(spv.as_words(), &alloc).expect("ray-query SPIR-V validates");
        spv.free(&alloc);

        // WGSL has no standard ray query: MUST refuse loudly with typed error (Rule 3).
        let wgsl_err = emit_wgsl(verified, WgslOpts::new("rq_main"), &alloc);
        assert!(matches!(wgsl_err, Err(EmitError::UnsupportedOp { op: Op::RayQuery, .. })));
        if let Ok(s) = wgsl_err {
            s.free(&alloc);
        }
    });
    counting.assert_empty();
}

#[test]
fn spirv_validator_rejects_corrupted_headers_bounds_and_merges() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);

        // 1. Bad magic.
        assert!(matches!(
            validate_spirv(&[0xdead_beef, SPIRV_VERSION_1_6, 0, 2, 0], &alloc),
            Err(SpirvValidationError::BadMagic { got: 0xdead_beef })
        ));

        // 2. ID out of bounds (`bound = 2`, result ID = 5).
        let bad_bound = [
            SPIRV_MAGIC,
            SPIRV_VERSION_1_6,
            0,
            2,
            0,
            (2 << 16) | 19, // OpTypeVoid %5
            5,
        ];
        assert!(matches!(
            validate_spirv(&bad_bound, &alloc),
            Err(SpirvValidationError::IdOutOfBounds { id: 5, bound: 2, .. })
        ));

        // 3. Missing OpSelectionMerge before OpBranchConditional.
        let missing_merge = [
            SPIRV_MAGIC,
            SPIRV_VERSION_1_6,
            0,
            10,
            0,
            (2 << 16) | 17, 1,          // OpCapability Shader
            (3 << 16) | 14, 0, 1,       // OpMemoryModel Logical GLSL450
            (2 << 16) | 19, 1,          // %1 = OpTypeVoid
            (2 << 16) | 20, 2,          // %2 = OpTypeBool
            (3 << 16) | 33, 3, 1,       // %3 = OpTypeFunction %1
            (3 << 16) | 41, 2, 4,       // %4 = OpConstantTrue %2
            (5 << 16) | 54, 1, 5, 0, 3, // %5 = OpFunction %1 None %3
            (2 << 16) | 248, 6,         // %6 = OpLabel
            (4 << 16) | 250, 4, 7, 8,   // OpBranchConditional %4 %7 %8 (NO OpSelectionMerge!)
            (2 << 16) | 248, 7,         // %7 = OpLabel
            (1 << 16) | 253,            // OpReturn
            (2 << 16) | 248, 8,         // %8 = OpLabel
            (1 << 16) | 253,            // OpReturn
            (1 << 16) | 56,             // OpFunctionEnd
        ];
        assert!(matches!(
            validate_spirv(&missing_merge, &alloc),
            Err(SpirvValidationError::MissingStructuredMerge { .. })
        ));
    });
    counting.assert_empty();
}

#[test]
fn zero_stored_allocator_layout_and_multilevel_structured_emission() {
    // Prove hardware-floor zero-stored-allocator header sizes!
    assert_eq!(core::mem::size_of::<crate::SpirvModule<'_>>(), 16);
    assert_eq!(core::mem::size_of::<Option<crate::SpirvModule<'_>>>(), 16);

    // Emit a multi-level-break + nested-loop + switch device function across MSL 4.1,
    // SPIR-V 1.6 (validated), and WGSL — including live `xcrun metal` compilation on macOS!
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(
        Conv::GpuDevice,
        Variadic::No,
        &[Param::of(Ty::I32), Param::of(Ty::I32)],
        &[Param::of(Ty::I32)],
    );
    b.set_signature(sig);

    let b0 = b.create_block(BlockKind::Normal);
    let b_hdr = b.create_block(BlockKind::Normal);
    let b_arm0 = b.create_block(BlockKind::Normal);
    let b_arm1 = b.create_block(BlockKind::Normal);
    let b_def = b.create_block(BlockKind::Normal);
    let b_latch = b.create_block(BlockKind::Normal);
    let b_exit = b.create_block(BlockKind::Normal);

    b.begin(b0);
    let a = b.param(Ty::I32);
    let n = b.param(Ty::I32);
    let zero = b.iconst(Ty::I32, 0);
    let one = b.iconst(Ty::I32, 1);
    let three = b.iconst(Ty::I32, 3);
    b.jump((b_hdr, &[zero, a]));

    b.begin(b_hdr);
    let idx = b.param(Ty::I32);
    let acc = b.param(Ty::I32);
    let tag = b.binary(Op::And, Flags::NONE, acc, three);
    b.switch(tag, (b_def, &[]), &[(0, (b_arm0, &[])), (1, (b_arm1, &[]))]);

    b.begin(b_arm0);
    let k5 = b.iconst(Ty::I32, 5);
    let v0 = b.binary(Op::Add, Flags::NONE, acc, k5);
    b.jump((b_latch, &[v0]));

    b.begin(b_arm1);
    let k9 = b.iconst(Ty::I32, 9);
    let v1 = b.binary(Op::Xor, Flags::NONE, acc, k9);
    b.jump((b_exit, &[v1]));

    b.begin(b_def);
    let v2 = b.binary(Op::Sub, Flags::NONE, acc, one);
    b.jump((b_latch, &[v2]));

    b.begin(b_latch);
    let next_acc = b.param(Ty::I32);
    let next_idx = b.binary(Op::Add, Flags::NONE, idx, one);
    let more = b.icmp(IntCond::Slt, next_idx, n);
    b.br(Flags::NONE, more, (b_hdr, &[next_idx, next_acc]), (b_exit, &[next_acc]));

    b.begin(b_exit);
    let fin = b.param(Ty::I32);
    b.ret(&[fin]);

    let func = b.finish().expect("build multilevel device fn");
    let verified = verify_in(func.view(), TestHeap).expect("verify multilevel device fn");

    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);

        let msl = emit_msl(verified, MslOpts::new("helper_loop"), &alloc).expect("emit multilevel MSL");
        assert!(msl.as_str().contains("static inline int helper_loop("), "{}", msl.as_str());
        assert!(msl.as_str().contains("_bz_br"), "expected multilevel break dispatch in MSL:\n{}", msl.as_str());
        maybe_metal_syntax_check(msl.as_str(), "multilevel_device_fn");
        msl.free(&alloc);

        let spv = emit_spirv(verified, SpirvOpts::new("helper_loop"), &alloc).expect("emit multilevel SPIR-V");
        let stats = validate_spirv(spv.as_words(), &alloc).expect("multilevel SPIR-V validates");
        assert!(stats.loop_merges >= 1 && stats.selection_merges >= 1);
        spv.free(&alloc);

        let wgsl = emit_wgsl(verified, WgslOpts::new("helper_loop"), &alloc).expect("emit multilevel WGSL");
        assert!(wgsl.as_str().contains("fn helper_loop("), "{}", wgsl.as_str());
        assert!(wgsl.as_str().contains("_bz_br"), "expected multilevel break dispatch in WGSL:\n{}", wgsl.as_str());
        wgsl.free(&alloc);
    });
    counting.assert_empty();
}
