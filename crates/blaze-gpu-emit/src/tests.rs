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
    BufferSpec, DEFAULT_MAX_SHARED_BYTES, EmitError, GpuSafetyError, GpuSafetyPolicy, MslOpts,
    SPIRV_MAGIC, SPIRV_VERSION_1_6, SafetyPlant, ShaderBlobOpts, ShaderTarget, SharedBufferSpec,
    SharedElemTy, SpirvOpts, SpirvValidationError, Stmt, StmtId, StructurizeError,
    StructurizePlant, StructuredCfg, UniformSchemaHash, Uniformity, UnsafeUncheckedGpuOptOut,
    WgslOpts, binary_archive_key, compile_shader_blob, emit_msl, emit_msl_safe,
    emit_msl_unchecked_opt_out, emit_spirv, emit_spirv_safe, emit_wgsl, emit_wgsl_safe,
    spirv::STORAGE_WORKGROUP, structurize, structurize_planted, validate_spirv,
    uniformity::{CalleeUniformitySummary, analyze_module_uniformity},
    verify_and_harden_gpu_kernel, verify_and_harden_gpu_kernel_planted, verify_uniformity,
    verify_uniformity_planted,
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
        let safe = verify_and_harden_gpu_kernel(verified, GpuSafetyPolicy::DEFAULT, &alloc)
            .expect("verify safe vertex shader");

        let msl = emit_msl(&safe, MslOpts::new("vs_main"), &alloc).expect("emit vertex MSL");
        assert!(msl.as_str().contains("vertex _bz_vs_out vs_main("), "{}", msl.as_str());
        assert!(msl.as_str().contains("[[vertex_id]]"), "{}", msl.as_str());
        assert!(msl.as_str().contains("[[instance_id]]"), "{}", msl.as_str());
        assert!(msl.as_str().contains("[[position]]"), "{}", msl.as_str());
        maybe_metal_syntax_check(msl.as_str(), "vertex_shader");
        msl.free(&alloc);

        let spv = emit_spirv(&safe, SpirvOpts::new("vs_main"), &alloc).expect("emit vertex SPIR-V");
        assert_eq!(spv.as_words()[0], SPIRV_MAGIC);
        assert_eq!(spv.as_words()[1], SPIRV_VERSION_1_6);
        let stats = validate_spirv(spv.as_words(), &alloc).expect("vertex SPIR-V validates");
        assert_eq!(stats.function_count, 1);
        assert!(stats.block_count >= 1);
        spv.free(&alloc);

        let wgsl = emit_wgsl(&safe, WgslOpts::new("vs_main"), &alloc).expect("emit vertex WGSL");
        assert!(wgsl.as_str().contains("@vertex"), "{}", wgsl.as_str());
        assert!(wgsl.as_str().contains("@builtin(vertex_index)"), "{}", wgsl.as_str());
        assert!(wgsl.as_str().contains("@builtin(position)"), "{}", wgsl.as_str());
        wgsl.free(&alloc);
        safe.free(&alloc);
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
        let safe = verify_and_harden_gpu_kernel(verified, GpuSafetyPolicy::DEFAULT, &alloc)
            .expect("verify safe fragment shader");

        let msl = emit_msl(&safe, MslOpts::new("fs_main"), &alloc).expect("emit fragment MSL");
        assert!(msl.as_str().contains("fragment float4 fs_main("), "{}", msl.as_str());
        assert!(msl.as_str().contains("dfdx("), "{}", msl.as_str());
        assert!(msl.as_str().contains("dfdy("), "{}", msl.as_str());
        assert!(msl.as_str().contains("fwidth("), "{}", msl.as_str());
        assert!(msl.as_str().contains(".sample("), "{}", msl.as_str());
        assert!(msl.as_str().contains("discard_fragment();"), "{}", msl.as_str());
        maybe_metal_syntax_check(msl.as_str(), "fragment_shader");
        msl.free(&alloc);

        let spv = emit_spirv(&safe, SpirvOpts::new("fs_main"), &alloc).expect("emit fragment SPIR-V");
        let stats = validate_spirv(spv.as_words(), &alloc).expect("fragment SPIR-V validates");
        assert!(stats.selection_merges >= 1, "expected OpSelectionMerge in fragment SPIR-V");
        spv.free(&alloc);

        let wgsl = emit_wgsl(&safe, WgslOpts::new("fs_main"), &alloc).expect("emit fragment WGSL");
        assert!(wgsl.as_str().contains("@fragment"), "{}", wgsl.as_str());
        assert!(wgsl.as_str().contains("dpdx("), "{}", wgsl.as_str());
        assert!(wgsl.as_str().contains("dpdyFine("), "{}", wgsl.as_str());
        assert!(wgsl.as_str().contains("fwidth("), "{}", wgsl.as_str());
        assert!(wgsl.as_str().contains("textureSample("), "{}", wgsl.as_str());
        assert!(wgsl.as_str().contains("discard;"), "{}", wgsl.as_str());
        wgsl.free(&alloc);
        safe.free(&alloc);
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
        let safe = verify_and_harden_gpu_kernel(verified, GpuSafetyPolicy::DEFAULT, &alloc)
            .expect("verify safe compute kernel");
        assert_eq!(safe.cert().uniform_barriers, 1);
        assert_eq!(safe.cert().statically_bounded_loops, 1);
        assert_eq!(safe.cert().fuel_instrumented_loops, 0);

        let msl = emit_msl(&safe, MslOpts::new("cs_main"), &alloc).expect("emit compute MSL");
        assert!(msl.as_str().contains("kernel void cs_main("), "{}", msl.as_str());
        assert!(msl.as_str().contains("device uchar*"), "{}", msl.as_str());
        assert!(msl.as_str().contains("constant uchar*"), "{}", msl.as_str());
        assert!(msl.as_str().contains("threadgroup uchar ss0[256];"), "{}", msl.as_str());
        assert!(msl.as_str().contains("threadgroup_barrier(mem_flags::mem_device | mem_flags::mem_threadgroup);"), "{}", msl.as_str());
        assert!(msl.as_str().contains("simd_ballot("), "{}", msl.as_str());
        assert!(msl.as_str().contains("simd_shuffle("), "{}", msl.as_str());
        assert!(msl.as_str().contains("simd_sum("), "{}", msl.as_str());
        assert!(msl.as_str().contains("simd_is_first()"), "{}", msl.as_str());
        // Statically bounded 0..4 loop MUST have zero fuel overhead!
        assert!(!msl.as_str().contains("_bz_gpu_fuel"), "unexpected fuel in 0..4 loop:\n{}", msl.as_str());
        maybe_metal_syntax_check(msl.as_str(), "compute_kernel");
        msl.free(&alloc);

        let spv = emit_spirv(&safe, SpirvOpts::new("cs_main").with_workgroup_size(32, 1, 1), &alloc)
            .expect("emit compute SPIR-V");
        let stats = validate_spirv(spv.as_words(), &alloc).expect("compute SPIR-V validates");
        assert!(stats.loop_merges >= 1, "expected OpLoopMerge in compute SPIR-V");
        spv.free(&alloc);

        let wgsl = emit_wgsl(&safe, WgslOpts::new("cs_main").with_workgroup_size(32, 1, 1), &alloc)
            .expect("emit compute WGSL");
        assert!(wgsl.as_str().contains("@compute @workgroup_size(32, 1, 1)"), "{}", wgsl.as_str());
        assert!(wgsl.as_str().contains("var<storage, read_write>"), "{}", wgsl.as_str());
        assert!(wgsl.as_str().contains("var<uniform>"), "{}", wgsl.as_str());
        assert!(wgsl.as_str().contains("var<workgroup> ss0:"), "{}", wgsl.as_str());
        assert!(wgsl.as_str().contains("workgroupBarrier();"), "{}", wgsl.as_str());
        assert!(wgsl.as_str().contains("subgroupAdd("), "{}", wgsl.as_str());
        assert!(!wgsl.as_str().contains("_bz_gpu_fuel"), "unexpected fuel in 0..4 WGSL loop:\n{}", wgsl.as_str());
        wgsl.free(&alloc);
        safe.free(&alloc);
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
        let safe = verify_and_harden_gpu_kernel(verified, GpuSafetyPolicy::DEFAULT, &alloc)
            .expect("verify safe ray-query kernel");

        let msl = emit_msl(&safe, MslOpts::new("rq_main"), &alloc).expect("emit ray-query MSL");
        assert!(msl.as_str().contains("#include <metal_raytracing>"), "{}", msl.as_str());
        assert!(msl.as_str().contains("intersector<triangle_data, instancing>"), "{}", msl.as_str());
        assert!(msl.as_str().contains("instance_acceleration_structure"), "{}", msl.as_str());
        maybe_metal_syntax_check(msl.as_str(), "ray_query_kernel");
        msl.free(&alloc);

        let spv = emit_spirv(&safe, SpirvOpts::new("rq_main"), &alloc).expect("emit ray-query SPIR-V");
        let _stats = validate_spirv(spv.as_words(), &alloc).expect("ray-query SPIR-V validates");
        spv.free(&alloc);

        // WGSL has no standard ray query: MUST refuse loudly with typed error (Rule 3).
        let wgsl_err = emit_wgsl(&safe, WgslOpts::new("rq_main"), &alloc);
        assert!(matches!(wgsl_err, Err(EmitError::UnsupportedOp { op: Op::RayQuery, .. })));
        if let Ok(s) = wgsl_err {
            s.free(&alloc);
        }
        safe.free(&alloc);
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
        let safe = verify_and_harden_gpu_kernel(verified, GpuSafetyPolicy::DEFAULT, &alloc)
            .expect("verify multilevel device fn");
        assert_eq!(safe.cert().fuel_instrumented_loops, 1);

        let msl = emit_msl(&safe, MslOpts::new("helper_loop"), &alloc).expect("emit multilevel MSL");
        assert!(msl.as_str().contains("static inline int helper_loop("), "{}", msl.as_str());
        assert!(msl.as_str().contains("_bz_br"), "expected multilevel break dispatch in MSL:\n{}", msl.as_str());
        assert!(msl.as_str().contains("_bz_gpu_fuel"), "expected dynamic loop fuel in MSL:\n{}", msl.as_str());
        maybe_metal_syntax_check(msl.as_str(), "multilevel_device_fn");
        msl.free(&alloc);

        let spv = emit_spirv(&safe, SpirvOpts::new("helper_loop"), &alloc).expect("emit multilevel SPIR-V");
        let stats = validate_spirv(spv.as_words(), &alloc).expect("multilevel SPIR-V validates");
        assert!(stats.loop_merges >= 1 && stats.selection_merges >= 1);
        spv.free(&alloc);

        let wgsl = emit_wgsl(&safe, WgslOpts::new("helper_loop"), &alloc).expect("emit multilevel WGSL");
        assert!(wgsl.as_str().contains("fn helper_loop("), "{}", wgsl.as_str());
        assert!(wgsl.as_str().contains("_bz_br"), "expected multilevel break dispatch in WGSL:\n{}", wgsl.as_str());
        assert!(wgsl.as_str().contains("_bz_gpu_fuel"), "expected dynamic loop fuel in WGSL:\n{}", wgsl.as_str());
        wgsl.free(&alloc);
        safe.free(&alloc);
    });
    counting.assert_empty();
}

// =================================================================================================
// 4. Safe GPU Compiler Passes Tests (`uniformity`, `bounds`, `gpu_fuel`, `safe_kernel` + controls)
// =================================================================================================

#[test]
fn safe_gpu_uniformity_rejects_divergent_barriers_mutable_loads_and_convergent_calls() {
    // Case A: Divergent `workgroup_barrier()` inside `if local_id.x % 2 == 0` -> REJECTED!
    // Built via `parse_in` so we test `verify_uniformity` directly without `verify_in` short-circuiting.
    let divergent_lid_lir = r#"
func ptr64 sig s0 attrs [nounwind] features ""
sig s0 = gpu_kernel () -> ()
block0 normal:
  v0 = gpu_builtin i32 1
  v1 = iconst i32 1
  v2 = and i32 v0, v1
  v3 = iconst i32 0
  v4 = icmp i1 eq, v2, v3
  br v4, block1(), block2()
block1 normal:
  gpu_barrier.acq_rel 5
  jump block2()
block2 normal:
  return ()
"#;
    let parsed = blaze_lir::parse::parse_in(divergent_lid_lir, TestHeap)
        .expect("parse divergent local_id barrier LIR");
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let err = verify_uniformity(parsed.view(), GpuSafetyPolicy::DEFAULT, &alloc);
        assert!(
            matches!(
                err,
                Err(GpuSafetyError::DivergentBarrier {
                    block: Block(1),
                    op: Op::GpuBarrier,
                    required: Uniformity::Uniform,
                    actual: Uniformity::Varying,
                    ..
                })
            ),
            "expected DivergentBarrier on `if local_id.x % 2 == 0`, got {err:?}"
        );
        if let Ok(r) = err {
            r.free(&alloc);
        }
    });
    counting.assert_empty();

    // Case A2: Divergent loop (`for i in 0..local_id.x { workgroup_barrier(); }`) -> REJECTED!
    let divergent_loop_lir = r#"
func ptr64 sig s0 attrs [nounwind] features ""
sig s0 = gpu_kernel () -> ()
block0 normal:
  v0 = gpu_builtin i32 1
  v1 = iconst i32 0
  v2 = iconst i32 1
  jump block1(v1)
block1 normal:
  v4 = param i32
  v5 = icmp i1 slt, v4, v0
  br v5, block2(), block3()
block2 normal:
  gpu_barrier.acq_rel 5
  v8 = add i32 v4, v2
  jump block1(v8)
block3 normal:
  return ()
"#;
    let parsed_loop = blaze_lir::parse::parse_in(divergent_loop_lir, TestHeap)
        .expect("parse divergent loop barrier LIR");
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let err = verify_uniformity(parsed_loop.view(), GpuSafetyPolicy::DEFAULT, &alloc);
        assert!(
            matches!(
                err,
                Err(GpuSafetyError::DivergentBarrier {
                    block: Block(2),
                    op: Op::GpuBarrier,
                    required: Uniformity::Uniform,
                    actual: Uniformity::Varying,
                    ..
                })
            ),
            "expected DivergentBarrier in divergent-bound loop, got {err:?}"
        );
        if let Ok(r) = err {
            r.free(&alloc);
        }
    });
    counting.assert_empty();

    // Case B (Soundness Gap #2 closed): `workgroup_barrier()` guarded by a MUTABLE global storage load!
    // `blaze_lir::verify_in` accepts this, but `verify_and_harden_gpu_kernel` MUST REJECT it!
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::GpuKernel, Variadic::No, &[Param::of(Ty::ptr_in(AddrSpace::Global))], &[]);
    b.set_signature(sig);
    let b0 = b.create_block(BlockKind::Normal);
    let b1 = b.create_block(BlockKind::Normal);
    let b2 = b.create_block(BlockKind::Normal);
    b.begin(b0);
    let buf = b.param(Ty::ptr_in(AddrSpace::Global));
    let flag = b.load(Ty::I32, Flags::NONE, buf, 0, MemAttrs::default());
    let zero = b.iconst(Ty::I32, 0);
    let cond = b.icmp(IntCond::Ne, flag, zero);
    b.br(Flags::NONE, cond, (b1, &[]), (b2, &[]));
    b.begin(b1);
    b.gpu_barrier(
        Flags::NONE.with_ordering(Ordering::AcqRel),
        gpu_barrier::SCOPE_WORKGROUP | gpu_barrier::MEM_SHARED,
    );
    b.jump((b2, &[]));
    b.begin(b2);
    b.ret(&[]);
    let mut_load_func = b.finish().expect("build mutable-load barrier kernel");
    let mut_load_verified = verify_in(mut_load_func.view(), TestHeap)
        .expect("blaze_lir::verify_in accepts mutable load (soundness gap our pass closes)");

    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let err = verify_and_harden_gpu_kernel(mut_load_verified, GpuSafetyPolicy::DEFAULT, &alloc);
        assert!(
            matches!(
                err,
                Err(GpuSafetyError::DivergentBarrier {
                    block: Block(1),
                    op: Op::GpuBarrier,
                    required: Uniformity::Uniform,
                    actual: Uniformity::Varying,
                    ..
                })
            ),
            "expected DivergentBarrier on mutable-storage-load branch, got {err:?}"
        );
        if let Ok(k) = err {
            k.free(&alloc);
        }

        // Planted-bug control: `SkipMutableLoadTaint` lets the bug slip through (Rule 43)!
        let planted_ok = verify_and_harden_gpu_kernel_planted(
            mut_load_verified,
            GpuSafetyPolicy::DEFAULT,
            Plant(SafetyPlant::SkipMutableLoadTaint),
            &alloc,
        )
        .expect("planted SkipMutableLoadTaint must miss mutable-load divergence");
        planted_ok.free(&alloc);

        // Planted-bug control: `SkipUniformityCheck` lets the bug slip through!
        let planted_skip = verify_and_harden_gpu_kernel_planted(
            mut_load_verified,
            GpuSafetyPolicy::DEFAULT,
            Plant(SafetyPlant::SkipUniformityCheck),
            &alloc,
        )
        .expect("planted SkipUniformityCheck must miss divergent barrier");
        planted_skip.free(&alloc);
    });
    counting.assert_empty();

    // Case C (Soundness Gap #1 closed): `Op::Call` to convergent helper under `if local_id.x % 2 == 0`!
    // `blaze_lir::verify_in` accepts this, but `verify_and_harden_gpu_kernel` MUST REJECT it!
    let mut bc = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let ksig = bc.sig(Conv::GpuKernel, Variadic::No, &[], &[]);
    let hsig = bc.sig(Conv::GpuDevice, Variadic::No, &[], &[]);
    let helper_ref = bc.reference(blaze_lir::func::RefKind::Func, 0);
    bc.set_signature(ksig);
    bc.set_attrs(FnAttrs(FnAttrs::NOUNWIND | FnAttrs::GPU_CONVERGENT));
    let c0 = bc.create_block(BlockKind::Normal);
    let c1 = bc.create_block(BlockKind::Normal);
    let c2 = bc.create_block(BlockKind::Normal);
    bc.begin(c0);
    let lid = bc.gpu_builtin(Ty::I32, GpuBuiltinKind::LocalId);
    let one = bc.iconst(Ty::I32, 1);
    let bit = bc.binary(Op::And, Flags::NONE, lid, one);
    let z = bc.iconst(Ty::I32, 0);
    let is_even = bc.icmp(IntCond::Eq, bit, z);
    bc.br(Flags::NONE, is_even, (c1, &[]), (c2, &[]));
    bc.begin(c1);
    let _ = bc.call(Flags::NONE, helper_ref, hsig, &[]);
    bc.jump((c2, &[]));
    bc.begin(c2);
    bc.ret(&[]);
    let call_func = bc.finish().expect("build convergent-call kernel");
    let call_verified = verify_in(call_func.view(), TestHeap)
        .expect("blaze_lir::verify_in accepts divergent Op::Call (soundness gap our pass closes)");

    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let err = verify_and_harden_gpu_kernel(call_verified, GpuSafetyPolicy::DEFAULT, &alloc);
        assert!(
            matches!(
                err,
                Err(GpuSafetyError::DivergentBarrier {
                    block: Block(1),
                    op: Op::Call,
                    required: Uniformity::Uniform,
                    actual: Uniformity::Varying,
                    ..
                })
            ),
            "expected DivergentBarrier on divergent convergent Op::Call, got {err:?}"
        );
        if let Ok(k) = err {
            k.free(&alloc);
        }

        // Planted-bug control: `SkipConvergentCallCheck` lets it slip through!
        let planted = verify_and_harden_gpu_kernel_planted(
            call_verified,
            GpuSafetyPolicy::DEFAULT,
            Plant(SafetyPlant::SkipConvergentCallCheck),
            &alloc,
        )
        .expect("planted SkipConvergentCallCheck must miss divergent Op::Call");
        planted.free(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn safe_gpu_uniform_barrier_in_uniform_if_is_accepted_and_emits_clean_msl_wgsl_spirv() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(
        Conv::GpuKernel,
        Variadic::No,
        &[Param::of(Ty::I32), Param::of(Ty::ptr_in(AddrSpace::Global))],
        &[],
    );
    b.set_signature(sig);
    let shared_slot = b.slot(64, 4, SlotKind::WorkgroupShared);

    let b0 = b.create_block(BlockKind::Normal);
    let b_then = b.create_block(BlockKind::Normal);
    let b_merge = b.create_block(BlockKind::Normal);

    b.begin(b0);
    let uniform_flag = b.param(Ty::I32);
    let out_buf = b.param(Ty::ptr_in(AddrSpace::Global));
    let p_shared = b.slot_addr_in(shared_slot, AddrSpace::Shared);
    let zero = b.iconst(Ty::I32, 0);
    let cond = b.icmp(IntCond::Ne, uniform_flag, zero);
    b.br(Flags::NONE, cond, (b_then, &[]), (b_merge, &[]));

    b.begin(b_then);
    b.store(Flags::NONE, uniform_flag, p_shared, 0, MemAttrs::default());
    b.gpu_barrier(
        Flags::NONE.with_ordering(Ordering::AcqRel),
        gpu_barrier::SCOPE_WORKGROUP | gpu_barrier::MEM_SHARED,
    );
    b.jump((b_merge, &[]));

    b.begin(b_merge);
    let loaded = b.load(Ty::I32, Flags::NONE, p_shared, 0, MemAttrs::default());
    b.store(Flags::NONE, loaded, out_buf, 0, MemAttrs::default());
    b.ret(&[]);

    let func = b.finish().expect("build uniform barrier kernel");
    let verified = verify_in(func.view(), TestHeap).expect("verify uniform barrier kernel");

    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let safe1 = verify_and_harden_gpu_kernel(verified, GpuSafetyPolicy::DEFAULT, &alloc)
            .expect("uniform barrier in uniform if must be ACCEPTED");
        let safe2 = verify_and_harden_gpu_kernel(verified, GpuSafetyPolicy::DEFAULT, &alloc)
            .expect("second verification must be deterministic");
        assert_eq!(safe1.cert(), safe2.cert(), "GpuSafetyCert must be deterministic!");
        assert_eq!(safe1.cert().uniform_barriers, 1);

        let msl = emit_msl_safe(&safe1, MslOpts::new("uniform_bar"), &alloc).expect("emit safe MSL");
        assert!(msl.as_str().contains("threadgroup_barrier("), "{}", msl.as_str());
        maybe_metal_syntax_check(msl.as_str(), "uniform_barrier_in_uniform_if");
        msl.free(&alloc);

        let wgsl = emit_wgsl_safe(&safe1, WgslOpts::new("uniform_bar"), &alloc).expect("emit safe WGSL");
        assert!(wgsl.as_str().contains("workgroupBarrier();"), "{}", wgsl.as_str());
        wgsl.free(&alloc);

        let spv = emit_spirv_safe(&safe1, SpirvOpts::new("uniform_bar"), &alloc).expect("emit safe SPIR-V");
        let _stats = validate_spirv(spv.as_words(), &alloc).expect("safe SPIR-V validates");
        spv.free(&alloc);

        safe1.free(&alloc);
        safe2.free(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn safe_gpu_bounds_rejects_raw_pointers_non_pod_elements_and_static_oob() {
    let counting = Counting::new(TestHeap);

    // 1. Raw generic pointer parameter -> REJECTED (`RawPointerInSafeKernel`).
    {
        let mut b = Builder::<TestHeap, Full>::new_in(32, TestHeap);
        let sig = b.sig(Conv::GpuKernel, Variadic::No, &[Param::of(Ty::PTR)], &[]);
        b.set_signature(sig);
        let b0 = b.create_block(BlockKind::Normal);
        b.begin(b0);
        let raw_ptr = b.param(Ty::PTR);
        let _v = b.load(Ty::I32, Flags::NONE, raw_ptr, 0, MemAttrs::default());
        b.ret(&[]);
        let func = b.finish().expect("build raw-ptr kernel");
        let verified = verify_in(func.view(), TestHeap).expect("verify raw-ptr LIR");
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let res = verify_and_harden_gpu_kernel(verified, GpuSafetyPolicy::DEFAULT, &alloc);
            assert!(
                matches!(res, Err(GpuSafetyError::RawPointerInSafeKernel { .. })),
                "expected RawPointerInSafeKernel, got {res:?}"
            );
            if let Ok(k) = res {
                k.free(&alloc);
            }
            // Planted-bug control: `SkipBoundsAndPodCheck` misses raw pointer!
            let planted = verify_and_harden_gpu_kernel_planted(
                verified,
                GpuSafetyPolicy::DEFAULT,
                Plant(SafetyPlant::SkipBoundsAndPodCheck),
                &alloc,
            )
            .expect("planted SkipBoundsAndPodCheck must miss raw pointer");
            planted.free(&alloc);
        });
    }

    // 2. Non-Pod buffer element (`Load` of `Ty::PTR` from global buffer) -> REJECTED (`NonPodBufferElement`).
    {
        let mut b = Builder::<TestHeap, Full>::new_in(32, TestHeap);
        let sig = b.sig(Conv::GpuKernel, Variadic::No, &[Param::of(Ty::ptr_in(AddrSpace::Global))], &[]);
        b.set_signature(sig);
        let b0 = b.create_block(BlockKind::Normal);
        b.begin(b0);
        let buf = b.param(Ty::ptr_in(AddrSpace::Global));
        let _ptr_val = b.load(Ty::ptr_in(AddrSpace::Global), Flags::NONE, buf, 0, MemAttrs::default());
        b.ret(&[]);
        let func = b.finish().expect("build non-pod ptr load kernel");
        let verified = verify_in(func.view(), TestHeap).expect("verify non-pod LIR");
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let res = verify_and_harden_gpu_kernel(verified, GpuSafetyPolicy::DEFAULT, &alloc);
            assert!(
                matches!(res, Err(GpuSafetyError::NonPodBufferElement { .. })),
                "expected NonPodBufferElement for pointer in buffer, got {res:?}"
            );
            if let Ok(k) = res {
                k.free(&alloc);
            }
        });
    }

    // 3. Non-Pod `i1` bool element in global buffer -> REJECTED (`NonPodBufferElement`).
    {
        let mut b = Builder::<TestHeap, Full>::new_in(32, TestHeap);
        let sig = b.sig(Conv::GpuKernel, Variadic::No, &[Param::of(Ty::ptr_in(AddrSpace::Global))], &[]);
        b.set_signature(sig);
        let b0 = b.create_block(BlockKind::Normal);
        b.begin(b0);
        let buf = b.param(Ty::ptr_in(AddrSpace::Global));
        let _bval = b.load(Ty::I1, Flags::NONE, buf, 0, MemAttrs::default());
        b.ret(&[]);
        let func = b.finish().expect("build non-pod i1 load kernel");
        let verified = verify_in(func.view(), TestHeap).expect("verify non-pod i1 LIR");
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let res = verify_and_harden_gpu_kernel(verified, GpuSafetyPolicy::DEFAULT, &alloc);
            assert!(
                matches!(res, Err(GpuSafetyError::NonPodBufferElement { ty: Ty::I1, .. })),
                "expected NonPodBufferElement for i1 in buffer, got {res:?}"
            );
            if let Ok(k) = res {
                k.free(&alloc);
            }
        });
    }

    // 4. Static out-of-bounds access into a 16-byte slot -> REJECTED (`StaticOutOfBounds`).
    {
        let mut b = Builder::<TestHeap, Full>::new_in(32, TestHeap);
        let sig = b.sig(Conv::GpuKernel, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let slot = b.slot(16, 4, SlotKind::WorkgroupShared);
        let b0 = b.create_block(BlockKind::Normal);
        b.begin(b0);
        let p = b.slot_addr_in(slot, AddrSpace::Shared);
        let _oob = b.load(Ty::I32, Flags::NONE, p, 16, MemAttrs::default());
        b.ret(&[]);
        let func = b.finish().expect("build static oob kernel");
        let verified = verify_in(func.view(), TestHeap).expect("verify static oob LIR");
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let res = verify_and_harden_gpu_kernel(verified, GpuSafetyPolicy::DEFAULT, &alloc);
            assert!(
                matches!(
                    res,
                    Err(GpuSafetyError::StaticOutOfBounds {
                        offset_bytes: 16,
                        access_bytes: 4,
                        len_bytes: 16,
                        ..
                    })
                ),
                "expected StaticOutOfBounds, got {res:?}"
            );
            if let Ok(k) = res {
                k.free(&alloc);
            }
        });
    }

    counting.assert_empty();
}

#[test]
fn safe_gpu_bounds_dynamic_clamping_and_zero_overhead_static_proof_msl_wgsl_spirv() {
    let counting = Counting::new(TestHeap);

    // Part A: Dynamic buffer index (`buf[gid.x]`) -> emits branchless clamp in MSL, WGSL, and SPIR-V!
    {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::GpuKernel, Variadic::No, &[Param::of(Ty::ptr_in(AddrSpace::Global))], &[]);
        b.set_signature(sig);
        let b0 = b.create_block(BlockKind::Normal);
        b.begin(b0);
        let buf = b.param(Ty::ptr_in(AddrSpace::Global));
        let gid = b.gpu_builtin(Ty::I32, GpuBuiltinKind::GlobalId);
        let four = b.iconst(Ty::I32, 4);
        let byte_off = b.binary(Op::Mul, Flags::NONE, gid, four);
        let ptr = b.ptr_add(Flags::NONE, buf, byte_off);
        let cur = b.load(Ty::I32, Flags::NONE, ptr, 0, MemAttrs::default());
        let one = b.iconst(Ty::I32, 1);
        let next = b.binary(Op::Add, Flags::NONE, cur, one);
        b.store(Flags::NONE, next, ptr, 0, MemAttrs::default());
        b.ret(&[]);
        let func = b.finish().expect("build dynamic index kernel");
        let verified = verify_in(func.view(), TestHeap).expect("verify dynamic index kernel");

        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let safe = verify_and_harden_gpu_kernel(verified, GpuSafetyPolicy::DEFAULT, &alloc)
                .expect("verify dynamic index kernel");
            assert_eq!(safe.cert().clamped_dynamic_accesses, 2);
            assert_eq!(safe.cert().proven_in_bounds_accesses, 0);

            let msl = emit_msl_safe(&safe, MslOpts::new("dyn_clamp"), &alloc).expect("emit clamped MSL");
            assert!(msl.as_str().contains("constant uint& _bz_len_v0"), "{}", msl.as_str());
            assert!(msl.as_str().contains("min(uint(v"), "{}", msl.as_str());
            assert!(msl.as_str().contains("_bz_len_v0 - 4u"), "{}", msl.as_str());
            maybe_metal_syntax_check(msl.as_str(), "dynamic_bounds_clamp");
            msl.free(&alloc);

            let wgsl = emit_wgsl_safe(&safe, WgslOpts::new("dyn_clamp"), &alloc).expect("emit clamped WGSL");
            assert!(wgsl.as_str().contains("arrayLength(&v0)"), "{}", wgsl.as_str());
            assert!(wgsl.as_str().contains("min("), "{}", wgsl.as_str());
            assert!(wgsl.as_str().contains("max(_bz_len, 1u) - 1u"), "{}", wgsl.as_str());
            wgsl.free(&alloc);

            let spv = emit_spirv_safe(&safe, SpirvOpts::new("dyn_clamp"), &alloc).expect("emit clamped SPIR-V");
            let stats = validate_spirv(spv.as_words(), &alloc).expect("clamped SPIR-V validates");
            assert!(stats.selection_merges >= 2, "expected empty-buffer guards in SPIR-V");
            spv.free(&alloc);

            // Also verify explicit `UnsafeUncheckedGpuOptOut` still works when deliberately opted out.
            let raw_msl = emit_msl_unchecked_opt_out(
                verified,
                MslOpts::new("dyn_raw"),
                UnsafeUncheckedGpuOptOut::new("unit test comparing unchecked vs clamped output"),
                &alloc,
            )
            .expect("opt-out unchecked MSL");
            assert!(!raw_msl.as_str().contains("_bz_len_v0"), "{}", raw_msl.as_str());
            raw_msl.free(&alloc);

            safe.free(&alloc);
        });
    }

    // Part B: Statically proved `for i in 0..16` indexing into `static_len_bytes: Some(64)` ->
    // ZERO clamping overhead AND ZERO fuel overhead!
    {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::GpuKernel, Variadic::No, &[Param::of(Ty::ptr_in(AddrSpace::Global))], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let hdr = b.create_block(BlockKind::Normal);
        let body = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let buf = b.param(Ty::ptr_in(AddrSpace::Global));
        let zero = b.iconst(Ty::I32, 0);
        let one = b.iconst(Ty::I32, 1);
        let four = b.iconst(Ty::I32, 4);
        let sixteen = b.iconst(Ty::I32, 16);
        b.jump((hdr, &[zero]));

        b.begin(hdr);
        let i = b.param(Ty::I32);
        let cond = b.icmp(IntCond::Slt, i, sixteen);
        b.br(Flags::NONE, cond, (body, &[]), (exit, &[]));

        b.begin(body);
        let byte_off = b.binary(Op::Mul, Flags::NONE, i, four);
        let ptr = b.ptr_add(Flags::NONE, buf, byte_off);
        b.store(Flags::NONE, i, ptr, 0, MemAttrs::default());
        let i_next = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((hdr, &[i_next]));

        b.begin(exit);
        b.ret(&[]);

        let func = b.finish().expect("build static 0..16 kernel");
        let verified = verify_in(func.view(), TestHeap).expect("verify static 0..16 kernel");
        let specs = [BufferSpec { param_index: 0, static_len_bytes: Some(64) }];
        let policy = GpuSafetyPolicy::DEFAULT.with_buffer_specs(&specs);

        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let safe = verify_and_harden_gpu_kernel(verified, policy, &alloc)
                .expect("verify static 0..16 kernel");
            assert_eq!(safe.cert().statically_bounded_loops, 1);
            assert_eq!(safe.cert().fuel_instrumented_loops, 0);
            assert_eq!(safe.cert().proven_in_bounds_accesses, 1);
            assert_eq!(safe.cert().clamped_static_accesses, 0);
            assert_eq!(safe.cert().clamped_dynamic_accesses, 0);

            let msl = emit_msl_safe(&safe, MslOpts::new("zero_overhead_loop"), &alloc).expect("emit MSL");
            assert!(!msl.as_str().contains("min("), "expected ZERO clamp overhead:\n{}", msl.as_str());
            assert!(!msl.as_str().contains("_bz_len_v0"), "expected ZERO runtime len param:\n{}", msl.as_str());
            assert!(!msl.as_str().contains("_bz_gpu_fuel"), "expected ZERO fuel overhead:\n{}", msl.as_str());
            maybe_metal_syntax_check(msl.as_str(), "zero_overhead_static_loop");
            msl.free(&alloc);

            let wgsl = emit_wgsl_safe(&safe, WgslOpts::new("zero_overhead_loop"), &alloc).expect("emit WGSL");
            assert!(!wgsl.as_str().contains("min("), "expected ZERO clamp overhead in WGSL:\n{}", wgsl.as_str());
            assert!(!wgsl.as_str().contains("arrayLength"), "expected ZERO arrayLength in WGSL:\n{}", wgsl.as_str());
            assert!(!wgsl.as_str().contains("_bz_gpu_fuel"), "expected ZERO fuel overhead in WGSL:\n{}", wgsl.as_str());
            wgsl.free(&alloc);

            let spv = emit_spirv_safe(&safe, SpirvOpts::new("zero_overhead_loop"), &alloc).expect("emit SPIR-V");
            let _stats = validate_spirv(spv.as_words(), &alloc).expect("zero-overhead SPIR-V validates");
            spv.free(&alloc);

            safe.free(&alloc);
        });
    }

    counting.assert_empty();
}

#[test]
fn safe_gpu_fuel_instruments_unbounded_while_true_and_planted_control() {
    // Build an unbounded `while true` loop (`bb1 -> bb1`).
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::GpuKernel, Variadic::No, &[Param::of(Ty::ptr_in(AddrSpace::Global))], &[]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    let spin = b.create_block(BlockKind::Normal);
    let exit = b.create_block(BlockKind::Normal);

    b.begin(entry);
    let buf = b.param(Ty::ptr_in(AddrSpace::Global));
    let zero = b.iconst(Ty::I32, 0);
    let one = b.iconst(Ty::I32, 1);
    let t = b.iconst(Ty::I1, 1);
    b.jump((spin, &[zero]));

    b.begin(spin);
    let acc = b.param(Ty::I32);
    let acc2 = b.binary(Op::Add, Flags::NONE, acc, one);
    b.br(Flags::NONE, t, (spin, &[acc2]), (exit, &[acc2]));

    b.begin(exit);
    let fin = b.param(Ty::I32);
    b.store(Flags::NONE, fin, buf, 0, MemAttrs::default());
    b.ret(&[]);

    let func = b.finish().expect("build while-true kernel");
    let verified = verify_in(func.view(), TestHeap).expect("verify while-true kernel");
    let policy = GpuSafetyPolicy::DEFAULT.with_dynamic_loop_fuel(4096);

    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let safe = verify_and_harden_gpu_kernel(verified, policy, &alloc)
            .expect("verify while-true kernel with fuel");
        assert_eq!(safe.cert().statically_bounded_loops, 0);
        assert_eq!(safe.cert().fuel_instrumented_loops, 1);

        let msl = emit_msl_safe(&safe, MslOpts::new("bounded_spin"), &alloc).expect("emit fuel MSL");
        assert!(msl.as_str().contains("uint _bz_gpu_fuel = 4096u;"), "{}", msl.as_str());
        assert!(msl.as_str().contains("_bz_gpu_fuel -= 1u; if (_bz_gpu_fuel == 0u) { return; }"), "{}", msl.as_str());
        maybe_metal_syntax_check(msl.as_str(), "fuel_instrumented_while_true");
        msl.free(&alloc);

        let wgsl = emit_wgsl_safe(&safe, WgslOpts::new("bounded_spin"), &alloc).expect("emit fuel WGSL");
        assert!(wgsl.as_str().contains("var _bz_gpu_fuel: u32 = 4096u;"), "{}", wgsl.as_str());
        assert!(wgsl.as_str().contains("_bz_gpu_fuel -= 1u; if (_bz_gpu_fuel == 0u) { return; }"), "{}", wgsl.as_str());
        wgsl.free(&alloc);

        let spv = emit_spirv_safe(&safe, SpirvOpts::new("bounded_spin"), &alloc).expect("emit fuel SPIR-V");
        let stats = validate_spirv(spv.as_words(), &alloc).expect("fuel SPIR-V validates");
        assert!(stats.loop_merges >= 1 && stats.selection_merges >= 1);
        spv.free(&alloc);

        // Planted-bug control: `SkipLoopFuelPass` leaves the `while true` loop UNMETERED (Rule 43)!
        let planted = verify_and_harden_gpu_kernel_planted(
            verified,
            policy,
            Plant(SafetyPlant::SkipLoopFuelPass),
            &alloc,
        )
        .expect("planted SkipLoopFuelPass builds");
        assert_eq!(planted.cert().fuel_instrumented_loops, 0);
        let unmetered_msl = emit_msl_safe(&planted, MslOpts::new("unmetered_spin"), &alloc).expect("emit planted MSL");
        assert!(
            !unmetered_msl.as_str().contains("_bz_gpu_fuel"),
            "planted SkipLoopFuelPass must omit fuel counter"
        );
        unmetered_msl.free(&alloc);
        planted.free(&alloc);

        // Policy with `dynamic_loop_fuel = 0` MUST refuse an unbounded loop loudly!
        let zero_fuel_err = verify_and_harden_gpu_kernel(
            verified,
            GpuSafetyPolicy::DEFAULT.with_dynamic_loop_fuel(0),
            &alloc,
        );
        assert!(matches!(zero_fuel_err, Err(GpuSafetyError::InvalidPolicy { .. })));
        if let Ok(k) = zero_fuel_err {
            k.free(&alloc);
        }

        safe.free(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn safe_gpu_ray_query_traversal_loop_is_always_fuel_metered_in_msl_and_spirv() {
    // Ray-traversal loop (`while ray_query.proceed()` / counted loop with `Op::RayQuery`):
    // Even with a small static loop counter (0..8), ANY loop containing `Op::RayQuery` MUST be
    // fuel-metered so a degenerate BVH cannot hang RT cores!
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(
        Conv::GpuKernel,
        Variadic::No,
        &[Param::of(Ty::TLAS), Param::of(Ty::ptr_in(AddrSpace::Global))],
        &[],
    );
    b.set_signature(sig);

    let entry = b.create_block(BlockKind::Normal);
    let ray_loop = b.create_block(BlockKind::Normal);
    let ray_body = b.create_block(BlockKind::Normal);
    let exit = b.create_block(BlockKind::Normal);

    b.begin(entry);
    let tlas = b.param(Ty::TLAS);
    let out_buf = b.param(Ty::ptr_in(AddrSpace::Global));
    let gid = b.gpu_builtin(Ty::I32, GpuBuiltinKind::GlobalId);
    let zero = b.iconst(Ty::I32, 0);
    let one = b.iconst(Ty::I32, 1);
    let eight = b.iconst(Ty::I32, 8);
    let zf = b.fconst(Ty::F32, u128::from(0.0f32.to_bits()));
    b.jump((ray_loop, &[zero, zf]));

    b.begin(ray_loop);
    let step = b.param(Ty::I32);
    let best_t = b.param(Ty::F32);
    let more = b.icmp(IntCond::Slt, step, eight);
    b.br(Flags::NONE, more, (ray_body, &[]), (exit, &[best_t]));

    b.begin(ray_body);
    let hit = b.ray_query(Ty::I1, RayQueryKind::Occluded, &[tlas, gid]);
    let dist = b.ray_query(Ty::F32, RayQueryKind::Trace, &[tlas, step]);
    let next_t = b.select(Flags::NONE, hit, dist, best_t);
    let next_step = b.binary(Op::Add, Flags::NONE, step, one);
    b.jump((ray_loop, &[next_step, next_t]));

    b.begin(exit);
    let fin_t = b.param(Ty::F32);
    b.store(Flags::NONE, fin_t, out_buf, 0, MemAttrs::default());
    b.ret(&[]);

    let func = b.finish().expect("build ray-traversal loop kernel");
    let verified = verify_in(func.view(), TestHeap).expect("verify ray-traversal loop kernel");
    let policy = GpuSafetyPolicy::DEFAULT.with_dynamic_loop_fuel(1024);

    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let safe = verify_and_harden_gpu_kernel(verified, policy, &alloc)
            .expect("ray-traversal loop kernel must be accepted and fuel-hardened");
        assert_eq!(safe.cert().ray_query_loops, 1);
        assert_eq!(safe.cert().fuel_instrumented_loops, 1);
        assert_eq!(safe.cert().statically_bounded_loops, 0);

        let msl = emit_msl_safe(&safe, MslOpts::new("rt_traverse"), &alloc).expect("emit RT MSL");
        assert!(msl.as_str().contains("#include <metal_raytracing>"), "{}", msl.as_str());
        assert!(msl.as_str().contains("intersector<triangle_data, instancing>"), "{}", msl.as_str());
        assert!(msl.as_str().contains("uint _bz_gpu_fuel = 1024u;"), "{}", msl.as_str());
        assert!(msl.as_str().contains("_bz_gpu_fuel -= 1u; if (_bz_gpu_fuel == 0u) { return; }"), "{}", msl.as_str());
        maybe_metal_syntax_check(msl.as_str(), "safe_ray_query_traversal_loop");
        msl.free(&alloc);

        let spv = emit_spirv_safe(&safe, SpirvOpts::new("rt_traverse"), &alloc).expect("emit RT SPIR-V");
        let stats = validate_spirv(spv.as_words(), &alloc).expect("RT fuel-metered SPIR-V validates");
        assert!(stats.loop_merges >= 1 && stats.selection_merges >= 1);
        // Verify SPV_KHR_ray_query extension string appears in emitted SPIR-V words!
        let spv_bytes: StdVec<u8> = spv.as_words().iter().flat_map(|w| w.to_le_bytes()).collect();
        assert!(
            spv_bytes.windows(b"SPV_KHR_ray_query".len()).any(|w| w == b"SPV_KHR_ray_query"),
            "expected SPV_KHR_ray_query extension in SPIR-V binary"
        );
        spv.free(&alloc);

        safe.free(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn safe_gpu_cert_is_deterministic_and_policy_sensitive_property() {
    let counting = Counting::new(TestHeap);
    blaze_sim::check(Config::cases(32), |tape| {
        let fuel_a = tape.range(1..10_000, "fuel_a") as u32;
        let fuel_b = fuel_a.saturating_add(1);
        let static_len = (tape.range(1..64, "static_words") as u32) * 4;

        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::GpuKernel, Variadic::No, &[Param::of(Ty::ptr_in(AddrSpace::Global))], &[]);
        b.set_signature(sig);
        let b0 = b.create_block(BlockKind::Normal);
        b.begin(b0);
        let buf = b.param(Ty::ptr_in(AddrSpace::Global));
        let gid = b.gpu_builtin(Ty::I32, GpuBuiltinKind::GlobalId);
        let four = b.iconst(Ty::I32, 4);
        let off = b.binary(Op::Mul, Flags::NONE, gid, four);
        let ptr = b.ptr_add(Flags::NONE, buf, off);
        b.store(Flags::NONE, gid, ptr, 0, MemAttrs::default());
        b.ret(&[]);
        let func = b.finish().map_err(|_| Broke::Oracle(std::format!("build failed")))?;
        let verified = verify_in(func.view(), TestHeap)
            .map_err(|_| Broke::Oracle(std::format!("verify failed")))?;

        let specs = [BufferSpec { param_index: 0, static_len_bytes: Some(static_len) }];
        let pol_a = GpuSafetyPolicy::DEFAULT.with_dynamic_loop_fuel(fuel_a).with_buffer_specs(&specs);
        let pol_b = GpuSafetyPolicy::DEFAULT.with_dynamic_loop_fuel(fuel_b).with_buffer_specs(&specs);

        let (c1, c2, c3) = with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let k1 = verify_and_harden_gpu_kernel(verified, pol_a, &alloc).unwrap();
            let k2 = verify_and_harden_gpu_kernel(verified, pol_a, &alloc).unwrap();
            let k3 = verify_and_harden_gpu_kernel(verified, pol_b, &alloc).unwrap();
            let out = (k1.cert(), k2.cert(), k3.cert());
            k1.free(&alloc);
            k2.free(&alloc);
            k3.free(&alloc);
            out
        });
        if c1 != c2 {
            return Err(Broke::Oracle(std::format!("cert non-deterministic: {c1:?} vs {c2:?}")));
        }
        if c1.digest == c3.digest {
            return Err(Broke::Oracle(std::format!("cert digest ignored fuel policy change")));
        }
        Ok(())
    });
    counting.assert_empty();
}

#[test]
fn emit_msl_safe_hardware_rt_and_writable_texture_options_zero_leaks() {
    // 1. Default options remain backwards-compatible (`has_raytracing == false`, `writable_texture_mask == 0`).
    let default_msl = MslOpts::new("default_cs");
    assert!(!default_msl.has_raytracing);
    assert_eq!(default_msl.writable_texture_mask, 0);
    assert!(!default_msl.is_writable_texture(0));

    // 2. Full `verify_and_harden_gpu_kernel` -> `emit_msl_safe` pipeline with TLAS + read texture +
    //    writable storage texture (`param 2`) + global output buffer.
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(
        Conv::GpuKernel,
        Variadic::No,
        &[
            Param::of(Ty::TLAS),
            Param::of(Ty::TEX2D),
            Param::of(Ty::TEX2D),
            Param::of(Ty::ptr_in(AddrSpace::Global)),
        ],
        &[],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let tlas = b.param(Ty::TLAS);
    let _in_tex = b.param(Ty::TEX2D);
    let _out_tex = b.param(Ty::TEX2D);
    let out_buf = b.param(Ty::ptr_in(AddrSpace::Global));
    let gid = b.gpu_builtin(Ty::I32, GpuBuiltinKind::GlobalId);
    let occluded = b.ray_query(Ty::I1, RayQueryKind::Occluded, &[tlas, gid]);
    let dist = b.ray_query(Ty::F32, RayQueryKind::Trace, &[tlas, gid]);
    let zero_f = b.fconst(Ty::F32, u128::from(0.0f32.to_bits()));
    let res = b.select(Flags::NONE, occluded, dist, zero_f);
    b.store(Flags::NONE, res, out_buf, 0, MemAttrs::default());
    b.ret(&[]);

    let func = b.finish().expect("build RT + writable texture kernel");
    let verified = verify_in(func.view(), TestHeap).expect("verify RT + writable texture kernel");

    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let safe = verify_and_harden_gpu_kernel(verified, GpuSafetyPolicy::DEFAULT, &alloc)
            .expect("verify safe RT + writable texture kernel");

        let opts = MslOpts::new("rt_tex_write").with_raytracing(true).with_writable_texture(2);
        assert!(opts.has_raytracing);
        assert!(!opts.is_writable_texture(1));
        assert!(opts.is_writable_texture(2));

        let msl = emit_msl_safe(&safe, opts, &alloc).expect("emit safe RT + writable texture MSL");
        let src = msl.as_str();
        assert!(src.contains("#include <metal_raytracing>"), "missing metal_raytracing include:\n{src}");
        assert!(src.contains("struct RtHit {"), "missing RtHit struct:\n{src}");
        assert!(src.contains("_gpu_trace_closest("), "missing _gpu_trace_closest intrinsic:\n{src}");
        assert!(src.contains("_gpu_trace_occluded("), "missing _gpu_trace_occluded intrinsic:\n{src}");
        assert!(
            src.contains("instance_acceleration_structure v0 [[buffer(0)]]"),
            "missing TLAS binding:\n{src}"
        );
        assert!(src.contains("texture2d<float> v1 [[texture(0)]]"), "missing sampled texture binding:\n{src}");
        assert!(
            src.contains("texture2d<float, access::write> v2 [[texture(1)]]"),
            "missing writable texture binding:\n{src}"
        );
        maybe_metal_syntax_check(src, "safe_rt_and_writable_texture");
        msl.free(&alloc);
        safe.free(&alloc);
    });

    // 3. Explicit `has_raytracing: true` on a non-RT kernel still emits hardware RT preamble + helpers.
    let mut b2 = Builder::<TestHeap, Full>::new_in(32, TestHeap);
    let sig2 = b2.sig(Conv::GpuKernel, Variadic::No, &[Param::of(Ty::ptr_in(AddrSpace::Global))], &[]);
    b2.set_signature(sig2);
    let bb = b2.create_block(BlockKind::Normal);
    b2.begin(bb);
    let buf = b2.param(Ty::ptr_in(AddrSpace::Global));
    let one = b2.iconst(Ty::I32, 1);
    b2.store(Flags::NONE, one, buf, 0, MemAttrs::default());
    b2.ret(&[]);
    let func2 = b2.finish().expect("build plain compute kernel");
    let verified2 = verify_in(func2.view(), TestHeap).expect("verify plain compute kernel");

    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let safe2 = verify_and_harden_gpu_kernel(verified2, GpuSafetyPolicy::DEFAULT, &alloc)
            .expect("verify safe plain compute kernel");

        let msl_default = emit_msl_safe(&safe2, MslOpts::new("plain_no_rt"), &alloc).expect("emit plain MSL");
        assert!(!msl_default.as_str().contains("#include <metal_raytracing>"));
        assert!(!msl_default.as_str().contains("struct RtHit"));
        msl_default.free(&alloc);

        let msl_rt = emit_msl_safe(&safe2, MslOpts::new("plain_with_rt").with_raytracing(true), &alloc)
            .expect("emit forced-RT MSL");
        assert!(msl_rt.as_str().contains("#include <metal_raytracing>"), "{}", msl_rt.as_str());
        assert!(msl_rt.as_str().contains("struct RtHit {"), "{}", msl_rt.as_str());
        assert!(msl_rt.as_str().contains("_gpu_trace_closest("), "{}", msl_rt.as_str());
        assert!(msl_rt.as_str().contains("_gpu_trace_occluded("), "{}", msl_rt.as_str());
        maybe_metal_syntax_check(msl_rt.as_str(), "forced_rt_preamble_on_compute_kernel");
        msl_rt.free(&alloc);
        safe2.free(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn emit_wgsl_safe_writable_texture_and_binding_helpers_zero_leaks() {
    let default_wgsl = WgslOpts::new("default_wgsl");
    assert!(!default_wgsl.has_raytracing);
    assert_eq!(default_wgsl.writable_texture_mask, 0);
    assert!(!default_wgsl.is_writable_texture(0));

    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(
        Conv::GpuKernel,
        Variadic::No,
        &[
            Param::of(Ty::TEX2D),
            Param::of(Ty::TEX2D),
            Param::of(Ty::ptr_in(AddrSpace::Global)),
        ],
        &[],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let _in_tex = b.param(Ty::TEX2D);
    let _out_tex = b.param(Ty::TEX2D);
    let out_buf = b.param(Ty::ptr_in(AddrSpace::Global));
    let gid = b.gpu_builtin(Ty::I32, GpuBuiltinKind::GlobalId);
    b.store(Flags::NONE, gid, out_buf, 0, MemAttrs::default());
    b.ret(&[]);

    let func = b.finish().expect("build WGSL writable texture kernel");
    let verified = verify_in(func.view(), TestHeap).expect("verify WGSL writable texture kernel");

    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let safe = verify_and_harden_gpu_kernel(verified, GpuSafetyPolicy::DEFAULT, &alloc)
            .expect("verify safe WGSL writable texture kernel");

        let wgsl_opts = WgslOpts::new("tex_write_cs")
            .with_workgroup_size(8, 8, 1)
            .with_writable_texture(1);
        assert!(!wgsl_opts.is_writable_texture(0));
        assert!(wgsl_opts.is_writable_texture(1));

        let wgsl = emit_wgsl_safe(&safe, wgsl_opts, &alloc).expect("emit safe WGSL writable texture");
        let src = wgsl.as_str();
        assert!(src.contains("@group(0) @binding(0) var v0: texture_2d<f32>;"), "missing sampled tex:\n{src}");
        assert!(
            src.contains("@group(0) @binding(1) var v1: texture_storage_2d<rgba16float, write>;"),
            "missing writable rgba16float storage texture:\n{src}"
        );
        assert!(
            src.contains("@group(0) @binding(2) var<storage, read_write> v2: array<u32>;"),
            "missing storage buffer:\n{src}"
        );
        assert!(src.contains("@compute @workgroup_size(8, 8, 1)"), "missing workgroup size:\n{src}");
        wgsl.free(&alloc);

        // Verify standalone writable texture binding helpers for both MSL and WGSL.
        let mut msl_decl = blaze_own::UnmanagedString::new();
        crate::msl::emit_msl_texture2d_write_binding(&mut msl_decl, "out_tex", 3, &alloc);
        assert_eq!(msl_decl.as_str(), "texture2d<float, access::write> out_tex [[texture(3)]]");
        msl_decl.free(&alloc);

        let mut wgsl_decl = blaze_own::UnmanagedString::new();
        crate::wgsl::emit_wgsl_texture2d_write_binding(&mut wgsl_decl, 0, 4, "out_tex", &alloc);
        assert_eq!(
            wgsl_decl.as_str(),
            "@group(0) @binding(4) var out_tex: texture_storage_2d<rgba16float, write>;\n"
        );
        wgsl_decl.free(&alloc);

        safe.free(&alloc);
    });
    counting.assert_empty();
}

// =================================================================================================
// 5. Wave-1 GPU Language Features: Workgroup-Shared SRAM, Material Enum Switch, Binary Archive Key
// =================================================================================================

#[test]
fn safe_gpu_shared_memory_budget_cert_and_msl_wgsl_spirv_emission_zero_leaks() {
    assert_eq!(DEFAULT_MAX_SHARED_BYTES, 32_768);

    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::GpuKernel, Variadic::No, &[Param::of(Ty::ptr_in(AddrSpace::Global))], &[]);
    b.set_signature(sig);
    let b0 = b.create_block(BlockKind::Normal);
    b.begin(b0);
    let out_buf = b.param(Ty::ptr_in(AddrSpace::Global));
    let gid = b.gpu_builtin(Ty::I32, GpuBuiltinKind::GlobalId);
    b.store(Flags::NONE, gid, out_buf, 0, MemAttrs::default());
    b.ret(&[]);
    let func = b.finish().expect("build shared-SRAM compute kernel");
    let verified = verify_in(func.view(), TestHeap).expect("verify shared-SRAM compute kernel");

    let exact_32k = [SharedBufferSpec::new("sram_32k", SharedElemTy::F32, 8_192)];
    assert_eq!(exact_32k[0].total_bytes(), Some(32_768));
    assert!(exact_32k[0].is_power_of_two_len());

    let over_64k = [SharedBufferSpec::new("sram_64k", SharedElemTy::F32, 16_384)];
    assert_eq!(over_64k[0].total_bytes(), Some(65_536));

    let fft_buffers = [
        SharedBufferSpec::new("fft_complex", SharedElemTy::Vec2F32, 128),
        SharedBufferSpec::new("fft_real", SharedElemTy::F32, 128),
        SharedBufferSpec::new("fft_half", SharedElemTy::F16, 64),
        SharedBufferSpec::new("fft_idx", SharedElemTy::U32, 128),
        SharedBufferSpec::new("fft_quad", SharedElemTy::Vec4F32, 32),
    ];
    let fft_alt_len = [SharedBufferSpec::new("fft_complex", SharedElemTy::Vec2F32, 256)];
    let fft_alt_name = [SharedBufferSpec::new("fft_other", SharedElemTy::Vec2F32, 128)];
    let zero_len = [SharedBufferSpec::new("bad_zero", SharedElemTy::F32, 0)];
    let empty_name = [SharedBufferSpec::new("", SharedElemTy::F32, 16)];
    let dup_names = [
        SharedBufferSpec::new("dup_buf", SharedElemTy::F32, 16),
        SharedBufferSpec::new("dup_buf", SharedElemTy::U32, 16),
    ];

    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);

        // 1. Exact 32 KiB SRAM passes under the default Apple Silicon / WGSL budget!
        let ok_32k = verify_and_harden_gpu_kernel(
            verified,
            GpuSafetyPolicy::DEFAULT.with_shared_buffers(&exact_32k),
            &alloc,
        )
        .expect("32 KiB shared buffer must fit default budget");
        assert_eq!(ok_32k.cert().shared_memory_bytes, 32_768);
        assert_eq!(ok_32k.cert().shared_buffer_count, 1);
        ok_32k.free(&alloc);

        // 2. 64 KiB SRAM is rejected with typed `SharedMemoryBudgetExceeded`!
        let err_64k = verify_and_harden_gpu_kernel(
            verified,
            GpuSafetyPolicy::DEFAULT.with_shared_buffers(&over_64k),
            &alloc,
        );
        assert!(
            matches!(
                err_64k,
                Err(GpuSafetyError::SharedMemoryBudgetExceeded { required: 65_536, max: 32_768 })
            ),
            "expected SharedMemoryBudgetExceeded for 64 KiB, got {err_64k:?}"
        );
        if let Ok(k) = err_64k {
            k.free(&alloc);
        }

        // 2b. Planted-bug control: `SkipBoundsAndPodCheck` misses the 64 KiB overflow (Rule 43).
        let planted_64k = verify_and_harden_gpu_kernel_planted(
            verified,
            GpuSafetyPolicy::DEFAULT.with_shared_buffers(&over_64k),
            Plant(SafetyPlant::SkipBoundsAndPodCheck),
            &alloc,
        )
        .expect("planted SkipBoundsAndPodCheck bypasses shared memory budget check");
        planted_64k.free(&alloc);

        // 3. Raising `max_shared_bytes` to 65_536 allows 64 KiB cleanly.
        let ok_64k = verify_and_harden_gpu_kernel(
            verified,
            GpuSafetyPolicy::DEFAULT
                .with_shared_buffers(&over_64k)
                .with_max_shared_bytes(65_536),
            &alloc,
        )
        .expect("64 KiB shared buffer passes with 64 KiB policy");
        assert_eq!(ok_64k.cert().shared_memory_bytes, 65_536);
        ok_64k.free(&alloc);

        // 4. Invalid specs (`len == 0`, empty name, duplicate names) fail loudly.
        for bad in [&zero_len[..], &empty_name[..], &dup_names[..]] {
            let res = verify_and_harden_gpu_kernel(
                verified,
                GpuSafetyPolicy::DEFAULT.with_shared_buffers(bad),
                &alloc,
            );
            assert!(
                matches!(res, Err(GpuSafetyError::InvalidPolicy { .. })),
                "expected InvalidPolicy, got {res:?}"
            );
            if let Ok(k) = res {
                k.free(&alloc);
            }
        }

        // 5. Rule-74 guard: passing > 32 KiB via emit opts on a default-policy kernel is rejected!
        let default_kernel = verify_and_harden_gpu_kernel(verified, GpuSafetyPolicy::DEFAULT, &alloc)
            .expect("verify default kernel");
        let emit_over_err = emit_msl_safe(
            &default_kernel,
            MslOpts::new("over_sram").with_shared_buffers(&over_64k),
            &alloc,
        );
        assert!(
            matches!(
                emit_over_err,
                Err(EmitError::Safety(GpuSafetyError::SharedMemoryBudgetExceeded {
                    required: 65_536,
                    max: 32_768
                }))
            ),
            "expected EmitError::Safety(SharedMemoryBudgetExceeded), got {emit_over_err:?}"
        );
        if let Ok(s) = emit_over_err {
            s.free(&alloc);
        }

        // 6. Cert digest determinism & sensitivity to shared buffer name, len, and budget.
        let k_fft_1 = verify_and_harden_gpu_kernel(
            verified,
            GpuSafetyPolicy::DEFAULT.with_shared_buffers(&fft_buffers[..1]),
            &alloc,
        )
        .expect("verify fft_1");
        let k_fft_2 = verify_and_harden_gpu_kernel(
            verified,
            GpuSafetyPolicy::DEFAULT.with_shared_buffers(&fft_buffers[..1]),
            &alloc,
        )
        .expect("verify fft_2");
        let k_fft_len = verify_and_harden_gpu_kernel(
            verified,
            GpuSafetyPolicy::DEFAULT.with_shared_buffers(&fft_alt_len),
            &alloc,
        )
        .expect("verify fft_alt_len");
        let k_fft_name = verify_and_harden_gpu_kernel(
            verified,
            GpuSafetyPolicy::DEFAULT.with_shared_buffers(&fft_alt_name),
            &alloc,
        )
        .expect("verify fft_alt_name");
        assert_eq!(k_fft_1.cert(), k_fft_2.cert(), "cert must be deterministic");
        assert_ne!(k_fft_1.cert().digest, default_kernel.cert().digest);
        assert_ne!(k_fft_1.cert().digest, k_fft_len.cert().digest);
        assert_ne!(k_fft_1.cert().digest, k_fft_name.cert().digest);
        k_fft_1.free(&alloc);
        k_fft_2.free(&alloc);
        k_fft_len.free(&alloc);
        k_fft_name.free(&alloc);
        default_kernel.free(&alloc);

        // 7. Full MSL 4.1 + WGSL + validated SPIR-V 1.6 emission for 128-element FFT SRAM buffers!
        let fft_safe = verify_and_harden_gpu_kernel(
            verified,
            GpuSafetyPolicy::DEFAULT.with_shared_buffers(&fft_buffers),
            &alloc,
        )
        .expect("verify FFT SRAM kernel");
        assert_eq!(fft_safe.cert().shared_memory_bytes, 2_688);
        assert_eq!(fft_safe.cert().shared_buffer_count, 5);

        let msl = emit_msl_safe(
            &fft_safe,
            MslOpts::new("fft_radix2").with_shared_buffers(&fft_buffers),
            &alloc,
        )
        .expect("emit FFT MSL");
        let msl_src = msl.as_str();
        assert!(msl_src.contains("threadgroup float2 fft_complex[128];"), "{msl_src}");
        assert!(msl_src.contains("threadgroup float fft_real[128];"), "{msl_src}");
        assert!(msl_src.contains("threadgroup half fft_half[64];"), "{msl_src}");
        assert!(msl_src.contains("threadgroup uint fft_idx[128];"), "{msl_src}");
        assert!(msl_src.contains("threadgroup float4 fft_quad[32];"), "{msl_src}");
        maybe_metal_syntax_check(msl_src, "fft_shared_sram");
        msl.free(&alloc);

        // Passing default `WgslOpts::new(...)` inherits verified `fft_safe.shared_buffers()` cleanly.
        let wgsl = emit_wgsl_safe(&fft_safe, WgslOpts::new("fft_radix2"), &alloc)
            .expect("emit FFT WGSL");
        let wgsl_src = wgsl.as_str();
        assert!(wgsl_src.contains("enable f16;"), "{wgsl_src}");
        assert!(wgsl_src.contains("var<workgroup> fft_complex: array<vec2<f32>, 128>;"), "{wgsl_src}");
        assert!(wgsl_src.contains("var<workgroup> fft_real: array<f32, 128>;"), "{wgsl_src}");
        assert!(wgsl_src.contains("var<workgroup> fft_half: array<f16, 64>;"), "{wgsl_src}");
        assert!(wgsl_src.contains("var<workgroup> fft_idx: array<u32, 128>;"), "{wgsl_src}");
        assert!(wgsl_src.contains("var<workgroup> fft_quad: array<vec4<f32>, 32>;"), "{wgsl_src}");
        wgsl.free(&alloc);

        let spv = emit_spirv_safe(
            &fft_safe,
            SpirvOpts::new("fft_radix2").with_shared_buffers(&fft_buffers),
            &alloc,
        )
        .expect("emit FFT SPIR-V");
        let _stats = validate_spirv(spv.as_words(), &alloc).expect("FFT SPIR-V validates");
        let mut type_arrays = 0u32;
        let mut wg_ptrs = 0u32;
        let mut wg_vars = 0u32;
        let words = spv.as_words();
        let mut pc = 5usize;
        while pc < words.len() {
            let wc = (words[pc] >> 16) as usize;
            let op = (words[pc] & 0xffff) as u16;
            match op {
                28 => type_arrays += 1, // OpTypeArray
                32 if wc >= 4 && words[pc + 2] == STORAGE_WORKGROUP => wg_ptrs += 1, // OpTypePointer Workgroup
                59 if wc >= 4 && words[pc + 3] == STORAGE_WORKGROUP => wg_vars += 1, // OpVariable Workgroup
                _ => {}
            }
            pc += wc;
        }
        assert!(type_arrays >= 5, "expected >= 5 OpTypeArray instructions, got {type_arrays}");
        assert!(wg_ptrs >= 5, "expected >= 5 OpTypePointer Workgroup instructions, got {wg_ptrs}");
        assert!(wg_vars >= 5, "expected >= 5 OpVariable Workgroup instructions, got {wg_vars}");
        spv.free(&alloc);

        fft_safe.free(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn material_enum_nine_arm_switch_dense_and_sparse_msl_wgsl_spirv_and_uniformity_zero_leaks() {
    #[derive(Clone, Copy)]
    enum TagSource {
        UniformConst,
        VaryingGlobalId,
        VaryingMutableLoad,
    }

    fn try_build_material_switch_kernel(
        discriminants: &[u128],
        tag_src: TagSource,
        barrier_arm: Option<usize>,
    ) -> Result<Func<TestHeap>, blaze_lir::BuildError> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::GpuKernel,
            Variadic::No,
            &[
                Param::of(Ty::ptr_in(AddrSpace::Constant)),
                Param::of(Ty::ptr_in(AddrSpace::Global)),
            ],
            &[],
        );
        b.set_signature(sig);

        let b_entry = b.create_block(BlockKind::Normal);
        let mut arm_blocks = StdVec::with_capacity(discriminants.len());
        for _ in discriminants {
            arm_blocks.push(b.create_block(BlockKind::Normal));
        }
        let b_def = b.create_block(BlockKind::Normal);
        let b_merge = b.create_block(BlockKind::Normal);

        b.begin(b_entry);
        let const_buf = b.param(Ty::ptr_in(AddrSpace::Constant));
        let global_buf = b.param(Ty::ptr_in(AddrSpace::Global));
        let tag = match tag_src {
            TagSource::UniformConst => b.load(Ty::I32, Flags::NONE, const_buf, 0, MemAttrs::default()),
            TagSource::VaryingGlobalId => b.gpu_builtin(Ty::I32, GpuBuiltinKind::GlobalId),
            TagSource::VaryingMutableLoad => {
                b.load(Ty::I32, Flags::NONE, global_buf, 0, MemAttrs::default())
            }
        };
        let empty_args: &[blaze_lir::Value] = &[];
        let mut cases = StdVec::with_capacity(discriminants.len());
        for (&disc, &blk) in discriminants.iter().zip(arm_blocks.iter()) {
            cases.push((disc, (blk, empty_args)));
        }
        b.switch(tag, (b_def, empty_args), &cases);

        for (i, &blk) in arm_blocks.iter().enumerate() {
            b.begin(blk);
            if barrier_arm == Some(i) {
                b.gpu_barrier(
                    Flags::NONE.with_ordering(Ordering::AcqRel),
                    gpu_barrier::SCOPE_WORKGROUP | gpu_barrier::MEM_SHARED,
                );
            }
            let shaded = b.iconst(Ty::I32, ((i as u128) + 1) * 100);
            b.jump((b_merge, &[shaded]));
        }

        b.begin(b_def);
        let fallback = b.iconst(Ty::I32, 999);
        b.jump((b_merge, &[fallback]));

        b.begin(b_merge);
        let out_val = b.param(Ty::I32);
        b.store(Flags::NONE, out_val, global_buf, 0, MemAttrs::default());
        b.ret(&[]);

        b.finish()
    }

    fn build_material_switch_kernel(
        discriminants: &[u128],
        tag_src: TagSource,
        barrier_arm: Option<usize>,
    ) -> Func<TestHeap> {
        try_build_material_switch_kernel(discriminants, tag_src, barrier_arm)
            .expect("build material switch kernel")
    }

    // 1. Dense 9-arm `Material` enum (`Hull = 0` .. `WetGlass = 8`) across MSL, WGSL, and SPIR-V 1.6!
    let dense_materials: [u128; 9] = [0, 1, 2, 3, 4, 5, 6, 7, 8];
    let dense_func = build_material_switch_kernel(&dense_materials, TagSource::VaryingGlobalId, None);
    let dense_verified = verify_in(dense_func.view(), TestHeap).expect("verify dense material switch");

    // 2. Sparse enum discriminants (`0, 17, 256, 4096`) across MSL, WGSL, and SPIR-V 1.6!
    let sparse_materials: [u128; 4] = [0, 17, 256, 4096];
    let sparse_func =
        build_material_switch_kernel(&sparse_materials, TagSource::VaryingGlobalId, None);
    let sparse_verified =
        verify_in(sparse_func.view(), TestHeap).expect("verify sparse material switch");

    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);

        // Dense 9-arm check.
        let dense_safe = verify_and_harden_gpu_kernel(dense_verified, GpuSafetyPolicy::DEFAULT, &alloc)
            .expect("verify safe dense 9-arm material switch");

        let msl = emit_msl_safe(&dense_safe, MslOpts::new("shade_material"), &alloc)
            .expect("emit 9-arm Material MSL");
        let msl_src = msl.as_str();
        assert!(msl_src.contains("switch (uint(v"), "expected structured MSL switch:\n{msl_src}");
        for arm in 0..9u32 {
            let needle = std::format!("case {arm}u: {{");
            assert!(msl_src.contains(&needle), "missing `{needle}` in MSL:\n{msl_src}");
        }
        assert!(msl_src.contains("default: {"), "missing default arm in MSL:\n{msl_src}");
        assert!(msl_src.contains("break;"), "missing break in MSL switch:\n{msl_src}");
        maybe_metal_syntax_check(msl_src, "material_enum_9_arm_switch");
        msl.free(&alloc);

        let wgsl = emit_wgsl_safe(&dense_safe, WgslOpts::new("shade_material"), &alloc)
            .expect("emit 9-arm Material WGSL");
        let wgsl_src = wgsl.as_str();
        assert!(wgsl_src.contains("switch (u32(v"), "expected structured WGSL switch:\n{wgsl_src}");
        for arm in 0..9u32 {
            let needle = std::format!("case {arm}u: {{");
            assert!(wgsl_src.contains(&needle), "missing `{needle}` in WGSL:\n{wgsl_src}");
        }
        assert!(wgsl_src.contains("default: {"), "missing default arm in WGSL:\n{wgsl_src}");
        assert!(wgsl_src.contains("break;"), "missing break in WGSL switch:\n{wgsl_src}");
        wgsl.free(&alloc);

        let spv = emit_spirv_safe(&dense_safe, SpirvOpts::new("shade_material"), &alloc)
            .expect("emit 9-arm Material SPIR-V");
        let _stats = validate_spirv(spv.as_words(), &alloc).expect("9-arm Material SPIR-V validates");
        let words = spv.as_words();
        let mut found_switch_9 = false;
        let mut pc = 5usize;
        while pc < words.len() {
            let wc = (words[pc] >> 16) as usize;
            let op = (words[pc] & 0xffff) as u16;
            if op == 251 /* OpSwitch */ && wc == 1 + 1 + 1 + 9 * 2 {
                found_switch_9 = true;
            }
            pc += wc;
        }
        assert!(found_switch_9, "expected SPIR-V OpSwitch with 9 material arms");
        spv.free(&alloc);
        dense_safe.free(&alloc);

        // Sparse discriminant check.
        let sparse_safe =
            verify_and_harden_gpu_kernel(sparse_verified, GpuSafetyPolicy::DEFAULT, &alloc)
                .expect("verify safe sparse switch");
        let smsl = emit_msl_safe(&sparse_safe, MslOpts::new("shade_sparse"), &alloc)
            .expect("emit sparse MSL");
        assert!(smsl.as_str().contains("case 17u: {"), "{}", smsl.as_str());
        assert!(smsl.as_str().contains("case 4096u: {"), "{}", smsl.as_str());
        maybe_metal_syntax_check(smsl.as_str(), "material_enum_sparse_switch");
        smsl.free(&alloc);

        let swgsl = emit_wgsl_safe(&sparse_safe, WgslOpts::new("shade_sparse"), &alloc)
            .expect("emit sparse WGSL");
        assert!(swgsl.as_str().contains("case 17u: {"), "{}", swgsl.as_str());
        assert!(swgsl.as_str().contains("case 4096u: {"), "{}", swgsl.as_str());
        swgsl.free(&alloc);

        let sspv = emit_spirv_safe(&sparse_safe, SpirvOpts::new("shade_sparse"), &alloc)
            .expect("emit sparse SPIR-V");
        let _sstats = validate_spirv(sspv.as_words(), &alloc).expect("sparse SPIR-V validates");
        sspv.free(&alloc);
        sparse_safe.free(&alloc);

        // 3. Uniformity verification on 9-arm `Material` switch:
        //    3a. Thread-varying `GlobalId` tag + `workgroup_barrier` inside `Material::Brass` (arm 5)
        //        is already refused by LIR's built-in GPU verifier!
        let div_gid_res =
            try_build_material_switch_kernel(&dense_materials, TagSource::VaryingGlobalId, Some(5));
        assert!(
            div_gid_res.is_err(),
            "expected LIR verifier to refuse divergent GlobalId barrier in Material switch arm"
        );

        //    3b. Thread-varying mutable-buffer `Material` tag + `workgroup_barrier` -> REJECTED by
        //        full `verify_and_harden_gpu_kernel`, AND missed by planted `SkipUniformityCheck`!
        let div_load_func =
            build_material_switch_kernel(&dense_materials, TagSource::VaryingMutableLoad, Some(5));
        let div_load_verified = verify_in(div_load_func.view(), TestHeap)
            .expect("blaze_lir::verify_in accepts mutable load");
        let div_load_err =
            verify_and_harden_gpu_kernel(div_load_verified, GpuSafetyPolicy::DEFAULT, &alloc);
        assert!(
            matches!(
                div_load_err,
                Err(GpuSafetyError::DivergentBarrier {
                    op: Op::GpuBarrier,
                    required: Uniformity::Uniform,
                    actual: Uniformity::Varying,
                    ..
                })
            ),
            "expected DivergentBarrier on mutable-load Material switch, got {div_load_err:?}"
        );
        if let Ok(k) = div_load_err {
            k.free(&alloc);
        }
        let planted_skip = verify_and_harden_gpu_kernel_planted(
            div_load_verified,
            GpuSafetyPolicy::DEFAULT,
            Plant(SafetyPlant::SkipUniformityCheck),
            &alloc,
        )
        .expect("planted SkipUniformityCheck misses divergent Material switch barrier");
        planted_skip.free(&alloc);

        //    3c. Workgroup-uniform `Constant` tag + `workgroup_barrier` inside `Material::Brass` -> ACCEPTED!
        let unif_func =
            build_material_switch_kernel(&dense_materials, TagSource::UniformConst, Some(5));
        let unif_verified = verify_in(unif_func.view(), TestHeap).expect("verify uniform switch");
        let unif_safe = verify_and_harden_gpu_kernel(unif_verified, GpuSafetyPolicy::DEFAULT, &alloc)
            .expect("uniform Material switch arm with workgroup_barrier must be accepted");
        assert_eq!(unif_safe.cert().uniform_barriers, 1);
        let unif_msl = emit_msl_safe(&unif_safe, MslOpts::new("uniform_material"), &alloc)
            .expect("emit uniform Material MSL");
        assert!(unif_msl.as_str().contains("threadgroup_barrier(mem_flags::mem_threadgroup);"));
        maybe_metal_syntax_check(unif_msl.as_str(), "uniform_material_switch_barrier");
        unif_msl.free(&alloc);
        unif_safe.free(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn binary_archive_key_is_deterministic_and_device_and_target_sensitive_zero_leaks() {
    fn make_kernel(k: u128) -> Func<TestHeap> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::GpuKernel, Variadic::No, &[Param::of(Ty::ptr_in(AddrSpace::Global))], &[]);
        b.set_signature(sig);
        let b0 = b.create_block(BlockKind::Normal);
        b.begin(b0);
        let buf = b.param(Ty::ptr_in(AddrSpace::Global));
        let val = b.iconst(Ty::I32, k);
        b.store(Flags::NONE, val, buf, 0, MemAttrs::default());
        b.ret(&[]);
        b.finish().expect("build archive key kernel")
    }

    let f1 = make_kernel(42);
    let f2 = make_kernel(99);
    let v1 = verify_in(f1.view(), TestHeap).expect("verify f1");
    let v2 = verify_in(f2.view(), TestHeap).expect("verify f2");

    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let msl_v1 = compile_shader_blob(
            v1,
            ShaderBlobOpts {
                canonical_path: "boat::water_fft_cs",
                target: ShaderTarget::Msl,
                entry_point: "water_fft",
                workgroup_size: [64, 1, 1],
                uniform_schema_hash: UniformSchemaHash::NONE,
                uniform_layout: None,
            },
            &alloc,
        )
        .expect("compile msl_v1");
        let msl_v2 = compile_shader_blob(
            v2,
            ShaderBlobOpts {
                canonical_path: "boat::water_fft_cs",
                target: ShaderTarget::Msl,
                entry_point: "water_fft",
                workgroup_size: [64, 1, 1],
                uniform_schema_hash: UniformSchemaHash::NONE,
                uniform_layout: None,
            },
            &alloc,
        )
        .expect("compile msl_v2");
        let wgsl_v1 = compile_shader_blob(
            v1,
            ShaderBlobOpts {
                canonical_path: "boat::water_fft_cs",
                target: ShaderTarget::Wgsl,
                entry_point: "water_fft",
                workgroup_size: [64, 1, 1],
                uniform_schema_hash: UniformSchemaHash::NONE,
                uniform_layout: None,
            },
            &alloc,
        )
        .expect("compile wgsl_v1");

        let k_m4_a = binary_archive_key(&msl_v1, "Apple M4 Max");
        let k_m4_b = binary_archive_key(&msl_v1, "Apple M4 Max");
        let k_m3 = binary_archive_key(&msl_v1, "Apple M3 Pro");
        let k_edited = binary_archive_key(&msl_v2, "Apple M4 Max");
        let k_wgsl = binary_archive_key(&wgsl_v1, "Apple M4 Max");

        assert_eq!(k_m4_a, k_m4_b, "binary_archive_key must be deterministic");
        assert_ne!(k_m4_a, k_m3, "binary_archive_key must be device-name sensitive");
        assert_ne!(k_m4_a, k_edited, "binary_archive_key must be shader-content sensitive");
        assert_ne!(k_m4_a, k_wgsl, "binary_archive_key must be target sensitive");

        msl_v1.free(&alloc);
        msl_v2.free(&alloc);
        wgsl_v1.free(&alloc);
    });
    counting.assert_empty();
}

// =================================================================================================
// 9. Wave 1E: TinyWGSL Uniformity Soundness Fixes, Planted Controls & Interprocedural RPO Summaries
// =================================================================================================

#[test]
fn tinywgsl_infinite_loop_branch_barrier_is_rejected_and_planted_control_slips_through() {
    // Bug 1a: `if local_id == 0 { loop {} } workgroup_barrier();`
    // Without the non-terminating postdom fix, `postdom.idom(block0) == block2`, so `block2`
    // falsely looks uniform and the barrier slips through (GPU deadlock!).
    let inf_loop_branch_lir = r#"
func ptr64 sig s0 attrs [nounwind] features ""
sig s0 = gpu_kernel () -> ()
block0 normal:
  v0 = gpu_builtin i32 1
  v1 = iconst i32 0
  v2 = icmp i1 eq, v0, v1
  br v2, block1(), block2()
block1 normal:
  jump block1()
block2 normal:
  gpu_barrier.acq_rel 5
  return ()
"#;
    let parsed = blaze_lir::parse::parse_in(inf_loop_branch_lir, TestHeap)
        .expect("parse infinite-loop branch LIR");

    // `blaze-lir`'s built-in `verify_gpu_convergence` MUST also reject this deadlock!
    assert!(
        verify_in(parsed.view(), TestHeap).is_err(),
        "expected blaze_lir::verify_in to reject post-infinite-loop divergent barrier"
    );

    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let err = verify_uniformity(parsed.view(), GpuSafetyPolicy::DEFAULT, &alloc);
        assert!(
            matches!(
                err,
                Err(GpuSafetyError::DivergentBarrier {
                    block: Block(2),
                    op: Op::GpuBarrier,
                    required: Uniformity::Uniform,
                    actual: Uniformity::Varying,
                    ..
                })
            ),
            "expected DivergentBarrier after non-terminating branch, got {err:?}"
        );
        if let Ok(r) = err {
            r.free(&alloc);
        }

        // Planted-bug control (Rule 43): `SkipInfiniteLoopPostdomFix` lets the deadlock slip through!
        let planted = verify_uniformity_planted(
            parsed.view(),
            GpuSafetyPolicy::DEFAULT,
            Plant(SafetyPlant::SkipInfiniteLoopPostdomFix),
            &alloc,
        )
        .expect("planted SkipInfiniteLoopPostdomFix must miss post-infinite-loop barrier deadlock");
        assert_eq!(planted.block_uniformity(Block(2)), Uniformity::Uniform);
        planted.free(&alloc);
    });
    counting.assert_empty();

    // Bug 1b: Divergent branch inside an exit-less loop (`!postdom.is_reachable(block1)`) with a
    // barrier in the branch body -> rejected by both `verify_in` and `verify_uniformity`!
    let exitless_loop_lir = r#"
func ptr64 sig s0 attrs [nounwind] features ""
sig s0 = gpu_kernel () -> ()
block0 normal:
  v0 = gpu_builtin i32 1
  v1 = iconst i32 0
  jump block1()
block1 normal:
  v3 = icmp i1 eq, v0, v1
  br v3, block2(), block1()
block2 normal:
  gpu_barrier.acq_rel 5
  jump block1()
"#;
    let parsed_exitless = blaze_lir::parse::parse_in(exitless_loop_lir, TestHeap)
        .expect("parse exit-less loop branch LIR");
    assert!(
        verify_in(parsed_exitless.view(), TestHeap).is_err(),
        "expected blaze_lir::verify_in to reject divergent barrier inside exit-less loop"
    );
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let err = verify_uniformity(parsed_exitless.view(), GpuSafetyPolicy::DEFAULT, &alloc);
        assert!(
            matches!(
                err,
                Err(GpuSafetyError::DivergentBarrier {
                    block: Block(2),
                    op: Op::GpuBarrier,
                    required: Uniformity::Uniform,
                    actual: Uniformity::Varying,
                    ..
                })
            ),
            "expected DivergentBarrier inside exit-less loop, got {err:?}"
        );
        if let Ok(r) = err {
            r.free(&alloc);
        }
    });
    counting.assert_empty();

    // Bug 1c: End-to-end `verify_and_harden_gpu_kernel` with a mutable global load guarding an
    // infinite loop vs post-branch barrier -> rejected normally, slips through planted control!
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::GpuKernel, Variadic::No, &[Param::of(Ty::ptr_in(AddrSpace::Global))], &[]);
    b.set_signature(sig);
    let b0 = b.create_block(BlockKind::Normal);
    let b_inf = b.create_block(BlockKind::Normal);
    let b_bar = b.create_block(BlockKind::Normal);
    b.begin(b0);
    let buf = b.param(Ty::ptr_in(AddrSpace::Global));
    let flag = b.load(Ty::I32, Flags::NONE, buf, 0, MemAttrs::default());
    let zero = b.iconst(Ty::I32, 0);
    let cond = b.icmp(IntCond::Ne, flag, zero);
    b.br(Flags::NONE, cond, (b_inf, &[]), (b_bar, &[]));
    b.begin(b_inf);
    b.jump((b_inf, &[]));
    b.begin(b_bar);
    b.gpu_barrier(
        Flags::NONE.with_ordering(Ordering::AcqRel),
        gpu_barrier::SCOPE_WORKGROUP | gpu_barrier::MEM_SHARED,
    );
    b.ret(&[]);
    let func = b.finish().expect("build mutable-load infinite-loop barrier kernel");
    let verified = verify_in(func.view(), TestHeap).expect("verify_in accepts mutable load");

    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let err = verify_and_harden_gpu_kernel(verified, GpuSafetyPolicy::DEFAULT, &alloc);
        assert!(
            matches!(
                err,
                Err(GpuSafetyError::DivergentBarrier {
                    block: Block(2),
                    op: Op::GpuBarrier,
                    required: Uniformity::Uniform,
                    actual: Uniformity::Varying,
                    ..
                })
            ),
            "expected verify_and_harden_gpu_kernel to reject post-infinite-loop barrier, got {err:?}"
        );
        if let Ok(k) = err {
            k.free(&alloc);
        }

        let planted = verify_and_harden_gpu_kernel_planted(
            verified,
            GpuSafetyPolicy::DEFAULT,
            Plant(SafetyPlant::SkipInfiniteLoopPostdomFix),
            &alloc,
        )
        .expect("planted SkipInfiniteLoopPostdomFix must slip through full pipeline");
        planted.free(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn tinywgsl_direct_branch_edge_param_taint_and_addrspace_cast_provenance() {
    // Bug 2a: Direct divergent `br cond, block1(const_0), block1(const_1)` into merge block1(p),
    // followed by `if p != 0 { workgroup_barrier(); }`.
    let direct_merge_lir = r#"
func ptr64 sig s0 attrs [nounwind] features ""
sig s0 = gpu_kernel () -> ()
block0 normal:
  v0 = gpu_builtin i32 1
  v1 = iconst i32 0
  v2 = iconst i32 1
  v3 = icmp i1 eq, v0, v1
  br v3, block1(v1), block1(v2)
block1 normal:
  v5 = param i32
  v6 = icmp i1 ne, v5, v1
  br v6, block2(), block3()
block2 normal:
  gpu_barrier.acq_rel 5
  jump block3()
block3 normal:
  return ()
"#;
    let parsed = blaze_lir::parse::parse_in(direct_merge_lir, TestHeap)
        .expect("parse direct branch-to-merge LIR");

    // `blaze-lir`'s built-in `verify_gpu_convergence` MUST also reject this!
    assert!(
        verify_in(parsed.view(), TestHeap).is_err(),
        "expected blaze_lir::verify_in to taint direct branch-to-merge block param"
    );

    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let err = verify_uniformity(parsed.view(), GpuSafetyPolicy::DEFAULT, &alloc);
        assert!(
            matches!(
                err,
                Err(GpuSafetyError::DivergentBarrier {
                    block: Block(2),
                    op: Op::GpuBarrier,
                    required: Uniformity::Uniform,
                    actual: Uniformity::Varying,
                    ..
                })
            ),
            "expected DivergentBarrier via tainted direct-branch merge param, got {err:?}"
        );
        if let Ok(r) = err {
            r.free(&alloc);
        }

        // Planted-bug control: `SkipBranchEdgeTaint` drops `branch_lvl` on block1's param v5!
        let planted = verify_uniformity_planted(
            parsed.view(),
            GpuSafetyPolicy::DEFAULT,
            Plant(SafetyPlant::SkipBranchEdgeTaint),
            &alloc,
        )
        .expect("planted SkipBranchEdgeTaint must leave direct-branch block param uniform");
        assert_eq!(planted.value_uniformity(5), Uniformity::Uniform);
        planted.free(&alloc);
    });
    counting.assert_empty();

    // Bug 2b: Direct divergent branch to a non-`ipdom` merge block (another arm exits early, so
    // `postdom.idom(b_div) == virtual_exit`, NOT `b_merge`) MUST still taint `b_merge`'s param!
    let mut bm = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig_m = bm.sig(Conv::GpuKernel, Variadic::No, &[Param::of(Ty::I32)], &[]);
    bm.set_signature(sig_m);
    let b_entry = bm.create_block(BlockKind::Normal);
    let b_div = bm.create_block(BlockKind::Normal);
    let b_unif = bm.create_block(BlockKind::Normal);
    let b_early = bm.create_block(BlockKind::Normal);
    let b_merge = bm.create_block(BlockKind::Normal);

    bm.begin(b_entry);
    let u_flag = bm.param(Ty::I32);
    let k0 = bm.iconst(Ty::I32, 0);
    let k1 = bm.iconst(Ty::I32, 1);
    let u_cond = bm.icmp(IntCond::Ne, u_flag, k0);
    bm.br(Flags::NONE, u_cond, (b_div, &[]), (b_unif, &[]));

    bm.begin(b_div);
    let lid = bm.gpu_builtin(Ty::I32, GpuBuiltinKind::LocalId);
    let v_cond = bm.icmp(IntCond::Eq, lid, k0);
    bm.br(Flags::NONE, v_cond, (b_merge, &[k0]), (b_early, &[]));

    bm.begin(b_unif);
    bm.jump((b_merge, &[k1]));

    bm.begin(b_early);
    bm.ret(&[]);

    bm.begin(b_merge);
    let merge_p = bm.param(Ty::I32);
    let _use_p = bm.binary(Op::Add, Flags::NONE, merge_p, k1);
    bm.ret(&[]);

    let non_ipdom_func = bm.finish().expect("build non-ipdom direct-branch merge kernel");
    let _ = verify_in(non_ipdom_func.view(), TestHeap).expect("verify non-ipdom merge kernel");

    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let report = verify_uniformity(non_ipdom_func.view(), GpuSafetyPolicy::DEFAULT, &alloc)
            .expect("no barrier in non-ipdom merge kernel");
        assert_eq!(
            report.value_uniformity(merge_p.index()),
            Uniformity::Varying,
            "direct divergent branch into non-ipdom merge block must taint block param"
        );
        report.free(&alloc);

        let planted = verify_uniformity_planted(
            non_ipdom_func.view(),
            GpuSafetyPolicy::DEFAULT,
            Plant(SafetyPlant::SkipBranchEdgeTaint),
            &alloc,
        )
        .expect("planted non-ipdom check");
        assert_eq!(
            planted.value_uniformity(merge_p.index()),
            Uniformity::Uniform,
            "planted SkipBranchEdgeTaint must miss non-ipdom branch-edge param taint"
        );
        planted.free(&alloc);
    });
    counting.assert_empty();

    // Bug 3: `Op::AddrSpaceCast` provenance (`ptr(global)` cast to `ptr(constant)` then loaded)
    // MUST still taint the load `Varying` and reject a barrier guarded by it!
    let mut bc = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig_c = bc.sig(
        Conv::GpuKernel,
        Variadic::No,
        &[Param::of(Ty::ptr_in(AddrSpace::Global))],
        &[],
    );
    bc.set_signature(sig_c);
    let c0 = bc.create_block(BlockKind::Normal);
    let c1 = bc.create_block(BlockKind::Normal);
    let c2 = bc.create_block(BlockKind::Normal);
    bc.begin(c0);
    let gptr = bc.param(Ty::ptr_in(AddrSpace::Global));
    let cast_ptr = bc.addrspace_cast(Ty::ptr_in(AddrSpace::Constant), gptr);
    let loaded_flag = bc.load(Ty::I32, Flags::NONE, cast_ptr, 0, MemAttrs::default());
    let zero = bc.iconst(Ty::I32, 0);
    let cond = bc.icmp(IntCond::Ne, loaded_flag, zero);
    bc.br(Flags::NONE, cond, (c1, &[]), (c2, &[]));
    bc.begin(c1);
    bc.gpu_barrier(
        Flags::NONE.with_ordering(Ordering::AcqRel),
        gpu_barrier::SCOPE_WORKGROUP | gpu_barrier::MEM_SHARED,
    );
    bc.jump((c2, &[]));
    bc.begin(c2);
    bc.ret(&[]);
    let cast_func = bc.finish().expect("build addrspace_cast provenance kernel");
    let _ = verify_in(cast_func.view(), TestHeap).expect("verify addrspace_cast kernel");

    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let err = verify_uniformity(cast_func.view(), GpuSafetyPolicy::DEFAULT, &alloc);
        assert!(
            matches!(
                err,
                Err(GpuSafetyError::DivergentBarrier {
                    block: Block(1),
                    op: Op::GpuBarrier,
                    required: Uniformity::Uniform,
                    actual: Uniformity::Varying,
                    ..
                })
            ),
            "expected DivergentBarrier on AddrSpaceCast(Global -> Constant) load, got {err:?}"
        );
        if let Ok(r) = err {
            r.free(&alloc);
        }

        let planted = verify_uniformity_planted(
            cast_func.view(),
            GpuSafetyPolicy::DEFAULT,
            Plant(SafetyPlant::SkipMutableLoadTaint),
            &alloc,
        )
        .expect("planted SkipMutableLoadTaint must miss AddrSpaceCast mutable load");
        planted.free(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn interprocedural_rpo_callee_summaries_enforce_convergence_and_preserve_uniform_returns() {
    use blaze_lir::flags::FloatCond;
    use blaze_lir::func::RefKind;

    // Helper 0 (`ref 0`): Pure `Conv::GpuDevice` math helper `(x: f32, gain: f32) -> f32` (NO barriers).
    let mut h0_b = Builder::<TestHeap, Full>::new_in(32, TestHeap);
    let h0_sig = h0_b.sig(
        Conv::GpuDevice,
        Variadic::No,
        &[Param::of(Ty::F32), Param::of(Ty::F32)],
        &[Param::of(Ty::F32)],
    );
    h0_b.set_signature(h0_sig);
    let h0_e = h0_b.create_block(BlockKind::Normal);
    h0_b.begin(h0_e);
    let x = h0_b.param(Ty::F32);
    let gain = h0_b.param(Ty::F32);
    let prod = h0_b.binary(Op::Fmul, Flags::NONE, x, gain);
    let half = h0_b.fconst(Ty::F32, u128::from(0.5_f32.to_bits()));
    let res = h0_b.binary(Op::Fadd, Flags::NONE, prod, half);
    h0_b.ret(&[res]);
    let h0_func = h0_b.finish().expect("build pure gain_add helper");

    // Helper 1 (`ref 1`): Conditional-barrier `Conv::GpuDevice` helper `(flag: i32, data: i32) -> i32`.
    // Executes `workgroup_barrier` inside `if flag != 0`, and returns `data` (depends ONLY on param 1).
    let mut h1_b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let h1_sig = h1_b.sig(
        Conv::GpuDevice,
        Variadic::No,
        &[Param::of(Ty::I32), Param::of(Ty::I32)],
        &[Param::of(Ty::I32)],
    );
    h1_b.set_signature(h1_sig);
    let h1_e = h1_b.create_block(BlockKind::Normal);
    let h1_then = h1_b.create_block(BlockKind::Normal);
    let h1_merge = h1_b.create_block(BlockKind::Normal);
    h1_b.begin(h1_e);
    let flag = h1_b.param(Ty::I32);
    let data = h1_b.param(Ty::I32);
    let zero = h1_b.iconst(Ty::I32, 0);
    let cond = h1_b.icmp(IntCond::Ne, flag, zero);
    h1_b.br(Flags::NONE, cond, (h1_then, &[]), (h1_merge, &[]));
    h1_b.begin(h1_then);
    h1_b.gpu_barrier(
        Flags::NONE.with_ordering(Ordering::AcqRel),
        gpu_barrier::SCOPE_WORKGROUP | gpu_barrier::MEM_SHARED,
    );
    h1_b.jump((h1_merge, &[]));
    h1_b.begin(h1_merge);
    h1_b.ret(&[data]);
    let h1_func = h1_b.finish().expect("build cond_sync helper");

    // Helper 2 (`ref 2`): Transitive wrapper calling `ref 1` (`cond_sync(flag, data)`).
    let mut h2_b = Builder::<TestHeap, Full>::new_in(32, TestHeap);
    let h2_sig = h2_b.sig(
        Conv::GpuDevice,
        Variadic::No,
        &[Param::of(Ty::I32), Param::of(Ty::I32)],
        &[Param::of(Ty::I32)],
    );
    let h1_ref_in_h2 = h2_b.reference(RefKind::Func, 0); // RefId(0) — we map ref id 0 to h1? No: match exact RefId!
    let _ = h1_ref_in_h2;
    let h1_ref = h2_b.reference(RefKind::Func, 1); // RefId(1) matches `callee == 1`!
    h2_b.set_signature(h2_sig);
    let h2_e = h2_b.create_block(BlockKind::Normal);
    h2_b.begin(h2_e);
    let w_flag = h2_b.param(Ty::I32);
    let w_data = h2_b.param(Ty::I32);
    let w_out = h2_b.call(Flags::NONE, h1_ref, h2_sig, &[w_flag, w_data]);
    h2_b.ret(&[w_out]);
    let h2_func = h2_b.finish().expect("build wrap_sync helper");

    // Mutual-recursion cycle (`ref 10 <-> ref 11`) to prove conservative SCC convergence!
    let build_cycle_fn = |target_ref_slot: u32| -> Func<TestHeap> {
        let mut cb = Builder::<TestHeap, Full>::new_in(32, TestHeap);
        let csig = cb.sig(Conv::GpuDevice, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
        // Fill slots up to `target_ref_slot` so `RefId(target_ref_slot)` matches callee ID.
        let mut target_ref = cb.reference(RefKind::Func, 0);
        for slot in 1..=target_ref_slot {
            target_ref = cb.reference(RefKind::Func, slot);
        }
        cb.set_signature(csig);
        let ce = cb.create_block(BlockKind::Normal);
        cb.begin(ce);
        let p = cb.param(Ty::I32);
        let r = cb.call(Flags::NONE, target_ref, csig, &[p]);
        cb.ret(&[r]);
        cb.finish().expect("build cyclic helper")
    };
    let cyc_a = build_cycle_fn(11);
    let cyc_b = build_cycle_fn(10);

    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);

        // Pass functions in REVERSE topological order `(2, 1, 0)` to prove bottom-up Tarjan ordering!
        let module = [(2u32, h2_func.view()), (1u32, h1_func.view()), (0u32, h0_func.view())];
        let summaries = analyze_module_uniformity(&module, &alloc)
            .expect("analyze_module_uniformity succeeds");
        assert_eq!(summaries.len(), 3);

        let s2 = summaries.as_slice()[0];
        let s1 = summaries.as_slice()[1];
        let s0 = summaries.as_slice()[2];

        assert_eq!(
            s0,
            CalleeUniformitySummary {
                callee: 0,
                required_cf: None,
                param_required: [None; 8],
                ret_base: Uniformity::Uniform,
                ret_param_dep_mask: 0b11,
            }
        );
        assert_eq!(s1.callee, 1);
        assert_eq!(s1.required_cf, Some(Uniformity::Uniform));
        assert_eq!(s1.param_required[0], Some(Uniformity::Uniform));
        assert_eq!(s1.param_required[1], None);
        assert_eq!(s1.ret_base, Uniformity::Uniform);
        assert_eq!(s1.ret_param_dep_mask, 0b10);

        // Transitive wrapper `wrap_sync` inherits `cond_sync`'s exact requirements bottom-up!
        assert_eq!(s2.callee, 2);
        assert_eq!(s2.required_cf, Some(Uniformity::Uniform));
        assert_eq!(s2.param_required[0], Some(Uniformity::Uniform));
        assert_eq!(s2.param_required[1], None);
        assert_eq!(s2.ret_base, Uniformity::Uniform);
        assert_eq!(s2.ret_param_dep_mask, 0b10);

        // Cyclic SCC (`10 <-> 11`) converges conservatively with `required_cf == Some(Uniform)`!
        let cyc_module = [(10u32, cyc_a.view()), (11u32, cyc_b.view())];
        let cyc_summaries = analyze_module_uniformity(&cyc_module, &alloc)
            .expect("cyclic module converges conservatively");
        assert_eq!(cyc_summaries.as_slice()[0].required_cf, Some(Uniformity::Uniform));
        assert_eq!(cyc_summaries.as_slice()[1].required_cf, Some(Uniformity::Uniform));
        cyc_summaries.free(&alloc);

        // Caller A: Calls pure `gain_add(u_x, u_gain)` (both `Uniform`) and branches on its return
        // value to guard a `workgroup_barrier`!
        // - WITH `callee_summaries`: return value stays `Uniform` -> ACCEPTED!
        // - WITHOUT `callee_summaries`: opaque call returns `Varying` -> REJECTED!
        let mut ka = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let ka_sig = ka.sig(
            Conv::GpuKernel,
            Variadic::No,
            &[Param::of(Ty::F32), Param::of(Ty::F32)],
            &[],
        );
        let h0_call_sig = ka.sig(
            Conv::GpuDevice,
            Variadic::No,
            &[Param::of(Ty::F32), Param::of(Ty::F32)],
            &[Param::of(Ty::F32)],
        );
        let ref0 = ka.reference(RefKind::Func, 0);
        ka.set_signature(ka_sig);
        let ka0 = ka.create_block(BlockKind::Normal);
        let ka1 = ka.create_block(BlockKind::Normal);
        let ka2 = ka.create_block(BlockKind::Normal);
        ka.begin(ka0);
        let ux = ka.param(Ty::F32);
        let ug = ka.param(Ty::F32);
        let call_res = ka.call(Flags::NONE, ref0, h0_call_sig, &[ux, ug]);
        let fzero = ka.fconst(Ty::F32, 0);
        let is_pos = ka.fcmp(FloatCond::Ogt, call_res, fzero);
        ka.br(Flags::NONE, is_pos, (ka1, &[]), (ka2, &[]));
        ka.begin(ka1);
        ka.gpu_barrier(
            Flags::NONE.with_ordering(Ordering::AcqRel),
            gpu_barrier::SCOPE_WORKGROUP | gpu_barrier::MEM_SHARED,
        );
        ka.jump((ka2, &[]));
        ka.begin(ka2);
        ka.ret(&[]);
        let ka_func = ka.finish().expect("build uniform-return caller kernel");
        let ka_verified = verify_in(ka_func.view(), TestHeap).expect("verify caller A");

        let policy_with_summaries =
            GpuSafetyPolicy::DEFAULT.with_callee_summaries(summaries.as_slice());
        let safe_a = verify_and_harden_gpu_kernel(ka_verified, policy_with_summaries, &alloc)
            .expect("pure helper with uniform inputs must preserve Uniform return");
        assert_eq!(
            safe_a.uniformity().value_uniformity(call_res.index()),
            Uniformity::Uniform
        );
        assert_eq!(safe_a.cert().uniform_barriers, 1);

        // Without callee summaries, the opaque call taints `call_res` Varying and rejects the barrier!
        let err_no_sum =
            verify_and_harden_gpu_kernel(ka_verified, GpuSafetyPolicy::DEFAULT, &alloc);
        assert!(
            matches!(err_no_sum, Err(GpuSafetyError::DivergentBarrier { op: Op::GpuBarrier, .. })),
            "without callee_summaries, opaque call return must be Varying; got {err_no_sum:?}"
        );
        if let Ok(k) = err_no_sum {
            k.free(&alloc);
        }

        // Cert digest MUST depend on `policy.callee_summaries` (Rule 21)!
        let policy_subset =
            GpuSafetyPolicy::DEFAULT.with_callee_summaries(&summaries.as_slice()[2..]);
        let safe_a_subset = verify_and_harden_gpu_kernel(ka_verified, policy_subset, &alloc)
            .expect("subset summary still verifies caller A");
        assert_ne!(
            safe_a.cert().digest,
            safe_a_subset.cert().digest,
            "GpuSafetyCert digest must hash policy.callee_summaries"
        );
        safe_a_subset.free(&alloc);
        safe_a.free(&alloc);

        // Caller B: Calls pure `gain_add(varying, uniform)` inside a divergent branch -> ACCEPTED
        // with `callee_summaries` (proving `required_cf == None` overrides opaque conservatism)!
        let mut kb = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let kb_sig = kb.sig(Conv::GpuKernel, Variadic::No, &[Param::of(Ty::F32)], &[]);
        let kb_hsig = kb.sig(
            Conv::GpuDevice,
            Variadic::No,
            &[Param::of(Ty::F32), Param::of(Ty::F32)],
            &[Param::of(Ty::F32)],
        );
        let kb_ref0 = kb.reference(RefKind::Func, 0);
        kb.set_signature(kb_sig);
        let kb0 = kb.create_block(BlockKind::Normal);
        let kb1 = kb.create_block(BlockKind::Normal);
        let kb2 = kb.create_block(BlockKind::Normal);
        kb.begin(kb0);
        let gain_p = kb.param(Ty::F32);
        let lid = kb.gpu_builtin(Ty::I32, GpuBuiltinKind::LocalId);
        let z = kb.iconst(Ty::I32, 0);
        let is_zero = kb.icmp(IntCond::Eq, lid, z);
        let lid_f = kb.convert(Op::SitoFp, Flags::NONE, Ty::F32, lid);
        kb.br(Flags::NONE, is_zero, (kb1, &[]), (kb2, &[]));
        kb.begin(kb1);
        let div_call = kb.call(Flags::NONE, kb_ref0, kb_hsig, &[lid_f, gain_p]);
        kb.jump((kb2, &[]));
        kb.begin(kb2);
        kb.ret(&[]);
        let kb_func = kb.finish().expect("build divergent pure-helper caller");
        let kb_verified = verify_in(kb_func.view(), TestHeap).expect("verify caller B");

        let safe_b = verify_and_harden_gpu_kernel(kb_verified, policy_with_summaries, &alloc)
            .expect("non-convergent helper must be allowed in divergent branch");
        assert_eq!(
            safe_b.uniformity().value_uniformity(div_call.index()),
            Uniformity::Varying
        );
        safe_b.free(&alloc);

        // Caller C: Helper with conditional barrier (`cond_sync`, `ref 1` / `wrap_sync`, `ref 2`):
        // - C1: `cond_sync(uniform_flag, varying_tid)` in uniform CF -> ACCEPTED!
        // - C2: `cond_sync(varying_tid, uniform_data)` in uniform CF -> REJECTED (`param_required[0]`)!
        // - C3: `cond_sync(uniform_flag, uniform_data)` in divergent CF -> REJECTED (`required_cf`)!
        // - C4: `wrap_sync(varying_tid, uniform_data)` in uniform CF -> REJECTED (transitive)!
        let build_sync_caller = |callee_slot: u32, varying_flag: bool, divergent_cf: bool| -> Func<TestHeap> {
            let mut kc = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            let kc_sig = kc.sig(
                Conv::GpuKernel,
                Variadic::No,
                &[Param::of(Ty::I32), Param::of(Ty::I32)],
                &[],
            );
            let kc_hsig = kc.sig(
                Conv::GpuDevice,
                Variadic::No,
                &[Param::of(Ty::I32), Param::of(Ty::I32)],
                &[Param::of(Ty::I32)],
            );
            let mut cref = kc.reference(RefKind::Func, 0);
            for slot in 1..=callee_slot {
                cref = kc.reference(RefKind::Func, slot);
            }
            kc.set_signature(kc_sig);
            let e = kc.create_block(BlockKind::Normal);
            kc.begin(e);
            let u_flag = kc.param(Ty::I32);
            let u_data = kc.param(Ty::I32);
            let lid = kc.gpu_builtin(Ty::I32, GpuBuiltinKind::LocalId);
            let arg0 = if varying_flag { lid } else { u_flag };
            let arg1 = if varying_flag { u_data } else { lid };
            if divergent_cf {
                let t = kc.create_block(BlockKind::Normal);
                let m = kc.create_block(BlockKind::Normal);
                let z = kc.iconst(Ty::I32, 0);
                let c = kc.icmp(IntCond::Eq, lid, z);
                kc.br(Flags::NONE, c, (t, &[]), (m, &[]));
                kc.begin(t);
                let _ = kc.call(Flags::NONE, cref, kc_hsig, &[arg0, arg1]);
                kc.jump((m, &[]));
                kc.begin(m);
                kc.ret(&[]);
            } else {
                let _ = kc.call(Flags::NONE, cref, kc_hsig, &[arg0, arg1]);
                kc.ret(&[]);
            }
            kc.finish().expect("build sync caller")
        };

        let c1 = build_sync_caller(1, false, false);
        let c1_v = verify_in(c1.view(), TestHeap).expect("verify C1");
        let safe_c1 = verify_and_harden_gpu_kernel(c1_v, policy_with_summaries, &alloc)
            .expect("cond_sync(uniform_flag, varying_tid) in uniform CF must succeed");
        safe_c1.free(&alloc);

        let c2 = build_sync_caller(1, true, false);
        let c2_v = verify_in(c2.view(), TestHeap).expect("verify C2");
        let err_c2 = verify_and_harden_gpu_kernel(c2_v, policy_with_summaries, &alloc);
        assert!(
            matches!(
                err_c2,
                Err(GpuSafetyError::DivergentBarrier {
                    op: Op::Call,
                    required: Uniformity::Uniform,
                    actual: Uniformity::Varying,
                    ..
                })
            ),
            "expected DivergentBarrier on varying param 0 to cond_sync, got {err_c2:?}"
        );
        if let Ok(k) = err_c2 {
            k.free(&alloc);
        }

        let c3 = build_sync_caller(1, false, true);
        let c3_v = verify_in(c3.view(), TestHeap).expect("verify C3");
        let err_c3 = verify_and_harden_gpu_kernel(c3_v, policy_with_summaries, &alloc);
        assert!(
            matches!(
                err_c3,
                Err(GpuSafetyError::DivergentBarrier {
                    op: Op::Call,
                    required: Uniformity::Uniform,
                    actual: Uniformity::Varying,
                    ..
                })
            ),
            "expected DivergentBarrier on divergent CF call to cond_sync, got {err_c3:?}"
        );
        if let Ok(k) = err_c3 {
            k.free(&alloc);
        }

        let c4 = build_sync_caller(2, true, false);
        let c4_v = verify_in(c4.view(), TestHeap).expect("verify C4");
        let err_c4 = verify_and_harden_gpu_kernel(c4_v, policy_with_summaries, &alloc);
        assert!(
            matches!(
                err_c4,
                Err(GpuSafetyError::DivergentBarrier {
                    op: Op::Call,
                    required: Uniformity::Uniform,
                    actual: Uniformity::Varying,
                    ..
                })
            ),
            "expected transitive DivergentBarrier on varying param 0 to wrap_sync, got {err_c4:?}"
        );
        if let Ok(k) = err_c4 {
            k.free(&alloc);
        }

        summaries.free(&alloc);
    });
    counting.assert_empty();
}
