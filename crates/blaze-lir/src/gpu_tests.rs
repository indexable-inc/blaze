//! GPU LIR verification, print/parse/persist round-trip tests, and `blaze-sim` postdom
//! convergence DST with `SkipConvergenceCheck` planted-bug control.

use blaze_format::Aligned;
use blaze_own::testing::TestHeap;
use blaze_sim::{Broke, Config, Tape};

use crate::{
    tests::{must_err_msg, must_ok, must_ok_msg, must_some},
    AddrSpace, GpuBuiltinKind, GpuDerivKind, Op, RayQueryKind, Scalar, SubgroupKind, TexSampleKind, Ty,
    builder::{BuildError, Builder, Full, MemAttrs, Param, Variadic},
    cfg::CfgAnalysis,
    flags::{Flags, IntCond, Ordering},
    func::{Block, BlockKind, Conv, FnAttrs, Func, RefKind, SlotKind},
    gpu_barrier, parse_in, persist, print,
    verify::{self, verify_in},
};

fn assert_round_trip(func: &Func<TestHeap>) {
    let view = func.view();
    must_ok_msg(verify_in(view, TestHeap), "GPU function must verify");

    // Print -> parse byte-for-byte round trip.
    let text = print(view);
    let parsed = parse_in(&text, TestHeap).unwrap_or_else(|e| panic!("parse failed: {e}\n{text}"));
    assert_eq!(parsed.view(), view, "parsed LIR differs from built LIR:\n{text}");
    assert_eq!(print(parsed.view()), text, "re-printed LIR differs");

    // Persist -> read byte-for-byte round trip.
    let bytes = persist::to_bytes_in(&view, TestHeap);
    let aligned = Aligned::copy_from(&bytes);
    let read = must_ok_msg(persist::read(&aligned), "persisted GPU LIR must read");
    assert_eq!(read, view, "persisted LIR view differs");
    assert_eq!(persist::to_bytes_in(&read, TestHeap), bytes, "re-persisted LIR bytes differ");
    must_ok_msg(verify_in(read, TestHeap), "persisted GPU LIR must verify");
}

#[test]
fn gpu_ops_and_workgroup_shared_print_parse_persist_round_trip() {
    // 1. Compute kernel exercising WorkgroupShared, AddrSpaceCast, GpuBarrier, SubgroupOp,
    //    GpuBuiltin, RayQuery, and FnAttrs::GPU_CONVERGENT.
    {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::GpuKernel,
            Variadic::No,
            &[
                Param::of(Ty::ptr_in(AddrSpace::Global)),
                Param::of(Ty::ptr_in(AddrSpace::Constant)),
                Param::of(Ty::ptr_in(AddrSpace::Param)),
                Param::of(Ty::TLAS),
            ],
            &[],
        );
        b.set_signature(sig);
        b.set_attrs(FnAttrs(FnAttrs::NOUNWIND | FnAttrs::GPU_CONVERGENT));
        let shared_slot = b.slot(256, 4, SlotKind::WorkgroupShared);
        let local_slot = b.slot(16, 2, SlotKind::Temp);

        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let p_global = b.param(Ty::ptr_in(AddrSpace::Global));
        let _p_const = b.param(Ty::ptr_in(AddrSpace::Constant));
        let _p_param = b.param(Ty::ptr_in(AddrSpace::Param));
        let tlas = b.param(Ty::TLAS);

        let p_shared = b.slot_addr_in(shared_slot, AddrSpace::Shared);
        let p_local = b.slot_addr_in(local_slot, AddrSpace::Local);
        let p_generic = b.addrspace_cast(Ty::PTR, p_global);
        let _p_back = b.addrspace_cast(Ty::ptr_in(AddrSpace::Global), p_generic);

        let gid = b.gpu_builtin(must_some(Ty::vector(Scalar::I32, 4)), GpuBuiltinKind::GlobalId);
        let lane = b.gpu_builtin(Ty::I32, GpuBuiltinKind::SubgroupLane);
        let _wg = b.gpu_builtin(Ty::I32, GpuBuiltinKind::WorkgroupId);
        let _sg = b.gpu_builtin(Ty::I32, GpuBuiltinKind::SubgroupId);

        let gx = b.extract(gid, 0);
        let zero = b.iconst(Ty::I32, 0);
        let cmp = b.icmp(IntCond::Ne, gx, zero);
        let _ballot = b.subgroup_op(Ty::I64, SubgroupKind::Ballot, &[cmp]);
        let _shuf = b.subgroup_op(Ty::I32, SubgroupKind::Shuffle, &[gx, lane]);
        let _red = b.subgroup_op(Ty::I32, SubgroupKind::ReduceAdd, &[gx]);
        let _elect = b.subgroup_op(Ty::I1, SubgroupKind::Elect, &[]);

        b.store(Flags::NONE, gx, p_shared, 0, MemAttrs::default());
        b.store(Flags::NONE, gx, p_local, 0, MemAttrs::default());
        b.gpu_barrier(
            Flags::NONE.with_ordering(Ordering::AcqRel),
            gpu_barrier::SCOPE_WORKGROUP | gpu_barrier::MEM_SHARED | gpu_barrier::MEM_GLOBAL,
        );
        let hit = b.ray_query(Ty::I1, RayQueryKind::Occluded, &[tlas, gx]);
        let _trace = b.ray_query(Ty::F32, RayQueryKind::Trace, &[tlas, hit]);
        b.ret(&[]);

        let func = must_ok_msg(b.finish(), "build compute kernel");
        assert_round_trip(&func);
    }

    // 2. Fragment shader exercising GpuBuiltin(FragCoord/FrontFacing), GpuDeriv, TexSample
    //    (Implicit, Lod, Grad, Load), and GpuDiscard.
    {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let vec4_f32 = must_some(Ty::vector(Scalar::F32, 4));
        let vec2_f32 = must_some(Ty::vector(Scalar::F32, 2));
        let vec2_i32 = must_some(Ty::vector(Scalar::I32, 2));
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
        let lod = b.fconst(Ty::F32, 0);

        let c_imp = b.tex_sample(vec4_f32, TexSampleKind::Implicit, tex, samp, &[uv]);
        let _c_lod = b.tex_sample(vec4_f32, TexSampleKind::Lod, tex, samp, &[uv, lod]);
        let _c_grad = b.tex_sample(vec4_f32, TexSampleKind::Grad, tex, samp, &[uv, dx, dy]);
        let _c_load = b.tex_sample(vec4_f32, TexSampleKind::Load, tex, samp, &[icoord]);
        let _sum = b.binary(Op::Fadd, Flags::NONE, c_imp, fc);

        b.br(Flags::NONE, ff, (ret_bb, &[]), (discard_bb, &[]));

        b.begin(discard_bb);
        b.gpu_discard();

        b.begin(ret_bb);
        b.ret(&[c_imp]);

        let func = must_ok_msg(b.finish(), "build fragment shader");
        assert_round_trip(&func);
    }

    // 3. Vertex shader and device helper conventions.
    for conv in [Conv::GpuVertex, Conv::GpuDevice] {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(conv, Variadic::No, &[], &[Param::of(Ty::I32)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let vid = b.gpu_builtin(Ty::I32, GpuBuiltinKind::VertexId);
        let iid = b.gpu_builtin(Ty::I32, GpuBuiltinKind::InstanceId);
        let sum = b.binary(Op::Add, Flags::NONE, vid, iid);
        b.ret(&[sum]);
        let func = must_ok_msg(b.finish(), "build gpu vertex/device");
        assert_round_trip(&func);
    }
}

#[test]
fn gpu_structural_refusals() {
    // 1. WorkgroupShared slot with plain Ty::PTR (not ptr(shared)) is rejected.
    {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::GpuKernel, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let slot = b.slot(64, 3, SlotKind::WorkgroupShared);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let _bad = b.slot_addr(slot); // emits Ty::PTR instead of ptr(shared)!
        b.ret(&[]);
        assert!(matches!(b.finish_checked(), Err(BuildError::Verify(_))), "WorkgroupShared with Ty::PTR must be rejected");
    }

    // 2. GpuDiscard in GpuKernel and C is rejected.
    for conv in [Conv::GpuKernel, Conv::C] {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(conv, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        b.gpu_discard();
        assert!(matches!(b.finish_checked(), Err(BuildError::Verify(_))), "gpu_discard in {conv:?} must be rejected");
    }

    // 3. Host-only ops (TlsAddr, Suspend) inside GpuKernel are rejected.
    {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::GpuKernel, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let tls = b.reference(RefKind::Tls, 0);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let _p = b.tls_addr(tls);
        b.ret(&[]);
        assert!(matches!(b.finish_checked(), Err(BuildError::Verify(_))), "TlsAddr in GpuKernel must be rejected");
    }
    {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::GpuKernel, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let resume = b.create_block(BlockKind::Normal);
        let cancel = b.create_block(BlockKind::Normal);
        b.begin(entry);
        b.suspend(0, resume, cancel, &[]);
        b.begin(resume);
        b.ret(&[]);
        b.begin(cancel);
        b.cancelled();
        assert!(matches!(b.finish_checked(), Err(BuildError::Verify(_))), "Suspend in GpuKernel must be rejected");
    }

    // 4. GpuDeriv inside GpuKernel is rejected (fragment/device only).
    {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::GpuKernel, Variadic::No, &[Param::of(Ty::F32)], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::F32);
        let _d = b.gpu_deriv(Flags::NONE, Ty::F32, GpuDerivKind::Dpdx, x);
        b.ret(&[]);
        assert!(matches!(b.finish_checked(), Err(BuildError::Verify(_))), "GpuDeriv in GpuKernel must be rejected");
    }
}

/// Generated GPU CFG pattern + ground-truth convergence expectation for `blaze-sim` DST.
#[derive(Clone, Copy, Debug)]
enum CfgShape {
    /// `if cond { op_in_then } else { .. } ; op_at_merge`
    Diamond { in_then: bool },
    /// `if cond { return/discard } ; op_after_early_exit` (no reconvergence!)
    EarlyExit { use_discard: bool },
    /// `loop { if cond { break } ; op_in_loop_latch } ; op_after_loop`
    LoopBreak { in_latch: bool },
}

#[derive(Clone, Copy, Debug)]
enum ConvOpKind {
    WorkgroupBarrier,
    SubgroupBarrier,
    SubgroupReduce,
    DerivDpdx,
    TexImplicit,
    TexExplicitLod,
}

impl ConvOpKind {
    /// Required max uniformity level (`0 = Uniform`, `1 = SubgroupUniform`, `2 = Varying`).
    const fn max_allowed_level(self) -> u8 {
        match self {
            Self::WorkgroupBarrier => 0,
            Self::SubgroupBarrier | Self::SubgroupReduce | Self::DerivDpdx | Self::TexImplicit => 1,
            Self::TexExplicitLod => 2,
        }
    }
}

fn emit_conv_op(
    b: &mut Builder<TestHeap, Full>,
    kind: ConvOpKind,
    tex: crate::Value,
    samp: crate::Value,
    uv: crate::Value,
    x: crate::Value,
) {
    let vec4_f32 = must_some(Ty::vector(Scalar::F32, 4));
    match kind {
        ConvOpKind::WorkgroupBarrier => b.gpu_barrier(
            Flags::NONE.with_ordering(Ordering::AcqRel),
            gpu_barrier::SCOPE_WORKGROUP | gpu_barrier::MEM_SHARED,
        ),
        ConvOpKind::SubgroupBarrier => b.gpu_barrier(
            Flags::NONE.with_ordering(Ordering::AcqRel),
            gpu_barrier::SCOPE_SUBGROUP | gpu_barrier::MEM_SHARED,
        ),
        ConvOpKind::SubgroupReduce => {
            let _ = b.subgroup_op(Ty::I32, SubgroupKind::ReduceAdd, &[x]);
        }
        ConvOpKind::DerivDpdx => {
            let _ = b.gpu_deriv(Flags::NONE, must_some(Ty::vector(Scalar::F32, 2)), GpuDerivKind::Dpdx, uv);
        }
        ConvOpKind::TexImplicit => {
            let _ = b.tex_sample(vec4_f32, TexSampleKind::Implicit, tex, samp, &[uv]);
        }
        ConvOpKind::TexExplicitLod => {
            let lod = b.fconst(Ty::F32, 0);
            let _ = b.tex_sample(vec4_f32, TexSampleKind::Lod, tex, samp, &[uv, lod]);
        }
    }
}

/// Property checked by both `blaze_sim::check` and `blaze_sim::control`:
/// builds a random GPU fragment CFG from `tape`, runs `verify_gpu_function`, and compares against
/// the exact ground-truth divergence oracle.
fn gpu_postdom_convergence_property(tape: &Tape, skip_convergence_plant: bool) -> Result<(), Broke> {
    let cond_lvl = must_ok(u8::try_from(tape.range(0..3, "cond_lvl"))); // 0 = Uniform (WorkgroupId), 1 = Subgroup (SubgroupId), 2 = Varying (SubgroupLane)
    let shape = match tape.range(0..6, "shape") {
        0 => CfgShape::Diamond { in_then: true },
        1 => CfgShape::Diamond { in_then: false },
        2 => CfgShape::EarlyExit { use_discard: false },
        3 => CfgShape::EarlyExit { use_discard: true },
        4 => CfgShape::LoopBreak { in_latch: true },
        _ => CfgShape::LoopBreak { in_latch: false },
    };
    let op_kind = match tape.range(0..6, "op_kind") {
        0 => ConvOpKind::WorkgroupBarrier,
        1 => ConvOpKind::SubgroupBarrier,
        2 => ConvOpKind::SubgroupReduce,
        3 => ConvOpKind::DerivDpdx,
        4 => ConvOpKind::TexImplicit,
        _ => ConvOpKind::TexExplicitLod,
    };

    let vec2_f32 = must_some(Ty::vector(Scalar::F32, 2));
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(
        Conv::GpuFragment,
        Variadic::No,
        &[Param::of(Ty::TEX2D), Param::of(Ty::SAMPLER), Param::of(vec2_f32)],
        &[],
    );
    b.set_signature(sig);

    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let tex = b.param(Ty::TEX2D);
    let samp = b.param(Ty::SAMPLER);
    let uv = b.param(vec2_f32);

    let builtin = match cond_lvl {
        0 => GpuBuiltinKind::WorkgroupId,
        1 => GpuBuiltinKind::SubgroupId,
        _ => GpuBuiltinKind::SubgroupLane,
    };
    let val = b.gpu_builtin(Ty::I32, builtin);
    let zero = b.iconst(Ty::I32, 0);
    let cond = b.icmp(IntCond::Ne, val, zero);

    // Ground-truth oracle: what is the control-flow uniformity level where `op_kind` is placed?
    let op_ctrl_lvl = match shape {
        CfgShape::Diamond { in_then } => {
            let then_bb = b.create_block(BlockKind::Normal);
            let else_bb = b.create_block(BlockKind::Normal);
            let merge_bb = b.create_block(BlockKind::Normal);
            b.br(Flags::NONE, cond, (then_bb, &[]), (else_bb, &[]));

            b.begin(then_bb);
            if in_then {
                emit_conv_op(&mut b, op_kind, tex, samp, uv, val);
            }
            b.jump((merge_bb, &[]));

            b.begin(else_bb);
            b.jump((merge_bb, &[]));

            b.begin(merge_bb);
            if !in_then {
                emit_conv_op(&mut b, op_kind, tex, samp, uv, val);
            }
            b.ret(&[]);
            if in_then { cond_lvl } else { 0 }
        }
        CfgShape::EarlyExit { use_discard } => {
            let exit_bb = b.create_block(BlockKind::Normal);
            let cont_bb = b.create_block(BlockKind::Normal);
            b.br(Flags::NONE, cond, (exit_bb, &[]), (cont_bb, &[]));

            b.begin(exit_bb);
            if use_discard {
                b.gpu_discard();
            } else {
                b.ret(&[]);
            }

            b.begin(cont_bb);
            emit_conv_op(&mut b, op_kind, tex, samp, uv, val);
            b.ret(&[]);
            // Because one arm exits without reconverging, `cont_bb` inherits `cond_lvl`!
            cond_lvl
        }
        CfgShape::LoopBreak { in_latch } => {
            let hdr_bb = b.create_block(BlockKind::Normal);
            let latch_bb = b.create_block(BlockKind::Normal);
            let after_bb = b.create_block(BlockKind::Normal);
            b.jump((hdr_bb, &[]));

            b.begin(hdr_bb);
            b.br(Flags::NONE, cond, (after_bb, &[]), (latch_bb, &[]));

            b.begin(latch_bb);
            if in_latch {
                emit_conv_op(&mut b, op_kind, tex, samp, uv, val);
            }
            b.jump((hdr_bb, &[]));

            b.begin(after_bb);
            if !in_latch {
                emit_conv_op(&mut b, op_kind, tex, samp, uv, val);
            }
            b.ret(&[]);
            // Inside the latch after a divergent break, lanes diverged (`cond_lvl`); after the
            // loop exits at `after_bb`, all lanes reconverge (`0`).
            if in_latch { cond_lvl } else { 0 }
        }
    };

    let func = must_ok_msg(b.finish_unverified(), "build random GPU CFG");
    let view = func.view();
    let cfg = CfgAnalysis::build(&view, &TestHeap);
    let mut of = crate::guard_filled(view.len(), 0u32, blaze_own::testing::heap().alloc());
    for blk in 0..view.blocks() {
        let block = must_ok(u32::try_from(blk));
        for at in view.block(Block(block)) {
            of[at] = block;
        }
    }
    let verdict = verify::verify_gpu_function(&view, Some(Conv::GpuFragment), &cfg, &of, &TestHeap, skip_convergence_plant);
    let expect_ok = op_ctrl_lvl <= op_kind.max_allowed_level();
    if expect_ok && verdict.is_err() {
        return Err(Broke::Oracle(alloc::format!(
            "expected clean GPU CFG ({shape:?}, cond={cond_lvl}, op={op_kind:?}), got {verdict:?}"
        )));
    } else if !expect_ok && verdict.is_ok() {
        return Err(Broke::Oracle(alloc::format!(
            "divergent convergent op missed ({shape:?}, cond={cond_lvl}, op={op_kind:?}, ctrl={op_ctrl_lvl})"
        )));
    }
    Ok(())
}

#[test]
fn dst_random_gpu_cfgs_postdom_convergence() {
    blaze_sim::check(Config::cases(256), |tape| gpu_postdom_convergence_property(tape, false));
}

#[test]
fn dst_control_catches_skip_convergence_check_plant() {
    blaze_sim::control(
        Config::cases(256),
        false,
        true,
        "divergent convergent op missed",
        gpu_postdom_convergence_property,
    );
}

#[test]
fn previous_version_3_is_rejected() {
    use blaze_format::{FormatError, Own, Part, Record, SchemaHash, SpanRef, Writer, WriterOpts, schema_of};

    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::GpuKernel, Variadic::No, &[], &[]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    b.ret(&[]);
    let func = must_ok_msg(b.finish_checked(), "trivial func");
    let view = func.view();

    let ops = crate::op::table_code();
    let mut parts = [Part::U64(0); Op::COUNT + 4];
    parts[0] = Part::Str("blaze_lir::Func");
    parts[1] = Part::U64(3);
    parts[2] = Part::Schema(<persist::LirRoot as Record>::SCHEMA);
    parts[3] = Part::Schema(<SpanRef as Record>::SCHEMA);
    for (i, code) in ops.iter().enumerate() {
        parts[4 + i] = Part::U64(*code);
    }
    let v3_schema: SchemaHash = schema_of(&parts);
    assert_ne!(v3_schema, persist::SCHEMA, "VERSION 4 schema must differ from VERSION 3");

    let mut out = Writer::new(WriterOpts {
        schema: v3_schema,
        alloc: Own(TestHeap),
        capacity: None,
    });
    let root = persist::write(&view, &mut out);
    let bytes = out.finish(root);
    let aligned = Aligned::copy_from(&bytes);
    let err = must_err_msg(persist::read(&aligned), "previous LIR VERSION 3 must be rejected");
    assert_eq!(err, persist::ReadError::Format(FormatError::Schema { found: v3_schema, wanted: persist::SCHEMA }));
}
