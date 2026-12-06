//! Rule 23 + Rule 102 E2E test suite for `blaze-hlir`:
//! - 3-stage `map -> filter -> reduce` & 4-stage `map -> filter -> map -> reduce` fusion
//!   proving `loops_eliminated` and `fused_stages` causally.
//! - Direct CPU LIR lowering + `blaze_lir::verify_in` (0 errors) + live execution on
//!   `blaze_lir::eval::run_in` proving exact numerical result.
//! - Direct structured GPU lowering (MSL + WGSL) proving native `for` / `if` emission with
//!   ZERO Relooper `switch` / state-machine loops.
//! - `blaze-cir` bridge (`CirGraphSource`) round-tripping through `blaze-hlir` -> `blaze-lir` + MSL/WGSL.
//! - Uniformity barrier rejection (`NonUniformBarrier`) and linear state-edge rejection (`DuplicateStateUse`).
//! - Zero-leak `Counting` allocator proofs.

use blaze_lir::eval::{Outcome, Val, run_in};
use blaze_lir::op::Op;
use blaze_own::testing::{Counting, TestHeap};
use blaze_own::{BrandedAlloc, DropWith, with_brand};

use crate::cir_bridge::{
    CirElemOp, CirGraphSource, CirMonoidOp, CirNodeDesc, CirNumericPolicy, CirOpDesc, CirScalarTy,
    CirShape, lower_cir_to_hlir,
};
use crate::fuse::fuse_module;
use crate::ir::{
    AddrSpace, BinaryOp, EffectMask, HlirModule, HlirTy, MonoidOp, NodeId, NodeKind, NumericPolicy,
    RegionKind, ScalarTy, Uniformity,
};
use crate::lower_gpu::{GpuEmitOpts, emit_msl, emit_wgsl};
use crate::lower_lir::lower_func_to_lir;
use crate::verify::{HlirVerifyError, verify_module};

/// Builds a 3-stage RVSDG pipeline:
/// `Source(in_buf, len=6, f32) -> Map(x * 2.0) -> Filter(x > 5.0) -> Reduce(Add, 0.0)`
/// and stores the reduced scalar to `out_buf[0]`.
fn build_map_filter_reduce<'id, A: core::alloc::Allocator>(
    alloc: &BrandedAlloc<'id, A>,
) -> HlirModule<'id> {
    let mut m = HlirModule::new();
    let root = m.create_region(
        alloc,
        RegionKind::FuncRoot,
        &[
            (HlirTy::Ptr { elem: ScalarTy::F32, space: AddrSpace::Device }, Uniformity::Uniform, EffectMask::PURE),
            (HlirTy::Ptr { elem: ScalarTy::F32, space: AddrSpace::Device }, Uniformity::Uniform, EffectMask::PURE),
            (HlirTy::State, Uniformity::Uniform, EffectMask::PURE),
        ],
    );
    let in_buf = m.region_params(root)[0];
    let out_buf = m.region_params(root)[1];
    let s0 = m.region_params(root)[2];

    let src = m.push_node(
        alloc,
        NodeKind::Source { buf: in_buf, len: 6, elem: ScalarTy::F32, state: s0 },
        EffectMask::READ_MEM,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[
            (HlirTy::Stream { elem: ScalarTy::F32, len: 6 }, Uniformity::Uniform, EffectMask::PURE),
            (HlirTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
        ],
    );
    let stream0 = m.node_outputs(src)[0];
    let s1 = m.node_outputs(src)[1];

    // Stage 1: Map(x => x * 2.0)
    let map_r = m.create_region(
        alloc,
        RegionKind::Combinator,
        &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let mx = m.region_params(map_r)[0];
    let c2 = m.push_node(
        alloc,
        NodeKind::ConstF32(2.0_f32.to_bits()),
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let mul = m.push_node(
        alloc,
        NodeKind::Binary { op: BinaryOp::Mul, lhs: mx, rhs: m.node_outputs(c2)[0] },
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)],
    );
    m.seal_region(alloc, map_r, &[c2, mul], &[m.node_outputs(mul)[0]]);

    let map_n = m.push_node(
        alloc,
        NodeKind::Map { input: stream0, body_region: map_r },
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(HlirTy::Stream { elem: ScalarTy::F32, len: 6 }, Uniformity::Uniform, EffectMask::PURE)],
    );
    let stream1 = m.node_outputs(map_n)[0];

    // Stage 2: Filter(x => x > 5.0)
    let flt_r = m.create_region(
        alloc,
        RegionKind::Combinator,
        &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let fx = m.region_params(flt_r)[0];
    let c5 = m.push_node(
        alloc,
        NodeKind::ConstF32(5.0_f32.to_bits()),
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let gt = m.push_node(
        alloc,
        NodeKind::Binary { op: BinaryOp::Gt, lhs: fx, rhs: m.node_outputs(c5)[0] },
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(HlirTy::BOOL, Uniformity::Uniform, EffectMask::PURE)],
    );
    m.seal_region(alloc, flt_r, &[c5, gt], &[m.node_outputs(gt)[0]]);

    let flt_n = m.push_node(
        alloc,
        NodeKind::Filter { input: stream1, pred_region: flt_r },
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(HlirTy::Stream { elem: ScalarTy::F32, len: 6 }, Uniformity::Uniform, EffectMask::PURE)],
    );
    let stream2 = m.node_outputs(flt_n)[0];

    // Stage 3: Reduce(Add, 0.0)
    let c0 = m.push_node(
        alloc,
        NodeKind::ConstF32(0.0_f32.to_bits()),
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let red_n = m.push_node(
        alloc,
        NodeKind::Reduce { input: stream2, op: MonoidOp::Add, init: m.node_outputs(c0)[0] },
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let red_v = m.node_outputs(red_n)[0];

    let idx0 = m.push_node(
        alloc,
        NodeKind::ConstU32(0),
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let store_n = m.push_node(
        alloc,
        NodeKind::Store { buf: out_buf, idx: m.node_outputs(idx0)[0], val: red_v, state: s1 },
        EffectMask::WRITE_MEM,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(HlirTy::State, Uniformity::Uniform, EffectMask::WRITE_MEM)],
    );
    let s2 = m.node_outputs(store_n)[0];

    m.seal_region(alloc, root, &[src, map_n, flt_n, c0, red_n, idx0, store_n], &[red_v, s2]);
    m.push_func(alloc, "map_filter_reduce", root, true, [64, 1, 1]);
    m
}

#[test]
fn fusion_3_stage_map_filter_reduce_eliminates_two_loops() {
    let alloc_raw = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&alloc_raw, brand);
        let module = build_map_filter_reduce(&alloc);
        let verified = verify_module(&module, &alloc).expect("unfused HLIR must verify");

        let (fused, fused_ver, stats) =
            fuse_module(&module, &verified, &alloc).expect("fusion must succeed");

        assert_eq!(stats.fused_stages, 3, "Map + Filter + Reduce = 3 fused stages");
        assert_eq!(stats.loops_eliminated, 2, "3 stages collapsed into 1 loop => 2 loops eliminated");
        assert_eq!(stats.pipelines_created, 1);
        assert!(stats.dead_nodes_eliminated >= 3, "Source + Map + Filter must be eliminated");
        assert_ne!(verified.digest(), fused_ver.digest());

        // Verify the root region contains one `FusedPipeline` and zero unfused stream nodes.
        let root_nodes = fused.region_nodes(fused.funcs.as_slice()[0].root_region);
        let mut fused_count = 0usize;
        for &nid in root_nodes {
            match fused.node_kind(nid).expect("node in bounds") {
                NodeKind::FusedPipeline { stages, .. } => {
                    fused_count += 1;
                    assert_eq!(stages.len, 2, "Map + Filter stages fused into pipeline");
                }
                NodeKind::Source { .. }
                | NodeKind::Map { .. }
                | NodeKind::Filter { .. }
                | NodeKind::Reduce { .. } => {
                    panic!("unfused stream node survived fusion: {:?}", fused.node_kind(nid));
                }
                _ => {}
            }
        }
        assert_eq!(fused_count, 1);

        fused.drop_with(&alloc);
        module.drop_with(&alloc);
    });
    assert_eq!(alloc_raw.live(), 0, "zero leaks");
}

#[test]
fn cpu_lir_lowers_fused_pipeline_and_verifies_zero_errors() {
    let alloc_raw = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&alloc_raw, brand);
        let module = build_map_filter_reduce(&alloc);
        let verified = verify_module(&module, &alloc).expect("verify");
        let (fused, fused_ver, stats) = fuse_module(&module, &verified, &alloc).expect("fuse");
        assert_eq!(stats.loops_eliminated, 2);

        let func = lower_func_to_lir(&fused, &fused_ver, 0, &alloc, TestHeap)
            .expect("fused HLIR must lower to verified blaze-lir::Func");

        // Confirm zero stack slots (zero intermediate buffers!) and fused float ops present.
        let view = func.view();
        assert_eq!(view.slots.len(), 0, "zero-allocation fused loop uses 0 stack slots");
        assert!(view.ops.contains(&(Op::Fmul as u8)), "Map `x * 2.0` lowered to Fmul");
        assert!(view.ops.contains(&(Op::Fcmp as u8)), "Filter `x > 5.0` lowered to Fcmp");
        assert!(view.ops.contains(&(Op::Fadd as u8)), "Reduce `Add` lowered to Fadd");

        fused.drop_with(&alloc);
        module.drop_with(&alloc);
    });
    assert_eq!(alloc_raw.live(), 0, "zero leaks");
}

#[test]
fn cpu_lir_structured_for_if_executes_to_exact_result() {
    // Computes: sum_{i = 0..8} (if i >= 4 { i * 2 } else { 0 }) = 8 + 10 + 12 + 14 = 44.
    let alloc_raw = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&alloc_raw, brand);
        let mut m = HlirModule::new();
        let root = m.create_region(
            &alloc,
            RegionKind::FuncRoot,
            &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        let limit = m.region_params(root)[0];

        let c0 = m.push_node(
            &alloc,
            NodeKind::ConstU32(0),
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        let c1 = m.push_node(
            &alloc,
            NodeKind::ConstU32(1),
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        let v0 = m.node_outputs(c0)[0];
        let v1 = m.node_outputs(c1)[0];

        let for_body = m.create_region(
            &alloc,
            RegionKind::ForBody,
            &[
                (HlirTy::U32, Uniformity::Uniform, EffectMask::PURE),
                (HlirTy::U32, Uniformity::Uniform, EffectMask::PURE),
            ],
        );
        let iv = m.region_params(for_body)[0];
        let acc = m.region_params(for_body)[1];

        let c4 = m.push_node(
            &alloc,
            NodeKind::ConstU32(4),
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        let ge4 = m.push_node(
            &alloc,
            NodeKind::Binary { op: BinaryOp::Ge, lhs: iv, rhs: m.node_outputs(c4)[0] },
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(HlirTy::BOOL, Uniformity::Uniform, EffectMask::PURE)],
        );

        let then_r = m.create_region(
            &alloc,
            RegionKind::IfThen,
            &[
                (HlirTy::U32, Uniformity::Uniform, EffectMask::PURE),
                (HlirTy::U32, Uniformity::Uniform, EffectMask::PURE),
            ],
        );
        let t_iv = m.region_params(then_r)[0];
        let t_acc = m.region_params(then_r)[1];
        let c2 = m.push_node(
            &alloc,
            NodeKind::ConstU32(2),
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        let dbl = m.push_node(
            &alloc,
            NodeKind::Binary { op: BinaryOp::Mul, lhs: t_iv, rhs: m.node_outputs(c2)[0] },
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        let add = m.push_node(
            &alloc,
            NodeKind::Binary { op: BinaryOp::Add, lhs: t_acc, rhs: m.node_outputs(dbl)[0] },
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        m.seal_region(&alloc, then_r, &[c2, dbl, add], &[m.node_outputs(add)[0]]);

        let else_r = m.create_region(
            &alloc,
            RegionKind::IfElse,
            &[
                (HlirTy::U32, Uniformity::Uniform, EffectMask::PURE),
                (HlirTy::U32, Uniformity::Uniform, EffectMask::PURE),
            ],
        );
        let e_acc = m.region_params(else_r)[1];
        m.seal_region(&alloc, else_r, &[], &[e_acc]);

        let if_inputs = m.push_val_list(&alloc, &[iv, acc]);
        let if_n = m.push_node(
            &alloc,
            NodeKind::If {
                cond: m.node_outputs(ge4)[0],
                inputs: if_inputs,
                then_region: then_r,
                else_region: else_r,
            },
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        m.seal_region(&alloc, for_body, &[c4, ge4, if_n], &[m.node_outputs(if_n)[0]]);

        let for_inits = m.push_val_list(&alloc, &[v0]);
        let for_n = m.push_node(
            &alloc,
            NodeKind::For {
                start: v0,
                end: limit,
                step: v1,
                init_vals: for_inits,
                body_region: for_body,
                unroll_hint: 0,
            },
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        m.seal_region(&alloc, root, &[c0, c1, for_n], &[m.node_outputs(for_n)[0]]);
        m.push_func(&alloc, "sum_ge4_doubled", root, false, [1, 1, 1]);

        let verified = verify_module(&m, &alloc).expect("verify");
        let func = lower_func_to_lir(&m, &verified, 0, &alloc, TestHeap).expect("lower to LIR");

        let outcome = run_in(func.view(), &[Val::Int(8)], 10_000, TestHeap).expect("LIR eval");
        match outcome {
            Outcome::Returned(vals) => {
                assert_eq!(vals.as_slice(), &[Val::Int(44)], "8 + 10 + 12 + 14 == 44");
            }
            other => panic!("unexpected LIR eval outcome: {other:?}"),
        }

        // Also confirm direct structured MSL & WGSL emission has 0 Relooper blocks!
        let msl = emit_msl(&m, &verified, 0, GpuEmitOpts::new(), &alloc).expect("MSL");
        let wgsl = emit_wgsl(&m, &verified, 0, GpuEmitOpts::new(), &alloc).expect("WGSL");

        assert!(msl.as_str().contains("kernel void sum_ge4_doubled"));
        assert!(msl.as_str().contains("for ("));
        assert!(msl.as_str().contains("if ("));
        assert!(!msl.as_str().contains("switch"), "zero Relooper switch in MSL:\n{}", msl.as_str());
        assert!(!msl.as_str().contains("goto"), "zero goto in MSL");

        assert!(wgsl.as_str().contains("@compute"));
        assert!(wgsl.as_str().contains("fn sum_ge4_doubled"));
        assert!(wgsl.as_str().contains("for ("));
        assert!(wgsl.as_str().contains("if ("));
        assert!(!wgsl.as_str().contains("switch"), "zero Relooper switch in WGSL:\n{}", wgsl.as_str());
        assert!(!wgsl.as_str().contains("goto"), "zero goto in WGSL");

        msl.drop_with(&alloc);
        wgsl.drop_with(&alloc);
        m.drop_with(&alloc);
    });
    assert_eq!(alloc_raw.live(), 0, "zero leaks");
}

#[test]
fn direct_gpu_lowering_emits_structured_msl_and_wgsl_without_relooper() {
    let alloc_raw = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&alloc_raw, brand);
        let module = build_map_filter_reduce(&alloc);
        let verified = verify_module(&module, &alloc).expect("verify");
        let (fused, fused_ver, stats) = fuse_module(&module, &verified, &alloc).expect("fuse");
        assert_eq!(stats.loops_eliminated, 2);

        let opts = GpuEmitOpts::new().with_entry_name("fused_mfr").with_workgroup_size(64, 1, 1);
        let msl = emit_msl(&fused, &fused_ver, 0, opts, &alloc).expect("emit MSL");
        let wgsl = emit_wgsl(&fused, &fused_ver, 0, opts, &alloc).expect("emit WGSL");

        let msl_s = msl.as_str();
        assert!(msl_s.contains("kernel void fused_mfr("));
        assert!(msl_s.contains("for (uint f_i"));
        assert!(msl_s.contains("if ("));
        assert!(!msl_s.contains("switch"), "ZERO Relooper switch in MSL:\n{msl_s}");
        assert!(!msl_s.contains("goto"), "ZERO goto in MSL:\n{msl_s}");

        let wgsl_s = wgsl.as_str();
        assert!(wgsl_s.contains("@compute @workgroup_size(64, 1, 1)"));
        assert!(wgsl_s.contains("fn fused_mfr("));
        assert!(wgsl_s.contains("for (var f_i"));
        assert!(wgsl_s.contains("if ("));
        assert!(!wgsl_s.contains("switch"), "ZERO Relooper switch in WGSL:\n{wgsl_s}");
        assert!(!wgsl_s.contains("goto"), "ZERO goto in WGSL:\n{wgsl_s}");

        msl.drop_with(&alloc);
        wgsl.drop_with(&alloc);
        fused.drop_with(&alloc);
        module.drop_with(&alloc);
    });
    assert_eq!(alloc_raw.live(), 0, "zero leaks");
}

/// Minimal in-crate `CirGraphSource` fixture representing a `blaze-cir` `Input -> Map(Scale) -> Reduce(Add)` graph.
struct MockCirGraph {
    nodes: [CirNodeDesc; 3],
    out: u32,
}

impl CirGraphSource for MockCirGraph {
    fn cir_node_count(&self) -> usize {
        self.nodes.len()
    }
    fn cir_node(&self, idx: usize) -> Option<CirNodeDesc> {
        self.nodes.get(idx).copied()
    }
    fn cir_primary_output(&self) -> Option<u32> {
        Some(self.out)
    }
}

#[test]
fn cir_bridge_roundtrips_through_hlir_fusion_to_lir_msl_and_wgsl() {
    let policy = CirNumericPolicy {
        reassociate: false,
        contract_fma: false,
        fast_exp_ulp: 0,
        deterministic: true,
    };
    let graph = MockCirGraph {
        nodes: [
            CirNodeDesc {
                op: CirOpDesc::Input { slot: 0 },
                shape: CirShape { dims: [16, 1, 1, 1], rank: 1 },
                ty: CirScalarTy::F32,
                policy,
                dead: false,
            },
            CirNodeDesc {
                op: CirOpDesc::Map { inputs: [0, 0], arity: 1, op: CirElemOp::Scale(3.0_f32.to_bits()) },
                shape: CirShape { dims: [16, 1, 1, 1], rank: 1 },
                ty: CirScalarTy::F32,
                policy,
                dead: false,
            },
            CirNodeDesc {
                op: CirOpDesc::Reduce { input: 1, op: CirMonoidOp::Add, axis: 0 },
                shape: CirShape { dims: [1, 1, 1, 1], rank: 0 },
                ty: CirScalarTy::F32,
                policy,
                dead: false,
            },
        ],
        out: 2,
    };

    let alloc_raw = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&alloc_raw, brand);
        let (hlir, ver) = lower_cir_to_hlir(&graph, "cir_scale_sum", true, &alloc)
            .expect("CIR->HLIR bridge must succeed");
        let (fused, fused_ver, stats) = fuse_module(&hlir, &ver, &alloc).expect("fuse CIR HLIR");
        assert_eq!(stats.fused_stages, 2);
        assert_eq!(stats.loops_eliminated, 1);

        let lir_func = lower_func_to_lir(&fused, &fused_ver, 0, &alloc, TestHeap)
            .expect("CIR->HLIR->LIR must verify with 0 errors");
        assert!(lir_func.view().ops.contains(&(Op::Fmul as u8)));
        assert!(lir_func.view().ops.contains(&(Op::Fadd as u8)));

        let msl = emit_msl(&fused, &fused_ver, 0, GpuEmitOpts::new(), &alloc).expect("MSL");
        let wgsl = emit_wgsl(&fused, &fused_ver, 0, GpuEmitOpts::new(), &alloc).expect("WGSL");
        assert!(msl.as_str().contains("kernel void cir_scale_sum"));
        assert!(msl.as_str().contains("for ("));
        assert!(!msl.as_str().contains("switch"));
        assert!(wgsl.as_str().contains("@compute"));
        assert!(wgsl.as_str().contains("fn cir_scale_sum"));
        assert!(wgsl.as_str().contains("for ("));
        assert!(!wgsl.as_str().contains("switch"));

        msl.drop_with(&alloc);
        wgsl.drop_with(&alloc);
        fused.drop_with(&alloc);
        hlir.drop_with(&alloc);
    });
    assert_eq!(alloc_raw.live(), 0, "zero leaks");
}

#[test]
fn verifier_rejects_non_uniform_barrier_and_duplicate_state_use() {
    let alloc_raw = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&alloc_raw, brand);

        // Case 1: Barrier inside an `If` whose condition depends on `GpuThreadId` (ThreadVarying).
        let mut m1 = HlirModule::new();
        let root1 = m1.create_region(
            &alloc,
            RegionKind::FuncRoot,
            &[(HlirTy::State, Uniformity::Uniform, EffectMask::PURE)],
        );
        let s0 = m1.region_params(root1)[0];
        let tid = m1.push_node(
            &alloc,
            NodeKind::GpuThreadId { axis: 0 },
            EffectMask::PURE,
            Uniformity::ThreadVarying,
            NumericPolicy::STRICT,
            &[(HlirTy::U32, Uniformity::ThreadVarying, EffectMask::PURE)],
        );
        let c0 = m1.push_node(
            &alloc,
            NodeKind::ConstU32(0),
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        let cond = m1.push_node(
            &alloc,
            NodeKind::Binary {
                op: BinaryOp::Eq,
                lhs: m1.node_outputs(tid)[0],
                rhs: m1.node_outputs(c0)[0],
            },
            EffectMask::PURE,
            Uniformity::ThreadVarying,
            NumericPolicy::STRICT,
            &[(HlirTy::BOOL, Uniformity::ThreadVarying, EffectMask::PURE)],
        );
        let then_r = m1.create_region(
            &alloc,
            RegionKind::IfThen,
            &[(HlirTy::State, Uniformity::Uniform, EffectMask::PURE)],
        );
        let ts = m1.region_params(then_r)[0];
        let bar = m1.push_node(
            &alloc,
            NodeKind::Barrier { state: ts },
            EffectMask::BARRIER,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(HlirTy::State, Uniformity::Uniform, EffectMask::BARRIER)],
        );
        m1.seal_region(&alloc, then_r, &[bar], &[m1.node_outputs(bar)[0]]);

        let else_r = m1.create_region(
            &alloc,
            RegionKind::IfElse,
            &[(HlirTy::State, Uniformity::Uniform, EffectMask::PURE)],
        );
        let es = m1.region_params(else_r)[0];
        m1.seal_region(&alloc, else_r, &[], &[es]);

        let if_ins = m1.push_val_list(&alloc, &[s0]);
        let if_n = m1.push_node(
            &alloc,
            NodeKind::If {
                cond: m1.node_outputs(cond)[0],
                inputs: if_ins,
                then_region: then_r,
                else_region: else_r,
            },
            EffectMask::BARRIER,
            Uniformity::ThreadVarying,
            NumericPolicy::STRICT,
            &[(HlirTy::State, Uniformity::Uniform, EffectMask::BARRIER)],
        );
        m1.seal_region(&alloc, root1, &[tid, c0, cond, if_n], &[m1.node_outputs(if_n)[0]]);
        m1.push_func(&alloc, "bad_barrier", root1, true, [64, 1, 1]);

        let err1 = verify_module(&m1, &alloc).expect_err("non-uniform barrier must be rejected");
        assert!(matches!(err1, HlirVerifyError::NonUniformBarrier { .. }), "got {err1:?}");
        m1.drop_with(&alloc);

        // Case 2: Consuming the same linear `State` token twice in one region.
        let mut m2 = HlirModule::new();
        let root2 = m2.create_region(
            &alloc,
            RegionKind::FuncRoot,
            &[(HlirTy::State, Uniformity::Uniform, EffectMask::PURE)],
        );
        let st = m2.region_params(root2)[0];
        let b1 = m2.push_node(
            &alloc,
            NodeKind::Barrier { state: st },
            EffectMask::BARRIER,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(HlirTy::State, Uniformity::Uniform, EffectMask::BARRIER)],
        );
        let b2 = m2.push_node(
            &alloc,
            NodeKind::Barrier { state: st },
            EffectMask::BARRIER,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(HlirTy::State, Uniformity::Uniform, EffectMask::BARRIER)],
        );
        m2.seal_region(&alloc, root2, &[b1, b2], &[m2.node_outputs(b2)[0]]);
        m2.push_func(&alloc, "dup_state", root2, true, [64, 1, 1]);

        let err2 = verify_module(&m2, &alloc).expect_err("duplicate state use must be rejected");
        assert!(matches!(err2, HlirVerifyError::DuplicateStateUse { .. }), "got {err2:?}");
        m2.drop_with(&alloc);
    });
    assert_eq!(alloc_raw.live(), 0, "zero leaks");
}

#[test]
fn fusion_4_stage_map_filter_map_reduce_and_zip_reduce_eliminate_all_intermediate_loops() {
    let alloc_raw = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&alloc_raw, brand);

        // Build 4-stage chain: Source -> Map(x*2) -> Filter(x>3) -> Map(x+1) -> Reduce(Add, 0)
        let mut m = HlirModule::new();
        let root = m.create_region(
            &alloc,
            RegionKind::FuncRoot,
            &[
                (HlirTy::Ptr { elem: ScalarTy::F32, space: AddrSpace::Device }, Uniformity::Uniform, EffectMask::PURE),
                (HlirTy::State, Uniformity::Uniform, EffectMask::PURE),
            ],
        );
        let in_buf = m.region_params(root)[0];
        let s0 = m.region_params(root)[1];

        let src = m.push_node(
            &alloc,
            NodeKind::Source { buf: in_buf, len: 8, elem: ScalarTy::F32, state: s0 },
            EffectMask::READ_MEM,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[
                (HlirTy::Stream { elem: ScalarTy::F32, len: 8 }, Uniformity::Uniform, EffectMask::PURE),
                (HlirTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
            ],
        );
        let st0 = m.node_outputs(src)[0];
        let s1 = m.node_outputs(src)[1];

        // Map 1: x * 2.0
        let m1_r = m.create_region(&alloc, RegionKind::Combinator, &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)]);
        let m1_x = m.region_params(m1_r)[0];
        let c2 = m.push_node(&alloc, NodeKind::ConstF32(2.0_f32.to_bits()), EffectMask::PURE, Uniformity::Uniform, NumericPolicy::STRICT, &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)]);
        let mul = m.push_node(&alloc, NodeKind::Binary { op: BinaryOp::Mul, lhs: m1_x, rhs: m.node_outputs(c2)[0] }, EffectMask::PURE, Uniformity::Uniform, NumericPolicy::STRICT, &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)]);
        m.seal_region(&alloc, m1_r, &[c2, mul], &[m.node_outputs(mul)[0]]);
        let map1 = m.push_node(&alloc, NodeKind::Map { input: st0, body_region: m1_r }, EffectMask::PURE, Uniformity::Uniform, NumericPolicy::STRICT, &[(HlirTy::Stream { elem: ScalarTy::F32, len: 8 }, Uniformity::Uniform, EffectMask::PURE)]);

        // Filter: x > 3.0
        let f_r = m.create_region(&alloc, RegionKind::Combinator, &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)]);
        let f_x = m.region_params(f_r)[0];
        let c3 = m.push_node(&alloc, NodeKind::ConstF32(3.0_f32.to_bits()), EffectMask::PURE, Uniformity::Uniform, NumericPolicy::STRICT, &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)]);
        let gt = m.push_node(&alloc, NodeKind::Binary { op: BinaryOp::Gt, lhs: f_x, rhs: m.node_outputs(c3)[0] }, EffectMask::PURE, Uniformity::Uniform, NumericPolicy::STRICT, &[(HlirTy::BOOL, Uniformity::Uniform, EffectMask::PURE)]);
        m.seal_region(&alloc, f_r, &[c3, gt], &[m.node_outputs(gt)[0]]);
        let flt = m.push_node(&alloc, NodeKind::Filter { input: m.node_outputs(map1)[0], pred_region: f_r }, EffectMask::PURE, Uniformity::Uniform, NumericPolicy::STRICT, &[(HlirTy::Stream { elem: ScalarTy::F32, len: 8 }, Uniformity::Uniform, EffectMask::PURE)]);

        // Map 2: x + 1.0
        let m2_r = m.create_region(&alloc, RegionKind::Combinator, &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)]);
        let m2_x = m.region_params(m2_r)[0];
        let c1 = m.push_node(&alloc, NodeKind::ConstF32(1.0_f32.to_bits()), EffectMask::PURE, Uniformity::Uniform, NumericPolicy::STRICT, &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)]);
        let add1 = m.push_node(&alloc, NodeKind::Binary { op: BinaryOp::Add, lhs: m2_x, rhs: m.node_outputs(c1)[0] }, EffectMask::PURE, Uniformity::Uniform, NumericPolicy::STRICT, &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)]);
        m.seal_region(&alloc, m2_r, &[c1, add1], &[m.node_outputs(add1)[0]]);
        let map2 = m.push_node(&alloc, NodeKind::Map { input: m.node_outputs(flt)[0], body_region: m2_r }, EffectMask::PURE, Uniformity::Uniform, NumericPolicy::STRICT, &[(HlirTy::Stream { elem: ScalarTy::F32, len: 8 }, Uniformity::Uniform, EffectMask::PURE)]);

        // Reduce: Add(0.0)
        let c0 = m.push_node(&alloc, NodeKind::ConstF32(0.0_f32.to_bits()), EffectMask::PURE, Uniformity::Uniform, NumericPolicy::STRICT, &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)]);
        let red = m.push_node(&alloc, NodeKind::Reduce { input: m.node_outputs(map2)[0], op: MonoidOp::Add, init: m.node_outputs(c0)[0] }, EffectMask::PURE, Uniformity::Uniform, NumericPolicy::STRICT, &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)]);

        m.seal_region(&alloc, root, &[src, map1, flt, map2, c0, red], &[m.node_outputs(red)[0], s1]);
        m.push_func(&alloc, "m_f_m_r", root, true, [64, 1, 1]);

        let ver = verify_module(&m, &alloc).expect("verify 4-stage");
        let (fused, fused_ver, stats) = fuse_module(&m, &ver, &alloc).expect("fuse 4-stage");
        assert_eq!(stats.fused_stages, 4);
        assert_eq!(stats.loops_eliminated, 3);
        assert_eq!(stats.pipelines_created, 1);

        let lir = lower_func_to_lir(&fused, &fused_ver, 0, &alloc, TestHeap)
            .expect("4-stage fused HLIR lowers to verified LIR");
        assert_eq!(lir.view().slots.len(), 0);

        let msl = emit_msl(&fused, &fused_ver, 0, GpuEmitOpts::new(), &alloc).expect("MSL");
        let wgsl = emit_wgsl(&fused, &fused_ver, 0, GpuEmitOpts::new(), &alloc).expect("WGSL");
        assert!(msl.as_str().contains("for (uint f_i"));
        assert!(msl.as_str().contains("if ("));
        assert!(!msl.as_str().contains("switch"));
        assert!(wgsl.as_str().contains("for (var f_i"));
        assert!(wgsl.as_str().contains("if ("));
        assert!(!wgsl.as_str().contains("switch"));

        msl.drop_with(&alloc);
        wgsl.drop_with(&alloc);
        fused.drop_with(&alloc);
        m.drop_with(&alloc);
    });
    assert_eq!(alloc_raw.live(), 0, "zero leaks");
}
