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
    CirBridgeError, CirElemOp, CirGraphSource, CirMonoidOp, CirNodeDesc, CirNumericPolicy,
    CirOpDesc, CirScalarTy, CirShape, lower_cir_to_hlir,
};
use crate::fuse::{
    FuseError, MemLevel, TargetMemHierarchy, TileEdge, TileTrafficPlan, fuse_module,
    fuse_module_for_target, propagate_tile_sizes, score_fusion_traffic, select_best_mem_level,
    set_connect,
};
use crate::ir::{
    AddrSpace, BinaryOp, EffectMask, EventId, EventOp, GpuBuiltinKind, HlirModule, HlirTy,
    MonoidOp, NodeId, NodeKind, NumericPolicy, ProcKind, RegionKind, ScalarTy, SwitchArm, UnaryOp,
    Uniformity,
};
use crate::lower_gpu::{GpuAbiMode, GpuEmitOpts, LowerGpuError, emit_msl, emit_wgsl};
use crate::lower_lir::{LowerLirError, lower_func_to_lir};
use crate::lower_ptx::{PtxEmitOpts, PtxTarget, emit_ptx};
use crate::lower_spirv::{
    SPIRV_MAGIC, SPIRV_VERSION_1_6, SpirvStats, SpirvValidationError, emit_spirv, validate_spirv,
};
use crate::verify::{
    DEFAULT_GPU_LOOP_FUEL, GpuSafetyPolicy, HlirVerifyError, VerifiedHlir, VerifiedSafeGpuHlir,
    verify_module, verify_safe_gpu_hlir,
};

impl core::fmt::Debug for CirBridgeError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.describe())
    }
}

impl core::fmt::Debug for FuseError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.describe())
    }
}

impl core::fmt::Debug for HlirVerifyError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.describe())
    }
}

impl core::fmt::Debug for LowerGpuError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.describe())
    }
}

impl core::fmt::Debug for LowerLirError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.describe())
    }
}

impl core::fmt::Debug for SpirvValidationError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.describe())
    }
}

impl core::fmt::Debug for MemLevel {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match *self {
            Self::Register => f.write_str("Register"),
            Self::Tmem => f.write_str("Tmem"),
            Self::Smem => f.write_str("Smem"),
            Self::Hbm => f.write_str("Hbm"),
        }
    }
}

impl core::fmt::Debug for NodeKind {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("NodeKind")
    }
}

impl core::fmt::Debug for SpirvStats {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(
            f,
            "SpirvStats {{ words: {}, fns: {}, blocks: {}, sel: {}, loop: {} }}",
            self.word_count,
            self.function_count,
            self.block_count,
            self.selection_merges,
            self.loop_merges
        )
    }
}

impl core::fmt::Debug for VerifiedHlir {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "VerifiedHlir({} fns, {} nodes)", self.func_count(), self.node_count())
    }
}

impl core::fmt::Debug for VerifiedSafeGpuHlir {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "VerifiedSafeGpuHlir(fn={})", self.func_idx())
    }
}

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

/// Builds a tiled `Source -> Map(x * 2.0) -> Reduce(Add, 0.0)` inside a `NodeKind::Tile` region
/// so Welder's `SetConnect`/`Propagate` cost model scores the shared/TMEM tile footprint live.
fn build_tiled_map_reduce<'id, A: core::alloc::Allocator>(
    alloc: &BrandedAlloc<'id, A>,
    tile_m: u16,
    tile_n: u16,
    tile_k: u16,
) -> HlirModule<'id> {
    let mut m = HlirModule::new();
    let root = m.create_region(
        alloc,
        RegionKind::FuncRoot,
        &[
            (
                HlirTy::Ptr { elem: ScalarTy::F32, space: AddrSpace::Device },
                Uniformity::Uniform,
                EffectMask::PURE,
            ),
            (HlirTy::State, Uniformity::Uniform, EffectMask::PURE),
        ],
    );
    let in_buf = m.region_params(root)[0];
    let s0 = m.region_params(root)[1];

    let tile_body = m.create_region(alloc, RegionKind::TileBody, &[]);
    let src = m.push_node(
        alloc,
        NodeKind::Source { buf: in_buf, len: 256, elem: ScalarTy::F32, state: s0 },
        EffectMask::READ_MEM,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[
            (HlirTy::Stream { elem: ScalarTy::F32, len: 256 }, Uniformity::Uniform, EffectMask::PURE),
            (HlirTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
        ],
    );
    let st0 = m.node_outputs(src)[0];
    let s1 = m.node_outputs(src)[1];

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
        NodeKind::Map { input: st0, body_region: map_r },
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(HlirTy::Stream { elem: ScalarTy::F32, len: 256 }, Uniformity::Uniform, EffectMask::PURE)],
    );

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
        NodeKind::Reduce {
            input: m.node_outputs(map_n)[0],
            op: MonoidOp::Add,
            init: m.node_outputs(c0)[0],
        },
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)],
    );
    m.seal_region(alloc, tile_body, &[src, map_n, c0, red_n], &[m.node_outputs(red_n)[0], s1]);

    let tile_node = m.push_node(
        alloc,
        NodeKind::Tile { input: in_buf, tile_m, tile_n, tile_k, body_region: tile_body },
        EffectMask::READ_MEM,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[],
    );
    m.seal_region(alloc, root, &[tile_node], &[]);
    m.push_func(alloc, "tiled_map_reduce", root, true, [64, 1, 1]);
    m
}

/// Builds a 4-node async pipeline (`Load` -> `Mul` -> `Add` -> `Store`) returning
/// `(module, n_tma, n_mma, n_comp, n_put)` for Cypress `EventArray` verification tests.
fn build_async_tma_mma_compute_pipeline<'id, A: core::alloc::Allocator>(
    alloc: &BrandedAlloc<'id, A>,
) -> (HlirModule<'id>, NodeId, NodeId, NodeId, NodeId) {
    let mut m = HlirModule::new();
    let root = m.create_region(
        alloc,
        RegionKind::FuncRoot,
        &[
            (
                HlirTy::Ptr { elem: ScalarTy::F32, space: AddrSpace::Device },
                Uniformity::Uniform,
                EffectMask::PURE,
            ),
            (
                HlirTy::Ptr { elem: ScalarTy::F32, space: AddrSpace::Device },
                Uniformity::Uniform,
                EffectMask::PURE,
            ),
            (HlirTy::State, Uniformity::Uniform, EffectMask::PURE),
        ],
    );
    let in_buf = m.region_params(root)[0];
    let out_buf = m.region_params(root)[1];
    let s0 = m.region_params(root)[2];

    let idx0 = m.push_node(
        alloc,
        NodeKind::ConstU32(0),
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let c2 = m.push_node(
        alloc,
        NodeKind::ConstF32(2.0_f32.to_bits()),
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let c1 = m.push_node(
        alloc,
        NodeKind::ConstF32(1.0_f32.to_bits()),
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)],
    );

    // Stage 1: TMA async load
    let n_tma = m.push_node(
        alloc,
        NodeKind::Load { buf: in_buf, idx: m.node_outputs(idx0)[0], state: s0 },
        EffectMask::READ_MEM,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[
            (HlirTy::F32, Uniformity::Uniform, EffectMask::PURE),
            (HlirTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
        ],
    );
    let v_tma = m.node_outputs(n_tma)[0];
    let s1 = m.node_outputs(n_tma)[1];

    // Stage 2: MMA multiply
    let n_mma = m.push_node(
        alloc,
        NodeKind::Binary { op: BinaryOp::Mul, lhs: v_tma, rhs: m.node_outputs(c2)[0] },
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let v_mma = m.node_outputs(n_mma)[0];

    // Stage 3: Compute epilogue
    let n_comp = m.push_node(
        alloc,
        NodeKind::Binary { op: BinaryOp::Add, lhs: v_mma, rhs: m.node_outputs(c1)[0] },
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let v_comp = m.node_outputs(n_comp)[0];

    // Stage 4: CommPut / store writeback
    let n_put = m.push_node(
        alloc,
        NodeKind::Store { buf: out_buf, idx: m.node_outputs(idx0)[0], val: v_comp, state: s1 },
        EffectMask::WRITE_MEM,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(HlirTy::State, Uniformity::Uniform, EffectMask::WRITE_MEM)],
    );
    let s2 = m.node_outputs(n_put)[0];

    m.seal_region(alloc, root, &[idx0, c2, c1, n_tma, n_mma, n_comp, n_put], &[v_comp, s2]);
    m.push_func(alloc, "tma_mma_compute", root, true, [128, 1, 1]);
    (m, n_tma, n_mma, n_comp, n_put)
}

#[test]
fn cypress_event_array_tma_mma_compute_verifies_cleanly() {
    let alloc_raw = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&alloc_raw, brand);
        let (mut m, n_tma, n_mma, n_comp, n_put) = build_async_tma_mma_compute_pipeline(&alloc);
        let ver_no_events = verify_module(&m, &alloc).expect("baseline without events must verify");

        // TMA -> MMA -> Compute (plus fan-out CommPut wait on e_mma)
        let e_tma = m.signal_event(&alloc, n_tma, ProcKind::TmaCopy);
        m.wait_event(&alloc, e_tma, n_mma, ProcKind::Mma);
        let e_mma = m.signal_event(&alloc, n_mma, ProcKind::Mma);
        m.wait_event(&alloc, e_mma, n_comp, ProcKind::Compute);
        m.wait_event(&alloc, e_mma, n_put, ProcKind::CommPut);

        assert_eq!(m.events.len(), 5);
        assert_eq!(m.events.event_count(), 2);

        let ver_with_events =
            verify_module(&m, &alloc).expect("valid TMA->MMA->Compute EventArray must verify");
        assert_ne!(
            ver_no_events.digest(),
            ver_with_events.digest(),
            "VerifiedHlir digest must commit to EventArray"
        );

        // Compile-time erasure proof: lowers cleanly to CPU LIR and GPU MSL/WGSL with 0 stack slots.
        let lir = lower_func_to_lir(&m, &ver_with_events, 0, &alloc, TestHeap)
            .expect("verified EventArray module lowers cleanly to LIR");
        assert_eq!(lir.view().slots.len(), 0);
        let msl = emit_msl(&m, &ver_with_events, 0, GpuEmitOpts::new(), &alloc).expect("MSL");
        let wgsl = emit_wgsl(&m, &ver_with_events, 0, GpuEmitOpts::new(), &alloc).expect("WGSL");
        assert!(msl.as_str().contains("kernel void tma_mma_compute"));
        assert!(wgsl.as_str().contains("fn tma_mma_compute"));

        msl.drop_with(&alloc);
        wgsl.drop_with(&alloc);
        m.drop_with(&alloc);
    });
    assert_eq!(alloc_raw.live(), 0, "zero leaks");
}

#[test]
fn cypress_event_array_rejects_unawaited_signal_undeclared_wait_and_deadlock_cycles() {
    let alloc_raw = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&alloc_raw, brand);

        // Case 1: Unawaited Signal (forgotten .wait() / barrier leak).
        {
            let (mut m, n_tma, _n_mma, _n_comp, _n_put) =
                build_async_tma_mma_compute_pipeline(&alloc);
            let e_leaked = m.signal_event(&alloc, n_tma, ProcKind::TmaCopy);
            let err = verify_module(&m, &alloc).expect_err("unawaited Signal must be rejected");
            assert_eq!(
                err,
                HlirVerifyError::UnawaitedEventSignal { event: e_leaked, producer_node: n_tma }
            );
            m.drop_with(&alloc);
        }

        // Case 2: Wait on an undeclared EventId.
        {
            let (mut m, _n_tma, n_mma, _n_comp, _n_put) =
                build_async_tma_mma_compute_pipeline(&alloc);
            m.wait_event(&alloc, EventId(99), n_mma, ProcKind::Mma);
            let err = verify_module(&m, &alloc).expect_err("undeclared Wait must be rejected");
            assert_eq!(
                err,
                HlirVerifyError::UndeclaredEventWait { event: EventId(99), consumer_node: n_mma }
            );
            m.drop_with(&alloc);
        }

        // Case 3: Pure EventArray deadlock cycle (n_tma -> n_mma -> n_tma).
        {
            let (mut m, n_tma, n_mma, _n_comp, _n_put) =
                build_async_tma_mma_compute_pipeline(&alloc);
            let e0 = m.signal_event(&alloc, n_tma, ProcKind::TmaCopy);
            m.wait_event(&alloc, e0, n_mma, ProcKind::Mma);
            let e1 = m.signal_event(&alloc, n_mma, ProcKind::Mma);
            m.wait_event(&alloc, e1, n_tma, ProcKind::TmaCopy);
            let err = verify_module(&m, &alloc).expect_err("cyclic EventArray must be rejected");
            assert!(
                matches!(err, HlirVerifyError::EventDeadlockCycle { .. }),
                "expected EventDeadlockCycle, got {err:?}"
            );
            m.drop_with(&alloc);
        }

        // Case 4: Mixed RVSDG dataflow + EventArray deadlock cycle
        // (n_tma -> n_mma via SSA value `v_tma`, and n_mma -> n_tma via EventArray).
        {
            let (mut m, n_tma, n_mma, _n_comp, _n_put) =
                build_async_tma_mma_compute_pipeline(&alloc);
            let e_back = m.signal_event(&alloc, n_mma, ProcKind::Mma);
            m.wait_event(&alloc, e_back, n_tma, ProcKind::TmaCopy);
            let err = verify_module(&m, &alloc)
                .expect_err("mixed dataflow + EventArray cycle must be rejected");
            assert!(
                matches!(err, HlirVerifyError::EventDeadlockCycle { .. }),
                "expected EventDeadlockCycle, got {err:?}"
            );
            m.drop_with(&alloc);
        }

        // Case 5: Duplicate Signal declaration for the same EventId.
        {
            let (mut m, n_tma, n_mma, n_comp, _n_put) =
                build_async_tma_mma_compute_pipeline(&alloc);
            let e0 = m.signal_event(&alloc, n_tma, ProcKind::TmaCopy);
            m.events.push_op(
                &alloc,
                EventOp::Signal { event: e0, producer_node: n_mma, proc_kind: ProcKind::Mma },
            );
            m.wait_event(&alloc, e0, n_comp, ProcKind::Compute);
            let err = verify_module(&m, &alloc).expect_err("duplicate Signal must be rejected");
            assert_eq!(err, HlirVerifyError::DuplicateEventSignal { event: e0 });
            m.drop_with(&alloc);
        }

        // Case 6: Cross-region Signal -> Wait (producer in FuncRoot, consumer in TileBody).
        {
            let mut m = build_tiled_map_reduce(&alloc, 32, 32, 1);
            let root = m.funcs.as_slice()[0].root_region;
            let tile_node = m.region_nodes(root)[0];
            let NodeKind::Tile { body_region, .. } = m.node_kind(tile_node).expect("tile") else {
                panic!("expected Tile node");
            };
            let inner_src = m.region_nodes(body_region)[0];
            let e_cross = m.signal_event(&alloc, tile_node, ProcKind::TmaCopy);
            m.wait_event(&alloc, e_cross, inner_src, ProcKind::Compute);
            let err = verify_module(&m, &alloc).expect_err("cross-region event must be rejected");
            assert_eq!(
                err,
                HlirVerifyError::CrossRegionEvent {
                    event: e_cross,
                    producer_region: root,
                    consumer_region: body_region,
                }
            );
            m.drop_with(&alloc);
        }
    });
    assert_eq!(alloc_raw.live(), 0, "zero leaks");
}

#[test]
fn welder_set_connect_propagate_scores_register_smem_tmem_and_rejects_oversized_tiles() {
    let m4 = TargetMemHierarchy::apple_m4();
    let m5 = TargetMemHierarchy::apple_m5();
    let hopper = TargetMemHierarchy::hopper_sm90();
    let blackwell = TargetMemHierarchy::blackwell_sm100();
    let cpu = TargetMemHierarchy::cpu_l1_l2_ram();
    assert!(m5.smem_bytes_per_sm > m4.smem_bytes_per_sm);

    // 1. Streaming elementwise 2-edge chain -> Welder chooses `MemLevel::Register`.
    let mut stream_plan = TileTrafficPlan::new([1, 1, 1]);
    let e0 = stream_plan
        .add_edge(TileEdge::new(NodeId(0), NodeId(1), 4, 1024, 1, false))
        .expect("edge 0");
    let e1 = stream_plan
        .add_edge(TileEdge::new(NodeId(1), NodeId(2), 4, 1024, 1, false))
        .expect("edge 1");
    let (stream_lvl, stream_score) = select_best_mem_level(&mut stream_plan, &m4);
    assert_eq!(stream_lvl, MemLevel::Register);
    assert!(stream_score.fits_capacity);
    assert!(stream_score.profitable);
    assert_eq!(stream_score.hbm_bytes_saved, 2 * 1024 * 4 * 2);
    assert_eq!(stream_score.smem_bytes_used, 0);
    assert_eq!(stream_plan.edges()[e0].tile_dims, [1, 1, 1]);
    assert_eq!(stream_plan.edges()[e1].tile_dims, [1, 1, 1]);

    // Also profitable in Register on CPU L1/L2/RAM hierarchy.
    let (cpu_lvl, cpu_score) = select_best_mem_level(&mut stream_plan, &cpu);
    assert_eq!(cpu_lvl, MemLevel::Register);
    assert!(cpu_score.profitable);

    // 2. Double-buffered 128x128 f32 shared tile (`128 KiB` footprint):
    //    - Fits Hopper SM90 SMEM (228 KiB), refuses Hopper TMEM (0 KiB).
    //    - Exceeds Apple M4 SMEM (32 KiB) -> refused!
    //    - Prefers Blackwell SM100 TMEM (256 KiB, 90 TB/s > 45 TB/s SMEM)!
    let mut tile_plan = TileTrafficPlan::new([128, 128, 1]);
    let te0 = tile_plan
        .add_edge(TileEdge::new(NodeId(10), NodeId(11), 4, 128 * 128 * 16, 2, true))
        .expect("tile edge");

    assert!(set_connect(&mut tile_plan, te0, MemLevel::Smem));
    propagate_tile_sizes(&mut tile_plan);
    assert!(tile_plan.propagated);
    assert_eq!(tile_plan.edges()[te0].tile_dims, [128, 128, 1]);

    let hopper_smem = score_fusion_traffic(&tile_plan, &hopper);
    assert!(hopper_smem.fits_capacity);
    assert!(hopper_smem.profitable);
    assert_eq!(hopper_smem.smem_bytes_used, 128 * 1024);
    assert_eq!(hopper_smem.fused_hbm_bytes, 0);

    let m4_smem = score_fusion_traffic(&tile_plan, &m4);
    assert!(!m4_smem.fits_capacity, "128 KiB tile exceeds Apple M4 32 KiB threadgroup memory");
    assert!(!m4_smem.profitable);

    assert!(set_connect(&mut tile_plan, te0, MemLevel::Tmem));
    propagate_tile_sizes(&mut tile_plan);
    let hopper_tmem = score_fusion_traffic(&tile_plan, &hopper);
    assert!(!hopper_tmem.fits_capacity, "Hopper SM90 has 0 TMEM");
    let bw_tmem = score_fusion_traffic(&tile_plan, &blackwell);
    assert!(bw_tmem.fits_capacity && bw_tmem.profitable);

    let (bw_best, bw_best_score) = select_best_mem_level(&mut tile_plan, &blackwell);
    assert_eq!(bw_best, MemLevel::Tmem, "Blackwell SM100 should choose faster TMEM over SMEM");
    assert!(bw_best_score.profitable);

    let (m4_best, m4_best_score) = select_best_mem_level(&mut tile_plan, &m4);
    assert_eq!(m4_best, MemLevel::Hbm, "Apple M4 must refuse fusion when SMEM is exceeded");
    assert!(!m4_best_score.profitable);
}

#[test]
fn welder_fusion_pass_selects_register_or_smem_and_refuses_when_smem_exceeded() {
    let alloc_raw = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&alloc_raw, brand);

        // A. Streaming pipeline in FuncRoot fuses in `MemLevel::Register` on Apple M4.
        let stream_m = build_map_filter_reduce(&alloc);
        let stream_ver = verify_module(&stream_m, &alloc).expect("verify stream");
        let (stream_fused, _ver, stream_stats) = fuse_module_for_target(
            &stream_m,
            &stream_ver,
            &TargetMemHierarchy::apple_m4(),
            &alloc,
        )
        .expect("stream fusion");
        assert_eq!(stream_stats.pipelines_created, 1);
        assert_eq!(stream_stats.fusions_rejected_by_cost, 0);
        assert_eq!(stream_stats.last_selected_level, Some(MemLevel::Register));
        assert!(stream_stats.hbm_bytes_saved > 0);
        stream_fused.drop_with(&alloc);
        stream_m.drop_with(&alloc);

        // B. Small 32x32 f32 tiled pipeline (2 edges * 4 KiB = 8 KiB <= 32 KiB M4 SMEM):
        //    Welder accepts fusion at `MemLevel::Smem`.
        let small_tile = build_tiled_map_reduce(&alloc, 32, 32, 1);
        let small_ver = verify_module(&small_tile, &alloc).expect("verify small tile");
        let (small_fused, _ver, small_stats) = fuse_module_for_target(
            &small_tile,
            &small_ver,
            &TargetMemHierarchy::apple_m4(),
            &alloc,
        )
        .expect("small tile fusion");
        assert_eq!(small_stats.pipelines_created, 1);
        assert_eq!(small_stats.fusions_rejected_by_cost, 0);
        assert_eq!(small_stats.last_selected_level, Some(MemLevel::Smem));
        assert!(small_stats.hbm_bytes_saved > 0);
        small_fused.drop_with(&alloc);
        small_tile.drop_with(&alloc);

        // C. Large 128x128 f32 tiled pipeline (2 edges * 64 KiB = 128 KiB):
        //    - Apple M4 (32 KiB SMEM): REFUSED by Welder cost model!
        //    - Hopper SM90 (228 KiB SMEM): FUSED at `MemLevel::Smem`!
        //    - Blackwell SM100 (256 KiB TMEM): FUSED at `MemLevel::Tmem`!
        let big_tile = build_tiled_map_reduce(&alloc, 128, 128, 1);
        let big_ver = verify_module(&big_tile, &alloc).expect("verify big tile");

        let (m4_out, _m4_ver, m4_stats) = fuse_module_for_target(
            &big_tile,
            &big_ver,
            &TargetMemHierarchy::apple_m4(),
            &alloc,
        )
        .expect("M4 cost-gated fusion returns valid unfused HLIR");
        assert_eq!(m4_stats.pipelines_created, 0, "must refuse fusion when 128 KiB > 32 KiB SMEM");
        assert_eq!(m4_stats.fusions_rejected_by_cost, 1);
        assert_eq!(m4_stats.hbm_bytes_saved, 0);
        assert_eq!(m4_stats.last_selected_level, None);

        let (hopper_out, _h_ver, hopper_stats) = fuse_module_for_target(
            &big_tile,
            &big_ver,
            &TargetMemHierarchy::hopper_sm90(),
            &alloc,
        )
        .expect("Hopper SM90 SMEM fusion");
        assert_eq!(hopper_stats.pipelines_created, 1);
        assert_eq!(hopper_stats.fusions_rejected_by_cost, 0);
        assert_eq!(hopper_stats.last_selected_level, Some(MemLevel::Smem));
        assert!(hopper_stats.hbm_bytes_saved > 0);

        let (bw_out, _bw_ver, bw_stats) = fuse_module_for_target(
            &big_tile,
            &big_ver,
            &TargetMemHierarchy::blackwell_sm100(),
            &alloc,
        )
        .expect("Blackwell SM100 TMEM fusion");
        assert_eq!(bw_stats.pipelines_created, 1);
        assert_eq!(bw_stats.fusions_rejected_by_cost, 0);
        assert_eq!(bw_stats.last_selected_level, Some(MemLevel::Tmem));
        assert!(bw_stats.hbm_bytes_saved > 0);

        m4_out.drop_with(&alloc);
        hopper_out.drop_with(&alloc);
        bw_out.drop_with(&alloc);
        big_tile.drop_with(&alloc);
    });
    assert_eq!(alloc_raw.live(), 0, "zero leaks");
}

/// Builds a rich GPU kernel exercising `GpuBuiltin` (all 4 kinds), `Barrier`, workgroup shared
/// memory, `Switch`, `For` (static), `While` (dynamic), `If`, and all extended math ops.
fn build_rich_gpu_kernel<'id, A: core::alloc::Allocator>(
    alloc: &BrandedAlloc<'id, A>,
    policy: NumericPolicy,
) -> HlirModule<'id> {
    let mut m = HlirModule::new();
    let root = m.create_region(
        alloc,
        RegionKind::FuncRoot,
        &[
            (HlirTy::Ptr { elem: ScalarTy::F32, space: AddrSpace::Device }, Uniformity::Uniform, EffectMask::PURE),
            (HlirTy::Ptr { elem: ScalarTy::F32, space: AddrSpace::Workgroup }, Uniformity::Uniform, EffectMask::PURE),
            (HlirTy::U32, Uniformity::Uniform, EffectMask::PURE),
            (HlirTy::State, Uniformity::Uniform, EffectMask::PURE),
        ],
    );
    let dev_buf = m.region_params(root)[0];
    let smem_buf = m.region_params(root)[1];
    let mode = m.region_params(root)[2];
    let s0 = m.region_params(root)[3];

    let g_id = m.push_node(
        alloc,
        NodeKind::GpuBuiltin { kind: GpuBuiltinKind::GlobalId, axis: 0 },
        EffectMask::PURE,
        Uniformity::ThreadVarying,
        policy,
        &[(HlirTy::U32, Uniformity::ThreadVarying, EffectMask::PURE)],
    );
    let l_id = m.push_node(
        alloc,
        NodeKind::GpuBuiltin { kind: GpuBuiltinKind::LocalId, axis: 0 },
        EffectMask::PURE,
        Uniformity::ThreadVarying,
        policy,
        &[(HlirTy::U32, Uniformity::ThreadVarying, EffectMask::PURE)],
    );
    let wg_id = m.push_node(
        alloc,
        NodeKind::GpuBuiltin { kind: GpuBuiltinKind::WorkgroupId, axis: 1 },
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let nwg = m.push_node(
        alloc,
        NodeKind::GpuBuiltin { kind: GpuBuiltinKind::NumWorkgroups, axis: 2 },
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let g_v = m.node_outputs(g_id)[0];
    let l_v = m.node_outputs(l_id)[0];
    let _wg_v = m.node_outputs(wg_id)[0];
    let _nwg_v = m.node_outputs(nwg)[0];

    let ld = m.push_node(
        alloc,
        NodeKind::Load { buf: dev_buf, idx: g_v, state: s0 },
        EffectMask::READ_MEM,
        Uniformity::ThreadVarying,
        policy,
        &[
            (HlirTy::F32, Uniformity::ThreadVarying, EffectMask::PURE),
            (HlirTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
        ],
    );
    let x = m.node_outputs(ld)[0];
    let s1 = m.node_outputs(ld)[1];

    // Store into workgroup shared memory + uniform barrier + reload.
    let st_sm = m.push_node(
        alloc,
        NodeKind::Store { buf: smem_buf, idx: l_v, val: x, state: s1 },
        EffectMask::WRITE_MEM,
        Uniformity::ThreadVarying,
        policy,
        &[(HlirTy::State, Uniformity::Uniform, EffectMask::WRITE_MEM)],
    );
    let s2 = m.node_outputs(st_sm)[0];
    let bar = m.push_node(
        alloc,
        NodeKind::Barrier { state: s2 },
        EffectMask::BARRIER,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::State, Uniformity::Uniform, EffectMask::BARRIER)],
    );
    let s3 = m.node_outputs(bar)[0];
    let ld_sm = m.push_node(
        alloc,
        NodeKind::Load { buf: smem_buf, idx: l_v, state: s3 },
        EffectMask::READ_MEM,
        Uniformity::ThreadVarying,
        policy,
        &[
            (HlirTy::F32, Uniformity::ThreadVarying, EffectMask::PURE),
            (HlirTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
        ],
    );
    let sx = m.node_outputs(ld_sm)[0];
    let s4 = m.node_outputs(ld_sm)[1];

    // Lossless float constants + extended math ops + FMA candidate `sx * c_scale + c_bias`.
    let c_scale = m.push_node(
        alloc,
        NodeKind::ConstF32(0.35355338_f32.to_bits()),
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let c_bias = m.push_node(
        alloc,
        NodeKind::ConstF32(1.2345679e-6_f32.to_bits()),
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let prod = m.push_node(
        alloc,
        NodeKind::Binary { op: BinaryOp::Mul, lhs: sx, rhs: m.node_outputs(c_scale)[0] },
        EffectMask::PURE,
        Uniformity::ThreadVarying,
        policy,
        &[(HlirTy::F32, Uniformity::ThreadVarying, EffectMask::PURE)],
    );
    let fma_add = m.push_node(
        alloc,
        NodeKind::Binary {
            op: BinaryOp::Add,
            lhs: m.node_outputs(prod)[0],
            rhs: m.node_outputs(c_bias)[0],
        },
        EffectMask::PURE,
        Uniformity::ThreadVarying,
        policy,
        &[(HlirTy::F32, Uniformity::ThreadVarying, EffectMask::PURE)],
    );
    let n_sin = m.push_node(
        alloc,
        NodeKind::Unary { op: UnaryOp::Sin, arg: m.node_outputs(fma_add)[0] },
        EffectMask::PURE,
        Uniformity::ThreadVarying,
        policy,
        &[(HlirTy::F32, Uniformity::ThreadVarying, EffectMask::PURE)],
    );
    let n_cos = m.push_node(
        alloc,
        NodeKind::Unary { op: UnaryOp::Cos, arg: m.node_outputs(n_sin)[0] },
        EffectMask::PURE,
        Uniformity::ThreadVarying,
        policy,
        &[(HlirTy::F32, Uniformity::ThreadVarying, EffectMask::PURE)],
    );
    let n_flr = m.push_node(
        alloc,
        NodeKind::Unary { op: UnaryOp::Floor, arg: m.node_outputs(n_cos)[0] },
        EffectMask::PURE,
        Uniformity::ThreadVarying,
        policy,
        &[(HlirTy::F32, Uniformity::ThreadVarying, EffectMask::PURE)],
    );
    let n_frc = m.push_node(
        alloc,
        NodeKind::Unary { op: UnaryOp::Fract, arg: m.node_outputs(n_flr)[0] },
        EffectMask::PURE,
        Uniformity::ThreadVarying,
        policy,
        &[(HlirTy::F32, Uniformity::ThreadVarying, EffectMask::PURE)],
    );
    let c_one = m.push_node(
        alloc,
        NodeKind::ConstF32(1.0_f32.to_bits()),
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let pos_val = m.push_node(
        alloc,
        NodeKind::Binary {
            op: BinaryOp::Max,
            lhs: m.node_outputs(n_frc)[0],
            rhs: m.node_outputs(c_one)[0],
        },
        EffectMask::PURE,
        Uniformity::ThreadVarying,
        policy,
        &[(HlirTy::F32, Uniformity::ThreadVarying, EffectMask::PURE)],
    );
    let n_rsqrt = m.push_node(
        alloc,
        NodeKind::Unary { op: UnaryOp::Rsqrt, arg: m.node_outputs(pos_val)[0] },
        EffectMask::PURE,
        Uniformity::ThreadVarying,
        policy,
        &[(HlirTy::F32, Uniformity::ThreadVarying, EffectMask::PURE)],
    );
    let n_pow = m.push_node(
        alloc,
        NodeKind::Binary {
            op: BinaryOp::Pow,
            lhs: m.node_outputs(n_rsqrt)[0],
            rhs: m.node_outputs(c_scale)[0],
        },
        EffectMask::PURE,
        Uniformity::ThreadVarying,
        policy,
        &[(HlirTy::F32, Uniformity::ThreadVarying, EffectMask::PURE)],
    );
    let n_atan2 = m.push_node(
        alloc,
        NodeKind::Binary {
            op: BinaryOp::Atan2,
            lhs: m.node_outputs(n_pow)[0],
            rhs: m.node_outputs(c_one)[0],
        },
        EffectMask::PURE,
        Uniformity::ThreadVarying,
        policy,
        &[(HlirTy::F32, Uniformity::ThreadVarying, EffectMask::PURE)],
    );

    // Structured `Switch` on uniform `mode`.
    let arm0_r = m.create_region(
        alloc,
        RegionKind::SwitchArm,
        &[(HlirTy::F32, Uniformity::ThreadVarying, EffectMask::PURE)],
    );
    let a0_in = m.region_params(arm0_r)[0];
    let a0_add = m.push_node(
        alloc,
        NodeKind::Binary { op: BinaryOp::Add, lhs: a0_in, rhs: a0_in },
        EffectMask::PURE,
        Uniformity::ThreadVarying,
        policy,
        &[(HlirTy::F32, Uniformity::ThreadVarying, EffectMask::PURE)],
    );
    m.seal_region(alloc, arm0_r, &[a0_add], &[m.node_outputs(a0_add)[0]]);

    let def_r = m.create_region(
        alloc,
        RegionKind::SwitchArm,
        &[(HlirTy::F32, Uniformity::ThreadVarying, EffectMask::PURE)],
    );
    let d_in = m.region_params(def_r)[0];
    m.seal_region(alloc, def_r, &[], &[d_in]);

    let sw_ins = m.push_val_list(alloc, &[m.node_outputs(n_atan2)[0]]);
    let sw_arms = m.push_switch_arms(alloc, &[SwitchArm { value: 1, region: arm0_r }]);
    let sw_n = m.push_node(
        alloc,
        NodeKind::Switch {
            scrutinee: mode,
            inputs: sw_ins,
            arms: sw_arms,
            default_region: def_r,
        },
        EffectMask::PURE,
        Uniformity::ThreadVarying,
        policy,
        &[(HlirTy::F32, Uniformity::ThreadVarying, EffectMask::PURE)],
    );

    // Statically bounded `For` loop (`0..4 step 1`) + dynamic `While` loop.
    let c0_u = m.push_node(
        alloc,
        NodeKind::ConstU32(0),
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let c1_u = m.push_node(
        alloc,
        NodeKind::ConstU32(1),
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let c4_u = m.push_node(
        alloc,
        NodeKind::ConstU32(4),
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );

    let for_r = m.create_region(
        alloc,
        RegionKind::ForBody,
        &[
            (HlirTy::U32, Uniformity::Uniform, EffectMask::PURE),
            (HlirTy::F32, Uniformity::ThreadVarying, EffectMask::PURE),
        ],
    );
    let f_acc = m.region_params(for_r)[1];
    let f_step = m.push_node(
        alloc,
        NodeKind::Binary { op: BinaryOp::Add, lhs: f_acc, rhs: m.node_outputs(c_one)[0] },
        EffectMask::PURE,
        Uniformity::ThreadVarying,
        policy,
        &[(HlirTy::F32, Uniformity::ThreadVarying, EffectMask::PURE)],
    );
    m.seal_region(alloc, for_r, &[f_step], &[m.node_outputs(f_step)[0]]);

    let for_inits = m.push_val_list(alloc, &[m.node_outputs(sw_n)[0]]);
    let for_n = m.push_node(
        alloc,
        NodeKind::For {
            start: m.node_outputs(c0_u)[0],
            end: m.node_outputs(c4_u)[0],
            step: m.node_outputs(c1_u)[0],
            init_vals: for_inits,
            body_region: for_r,
            unroll_hint: 0,
        },
        EffectMask::PURE,
        Uniformity::ThreadVarying,
        policy,
        &[(HlirTy::F32, Uniformity::ThreadVarying, EffectMask::PURE)],
    );

    let w_cond = m.create_region(
        alloc,
        RegionKind::WhileCond,
        &[
            (HlirTy::U32, Uniformity::Uniform, EffectMask::PURE),
            (HlirTy::F32, Uniformity::ThreadVarying, EffectMask::PURE),
        ],
    );
    let wc_i = m.region_params(w_cond)[0];
    let wc_lt = m.push_node(
        alloc,
        NodeKind::Binary { op: BinaryOp::Lt, lhs: wc_i, rhs: mode },
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::BOOL, Uniformity::Uniform, EffectMask::PURE)],
    );
    m.seal_region(alloc, w_cond, &[wc_lt], &[m.node_outputs(wc_lt)[0]]);

    let w_body = m.create_region(
        alloc,
        RegionKind::WhileBody,
        &[
            (HlirTy::U32, Uniformity::Uniform, EffectMask::PURE),
            (HlirTy::F32, Uniformity::ThreadVarying, EffectMask::PURE),
        ],
    );
    let wb_i = m.region_params(w_body)[0];
    let wb_a = m.region_params(w_body)[1];
    let wb_next_i = m.push_node(
        alloc,
        NodeKind::Binary { op: BinaryOp::Add, lhs: wb_i, rhs: m.node_outputs(c1_u)[0] },
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let wb_next_a = m.push_node(
        alloc,
        NodeKind::Binary { op: BinaryOp::Add, lhs: wb_a, rhs: m.node_outputs(c_one)[0] },
        EffectMask::PURE,
        Uniformity::ThreadVarying,
        policy,
        &[(HlirTy::F32, Uniformity::ThreadVarying, EffectMask::PURE)],
    );
    m.seal_region(
        alloc,
        w_body,
        &[wb_next_i, wb_next_a],
        &[m.node_outputs(wb_next_i)[0], m.node_outputs(wb_next_a)[0]],
    );

    let w_inits = m.push_val_list(alloc, &[m.node_outputs(c0_u)[0], m.node_outputs(for_n)[0]]);
    let while_n = m.push_node(
        alloc,
        NodeKind::While { init_vals: w_inits, cond_region: w_cond, body_region: w_body },
        EffectMask::PURE,
        Uniformity::ThreadVarying,
        policy,
        &[
            (HlirTy::U32, Uniformity::Uniform, EffectMask::PURE),
            (HlirTy::F32, Uniformity::ThreadVarying, EffectMask::PURE),
        ],
    );

    let st_out = m.push_node(
        alloc,
        NodeKind::Store { buf: dev_buf, idx: g_v, val: m.node_outputs(while_n)[1], state: s4 },
        EffectMask::WRITE_MEM,
        Uniformity::ThreadVarying,
        policy,
        &[(HlirTy::State, Uniformity::Uniform, EffectMask::WRITE_MEM)],
    );
    let s5 = m.node_outputs(st_out)[0];

    m.seal_region(
        alloc,
        root,
        &[
            g_id, l_id, wg_id, nwg, ld, st_sm, bar, ld_sm, c_scale, c_bias, prod, fma_add, n_sin,
            n_cos, n_flr, n_frc, c_one, pos_val, n_rsqrt, n_pow, n_atan2, sw_n, c0_u, c1_u, c4_u,
            for_n, while_n, st_out,
        ],
        &[s5],
    );
    m.push_func(alloc, "rich_gpu_kernel", root, true, [64, 1, 1]);
    m
}

#[test]
fn gpu_safety_certificate_verifies_barriers_loops_shared_mem_and_pod() {
    let alloc_raw = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&alloc_raw, brand);
        let m = build_rich_gpu_kernel(&alloc, NumericPolicy::STRICT);
        let ver = verify_module(&m, &alloc).expect("rich kernel verifies");

        let safe1 = verify_safe_gpu_hlir(&m, &ver, 0, GpuSafetyPolicy::default(), &alloc)
            .expect("safe GPU verification passes");
        let safe2 = verify_safe_gpu_hlir(&m, &ver, 0, GpuSafetyPolicy::default(), &alloc)
            .expect("safe GPU verification is deterministic");

        assert_eq!(safe1.digest(), safe2.digest(), "certificate digest must be deterministic");
        assert_eq!(safe1.verified().digest(), ver.digest());
        assert_eq!(safe1.cert().uniform_barriers, 1);
        assert_eq!(safe1.cert().statically_bounded_loops, 1, "static For(0..4)");
        assert_eq!(safe1.cert().fuel_instrumented_loops, 1, "dynamic While");
        assert_eq!(safe1.cert().checked_memory_ops, 4, "2 loads + 2 stores");
        assert_eq!(safe1.cert().shared_memory_bytes, 1024, "256 * 4 B workgroup slot");

        // Tighter static iter limit reclassifies the static For(0..4) as fuel-instrumented.
        let tight_policy = GpuSafetyPolicy { max_static_iters: 2, ..GpuSafetyPolicy::default() };
        let safe_tight = verify_safe_gpu_hlir(&m, &ver, 0, tight_policy, &alloc)
            .expect("tight policy verifies with fuel");
        assert_eq!(safe_tight.cert().statically_bounded_loops, 0);
        assert_eq!(safe_tight.cert().fuel_instrumented_loops, 2);
        assert_ne!(safe_tight.digest(), safe1.digest());

        // Zero fuel must fail when dynamic loops exist.
        let zero_fuel = GpuSafetyPolicy { loop_fuel: 0, ..GpuSafetyPolicy::default() };
        assert_eq!(
            verify_safe_gpu_hlir(&m, &ver, 0, zero_fuel, &alloc),
            Err(HlirVerifyError::ZeroLoopFuel)
        );

        // Exceeding shared memory limit must fail loud.
        let tiny_smem = GpuSafetyPolicy { max_shared_bytes: 512, ..GpuSafetyPolicy::default() };
        assert!(matches!(
            verify_safe_gpu_hlir(&m, &ver, 0, tiny_smem, &alloc),
            Err(HlirVerifyError::SharedMemoryLimitExceeded { bytes: 1024, limit: 512 })
        ));

        m.drop_with(&alloc);

        // Non-Pod F64 kernel must be rejected under `require_pod: true` and accepted under `false`.
        let mut f64_m = HlirModule::new();
        let r = f64_m.create_region(
            &alloc,
            RegionKind::FuncRoot,
            &[(HlirTy::F64, Uniformity::Uniform, EffectMask::PURE)],
        );
        let p0 = f64_m.region_params(r)[0];
        f64_m.seal_region(&alloc, r, &[], &[p0]);
        f64_m.push_func(&alloc, "f64_kernel", r, true, [64, 1, 1]);
        let f64_ver = verify_module(&f64_m, &alloc).expect("f64 HLIR verifies");
        assert!(matches!(
            verify_safe_gpu_hlir(&f64_m, &f64_ver, 0, GpuSafetyPolicy::default(), &alloc),
            Err(HlirVerifyError::NonPodGpuType { ty: ScalarTy::F64, .. })
        ));
        let allow_f64 = GpuSafetyPolicy { require_pod: false, ..GpuSafetyPolicy::default() };
        assert!(verify_safe_gpu_hlir(&f64_m, &f64_ver, 0, allow_f64, &alloc).is_ok());
        f64_m.drop_with(&alloc);
    });
    assert_eq!(alloc_raw.live(), 0, "zero leaks");
}

#[test]
fn lossless_floats_root_pointer_abi_builtins_math_and_loop_fuel_emit_cleanly() {
    let alloc_raw = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&alloc_raw, brand);
        let m = build_rich_gpu_kernel(&alloc, NumericPolicy::STRICT);
        let ver = verify_module(&m, &alloc).expect("verify rich kernel");

        // CPU LIR lowering must also accept all new math ops + GpuBuiltin and verify with 0 errors.
        let _lir = lower_func_to_lir(&m, &ver, 0, &alloc, TestHeap)
            .expect("rich kernel lowers to verified LIR");

        let opts = GpuEmitOpts::new()
            .with_abi_mode(GpuAbiMode::RootPointer)
            .with_loop_fuel(Some(DEFAULT_GPU_LOOP_FUEL));
        let msl = emit_msl(&m, &ver, 0, opts, &alloc).expect("MSL emit");
        let wgsl = emit_wgsl(&m, &ver, 0, opts, &alloc).expect("WGSL emit");

        let msl_s = msl.as_str();
        assert!(msl_s.contains("struct Root {"), "missing Root struct:\n{msl_s}");
        assert!(msl_s.contains("constant Root& root [[buffer(0)]]"), "missing single root ptr:\n{msl_s}");
        assert!(msl_s.contains("device float*"), "missing device float* in Root:\n{msl_s}");
        assert!(msl_s.contains("0.35355338f"), "lossless float formatting failed:\n{msl_s}");
        assert!(msl_s.contains("1.2345679e-6f"), "scientific lossless float failed:\n{msl_s}");
        assert!(msl_s.contains("lid.x") && msl_s.contains("wgid.y") && msl_s.contains("nwg.z"));
        assert!(msl_s.contains("sin(") && msl_s.contains("cos(") && msl_s.contains("floor("));
        assert!(msl_s.contains("fract(") && msl_s.contains("rsqrt(") && msl_s.contains("pow(") && msl_s.contains("atan2("));
        assert!(msl_s.contains("uint _bz_gpu_fuel = 65536u;"), "missing MSL loop fuel:\n{msl_s}");

        let wgsl_s = wgsl.as_str();
        assert!(wgsl_s.contains("struct Root {"), "missing WGSL Root struct:\n{wgsl_s}");
        assert!(wgsl_s.contains("0.35355338"), "lossless WGSL float failed:\n{wgsl_s}");
        assert!(wgsl_s.contains("inverseSqrt("), "missing WGSL inverseSqrt:\n{wgsl_s}");
        assert!(wgsl_s.contains("var _bz_gpu_fuel: u32 = 65536u;"), "missing WGSL loop fuel:\n{wgsl_s}");
        assert!(wgsl_s.contains("@builtin(local_invocation_id) lid"));
        assert!(wgsl_s.contains("@builtin(workgroup_id) wgid"));
        assert!(wgsl_s.contains("@builtin(num_workgroups) nwg"));

        msl.drop_with(&alloc);
        wgsl.drop_with(&alloc);
        m.drop_with(&alloc);
    });
    assert_eq!(alloc_raw.live(), 0, "zero leaks");
}

#[test]
fn direct_spirv_16_emits_and_validates_fused_and_structured_kernels() {
    let alloc_raw = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&alloc_raw, brand);

        // 1. Fused 3-stage pipeline -> SPIR-V 1.6 + validator.
        let mfr = build_map_filter_reduce(&alloc);
        let mfr_ver = verify_module(&mfr, &alloc).expect("verify mfr");
        let (fused, fused_ver, stats) = fuse_module(&mfr, &mfr_ver, &alloc).expect("fuse mfr");
        assert_eq!(stats.loops_eliminated, 2);

        let spv_mfr = emit_spirv(&fused, &fused_ver, 0, GpuEmitOpts::new(), &alloc)
            .expect("emit SPIR-V for fused pipeline");
        let words = spv_mfr.as_words();
        assert_eq!(words[0], SPIRV_MAGIC);
        assert_eq!(words[1], SPIRV_VERSION_1_6);
        let spv_stats = validate_spirv(words, &alloc).expect("fused SPIR-V 1.6 must validate");
        assert_eq!(spv_stats.word_count, words.len());
        assert_eq!(spv_stats.function_count, 1);
        assert!(spv_stats.block_count >= 5);
        assert!(spv_stats.loop_merges >= 1);
        assert!(spv_stats.selection_merges >= 1);

        // Negative validation tests (Rule 23 causal proof).
        let mut bad_magic = blaze_own::UnmanagedVec::new();
        bad_magic.extend_from_slice(&alloc, words);
        bad_magic.as_mut_slice()[0] = 0xDEAD_BEEF;
        assert_eq!(
            validate_spirv(bad_magic.as_slice(), &alloc),
            Err(SpirvValidationError::BadMagic { got: 0xDEAD_BEEF })
        );
        bad_magic.free(&alloc);
        assert_eq!(
            validate_spirv(&words[..3], &alloc),
            Err(SpirvValidationError::TooShort { words: 3 })
        );

        spv_mfr.drop_with(&alloc);
        fused.drop_with(&alloc);
        mfr.drop_with(&alloc);

        // 2. Rich kernel (Switch + For + While + Barrier + all 4 GpuBuiltins + math + loop fuel).
        let rich = build_rich_gpu_kernel(&alloc, NumericPolicy::STRICT);
        let rich_ver = verify_module(&rich, &alloc).expect("verify rich");
        let spv_rich = emit_spirv(
            &rich,
            &rich_ver,
            0,
            GpuEmitOpts::new().with_loop_fuel(Some(DEFAULT_GPU_LOOP_FUEL)),
            &alloc,
        )
        .expect("emit SPIR-V for rich kernel");
        let rich_stats =
            validate_spirv(spv_rich.as_words(), &alloc).expect("rich SPIR-V 1.6 must validate");
        assert_eq!(rich_stats.function_count, 1);
        assert!(rich_stats.loop_merges >= 2, "For + While loop merges: {rich_stats:?}");
        assert!(rich_stats.selection_merges >= 2, "Switch + fuel/cond merges: {rich_stats:?}");

        spv_rich.drop_with(&alloc);
        rich.drop_with(&alloc);
    });
    assert_eq!(alloc_raw.live(), 0, "zero leaks");
}

#[test]
fn direct_ptx_84_and_87_respects_numeric_policy_and_structured_cfg() {
    let alloc_raw = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&alloc_raw, brand);

        // 1. Strict IEEE kernel on Ampere (PTX 8.4, sm_80): separate mul.rn.f32 + add.rn.f32.
        let strict_k = build_rich_gpu_kernel(&alloc, NumericPolicy::STRICT);
        let strict_ver = verify_module(&strict_k, &alloc).expect("verify strict");
        let ptx_strict = emit_ptx(
            &strict_k,
            &strict_ver,
            0,
            PtxEmitOpts::new().with_target(PtxTarget::Sm80Ampere),
            &alloc,
        )
        .expect("emit PTX 8.4");
        let ps = ptx_strict.as_str();
        assert!(ps.contains(".version 8.4"), "missing .version 8.4:\n{ps}");
        assert!(ps.contains(".target sm_80"), "missing .target sm_80:\n{ps}");
        assert!(ps.contains(".address_size 64"));
        assert!(ps.contains(".visible .entry rich_gpu_kernel("));
        assert!(ps.contains("0f3EB504F3"), "exact IEEE hex for 0.35355338f:\n{ps}");
        assert!(ps.contains("mul.rn.f32"));
        assert!(ps.contains("add.rn.f32"));
        assert!(!ps.contains("fma.rn.f32"), "STRICT policy must NOT emit fma.rn.f32:\n{ps}");
        assert!(ps.contains("bar.sync 0;"));
        assert!(ps.contains("%ctaid.x") && ps.contains("%ntid.x") && ps.contains("%tid.x"));
        assert!(ps.contains("ld.global.f32") && ps.contains("st.global.f32"));
        assert!(ps.contains("ld.shared.f32") && ps.contains("st.shared.f32"));
        assert!(ps.contains("L_for_hdr_") && ps.contains("L_while_hdr_") && ps.contains("L_sw_arm_"));
        assert!(ps.contains("ret;"));

        ptx_strict.drop_with(&alloc);
        strict_k.drop_with(&alloc);

        // 2. Relaxed kernel on Blackwell (PTX 8.7, sm_100a): contracts `a * b + c` to `fma.rn.f32`.
        let relaxed_k = build_rich_gpu_kernel(&alloc, NumericPolicy::RELAXED);
        let relaxed_ver = verify_module(&relaxed_k, &alloc).expect("verify relaxed");
        let ptx_relaxed = emit_ptx(
            &relaxed_k,
            &relaxed_ver,
            0,
            PtxEmitOpts::new().with_target(PtxTarget::Sm100aBlackwell),
            &alloc,
        )
        .expect("emit PTX 8.7");
        let pr = ptx_relaxed.as_str();
        assert!(pr.contains(".version 8.7"), "missing .version 8.7:\n{pr}");
        assert!(pr.contains(".target sm_100a"), "missing .target sm_100a:\n{pr}");
        assert!(pr.contains("fma.rn.f32"), "RELAXED contract_fma must emit fma.rn.f32:\n{pr}");

        ptx_relaxed.drop_with(&alloc);
        relaxed_k.drop_with(&alloc);

        // 3. Fused 3-stage pipeline on Hopper (PTX 8.7, sm_90a).
        let mfr = build_map_filter_reduce(&alloc);
        let mfr_ver = verify_module(&mfr, &alloc).expect("verify mfr");
        let (fused, fused_ver, _) = fuse_module(&mfr, &mfr_ver, &alloc).expect("fuse mfr");
        let ptx_fused = emit_ptx(
            &fused,
            &fused_ver,
            0,
            PtxEmitOpts::new().with_target(PtxTarget::Sm90aHopper).with_entry_name("fused_ptx"),
            &alloc,
        )
        .expect("emit fused PTX");
        assert!(ptx_fused.as_str().contains(".version 8.7"));
        assert!(ptx_fused.as_str().contains(".target sm_90a"));
        assert!(ptx_fused.as_str().contains(".visible .entry fused_ptx("));
        assert!(ptx_fused.as_str().contains("L_fused_hdr_"));
        assert!(ptx_fused.as_str().contains("0f40000000"), "exact hex for 2.0f");

        ptx_fused.drop_with(&alloc);
        fused.drop_with(&alloc);
        mfr.drop_with(&alloc);
    });
    assert_eq!(alloc_raw.live(), 0, "zero leaks");
}
