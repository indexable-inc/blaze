use core::{alloc::Allocator, fmt::Write};

use blaze_air::gpu::{
    AddrSpace, AirGpuModule, AirGpuTy, BarrierScope, BinaryOp, CuteLayoutAnnotation,
    CuteSwizzleAnnotation, CuteTileAnnotation, EffectMask, NodeId, NodeKind, RegionKind,
    Uniformity, ValId,
};
use blaze_lir::eval::{Outcome, Val, run_in};
use blaze_own::{
    BrandedAlloc, Erased, String,
    testing::{Counting, TestHeap},
    with_brand,
};
use blaze_sim::{Config, Tape};

use crate::{
    AneEmitError, ComputeGraph, ComputeOp, ComputePtxOpts, GpuAirVerifyError, GpuEmitOpts,
    GpuSafetyPolicy, LowerGpuError, LowerLirError, MonoidOp, Msl41ElemMode, MslTarget,
    MslTargetVersion, NpuIneligibleReason, NumericPolicy, PtxEmitOpts, PtxTarget,
    SPIRV_VERSION_1_6, ScalarTy, Shape, SpirvValidationError, ane_input_abi, ane_output_abi,
    ane_tensor_abi_for, check_npu_eligible, emit_ane_mil, emit_compute_msl_for_target,
    emit_compute_ptx, emit_compute_wgsl, emit_msl, emit_ptx, emit_spirv, emit_wgsl, eval_f32,
    lower_func_to_lir, lower_graph_to_lir, optimize_graph, validate_spirv, verify_module,
    verify_safe_gpu_air,
};

use Uniformity::{Divergent, Uniform};

const PURE: EffectMask = EffectMask::PURE;
const BARRIER: EffectMask = EffectMask::BARRIER;
const READ_MEM: EffectMask = EffectMask::READ_MEM;
const WRITE_MEM: EffectMask = EffectMask::WRITE_MEM;

struct KernelCase {
    width: u32,
    iters: u32,
    bias: f32,
    add: bool,
    input: f32,
}

fn scalar<'id, A: Allocator>(
    module: &mut AirGpuModule<'id>,
    alloc: &BrandedAlloc<'id, A>,
    kind: NodeKind,
    ty: AirGpuTy,
    uniformity: Uniformity,
) -> (NodeId, ValId) {
    let node = module.push_node(
        alloc,
        kind,
        PURE,
        uniformity,
        NumericPolicy::STRICT,
        &[(ty, uniformity, PURE)],
    );
    (node, module.node_outputs(node)[0])
}

// Use one builder for the kernel's arithmetic and the scalar entry used by the CPU evaluator.
// The evaluator's run_in has no host-buffer binding API.
fn add_kernel<'id, A: Allocator>(
    module: &mut AirGpuModule<'id>,
    alloc: &BrandedAlloc<'id, A>,
    case: &KernelCase,
    gpu: bool,
    divergent_barrier: bool,
    cute_extra_shared_bytes: Option<u32>,
) -> usize {
    let buffer = AirGpuTy::Ptr { elem: ScalarTy::F32, space: AddrSpace::Global };
    let state_port = (AirGpuTy::State, Uniform, PURE);
    let gpu_ports = [(buffer, Uniform, PURE), (buffer, Uniform, PURE), state_port];
    let cpu_ports = [(AirGpuTy::F32, Uniform, PURE), state_port];
    let ports: &[_] = if gpu { &gpu_ports } else { &cpu_ports };
    let root = module.create_region(alloc, RegionKind::FuncRoot, ports);
    let first = module.region_params(root)[0];
    let second = module.region_params(root)[1];
    let mut state = module.region_params(root)[ports.len() - 1];
    let data_u = if gpu { Divergent } else { Uniform };
    let (zero_node, zero) = scalar(module, alloc, NodeKind::ConstU32(0), AirGpuTy::U32, Uniform);
    let (one_node, one) = scalar(module, alloc, NodeKind::ConstU32(1), AirGpuTy::U32, Uniform);
    let (end_node, end) =
        scalar(module, alloc, NodeKind::ConstU32(case.iters), AirGpuTy::U32, Uniform);
    let (bias_node, bias) =
        scalar(module, alloc, NodeKind::ConstF32(case.bias.to_bits()), AirGpuTy::F32, Uniform);
    let (index_node, index) =
        scalar(module, alloc, NodeKind::GpuThreadId { axis: 0 }, AirGpuTy::U32, Divergent);
    let load = if gpu {
        let node = module.push_node(
            alloc,
            NodeKind::Load { buf: first, idx: index, state },
            READ_MEM,
            Divergent,
            NumericPolicy::STRICT,
            &[(AirGpuTy::F32, Divergent, PURE), (AirGpuTy::State, Divergent, READ_MEM)],
        );
        state = module.node_outputs(node)[1];
        Some(node)
    } else {
        None
    };
    let input = load.map_or(first, |node| module.node_outputs(node)[0]);

    // CuTe's swizzle toggles the low offset bit within a two-element row.
    let tile_body = module.create_region(alloc, RegionKind::TileBody, &[]);
    module.seal_region(alloc, tile_body, &[], &[]);
    let layout = CuteLayoutAnnotation::row_major(case.width, 2);
    let tile = module.push_node(
        alloc,
        NodeKind::Tile {
            input,
            tile_m: u16::try_from(case.width).expect("workgroup width fits in u16"),
            tile_n: 2,
            tile_k: 1,
            body_region: tile_body,
            cute_tile: cute_extra_shared_bytes.map(|extra_shared_bytes| CuteTileAnnotation {
                layout,
                swizzle: Some(CuteSwizzleAnnotation::new(1, 0, 1)),
                shared_bytes: layout.cosize() * 4 + extra_shared_bytes,
            }),
        },
        PURE,
        data_u,
        NumericPolicy::STRICT,
        &[],
    );

    let (condition, condition_u) = if divergent_barrier {
        (NodeKind::Binary { op: BinaryOp::Eq, lhs: index, rhs: zero }, Divergent)
    } else {
        let (lhs, rhs) = if case.add { (one, zero) } else { (zero, one) };
        (NodeKind::Binary { op: BinaryOp::Gt, lhs, rhs }, Uniform)
    };
    let (condition_node, cond) = scalar(module, alloc, condition, AirGpuTy::BOOL, condition_u);
    let [then_region, else_region] = [RegionKind::IfThen, RegionKind::IfElse].map(|kind| {
        let branch = module.create_region(alloc, kind, &[state_port]);
        let incoming = module.region_params(branch)[0];
        let barrier = module.push_node(
            alloc,
            NodeKind::Barrier { state: incoming, scope: BarrierScope::Workgroup },
            BARRIER,
            Uniform,
            NumericPolicy::STRICT,
            &[(AirGpuTy::State, Uniform, BARRIER)],
        );
        let op = if kind == RegionKind::IfThen { BinaryOp::Add } else { BinaryOp::Sub };
        let (adjust, value) = scalar(
            module,
            alloc,
            NodeKind::Binary { op, lhs: input, rhs: bias },
            AirGpuTy::F32,
            data_u,
        );
        module.seal_region(
            alloc,
            branch,
            &[barrier, adjust],
            &[value, module.node_outputs(barrier)[0]],
        );
        branch
    });
    let inputs = module.push_val_list(alloc, &[state]);
    let if_node = module.push_node(
        alloc,
        NodeKind::If { cond, inputs, then_region, else_region },
        BARRIER,
        data_u,
        NumericPolicy::STRICT,
        &[(AirGpuTy::F32, data_u, PURE), (AirGpuTy::State, Uniform, BARRIER)],
    );
    state = module.node_outputs(if_node)[1];
    let body = module.create_region(
        alloc,
        RegionKind::ForBody,
        &[(AirGpuTy::U32, Uniform, PURE), (AirGpuTy::F32, data_u, PURE)],
    );
    let acc = module.region_params(body)[1];
    let (step_node, step_value) = scalar(
        module,
        alloc,
        NodeKind::Binary { op: BinaryOp::Add, lhs: acc, rhs: bias },
        AirGpuTy::F32,
        data_u,
    );
    module.seal_region(alloc, body, &[step_node], &[step_value]);
    let init_vals = module.push_val_list(alloc, &[module.node_outputs(if_node)[0]]);
    let loop_node = module.push_node(
        alloc,
        NodeKind::For { start: zero, end, step: one, init_vals, body_region: body, unroll_hint: 0 },
        PURE,
        data_u,
        NumericPolicy::STRICT,
        &[(AirGpuTy::F32, data_u, PURE)],
    );
    let result = module.node_outputs(loop_node)[0];
    let prefix = [zero_node, one_node, end_node, bias_node];
    if let Some(load) = load {
        let store = module.push_node(
            alloc,
            NodeKind::Store { buf: second, idx: index, val: result, state },
            WRITE_MEM,
            Divergent,
            NumericPolicy::STRICT,
            &[(AirGpuTy::State, Divergent, WRITE_MEM)],
        );
        let [zero, one, end, bias] = prefix;
        module.seal_region(
            alloc,
            root,
            &[
                zero,
                one,
                end,
                bias,
                index_node,
                load,
                tile,
                condition_node,
                if_node,
                loop_node,
                store,
            ],
            &[module.node_outputs(store)[0]],
        );
    } else {
        let [zero, one, end, bias] = prefix;
        module.seal_region(
            alloc,
            root,
            &[zero, one, end, bias, index_node, tile, condition_node, if_node, loop_node],
            &[result, state],
        );
    }
    module.push_func(
        alloc,
        if gpu { "dst_kernel" } else { "dst_scalar" },
        root,
        gpu,
        [case.width, 1, 1],
    )
}

fn reference_kernel(case: &KernelCase) -> f32 {
    let initial = if case.add { case.input + case.bias } else { case.input - case.bias };
    (0..case.iters).fold(initial, |acc, _| acc + case.bias)
}

#[test]
fn dst_gpu_air_kernels_verify_spirv_and_cpu_oracle() {
    let counting = Counting::new(TestHeap);
    blaze_sim::check(Config::cases(256), |tape| {
        let case = KernelCase {
            width: tape.int_in(1..=8_u32, "workgroup width"),
            iters: tape.int_in(1..=8_u32, "loop trips"),
            bias: crate::numeric::i32_to_f32(tape.int_in(-8..=8_i32, "bias")) * 0.125,
            add: tape.coin("add bias in the branch"),
            input: crate::numeric::i32_to_f32(tape.int_in(-16..=16_i32, "loaded value")) * 0.25,
        };
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let mut module = AirGpuModule::new();
            let gpu = add_kernel(&mut module, &alloc, &case, true, false, Some(0));
            let portable = add_kernel(&mut module, &alloc, &case, true, false, None);
            let cpu = add_kernel(&mut module, &alloc, &case, false, false, None);
            let verified = verify_module(&module, &alloc).unwrap();
            let policy = GpuSafetyPolicy::default();
            let safe = verify_safe_gpu_air(&module, &verified, gpu, policy, &alloc).unwrap();
            let repeated = verify_safe_gpu_air(&module, &verified, gpu, policy, &alloc).unwrap();
            assert_eq!(safe.cert(), repeated.cert());
            assert_ne!(safe.cert().digest, [0; 32]);
            assert_eq!(safe.cert().uniform_barriers, 2);
            assert_eq!(safe.cert().statically_bounded_loops, 1);
            assert_eq!(safe.cert().checked_memory_ops, 2);
            assert_eq!(safe.cert().shared_memory_bytes, case.width * 8);

            let opts = GpuEmitOpts::new().with_msl_version(MslTargetVersion::V4_1);
            emit_msl(&module, safe.verified(), gpu, opts, &alloc).unwrap().free(&alloc);
            emit_wgsl(&module, safe.verified(), gpu, opts, &alloc).unwrap().free(&alloc);
            let portable_safe =
                verify_safe_gpu_air(&module, &verified, portable, policy, &alloc).unwrap();
            let ptx_error = match emit_ptx(
                &module,
                &verified,
                gpu,
                PtxEmitOpts::new().with_target(PtxTarget::Sm90a),
                &alloc,
            ) {
                Ok(ptx) => {
                    ptx.free(&alloc);
                    panic!("PTX unexpectedly accepted CuTe tile storage");
                }
                Err(error) => error,
            };
            assert!(matches!(
                ptx_error,
                LowerGpuError::UnsupportedOperation {
                    what: "PTX: CuTe tile storage is unsupported"
                }
            ));
            let spirv_error = match emit_spirv(&module, &verified, gpu, opts, &alloc) {
                Ok(spirv) => {
                    spirv.free(&alloc);
                    panic!("SPIR-V unexpectedly accepted CuTe tile storage");
                }
                Err(error) => error,
            };
            assert!(matches!(
                spirv_error,
                LowerGpuError::UnsupportedOperation {
                    what: "SPIR-V: CuTe tile storage is unsupported"
                }
            ));
            for target in [PtxTarget::Sm90a, PtxTarget::Sm100a] {
                let ptx = emit_ptx(
                    &module,
                    portable_safe.verified(),
                    portable,
                    PtxEmitOpts::new().with_target(target),
                    &alloc,
                )
                .unwrap();
                assert!(ptx.as_str().contains(target.sm_arch()));
                ptx.free(&alloc);
            }
            let mut spirv =
                emit_spirv(&module, portable_safe.verified(), portable, opts, &alloc).unwrap();
            assert_eq!(spirv.as_words()[1], SPIRV_VERSION_1_6);
            let stats = validate_spirv(spirv.as_words(), &alloc).unwrap();
            assert_eq!(stats.loop_merges, 1);
            spirv.words.as_mut_slice()[0] ^= 1;
            assert!(matches!(
                validate_spirv(spirv.as_words(), &alloc),
                Err(SpirvValidationError::BadMagic { .. })
            ));
            spirv.free(&alloc);

            assert!(matches!(
                lower_func_to_lir(&module, &verified, gpu, &alloc, &counting),
                Err(LowerLirError::UnsupportedFeature {
                    what: "GPU AIR->LIR: CuTe tile storage is unsupported"
                })
            ));
            let gpu_lir = lower_func_to_lir(&module, &verified, portable, &alloc, &counting)
                .unwrap_or_else(|err| {
                    panic!("lower portable GPU kernel to LIR: {}", err.describe())
                });
            blaze_lir::verify_in(gpu_lir.view(), &counting).unwrap();
            let cpu_lir = lower_func_to_lir(&module, &verified, cpu, &alloc, &counting)
                .unwrap_or_else(|err| panic!("lower scalar kernel to LIR: {}", err.describe()));
            blaze_lir::verify_in(cpu_lir.view(), &counting).unwrap();
            let result = run_in(
                cpu_lir.view(),
                &[Val::Int(u128::from(case.input.to_bits()))],
                1024,
                &counting,
            )
            .unwrap();
            let Outcome::Returned(values) = result else { panic!("scalar kernel did not return") };
            assert_eq!(&values[..], &[Val::Int(u128::from(reference_kernel(&case).to_bits()))]);
            module.free(&alloc);

            let mut divergent = AirGpuModule::new();
            add_kernel(&mut divergent, &alloc, &case, true, true, Some(0));
            assert!(matches!(
                verify_module(&divergent, &alloc),
                Err(GpuAirVerifyError::NonUniformBarrier { .. })
            ));
            divergent.free(&alloc);

            let mut over_budget = AirGpuModule::new();
            let index = add_kernel(
                &mut over_budget,
                &alloc,
                &case,
                true,
                false,
                Some(policy.max_shared_bytes),
            );
            let verified = verify_module(&over_budget, &alloc).unwrap();
            assert!(matches!(
                verify_safe_gpu_air(&over_budget, &verified, index, policy, &alloc),
                Err(GpuAirVerifyError::SharedMemoryLimitExceeded { bytes, limit })
                    if bytes == policy.max_shared_bytes + case.width * 8 && limit == policy.max_shared_bytes
            ));
            over_budget.free(&alloc);

            let mut non_pod = AirGpuModule::new();
            let root = non_pod.create_region(
                &alloc,
                RegionKind::FuncRoot,
                &[(AirGpuTy::F64, Uniform, PURE)],
            );
            non_pod.seal_region(&alloc, root, &[], &[]);
            let index = non_pod.push_func(&alloc, "non_pod_kernel", root, true, [case.width, 1, 1]);
            let verified = verify_module(&non_pod, &alloc).unwrap();
            assert!(matches!(
                verify_safe_gpu_air(&non_pod, &verified, index, policy, &alloc),
                Err(GpuAirVerifyError::NonPodGpuType { ty: ScalarTy::F64, .. })
            ));
            non_pod.free(&alloc);
        });
        counting.assert_empty();
    });
}

#[derive(Clone, Copy)]
enum Workload {
    MatMul,
    MapReduce,
    Softmax { axis: u8 },
    Attention { causal: bool },
}

fn draw_shape(tape: &Tape) -> [u32; 3] {
    let m = tape.int_in(1..=8_u32, "rows");
    let mut k = tape.int_in(1..=7_u32, "inner extent");
    k += u32::from(k >= m);
    let mut n = tape.int_in(1..=6_u32, "columns");
    for excluded in [m.min(k), m.max(k)] {
        n += u32::from(n >= excluded);
    }
    [m, k, n]
}

fn check_mil_abi(graph: &ComputeGraph<'_>, storage: blaze_own::Alloc<'_>) {
    let proof = check_npu_eligible(graph, u64::MAX).unwrap();
    assert!(proof.graph_id() == graph.content_id());
    let required = proof.required_sram_bytes();
    let expected_sram: u64 = graph
        .nodes()
        .iter()
        .zip(graph.dead_flags())
        .filter(|&(_, &dead)| !dead)
        .map(|(node, _)| {
            let rows = if node.shape.rank == 2 { node.shape.dims[0] } else { 1 };
            u64::from(rows * 64)
        })
        .sum();
    assert_eq!(required, expected_sram);
    assert_eq!(
        check_npu_eligible(graph, required - 1),
        Err(NpuIneligibleReason::ExceedsSramBudget { required, available: required - 1 }),
    );
    let mut mil = String::new_in(storage);
    emit_ane_mil(graph, &proof, &mut mil).unwrap();
    assert!(mil.as_str().starts_with("program(1.3)\n"));
    let mut declaration = String::new_in(storage);
    let mut legacy = String::new_in(storage);
    let mut returns = String::new_in(storage);
    let mut assert_tensor =
        |shape: Shape, abi: crate::AneTensorAbi, variable: &str, suffix: &str| {
            let [rows, cols] = match shape.rank {
                1 => [1, shape.dims[0]],
                2 => [shape.dims[0], shape.dims[1]],
                _ => panic!("unexpected workload rank"),
            };
            assert_eq!([abi.n, abi.c, abi.h, abi.w], [1, 1, rows, cols]);
            assert_eq!(abi.packed_fp16_bytes, u64::from(rows * cols * 2));
            assert_eq!(abi.row_stride_bytes, 64);
            assert_eq!(abi.total_bytes, u64::from(rows * 64));
            declaration.clear();
            write!(declaration, "tensor<fp16, [1, 1, {rows}, {cols}]> {variable}{suffix}").unwrap();
            assert!(mil.as_str().contains(declaration.as_str()), "{}", declaration.as_str());
            if rows != cols {
                legacy.clear();
                write!(legacy, "tensor<fp16, [1, {cols}, 1, {rows}]> {variable}{suffix}").unwrap();
                assert!(!mil.as_str().contains(legacy.as_str()), "{}", legacy.as_str());
            }
        };
    let mut name = String::new_in(storage);
    for (node, &dead) in graph.nodes().iter().zip(graph.dead_flags()) {
        if let ComputeOp::Input { slot, .. } = node.op
            && !dead
        {
            let abi = ane_input_abi(graph, &proof, slot).unwrap();
            assert_eq!(abi.slot, slot);
            assert_eq!(abi, ane_tensor_abi_for(node.shape).with_slot(slot));
            name.clear();
            write!(name, "in{slot}").unwrap();
            assert_tensor(node.shape, abi, name.as_str(), "");
        }
    }
    write!(returns, "}} -> (").unwrap();
    for (slot, &id) in graph.outputs().iter().enumerate() {
        let slot = u16::try_from(slot).expect("output slot fits in u16");
        let shape = graph.node(id).unwrap().shape;
        let abi = ane_output_abi(graph, &proof, slot).unwrap();
        assert_eq!(abi, ane_tensor_abi_for(shape).with_slot(slot));
        name.clear();
        write!(name, "v{}", id.0).unwrap();
        assert_tensor(shape, abi, name.as_str(), " =");
        if slot > 0 {
            write!(returns, ", ").unwrap();
        }
        write!(returns, "{}", name.as_str()).unwrap();
    }
    write!(returns, ");").unwrap();
    assert!(mil.as_str().contains(returns.as_str()));

    let mut other = ComputeGraph::new(storage);
    let lhs = other.input(7, Shape::d2(2, 3), ScalarTy::F32, NumericPolicy::STRICT);
    let rhs = other.input(0, Shape::d2(3, 37), ScalarTy::F32, NumericPolicy::STRICT);
    let output = other.matmul(lhs, rhs, false, NumericPolicy::STRICT);
    other.add_output(output);
    let other_proof = check_npu_eligible(&other, u64::MAX).unwrap();
    assert_eq!(other_proof.required_sram_bytes(), 2 * 64 + 3 * 128 + 2 * 128);
    assert_eq!(ane_input_abi(&other, &other_proof, 7).unwrap().slot, 0);
    let second_input = ane_input_abi(&other, &other_proof, 0).unwrap();
    assert_eq!(second_input.slot, 1);
    assert_eq!(second_input.row_stride_bytes, 128);
    mil.clear();
    assert!(matches!(
        emit_ane_mil(&other, &proof, &mut mil),
        Err(AneEmitError::ProofGraphMismatch)
    ));
    assert!(mil.as_str().is_empty());
    assert_eq!(ane_input_abi(&other, &proof, 0), Err(AneEmitError::ProofGraphMismatch));
    assert_eq!(ane_output_abi(&other, &proof, 0), Err(AneEmitError::ProofGraphMismatch));
    emit_ane_mil(&other, &other_proof, &mut mil).unwrap();
    assert!(mil.as_str().contains(
        "func main<ios18>(tensor<fp16, [1, 1, 2, 3]> in7, tensor<fp16, [1, 1, 3, 37]> in0)"
    ));

    let unsupported = other.input(1, Shape::d2(2, 3), ScalarTy::F64, NumericPolicy::STRICT);
    other.set_output(unsupported);
    assert_eq!(
        check_npu_eligible(&other, u64::MAX),
        Err(NpuIneligibleReason::UnsupportedScalarTy { node: unsupported, ty: ScalarTy::F64 }),
    );

    let mut empty = ComputeGraph::new(storage);
    let input = empty.input(0, Shape::d2(2, 0), ScalarTy::F32, NumericPolicy::STRICT);
    empty.add_output(input);
    assert_eq!(
        check_npu_eligible(&empty, u64::MAX),
        Err(NpuIneligibleReason::EmptyTensor { node: input })
    );

    let mut unrepresentable = ComputeGraph::new(storage);
    let input = unrepresentable.input(
        0,
        Shape::d2(i32::MAX.cast_unsigned() + 1, 1),
        ScalarTy::F32,
        NumericPolicy::STRICT,
    );
    unrepresentable.add_output(input);
    assert_eq!(
        check_npu_eligible(&unrepresentable, u64::MAX),
        Err(NpuIneligibleReason::AbiOverflow)
    );
}

#[test]
fn dst_compute_graph_egraph_ane_abi_and_oracle() {
    let allocator = Erased::new(Counting::new(TestHeap));
    blaze_sim::check(Config::cases(256), |tape| {
        let [m, k, n] = draw_shape(tape);
        let workload = match tape.index(5, "graph workload") {
            0 => Workload::MatMul,
            1 => Workload::MapReduce,
            2 => Workload::Softmax { axis: u8::from(tape.coin("normalize rows")) },
            3 => Workload::Attention { causal: false },
            _ => Workload::Attention { causal: true },
        };
        {
            let storage = allocator.handle();
            let mut graph = ComputeGraph::new(storage);
            let strict = NumericPolicy::STRICT;
            let rearrange = NumericPolicy::FLASH_F32;
            let ty = ScalarTy::F32;
            let a = graph.input(0, Shape::d2(m, k), ty, strict);
            let output = match workload {
                Workload::MatMul => {
                    let b = graph.input(1, Shape::d2(k, n), ty, strict);
                    graph.matmul(a, b, false, strict)
                }
                Workload::MapReduce => {
                    let scaled = graph.scale(a, 0.5, rearrange);
                    graph.reduce(scaled, MonoidOp::Add, 1, rearrange)
                }
                Workload::Softmax { axis } => graph.softmax(a, axis, strict),
                Workload::Attention { causal } => {
                    let key = graph.input(1, Shape::d2(m, k), ty, strict);
                    let value = graph.input(2, Shape::d2(m, k), ty, strict);
                    let logits = graph.matmul(a, key, true, rearrange);
                    let scaled = graph.scale(logits, 0.5, rearrange);
                    let masked = if causal { graph.causal_mask(scaled, rearrange) } else { scaled };
                    let probs = graph.softmax(masked, 1, rearrange);
                    graph.matmul(probs, value, false, rearrange)
                }
            };
            graph.add_output(output);
            let mut values = [[0.0; 64]; 3];
            let mut inputs: [&[f32]; 3] = [&[]; 3];
            for (slot, (data, input)) in values.iter_mut().zip(&mut inputs).enumerate() {
                let len = crate::numeric::u32_to_usize(match (slot, workload) {
                    (0, _) | (_, Workload::Attention { .. }) => m * k,
                    (1, Workload::MatMul) => k * n,
                    _ => 0,
                });
                let data = &mut data[..len];
                for value in &mut *data {
                    *value = crate::numeric::i32_to_f32(tape.int_in(-4..=4_i32, "tensor element")) * 0.125;
                }
                *input = data;
            }
            let reference = eval_f32(&graph, &inputs, storage).unwrap();
            let rewrites = optimize_graph(&mut graph);
            match workload {
                Workload::MapReduce => assert_eq!(rewrites.map_reduce_fused, 1),
                Workload::Attention { causal } => {
                    assert_eq!(rewrites.flash_attention_fused, 1);
                    assert!(matches!(
                        graph.node(output).unwrap().op,
                        ComputeOp::FusedFlashAttention { causal: fused_causal, .. }
                            if fused_causal == causal
                    ));
                }
                Workload::MatMul | Workload::Softmax { .. } => {}
            }
            let optimized = eval_f32(&graph, &inputs, storage).unwrap();
            let expected = reference.output(0).unwrap();
            let actual = optimized.output(0).unwrap();
            assert_eq!(expected.len(), actual.len());
            for (&expected, &actual) in expected.iter().zip(actual) {
                assert!((actual - expected).abs() <= 2e-6, "{actual} differs from {expected}");
            }
            if let Workload::Softmax { axis: 0 } = workload {
                let columns = crate::numeric::u32_to_usize(k);
                for col in 0..columns {
                    let sum: f32 = actual.iter().skip(col).step_by(columns).sum();
                    assert!((sum - 1.0).abs() <= 2e-6, "column {col} sums to {sum}");
                }
            }
            check_mil_abi(&graph, storage);
            let mut shader = String::new_in(storage);
            emit_compute_msl_for_target(
                &graph,
                None,
                "dst_graph",
                MslTarget::Msl41NeuralAccelerator,
                Msl41ElemMode::FromGraph,
                &mut shader,
            )
            .unwrap();
            assert!(shader.as_str().contains("dst_graph"));
            shader.clear();
            emit_compute_wgsl(&graph, None, "dst_graph", &mut shader).unwrap();
            assert!(shader.as_str().contains("dst_graph"));
            shader.clear();
            emit_compute_ptx(&graph, None, "dst_graph", ComputePtxOpts::BLACKWELL, &mut shader)
                .unwrap();
            assert!(shader.as_str().contains("dst_graph"));
            let lowered = lower_graph_to_lir(&graph, None, storage).unwrap();
            blaze_lir::verify_in(lowered.func.view(), storage).unwrap();
        }
        allocator.inner().assert_empty();
    });
}
