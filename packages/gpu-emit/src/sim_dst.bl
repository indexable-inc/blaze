use core::fmt::Write;

use crate::gpu::{
    AddrSpace, AirGpuModule, AirGpuTy, BarrierScope, BinaryOp, CuteLayoutAnnotation,
    CuteSwizzleAnnotation, CuteTileAnnotation, EffectMask, NodeId, NodeKind, RegionKind,
    Uniformity, ValId,
};
use crate::tests::Sink;
use blaze_lir::eval::{Outcome, Val, run_in};
use blaze_lir::{FloatCond, Op};
use blaze_own::{
    Alloc, DropWith, Erased, LinearGuard, cap::String,
    testing::{Counting, TestHeap},
};
use blaze_sim::{Broke, Config, Tape};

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

fn oracle_error(error: impl core::fmt::Debug) -> Broke using alloc: Alloc<'_> {
    let mut message = String::new();
    let failure = match write!(Sink(&mut message, alloc), "{error:?}") {
        Ok(()) => Broke::oracle(message.as_str()),
        Err(_) => Broke::oracle("failed to format GPU oracle error"),
    };
    message.free();
    failure
}

const PURE: EffectMask = EffectMask::PURE;
const BARRIER: EffectMask = EffectMask::BARRIER;
const READ_MEM: EffectMask = EffectMask::READ_MEM;
const WRITE_MEM: EffectMask = EffectMask::WRITE_MEM;

struct KernelCase {
    width: u16,
    iters: u32,
    bias: f32,
    add: bool,
    input: f32,
}

fn scalar(
    module: &mut AirGpuModule,
    kind: NodeKind,
    ty: AirGpuTy,
    uniformity: Uniformity,
) -> (NodeId, ValId) using alloc: Alloc<'_> {
    let node = module.push_node(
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
fn add_kernel(
    module: &mut AirGpuModule,
    case: &KernelCase,
    gpu: bool,
    divergent_barrier: bool,
    cute_extra_shared_bytes: Option<u32>,
) -> usize using alloc: Alloc<'_> {
    let buffer = AirGpuTy::Ptr { elem: ScalarTy::F32, space: AddrSpace::Global };
    let state_port = (AirGpuTy::State, Uniform, PURE);
    let gpu_ports = [(buffer, Uniform, PURE), (buffer, Uniform, PURE), state_port];
    let cpu_ports = [(AirGpuTy::F32, Uniform, PURE), state_port];
    let ports: &[_] = if gpu { &gpu_ports } else { &cpu_ports };
    let root = module.create_region(RegionKind::FuncRoot, ports);
    let first = module.region_params(root)[0];
    let second = module.region_params(root)[1];
    let mut state = module.region_params(root)[ports.len() - 1];
    let data_u = if gpu { Divergent } else { Uniform };
    let (zero_node, zero) = scalar(module, NodeKind::ConstU32(0), AirGpuTy::U32, Uniform);
    let (one_node, one) = scalar(module, NodeKind::ConstU32(1), AirGpuTy::U32, Uniform);
    let (end_node, end) =
        scalar(module, NodeKind::ConstU32(case.iters), AirGpuTy::U32, Uniform);
    let (bias_node, bias) =
        scalar(module, NodeKind::ConstF32(case.bias.to_bits()), AirGpuTy::F32, Uniform);
    let (index_node, index) =
        scalar(module, NodeKind::GpuThreadId { axis: 0 }, AirGpuTy::U32, Divergent);
    let load = if gpu {
        let node = module.push_node(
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
    let tile_body = module.create_region(RegionKind::TileBody, &[]);
    module.seal_region(tile_body, &[], &[]);
    let layout = CuteLayoutAnnotation::row_major(u32::from(case.width), 2);
    let tile = module.push_node(
        NodeKind::Tile {
            input,
            tile_m: case.width,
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
    let (condition_node, cond) = scalar(module, condition, AirGpuTy::BOOL, condition_u);
    let [then_region, else_region] = [RegionKind::IfThen, RegionKind::IfElse].map(|kind| {
        let branch = module.create_region(kind, &[state_port]);
        let incoming = module.region_params(branch)[0];
        let barrier = module.push_node(
            NodeKind::Barrier { state: incoming, scope: BarrierScope::Workgroup },
            BARRIER,
            Uniform,
            NumericPolicy::STRICT,
            &[(AirGpuTy::State, Uniform, BARRIER)],
        );
        let op = if kind == RegionKind::IfThen { BinaryOp::Add } else { BinaryOp::Sub };
        let (adjust, value) = scalar(
            module,
            NodeKind::Binary { op, lhs: input, rhs: bias },
            AirGpuTy::F32,
            data_u,
        );
        module.seal_region(
            branch,
            &[barrier, adjust],
            &[value, module.node_outputs(barrier)[0]],
        );
        branch
    });
    let inputs = module.push_val_list(&[state]);
    let if_node = module.push_node(
        NodeKind::If { cond, inputs, then_region, else_region },
        BARRIER,
        data_u,
        NumericPolicy::STRICT,
        &[(AirGpuTy::F32, data_u, PURE), (AirGpuTy::State, Uniform, BARRIER)],
    );
    state = module.node_outputs(if_node)[1];
    let body = module.create_region(
        RegionKind::ForBody,
        &[(AirGpuTy::U32, Uniform, PURE), (AirGpuTy::F32, data_u, PURE)],
    );
    let acc = module.region_params(body)[1];
    let (step_node, step_value) = scalar(
        module,
        NodeKind::Binary { op: BinaryOp::Add, lhs: acc, rhs: bias },
        AirGpuTy::F32,
        data_u,
    );
    module.seal_region(body, &[step_node], &[step_value]);
    let init_vals = module.push_val_list(&[module.node_outputs(if_node)[0]]);
    let loop_node = module.push_node(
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
            NodeKind::Store { buf: second, idx: index, val: result, state },
            WRITE_MEM,
            Divergent,
            NumericPolicy::STRICT,
            &[(AirGpuTy::State, Divergent, WRITE_MEM)],
        );
        let [zero, one, end, bias] = prefix;
        module.seal_region(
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
            root,
            &[zero, one, end, bias, index_node, tile, condition_node, if_node, loop_node],
            &[result, state],
        );
    }
    module.push_func(
        if gpu { "dst_kernel" } else { "dst_scalar" },
        root,
        gpu,
        [u32::from(case.width), 1, 1],
    )
}

fn reference_kernel(case: &KernelCase) -> f32 {
    let initial = if case.add { case.input + case.bias } else { case.input - case.bias };
    (0..case.iters).fold(initial, |acc, _| acc + case.bias)
}

#[test]
fn dst_gpu_air_kernels_verify_spirv_and_cpu_oracle() {
    blaze_sim::check(Config::cases(256), |tape| -> Result<(), Broke> {
        let counting = Counting::new(TestHeap);
        let case = KernelCase {
            width: tape.int_in(1..=8_u16, "workgroup width"),
            iters: tape.int_in(1..=8_u32, "loop trips"),
            bias: crate::numeric::i32_to_f32(tape.int_in(-8..=8_i32, "bias")) * 0.125,
            add: tape.coin("add bias in the branch"),
            input: crate::numeric::i32_to_f32(tape.int_in(-16..=16_i32, "loaded value")) * 0.25,
        };
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let mut module = LinearGuard::new(AirGpuModule::new(), |v| v.drop_with(alloc));
            let gpu = add_kernel(&mut module, &case, true, false, Some(0));
            let portable = add_kernel(&mut module, &case, true, false, None);
            let cpu = add_kernel(&mut module, &case, false, false, None);
            let verified = verify_module(&module).map_err(|err| oracle_error(err))?;
            let policy = GpuSafetyPolicy::default();
            let safe = verify_safe_gpu_air(&module, &verified, gpu, policy).map_err(|err| oracle_error(err))?;
            let repeated = verify_safe_gpu_air(&module, &verified, gpu, policy).map_err(|err| oracle_error(err))?;
            assert_eq!(safe.cert(), repeated.cert());
            assert_ne!(safe.cert().digest, [0; 32]);
            assert_eq!(safe.cert().uniform_barriers, 2);
            assert_eq!(safe.cert().statically_bounded_loops, 1);
            assert_eq!(safe.cert().checked_memory_ops, 2);
            assert_eq!(safe.cert().shared_memory_bytes, u32::from(case.width) * 8);

            let opts = GpuEmitOpts::new().with_msl_version(MslTargetVersion::V4_1);
            emit_msl(&module, safe.verified(), gpu, opts).map_err(|err| oracle_error(err))?.free();
            emit_wgsl(&module, safe.verified(), gpu, opts).map_err(|err| oracle_error(err))?.free();
            let portable_safe =
                verify_safe_gpu_air(&module, &verified, portable, policy).map_err(|err| oracle_error(err))?;
            let ptx_error = match emit_ptx(
                &module,
                &verified,
                gpu,
                PtxEmitOpts::new().with_target(PtxTarget::Sm90a),
            ) {
                Ok(ptx) => {
                    ptx.free();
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
            let spirv_error = match emit_spirv(&module, &verified, gpu, opts) {
                Ok(spirv) => {
                    spirv.free();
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
                )
                .map_err(|err| oracle_error(err))?;
                assert!(ptx.as_str().contains(target.sm_arch()));
                ptx.free();
            }
            let mut spirv = LinearGuard::new(
                emit_spirv(&module, portable_safe.verified(), portable, opts)
                    .map_err(|err| oracle_error(err))?,
                |v| v.drop_with(alloc),
            );
            assert_eq!(spirv.as_words()[1], SPIRV_VERSION_1_6);
            let stats = validate_spirv(spirv.as_words()).map_err(|err| oracle_error(err))?;
            assert_eq!(stats.loop_merges, 1);
            spirv.words.as_mut_slice()[0] ^= 1;
            assert!(matches!(
                validate_spirv(spirv.as_words()),
                Err(SpirvValidationError::BadMagic { .. })
            ));

            assert!(matches!(
                lower_func_to_lir(&module, &verified, gpu, &counting),
                Err(LowerLirError::UnsupportedFeature {
                    what: "GPU AIR->LIR: CuTe tile storage is unsupported"
                })
            ));
            let gpu_lir = lower_func_to_lir(&module, &verified, portable, &counting)
                .map_err(|err| oracle_error(err))?;
            let _verified = blaze_lir::verify_in(gpu_lir.view(), &counting).map_err(|err| oracle_error(err))?;
            let cpu_lir = lower_func_to_lir(&module, &verified, cpu, &counting)
                .map_err(|err| oracle_error(err))?;
            let _verified = blaze_lir::verify_in(cpu_lir.view(), &counting).map_err(|err| oracle_error(err))?;
            let result = run_in(
                cpu_lir.view(),
                &[Val::Int(u128::from(case.input.to_bits()))],
                1024,
                &counting,
            )
            .map_err(|err| oracle_error(err))?;
            let Outcome::Returned(values) = result else { panic!("scalar kernel did not return") };
            assert_eq!(&values[..], &[Val::Int(u128::from(reference_kernel(&case).to_bits()))]);

            let mut divergent = AirGpuModule::new();
            add_kernel(&mut divergent, &case, true, true, Some(0));
            assert!(matches!(
                verify_module(&divergent),
                Err(GpuAirVerifyError::NonUniformBarrier { .. })
            ));
            divergent.free();

            let mut over_budget = LinearGuard::new(AirGpuModule::new(), |v| v.drop_with(alloc));
            let index = add_kernel(
                &mut over_budget,
                &case,
                true,
                false,
                Some(policy.max_shared_bytes),
            );
            let verified = verify_module(&over_budget).map_err(|err| oracle_error(err))?;
            assert!(matches!(
                verify_safe_gpu_air(&over_budget, &verified, index, policy),
                Err(GpuAirVerifyError::SharedMemoryLimitExceeded { bytes, limit })
                    if bytes == policy.max_shared_bytes + u32::from(case.width) * 8 && limit == policy.max_shared_bytes
            ));

            let mut non_pod = LinearGuard::new(AirGpuModule::new(), |v| v.drop_with(alloc));
            let root = non_pod.create_region(
                RegionKind::FuncRoot,
                &[(AirGpuTy::F64, Uniform, PURE)],
            );
            non_pod.seal_region(root, &[], &[]);
            let index = non_pod.push_func("non_pod_kernel", root, true, [u32::from(case.width), 1, 1]);
            let verified = verify_module(&non_pod).map_err(|err| oracle_error(err))?;
            assert!(matches!(
                verify_safe_gpu_air(&non_pod, &verified, index, policy),
                Err(GpuAirVerifyError::NonPodGpuType { ty: ScalarTy::F64, .. })
            ));
        }
        counting.assert_empty();
        Ok(())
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

fn check_mil_abi(graph: &ComputeGraph, workload: Workload, m: u32, k: u32) -> Result<(), AneEmitError> using alloc: Alloc<'_> {
    let proof = check_npu_eligible(graph, u64::MAX).map_err(AneEmitError::Ineligible)?;
    assert!(proof.graph_id() == graph.content_id());
    let required = proof.required_sram_bytes();
    // All generated rows fit one 64-byte stride. Include the mapped matrix
    // and explicit attention scores even after graph fusion. The fixed scale
    // 0.5 selects native noncausal attention only for head dimension four.
    let rows = match workload {
        Workload::MatMul => 2 * m + k,
        // Reducing axis 1 keeps [m, 1] until reshape to [m]. Only m = 1
        // has identical padded dimensions and needs no intermediate.
        Workload::MapReduce if m == 1 => 3,
        Workload::MapReduce => 3 * m + 1,
        Workload::Softmax { .. } => 2 * m,
        Workload::Attention { causal: false } if k == 4 => 4 * m,
        Workload::Attention { causal: false } => 7 * m,
        Workload::Attention { causal: true } => 12 * m,
    };
    let expected_sram = u64::from(rows) * 64;
    assert_eq!(required, expected_sram);
    assert_eq!(
        check_npu_eligible(graph, required - 1),
        Err(NpuIneligibleReason::ExceedsSramBudget { required, available: required - 1 }),
    );
    let mut mil = LinearGuard::new(String::new(), |v| v.drop_with(alloc));
    emit_ane_mil(graph, &proof, &mut Sink(&mut mil, alloc))?;
    assert!(mil.as_str().starts_with("program(1.3)\n"));
    let mut declaration = LinearGuard::new(String::new(), |v| v.drop_with(alloc));
    let mut legacy = LinearGuard::new(String::new(), |v| v.drop_with(alloc));
    let mut returns = LinearGuard::new(String::new(), |v| v.drop_with(alloc));
    let mut assert_tensor =
        |shape: Shape, abi: crate::AneTensorAbi, variable: &str, suffix: &str| -> core::fmt::Result {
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
            write!(
                Sink(&mut declaration, alloc),
                "tensor<fp16, [1, 1, {rows}, {cols}]> {variable}{suffix}"
            )?;
            assert!(mil.as_str().contains(declaration.as_str()), "{}", declaration.as_str());
            if rows != cols {
                legacy.clear();
                write!(
                    Sink(&mut legacy, alloc),
                    "tensor<fp16, [1, {cols}, 1, {rows}]> {variable}{suffix}"
                )?;
                assert!(!mil.as_str().contains(legacy.as_str()), "{}", legacy.as_str());
            }
            Ok(())
        };
    let mut name = LinearGuard::new(String::new(), |v| v.drop_with(alloc));
    for (node, &dead) in graph.nodes().iter().zip(graph.dead_flags()) {
        if let (ComputeOp::Input { slot, .. }, false) = (node.op, dead) {
            let abi = ane_input_abi(graph, &proof, slot)?;
            assert_eq!(abi.slot, slot);
            assert_eq!(abi, ane_tensor_abi_for(node.shape).with_slot(slot));
            name.clear();
            write!(Sink(&mut name, alloc), "in{slot}")?;
            assert_tensor(node.shape, abi, name.as_str(), "")?;
        }
    }
    returns.push_str("} -> (");
    for (slot, &id) in graph.outputs().iter().enumerate() {
        let slot = u16::try_from(slot).map_err(|_| AneEmitError::Ineligible(NpuIneligibleReason::AbiOverflow))?;
        let shape = graph.node(id).ok_or(AneEmitError::UnknownSlot { slot })?.shape;
        let abi = ane_output_abi(graph, &proof, slot)?;
        assert_eq!(abi, ane_tensor_abi_for(shape).with_slot(slot));
        name.clear();
        write!(Sink(&mut name, alloc), "v{}", id.0)?;
        assert_tensor(shape, abi, name.as_str(), " =")?;
        if slot > 0 {
            returns.push_str(", ");
        }
        returns.push_str(name.as_str());
    }
    returns.push_str(");");
    assert!(mil.as_str().contains(returns.as_str()));

    let mut other = LinearGuard::new(ComputeGraph::new(), |v| v.drop_with(alloc));
    let lhs = other.input(7, Shape::d2(2, 3), ScalarTy::F32, NumericPolicy::STRICT);
    let rhs = other.input(0, Shape::d2(3, 37), ScalarTy::F32, NumericPolicy::STRICT);
    let output = other.matmul(lhs, rhs, false, NumericPolicy::STRICT);
    other.add_output(output);
    let other_proof = check_npu_eligible(&other, u64::MAX).map_err(AneEmitError::Ineligible)?;
    assert_eq!(other_proof.required_sram_bytes(), 2 * 64 + 3 * 128 + 2 * 128);
    assert_eq!(ane_input_abi(&other, &other_proof, 7)?.slot, 0);
    let second_input = ane_input_abi(&other, &other_proof, 0)?;
    assert_eq!(second_input.slot, 1);
    assert_eq!(second_input.row_stride_bytes, 128);
    mil.clear();
    assert!(matches!(
        emit_ane_mil(&other, &proof, &mut Sink(&mut mil, alloc)),
        Err(AneEmitError::ProofGraphMismatch)
    ));
    assert!(mil.as_str().is_empty());
    assert_eq!(ane_input_abi(&other, &proof, 0), Err(AneEmitError::ProofGraphMismatch));
    assert_eq!(ane_output_abi(&other, &proof, 0), Err(AneEmitError::ProofGraphMismatch));
    emit_ane_mil(&other, &other_proof, &mut Sink(&mut mil, alloc))?;
    assert!(mil.as_str().contains(
        "func main<ios18>(tensor<fp16, [1, 1, 2, 3]> in7, tensor<fp16, [1, 1, 3, 37]> in0)"
    ));

    let unsupported = other.input(1, Shape::d2(2, 3), ScalarTy::F64, NumericPolicy::STRICT);
    other.set_output(unsupported);
    assert_eq!(
        check_npu_eligible(&other, u64::MAX),
        Err(NpuIneligibleReason::UnsupportedScalarTy { node: unsupported, ty: ScalarTy::F64 }),
    );

    let mut empty = ComputeGraph::new();
    let input = empty.input(0, Shape::d2(2, 0), ScalarTy::F32, NumericPolicy::STRICT);
    empty.add_output(input);
    assert_eq!(
        check_npu_eligible(&empty, u64::MAX),
        Err(NpuIneligibleReason::EmptyTensor { node: input })
    );

    empty.free();
    let mut unrepresentable = ComputeGraph::new();
    let input = unrepresentable.input(
        0,
        Shape::d2(1_u32 << 31, 1),
        ScalarTy::F32,
        NumericPolicy::STRICT,
    );
    unrepresentable.add_output(input);
    assert_eq!(
        check_npu_eligible(&unrepresentable, u64::MAX),
        Err(NpuIneligibleReason::AbiOverflow)
    );
    unrepresentable.free();
    Ok(())
}

#[test]
fn dst_compute_graph_egraph_ane_abi_and_oracle() {
    blaze_sim::check(Config::cases(256), |tape| -> Result<(), Broke> {
        let allocator = Erased::new(Counting::new(TestHeap));
        let [m, k, n] = draw_shape(tape);
        let workload = match tape.index(5, "graph workload") {
            0 => Workload::MatMul,
            1 => Workload::MapReduce,
            2 => Workload::Softmax { axis: u8::from(tape.coin("normalize rows")) },
            3 => Workload::Attention { causal: false },
            _ => Workload::Attention { causal: true },
        };
        let alloc = allocator.handle();
        with alloc = alloc {
            let mut graph = LinearGuard::new(ComputeGraph::new(), |v| v.drop_with(alloc));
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
                let len = crate::numeric::u32_to_usize(match workload {
                    Workload::Attention { .. } => m * k,
                    Workload::MatMul | Workload::MapReduce | Workload::Softmax { .. }
                        if slot == 0 => m * k,
                    Workload::MatMul if slot == 1 => k * n,
                    Workload::MatMul | Workload::MapReduce | Workload::Softmax { .. } => 0,
                });
                let data = &mut data[..len];
                for value in &mut *data {
                    *value = crate::numeric::i32_to_f32(tape.int_in(-4..=4_i32, "tensor element")) * 0.125;
                }
                *input = data;
            }
            let reference = LinearGuard::new(
                eval_f32(&graph, &inputs).map_err(|err| oracle_error(err))?,
                |v| v.drop_with(alloc),
            );
            let rewrites = optimize_graph(&mut graph);
            match workload {
                Workload::MapReduce => assert_eq!(rewrites.map_reduce_fused, 1),
                Workload::Attention { causal } => {
                    assert_eq!(rewrites.flash_attention_fused, 1);
                    assert!(matches!(
                        graph.node(output).ok_or_else(|| Broke::oracle("missing optimized graph node"))?.op,
                        ComputeOp::FusedFlashAttention { causal: fused_causal, .. }
                            if fused_causal == causal
                    ));
                }
                Workload::MatMul | Workload::Softmax { .. } => {}
            }
            let optimized = LinearGuard::new(
                eval_f32(&graph, &inputs).map_err(|err| oracle_error(err))?,
                |v| v.drop_with(alloc),
            );
            let expected = reference.output(0).ok_or_else(|| Broke::oracle("missing reference output"))?;
            let actual = optimized.output(0).ok_or_else(|| Broke::oracle("missing optimized output"))?;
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
            check_mil_abi(&graph, workload, m, k).map_err(|err| oracle_error(err))?;
            let mut shader = LinearGuard::new(String::new(), |v| v.drop_with(alloc));
            emit_compute_msl_for_target(
                &graph,
                None,
                "dst_graph",
                MslTarget::Msl41NeuralAccelerator,
                Msl41ElemMode::FromGraph,
                &mut Sink(&mut shader, alloc),
            )
            .map_err(|err| oracle_error(err))?;
            assert!(shader.as_str().contains("dst_graph"));
            shader.clear();
            emit_compute_wgsl(&graph, None, "dst_graph", &mut Sink(&mut shader, alloc)).map_err(|err| oracle_error(err))?;
            assert!(shader.as_str().contains("dst_graph"));
            shader.clear();
            let ptx = emit_compute_ptx(
                &graph,
                None,
                "dst_graph",
                ComputePtxOpts::BLACKWELL,
                &mut Sink(&mut shader, alloc),
            );
            if matches!(workload, Workload::Softmax { .. }) {
                // This graph requests correctly rounded exp. PTX ex2.approx
                // cannot satisfy that contract.
                assert!(ptx.is_err());
                assert!(shader.as_str().is_empty());
            } else {
                ptx.map_err(|err| oracle_error(err))?;
                assert!(shader.as_str().contains("dst_graph"));
            }
            let lowered = lower_graph_to_lir(&graph, None, alloc).map_err(|err| oracle_error(err))?;
            let view = lowered.func.view();
            let _verified = blaze_lir::verify_in(view, alloc).map_err(|err| oracle_error(err))?;
            if matches!(workload, Workload::Softmax { .. } | Workload::Attention { .. }) {
                // The maximum of [NaN, -inf] must not look like an entirely masked row.
                assert!(!(0..view.len()).any(|i| view.op(i) == Op::FmaxNum));
                assert!((0..view.len()).any(|i| {
                    view.op(i) == Op::Fcmp && view.operands(i).float_cond() == FloatCond::Uno
                }));
            }
        }
        allocator.inner().assert_empty();
        Ok(())
    });
}
