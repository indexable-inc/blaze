//! End-to-end acceptance tests (Rule 102 `failing-e2e-first`) for compiler-native Rust source ->
//! `blaze-zir` -> `blaze-typeck` -> `blaze-body-lower::hlir` -> `blaze-hlir` ->
//! `{MSL + live Metal GPU, WGSL, SPIR-V 1.6, PTX sm_90a, CPU LIR}` with ZERO `gpu-macros` and
//! ZERO hand-built HLIR.

#![no_std]
#![feature(allocator_api)]

use blaze_body_lower::BodyFacts;
use blaze_body_lower::hlir::{HlirLowerError, lower_to_hlir};
use blaze_flow_lower::{AdtFacts, CalleeFacts, Facts};
use blaze_hlir::{
    GpuEmitOpts, GpuSafetyPolicy, HlirVerifyError, NodeKind, PtxEmitOpts, PtxTarget, emit_msl,
    emit_ptx, emit_spirv, emit_wgsl, fuse_module, lower_func_to_lir, validate_spirv,
    verify_safe_gpu_hlir,
};
use blaze_lir::builder::{Builder, Full, MemAttrs, Param, Variadic};
use blaze_lir::eval::{Bodies, BodyId, Outcome as LirOutcome, Val, run_calls_in};
use blaze_lir::flags::Flags;
use blaze_lir::func::{BlockKind, Conv, Func, RefId, RefKind, SlotKind};
use blaze_lir::ty::Ty;
use blaze_own::testing::{Counting, TestHeap};
use blaze_own::{Alloc, BrandedAlloc, DropWith, with_brand};
use blaze_silicon::metal::MetalDevice;
use blaze_typeck::fixture::Fx;
use blaze_typeck::zir::{Refused, TypeckBody, Types, no_const_arg, to_typeck};
use blaze_typeck::{
    Checked, ExprId, FloatTy, InferCtx, IntTy, ItemKey, Mutbl, Name, Needs, Outcome, PNode, PTy,
    PortableTys, Range, UintTy,
};
use blaze_zir::ZirFile;
use blaze_zir::body::form::{ConstIdx, ExprId as ZirExprId, TypeId as ZirTypeId};
use blaze_zir::body::{Cfg, CfgAnswer, NoModule, ZirBodyView};

/// Real Rust compute kernel source compiled through `blaze-zir` + `blaze-typeck` -> `blaze-hlir`.
const SAXPY_RELU_SRC: &str = r#"
fn saxpy_relu_kernel(a: &[f32], b: &[f32], out: &mut [f32], alpha: f32, len: u32) {
    let gid: u32 = gpu_global_id_x();
    if gid < len {
        let idx: usize = gid as usize;
        let ai: f32 = a[idx];
        let bi: f32 = b[idx];
        let mut acc: f32 = 0.0;
        let mut k: u32 = 0;
        while k < 4 {
            acc = acc + alpha * ai + bi;
            k = k + 1;
        }
        if acc > 0.0 {
            out[idx] = acc;
        } else {
            out[idx] = 0.0;
        }
    }
}
"#;

/// Real Rust kernel with a divergent `workgroup_barrier()` inside thread-varying `if gid < len`.
const DIVERGENT_BARRIER_SRC: &str = r#"
fn divergent_barrier_kernel(out: &mut [f32], len: u32) {
    let gid: u32 = gpu_global_id_x();
    if gid < len {
        workgroup_barrier();
        out[gid as usize] = 1.0;
    }
}
"#;

fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

struct NoCfg;

impl Cfg for NoCfg {
    fn atom(&mut self, _: &str, _: Option<&str>) -> CfgAnswer {
        CfgAnswer::No
    }
}

/// Resolves written primitive & slice types in real kernel source text for `blaze-typeck::zir`.
struct KernelTypes;

impl Types for KernelTypes {
    fn ty(
        &mut self,
        v: &ZirBodyView<'_>,
        t: ZirTypeId,
        tys: &mut PortableTys<'_>,
    ) -> Result<PTy, Refused> {
        let bad = Refused::Form {
            what: "unsupported type in GPU kernel E2E test",
            range: Default::default(),
        };
        let r = v.type_range(t).map_err(|_| bad)?;
        let text = v.text_at(r).map_err(|_| bad)?.trim();
        let node = match text {
            "f32" => PNode::Float(FloatTy::F32),
            "f64" => PNode::Float(FloatTy::F64),
            "u32" => PNode::Uint(UintTy::U32),
            "usize" => PNode::Uint(UintTy::Usize),
            "i32" => PNode::Int(IntTy::I32),
            "bool" => PNode::Bool,
            "&[f32]" => {
                let elem = tys.intern(PNode::Float(FloatTy::F32))?;
                let slice = tys.intern(PNode::Slice(elem))?;
                PNode::Ref(Mutbl::Not, slice)
            }
            "&mut [f32]" => {
                let elem = tys.intern(PNode::Float(FloatTy::F32))?;
                let slice = tys.intern(PNode::Slice(elem))?;
                PNode::Ref(Mutbl::Mut, slice)
            }
            _ => return Err(bad),
        };
        Ok(tys.intern(node)?)
    }

    fn repeat_len(&mut self, _: &ZirBodyView<'_>, _: ZirExprId) -> Result<u64, Refused> {
        Err(Refused::Form { what: "repeat length unused in kernel E2E", range: Default::default() })
    }

    fn const_arg(
        &mut self,
        view: &ZirBodyView<'_>,
        c: ConstIdx,
        _: &mut PortableTys<'_>,
    ) -> Result<PTy, Refused> {
        Err(no_const_arg(view, c))
    }
}

/// Source-backed `BodyFacts` extracting real integer/float literals from the parsed Rust snippet.
struct SourceFacts<'a> {
    src: &'a str,
    expr_ranges: &'a [Range],
}

impl Facts for SourceFacts<'_> {
    fn regions(&self) -> &dyn blaze_flow_lower::RegionFacts {
        &blaze_flow_lower::NoRegions
    }
    fn region_tys(&self) -> Option<blaze_typeck::PTys<'_>> {
        None
    }
    fn adt_variances(&self, _: ItemKey) -> Option<&[blaze_flow_lower::Variance]> {
        None
    }
    fn implied_bounds(
        &self,
    ) -> Option<(
        &[(u32, blaze_flow_lower::Region)],
        &[(blaze_flow_lower::Region, blaze_flow_lower::Region)],
    )> {
        None
    }
    fn constant_initializer(&self) -> bool {
        false
    }
    fn fn_binders(&self) -> bool {
        true
    }
    fn closure_bodies_checked(&self) -> bool {
        false
    }
    fn closure_requirements(&self, _: ExprId) -> &[blaze_flow_lower::Requirement] {
        &[]
    }
    fn async_bodies_checked(&self) -> bool {
        false
    }
    fn is_future(&self, _: PTy) -> Option<bool> {
        None
    }
    fn shape(&self, _: ItemKey) -> Option<blaze_flow_lower::Shape<'_>> {
        None
    }
    fn object_trait_lifetimes(&self, _: ItemKey) -> Option<bool> {
        None
    }
    fn call_bounds(&self, _: ItemKey) -> Option<blaze_flow_lower::CallBounds<'_>> {
        None
    }
    fn trait_lifetimes(&self, _: ItemKey) -> Option<u32> {
        None
    }
    fn alias_lifetimes(&self, _: ItemKey, _: Name) -> Option<u32> {
        None
    }
    fn ties(&self, _: ItemKey) -> Option<blaze_flow_lower::Ties<'_>> {
        None
    }
    fn field_param(&self, _: ItemKey, _: u32, _: u32) -> Option<u32> {
        None
    }
    fn field_lead(&self, _: ItemKey, _: u32, _: u32) -> Option<blaze_flow_lower::FieldLead> {
        None
    }
    fn field_regions(&self, _: ItemKey, _: u32, _: u32) -> Option<&[blaze_flow_lower::FieldRegion]> {
        None
    }
    fn copy_args(&self, _: ItemKey) -> Option<&[bool]> {
        None
    }
    fn adt(&self, _: ItemKey) -> Option<AdtFacts> {
        Some(AdtFacts {
            copy: true,
            drop_impl: false,
            needs_drop: false,
            lifetimes: 0,
            union: false,
            is_enum: false,
            is_box: false,
        })
    }
    fn callee(&self, _: ItemKey) -> Option<CalleeFacts> {
        Some(CalleeFacts { writes_lifetimes: false, self_ref: false, c_variadic: false })
    }
    fn field(&self, _: ItemKey, _: u32, _: Name) -> Option<u32> {
        None
    }
    fn field_count(&self, _: ItemKey, _: u32) -> Option<u32> {
        None
    }
    fn param_copy(&self, _: u32) -> bool {
        true
    }
}

impl BodyFacts for SourceFacts<'_> {
    fn int_lit(&self, e: ExprId) -> Option<u128> {
        let r = *self.expr_ranges.get(e.ix())?;
        let raw = self.src.get(r.start as usize..r.end as usize)?.trim();
        let digits = raw.trim_end_matches(|c: char| !c.is_ascii_digit());
        digits.replace('_', "").parse::<u128>().ok()
    }

    fn float_lit(&self, e: ExprId) -> Option<u128> {
        let r = *self.expr_ranges.get(e.ix())?;
        let raw = self.src.get(r.start as usize..r.end as usize)?.trim();
        let cleaned = raw.trim_end_matches("f32").trim_end_matches("f64").replace('_', "");
        let val: f32 = cleaned.parse().ok()?;
        Some(u128::from(val.to_bits()))
    }

    fn pointer_bits(&self) -> Option<u32> {
        Some(64)
    }

    fn trait_item(&self, _: ItemKey) -> Option<bool> {
        Some(false)
    }
}

/// Builds the typechecker fixture world containing GPU intrinsics and the two kernel signatures.
fn gpu_kernel_world() -> (Fx, ItemKey, ItemKey) {
    let mut fx = Fx::new();
    let unit = fx.unit();
    let u32_ty = fx.u32();
    let f32_ty = fx.ty(PNode::Float(FloatTy::F32));
    let slice_f32 = fx.ty(PNode::Slice(f32_ty));
    let ref_slice_f32 = fx.r(Mutbl::Not, slice_f32);
    let mut_slice_f32 = fx.r(Mutbl::Mut, slice_f32);

    fx.func("gpu_global_id_x", 0, &[], u32_ty, Default::default());
    fx.func("workgroup_barrier", 0, &[], unit, Default::default());

    let saxpy = fx.func(
        "saxpy_relu_kernel",
        0,
        &[ref_slice_f32, ref_slice_f32, mut_slice_f32, f32_ty, u32_ty],
        unit,
        Default::default(),
    );
    let div_bar = fx.func(
        "divergent_barrier_kernel",
        0,
        &[mut_slice_f32, u32_ty],
        unit,
        Default::default(),
    );
    fx.finish();
    (fx, saxpy, div_bar)
}

/// Parses and lowers (`blaze-zir`), then typechecks (`blaze-typeck`) real Rust kernel source text.
fn parse_and_typecheck_rust<'s>(
    fx: &Fx,
    owner: ItemKey,
    src: &'s str,
) -> (TypeckBody<'static>, PortableTys<'static>, Checked<'static>, &'s str) {
    let alloc = heap();
    let file = with alloc = alloc { ZirFile::parse(src) }
        .unwrap_or_else(|e| panic!("ZIR parse failed {e:?} for:\n{src}"));
    assert_eq!(file.item_count(), 1, "kernel source must contain exactly one item");
    let zir = file.view();
    let range = zir.item_source_range(0).expect("kernel item source range");
    // Literal facts must use the same item-relative source origin as the lowered body.
    let item_src = &src[range.start as usize..range.end as usize];
    let mut tys = PortableTys::new_in(alloc);
    let body = {
        let lowered = zir.lower_item_body(0, &mut NoCfg, &mut NoModule, alloc)
            .unwrap_or_else(|need| panic!("ZIR body needed cfg atoms {:?} for:\n{src}", need.atoms));
        to_typeck(&lowered.view(), owner, &mut tys, &mut KernelTypes, alloc)
            .unwrap_or_else(|e| panic!("to_typeck refused {e:?} for:\n{src}"))
    };
    file.drop_with(alloc);
    let bv = body.view(tys.view());
    let mut cx = InferCtx::new_in(alloc);
    let ck = match blaze_typeck::check(&bv, fx, &mut cx, &Needs::new_in(alloc), alloc) {
        Ok(Outcome::Done(c)) => {
            assert!(c.diags.is_empty(), "kernel source must typecheck clean: {:?}", c.diags);
            c
        }
        Ok(Outcome::Need(n)) => panic!("world missed {:?} for:\n{src}", n.questions),
        Err(e) => panic!("blaze_typeck::check failed {e:?} for:\n{src}"),
    };
    (body, tys, ck, item_src)
}

/// Analytical scalar oracle for `saxpy_relu_kernel` at a single element `(ai, bi, alpha)`.
fn analytical_saxpy_relu(ai: f32, bi: f32, alpha: f32) -> f32 {
    let mut acc: f32 = 0.0;
    let mut k: u32 = 0;
    while k < 4 {
        acc = acc + alpha * ai + bi;
        k = k + 1;
    }
    if acc > 0.0 { acc } else { 0.0 }
}

/// Executes the lowered CPU LIR `saxpy_relu_kernel` via `blaze_lir::eval::run_calls_in` on one
/// element `(ai, bi, alpha, len)` backed by 3 real stack-slot buffers and returns the `out[0]` f32.
fn eval_saxpy_relu_cpu_lir(kernel: &Func<TestHeap>, ai: f32, bi: f32, alpha: f32, len: u32) -> f32 {
    const CALLER_ID: BodyId = BodyId([1; 32]);
    const KERNEL_ID: BodyId = BodyId([2; 32]);

    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let caller_sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::F32), Param::of(Ty::F32), Param::of(Ty::F32), Param::of(Ty::I32)],
        &[Param::of(Ty::F32)],
    );
    let kernel_sig = b.sig(
        Conv::C,
        Variadic::No,
        &[
            Param::of(Ty::PTR),
            Param::of(Ty::PTR),
            Param::of(Ty::PTR),
            Param::of(Ty::F32),
            Param::of(Ty::I32),
        ],
        &[],
    );
    b.set_signature(caller_sig);
    let callee_ref = b.reference(RefKind::Func, 0);

    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let p_ai = b.param(Ty::F32);
    let p_bi = b.param(Ty::F32);
    let p_alpha = b.param(Ty::F32);
    let p_len = b.param(Ty::I32);

    let slot_a = b.slot(4, 2, SlotKind::Named);
    let slot_b = b.slot(4, 2, SlotKind::Named);
    let slot_out = b.slot(4, 2, SlotKind::Named);
    let ptr_a = b.slot_addr(slot_a);
    let ptr_b = b.slot_addr(slot_b);
    let ptr_out = b.slot_addr(slot_out);

    let zero_f = b.fconst(Ty::F32, u128::from(0.0_f32.to_bits()));
    b.store(Flags::NONE, p_ai, ptr_a, 0, MemAttrs::aligned(2));
    b.store(Flags::NONE, p_bi, ptr_b, 0, MemAttrs::aligned(2));
    b.store(Flags::NONE, zero_f, ptr_out, 0, MemAttrs::aligned(2));

    let _ = b.call(Flags::NONE, callee_ref, kernel_sig, &[ptr_a, ptr_b, ptr_out, p_alpha, p_len]);
    let res = b.load(Ty::F32, Flags::NONE, ptr_out, 0, MemAttrs::aligned(2));
    b.ret(&[res]);

    let caller = b.finish_checked().expect("CPU LIR harness builds cleanly");

    struct KernelProgram<'a> {
        kernel: &'a Func<TestHeap>,
    }

    impl Bodies for KernelProgram<'_> {
        fn callee(
            &self,
            from: BodyId,
            reference: RefId,
        ) -> Option<(BodyId, blaze_lir::View<'_>)> {
            match (from, reference) {
                (CALLER_ID, RefId(0)) => Some((KERNEL_ID, self.kernel.view())),
                _ => None,
            }
        }
    }

    let args = [
        Val::Int(u128::from(ai.to_bits())),
        Val::Int(u128::from(bi.to_bits())),
        Val::Int(u128::from(alpha.to_bits())),
        Val::Int(u128::from(len)),
    ];
    let prog = KernelProgram { kernel };
    let outcome = run_calls_in(caller.view(), CALLER_ID, &args, 100_000, &prog, TestHeap)
        .expect("CPU LIR evaluator must run saxpy_relu_kernel without error");
    match outcome {
        LirOutcome::Returned(vals) => {
            assert_eq!(vals.len(), 1, "harness returns 1 f32");
            match vals[0] {
                Val::Int(bits) => f32::from_bits(bits as u32),
                other => panic!("expected f32 bits in Val::Int, got {other:?}"),
            }
        }
        other => panic!("unexpected CPU LIR eval outcome: {other:?}"),
    }
}

#[test]
fn e2e_rust_source_to_hlir_all_four_gpu_backends_and_cpu_lir_oracle() {
    let (fx, saxpy_key, _) = gpu_kernel_world();
    let (body, tys, ck, src) = parse_and_typecheck_rust(&fx, saxpy_key, SAXPY_RELU_SRC);
    let bv = body.view(tys.view());
    let facts = SourceFacts { src, expr_ranges: &body.expr_ranges };

    let alloc_raw = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&alloc_raw, brand);

        // 1. Real Rust AST -> `blaze-body-lower::hlir::lower_to_hlir` -> verified RVSDG HLIR.
        let (module, verified) = lower_to_hlir(
            &bv,
            &ck,
            &facts,
            "saxpy_relu_kernel",
            true,
            [64, 1, 1],
            &alloc,
        )
        .unwrap_or_else(|e| {
            panic!("real Rust saxpy_relu_kernel must lower to verified HLIR: {}", e.describe())
        });

        // Assert structured RVSDG `NodeKind::If` and `NodeKind::While` exist (zero Relooper!).
        assert_eq!(module.func_count(), 1);
        let if_count = module
            .node_kinds()
            .iter()
            .filter(|k| matches!(k, NodeKind::If { .. }))
            .count();
        let while_count = module
            .node_kinds()
            .iter()
            .filter(|k| matches!(k, NodeKind::While { .. }))
            .count();
        assert!(if_count >= 2, "expected >= 2 structured NodeKind::If regions, got {if_count}");
        assert!(
            while_count >= 1,
            "expected >= 1 structured NodeKind::While region, got {while_count}"
        );

        // 2. Tree-level fusion pass.
        let (fused, fused_ver, _stats) = fuse_module(&module, &verified, &alloc)
            .unwrap_or_else(|_| panic!("HLIR fusion must succeed"));

        // 3. GPU safety verification & certification.
        let safe_gpu = verify_safe_gpu_hlir(
            &fused,
            &fused_ver,
            0,
            GpuSafetyPolicy::default(),
            &alloc,
        )
        .unwrap_or_else(|_| panic!("safe GPU HLIR verification must pass"));
        let safe_cert = safe_gpu.cert();
        assert_ne!(safe_cert.digest, [0u8; 32], "safety certificate BLAKE3 digest must be non-zero");
        assert!(
            safe_cert.fuel_instrumented_loops >= 1 || safe_cert.statically_bounded_loops >= 1,
            "while loop must be fuel-instrumented or statically bounded (fuel={}, bounded={})",
            safe_cert.fuel_instrumented_loops,
            safe_cert.statically_bounded_loops
        );

        let opts = GpuEmitOpts::new()
            .with_entry_name("saxpy_relu_kernel")
            .with_workgroup_size(64, 1, 1);

        // 4a. Emit structured MSL + live Apple Silicon Metal execution (when Metal GPU available).
        let msl = emit_msl(&fused, &fused_ver, 0, opts, &alloc)
            .unwrap_or_else(|_| panic!("emit MSL failed"));
        let msl_s = msl.as_str();
        assert!(msl_s.contains("kernel void saxpy_relu_kernel"), "missing MSL entry:\n{msl_s}");
        assert!(msl_s.contains("if ("), "missing structured if in MSL:\n{msl_s}");
        assert!(msl_s.contains("while ("), "missing structured while in MSL:\n{msl_s}");
        assert!(!msl_s.contains("_bz_state"), "Relooper _bz_state leaked into MSL:\n{msl_s}");
        assert!(!msl_s.contains("goto "), "goto leaked into MSL:\n{msl_s}");

        const N: usize = 256;
        let alpha: f32 = 1.5;
        let mut a_data = [0.0f32; N];
        let mut b_data = [0.0f32; N];
        for i in 0..N {
            a_data[i] = ((i as i32) - 128) as f32 * 0.25;
            b_data[i] = ((i % 7) as f32 - 3.0) * 0.5;
        }

        if let Ok(dev) = MetalDevice::system_default() {
            let kernel = dev
                .compile_msl(msl_s, "saxpy_relu_kernel")
                .unwrap_or_else(|e| panic!("Apple Metal failed to compile emitted MSL: {e}\n{msl_s}"));

            let a_buf = dev.new_typed_buffer_from_slice(&a_data).expect("alloc a_buf");
            let b_buf = dev.new_typed_buffer_from_slice(&b_data).expect("alloc b_buf");
            let out_buf = dev.new_typed_buffer::<f32>(N).expect("alloc out_buf");
            let alpha_buf = dev.new_typed_buffer_from_slice(&[alpha]).expect("alloc alpha_buf");
            let len_buf = dev.new_typed_buffer_from_slice(&[N as u32]).expect("alloc len_buf");

            dev.dispatch_buffers(
                &kernel,
                &[
                    a_buf.raw_buffer_ref(),
                    b_buf.raw_buffer_ref(),
                    out_buf.raw_buffer_ref(),
                    alpha_buf.raw_buffer_ref(),
                    len_buf.raw_buffer_ref(),
                ],
                [N / 64, 1, 1],
                [64, 1, 1],
            )
            .expect("live Metal dispatch must succeed");

            let gpu_out = out_buf.as_slice();
            for i in 0..N {
                let expected = analytical_saxpy_relu(a_data[i], b_data[i], alpha);
                let got = gpu_out[i];
                assert!(
                    (got - expected).abs() < 1e-5,
                    "Metal GPU mismatch at i={i}: got={got}, expected={expected}"
                );
            }
        }

        // 4b. Emit structured WGSL.
        let wgsl = emit_wgsl(&fused, &fused_ver, 0, opts, &alloc)
            .unwrap_or_else(|_| panic!("emit WGSL failed"));
        let wgsl_s = wgsl.as_str();
        assert!(wgsl_s.contains("@compute"), "missing @compute in WGSL:\n{wgsl_s}");
        assert!(
            wgsl_s.contains("@workgroup_size(64, 1, 1)"),
            "missing @workgroup_size(64, 1, 1) in WGSL:\n{wgsl_s}"
        );
        assert!(wgsl_s.contains("if ("), "missing structured if in WGSL:\n{wgsl_s}");
        assert!(
            wgsl_s.contains("loop {") || wgsl_s.contains("while ("),
            "missing structured loop/while in WGSL:\n{wgsl_s}"
        );
        assert!(!wgsl_s.contains("_bz_state"), "Relooper _bz_state leaked into WGSL:\n{wgsl_s}");

        // 4c. Emit and validate structured SPIR-V 1.6 binary.
        let spirv = emit_spirv(&fused, &fused_ver, 0, opts, &alloc)
            .unwrap_or_else(|_| panic!("emit SPIR-V failed"));
        let spv_words = spirv.as_words();
        assert!(spv_words.len() >= 5, "SPIR-V binary too short");
        assert_eq!(spv_words[0], 0x0723_0203, "SPIR-V magic mismatch");
        assert_eq!(spv_words[1], 0x0001_0600, "SPIR-V version must be 1.6");
        let spv_stats = validate_spirv(spv_words, &alloc)
            .unwrap_or_else(|_| panic!("SPIR-V binary must validate"));
        assert!(
            spv_stats.selection_merges >= 1,
            "SPIR-V must emit OpSelectionMerge for structured if (got {})",
            spv_stats.selection_merges
        );
        assert!(
            spv_stats.loop_merges >= 1,
            "SPIR-V must emit OpLoopMerge for structured while (got {})",
            spv_stats.loop_merges
        );

        // 4d. Emit NVIDIA PTX (`sm_90a` Hopper).
        let ptx_opts = PtxEmitOpts::new()
            .with_entry_name("saxpy_relu_kernel")
            .with_target(PtxTarget::Sm90aHopper)
            .with_workgroup_size(64, 1, 1);
        let ptx = emit_ptx(&fused, &fused_ver, 0, ptx_opts, &alloc)
            .unwrap_or_else(|_| panic!("emit PTX failed"));
        let ptx_s = ptx.as_str();
        assert!(
            ptx_s.contains(".version 8.7") || ptx_s.contains(".version 8.4"),
            "missing PTX .version 8.x in PTX:\n{ptx_s}"
        );
        assert!(ptx_s.contains(".target sm_90a"), "missing .target sm_90a in PTX:\n{ptx_s}");
        assert!(
            ptx_s.contains(".entry saxpy_relu_kernel"),
            "missing .entry saxpy_relu_kernel in PTX:\n{ptx_s}"
        );
        assert!(ptx_s.contains("0f"), "missing 0f hex float literal in PTX:\n{ptx_s}");

        // 5. Lower to CPU LIR and verify bit-exact match with analytical oracle for sample indices.
        let lir_func = lower_func_to_lir(&fused, &fused_ver, 0, &alloc, TestHeap)
            .unwrap_or_else(|_| panic!("fused HLIR must lower to verified CPU LIR"));
        for &idx in &[0usize, 1, 7, 15, 63, 128, 199, 255] {
            let expected = analytical_saxpy_relu(a_data[idx], b_data[idx], alpha);
            let got = eval_saxpy_relu_cpu_lir(&lir_func, a_data[idx], b_data[idx], alpha, 1);
            assert_eq!(
                got.to_bits(),
                expected.to_bits(),
                "CPU LIR mismatch at sample idx={idx}: got={got} ({:#010x}), expected={expected} ({:#010x})",
                got.to_bits(),
                expected.to_bits()
            );
        }

        // Clean linear teardown.
        ptx.drop_with(&alloc);
        spirv.drop_with(&alloc);
        wgsl.drop_with(&alloc);
        msl.drop_with(&alloc);
        fused.drop_with(&alloc);
        module.drop_with(&alloc);
    });
    assert_eq!(alloc_raw.live_bytes(), 0, "zero leaked bytes in E2E pipeline");
}

#[test]
fn e2e_divergent_workgroup_barrier_rejected_by_hlir_verifier() {
    let (fx, _, div_bar_key) = gpu_kernel_world();
    let (body, tys, ck, src) = parse_and_typecheck_rust(&fx, div_bar_key, DIVERGENT_BARRIER_SRC);
    let bv = body.view(tys.view());
    let facts = SourceFacts { src, expr_ranges: &body.expr_ranges };

    let alloc_raw = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&alloc_raw, brand);
        let res = lower_to_hlir(
            &bv,
            &ck,
            &facts,
            "divergent_barrier_kernel",
            true,
            [64, 1, 1],
            &alloc,
        );
        match res {
            Err(HlirLowerError::Verify(HlirVerifyError::NonUniformBarrier { .. })) => {}
            Ok((module, _)) => {
                module.drop_with(&alloc);
                panic!(
                    "divergent workgroup_barrier() inside `if gid < len` MUST fail with HlirVerifyError::NonUniformBarrier"
                );
            }
            Err(other) => {
                panic!(
                    "expected HlirLowerError::Verify(HlirVerifyError::NonUniformBarrier), got: {}",
                    other.describe()
                );
            }
        }
    });
    assert_eq!(alloc_raw.live_bytes(), 0, "zero leaks even on verification rejection");
}

#[test]
fn e2e_zero_memory_leak_under_counting_allocator() {
    let (fx, saxpy_key, _) = gpu_kernel_world();
    let (body, tys, ck, src) = parse_and_typecheck_rust(&fx, saxpy_key, SAXPY_RELU_SRC);
    let bv = body.view(tys.view());
    let facts = SourceFacts { src, expr_ranges: &body.expr_ranges };

    let alloc_raw = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&alloc_raw, brand);
        let (module, verified) = lower_to_hlir(
            &bv,
            &ck,
            &facts,
            "saxpy_relu_kernel",
            true,
            [64, 1, 1],
            &alloc,
        )
        .unwrap_or_else(|e| panic!("lower to HLIR failed: {}", e.describe()));
        let (fused, fused_ver, _) =
            fuse_module(&module, &verified, &alloc).unwrap_or_else(|_| panic!("fuse HLIR failed"));
        let _cert = verify_safe_gpu_hlir(&fused, &fused_ver, 0, GpuSafetyPolicy::default(), &alloc)
            .unwrap_or_else(|_| panic!("verify safe GPU HLIR failed"));

        let opts = GpuEmitOpts::new()
            .with_entry_name("saxpy_relu_kernel")
            .with_workgroup_size(64, 1, 1);
        let msl =
            emit_msl(&fused, &fused_ver, 0, opts, &alloc).unwrap_or_else(|_| panic!("emit MSL"));
        let wgsl =
            emit_wgsl(&fused, &fused_ver, 0, opts, &alloc).unwrap_or_else(|_| panic!("emit WGSL"));
        let spirv = emit_spirv(&fused, &fused_ver, 0, opts, &alloc)
            .unwrap_or_else(|_| panic!("emit SPIR-V"));
        let _spv_stats = validate_spirv(spirv.as_words(), &alloc)
            .unwrap_or_else(|_| panic!("validate SPIR-V"));
        let ptx_opts = PtxEmitOpts::new()
            .with_entry_name("saxpy_relu_kernel")
            .with_target(PtxTarget::Sm90aHopper)
            .with_workgroup_size(64, 1, 1);
        let ptx = emit_ptx(&fused, &fused_ver, 0, ptx_opts, &alloc)
            .unwrap_or_else(|_| panic!("emit PTX"));
        let _lir = lower_func_to_lir(&fused, &fused_ver, 0, &alloc, TestHeap)
            .unwrap_or_else(|_| panic!("lower LIR"));

        ptx.drop_with(&alloc);
        spirv.drop_with(&alloc);
        wgsl.drop_with(&alloc);
        msl.drop_with(&alloc);
        fused.drop_with(&alloc);
        module.drop_with(&alloc);
    });
    assert_eq!(
        alloc_raw.live_bytes(),
        0,
        "full 4-backend HLIR compile pipeline must leak 0 bytes"
    );
}
