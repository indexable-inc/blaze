//! Real `BoundKernel -> blaze_gpu_emit::gpu::AirGpuModule -> blaze_gpu_emit::verify_safe_gpu_air ->
//! MSL 4.1 / WGSL / SPIR-V 1.6 / NVIDIA PTX 8.7` structured RVSDG lowering bridge (zero Relooper).
//!
//! The caller's [`Alloc`] capability supplies all temporary and output buffers.

#![forbid(unsafe_code)]

use core::fmt;

use blaze_gpu_emit::gpu::{
    AddrSpace, AirGpuModule, AirGpuTy, BarrierScope, BinaryOp, CuteLayoutAnnotation,
    CuteSwizzleAnnotation, CuteTileAnnotation, EffectMask, GpuBuiltinKind, NodeId, NodeKind,
    NumericPolicy, RegionKind, ScalarTy, Uniformity, ValId,
};
use blaze_gpu_emit::{
    AirGpuSafetyCert, GpuAirVerifyError, GpuEmitOpts, GpuSafetyPolicy, MslTargetVersion,
    PtxEmitOpts, PtxTarget, SpirvModule, SpirvStats, SpirvValidationError, emit_msl, emit_ptx,
    emit_spirv, emit_wgsl, validate_spirv, verify_module, verify_safe_gpu_air,
};
use blaze_own::cap::String;
use blaze_own::{Alloc, DropWith, FixedVec, LinearGuard};

use crate::layout::CuteLayout;
use crate::schedule::BoundKernel;

/// Backend target selection for [`compile_bound_kernel_verified`].
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum GpuBackendTarget {
    /// Metal 4.1 / MSL only.
    Msl41,
    /// WebGPU WGSL only.
    Wgsl,
    /// Structurally validated SPIR-V 1.6 binary only.
    Spirv16,
    /// NVIDIA PTX 8.7 (`sm_90a` Hopper) only.
    Ptx,
    /// Emit and verify all four GPU backends (`MSL`, `WGSL`, `SPIR-V 1.6`, `PTX`).
    All,
}

/// Typed failure returned by [`lower_bound_kernel_to_gpu_air`] and [`compile_bound_kernel_verified`].
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum LowerGpuError {
    /// Bound kernel geometry or shared-memory layout is invalid for GPU AIR lowering.
    InvalidKernel,
    /// `blaze_gpu_emit::verify_module` or `verify_safe_gpu_air` refused a safety invariant.
    Safety(GpuAirVerifyError),
    /// Target shader emitter (`MSL` / `WGSL` / `SPIR-V 1.6` / `PTX`) refused emission.
    Emit(blaze_gpu_emit::LowerGpuError),
    /// Built-in SPIR-V 1.6 structural/dominance validator refused the emitted module.
    SpirvValidation(SpirvValidationError),
}

impl fmt::Display for LowerGpuError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::InvalidKernel => f.write_str("gpu::emit_lir: invalid BoundKernel geometry"),
            Self::Safety(e) => write!(f, "gpu::emit_lir: safe GPU AIR verification failed: {e}"),
            Self::Emit(e) => write!(f, "gpu::emit_lir: GPU AIR shader emission failed: {e}"),
            Self::SpirvValidation(e) => {
                write!(f, "gpu::emit_lir: SPIR-V 1.6 validation failed: {e}")
            }
        }
    }
}

/// Verified compiled GPU shader bundle produced by [`compile_bound_kernel_verified`], carrying
/// the deterministic BLAKE3 [`AirGpuSafetyCert`] from `blaze-gpu-emit`.
///
/// Release all shader buffers with the original allocator via [`Self::free`] or [`DropWith`].
#[blaze::linear]
pub struct CompiledGpuKernel {
    pub entry_name: &'static str,
    pub workgroup_size: [u32; 3],
    pub safety_cert: AirGpuSafetyCert,
    pub msl: Option<String>,
    pub wgsl: Option<String>,
    pub spirv: Option<SpirvModule>,
    pub spirv_stats: Option<SpirvStats>,
    pub ptx: Option<String>,
}

impl fmt::Debug for CompiledGpuKernel {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CompiledGpuKernel")
            .field("entry_name", &self.entry_name)
            .field("workgroup_size", &self.workgroup_size)
            .field("safety_cert", &self.safety_cert)
            .field("msl_len", &self.msl.as_ref().map(|s| s.as_str().len()))
            .field("wgsl_len", &self.wgsl.as_ref().map(|s| s.as_str().len()))
            .field("spirv_words", &self.spirv.as_ref().map(|s| s.words.as_slice().len()))
            .field("spirv_stats", &self.spirv_stats)
            .field("ptx_len", &self.ptx.as_ref().map(|s| s.as_str().len()))
            .finish()
    }
}

impl CompiledGpuKernel {
    /// Emitted Metal 4 / MSL source, if requested.
    #[inline]
    pub fn msl_str(&self) -> Option<&str> {
        self.msl.as_ref().map(String::as_str)
    }

    /// Emitted WGSL source, if requested.
    #[inline]
    pub fn wgsl_str(&self) -> Option<&str> {
        self.wgsl.as_ref().map(String::as_str)
    }

    /// Emitted SPIR-V 1.6 binary word stream, if requested.
    #[inline]
    pub fn spirv_words(&self) -> Option<&[u32]> {
        self.spirv.as_ref().map(SpirvModule::as_words)
    }

    /// Emitted NVIDIA PTX 8.7 source, if requested.
    #[inline]
    pub fn ptx_str(&self) -> Option<&str> {
        self.ptx.as_ref().map(String::as_str)
    }

    /// Releases every emitted shader buffer back into `alloc`.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        if let Some(s) = self.msl {
            s.free();
        }
        if let Some(s) = self.wgsl {
            s.free();
        }
        if let Some(m) = self.spirv {
            m.free();
        }
        if let Some(p) = self.ptx {
            p.free();
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for CompiledGpuKernel {
    #[inline]
    fn drop_with(self, alloc: Alloc<'a>) {
        with alloc = alloc { self.free() }
    }
}

fn tile_annotation(
    layout: CuteLayout,
    elem_bytes: u32,
) -> Result<CuteTileAnnotation, LowerGpuError> {
    let Ok(span) = u32::try_from(layout.span_elems()) else {
        return Err(LowerGpuError::InvalidKernel);
    };
    let shared_bytes = span
        .checked_mul(elem_bytes)
        .ok_or(LowerGpuError::InvalidKernel)?;
    let mut annotation = CuteLayoutAnnotation { rank: layout.rank, shape: [1; 4], stride: [0; 4] };
    if usize::from(layout.rank) > annotation.shape.len() {
        return Err(LowerGpuError::InvalidKernel);
    }
    let axes = annotation.shape.iter_mut().zip(&mut annotation.stride);
    for ((shape, stride), mode) in axes.zip(layout.active_modes()) {
        *shape = mode.shape;
        *stride = mode.stride;
    }
    let swizzle = layout.swizzle;
    Ok(CuteTileAnnotation {
        layout: annotation,
        swizzle: (!swizzle.is_none()).then_some(CuteSwizzleAnnotation::new(
            swizzle.bits,
            swizzle.base,
            swizzle.shift,
        )),
        shared_bytes,
    })
}

// Require exactly the declared parameter or result arity before wiring an AIR edge.
fn air_values<const N: usize>(values: &[ValId]) -> Result<[ValId; N], LowerGpuError> {
    match values.try_into() {
        Ok(array) => Ok(array),
        Err(_) => Err(LowerGpuError::InvalidKernel),
    }
}

#[derive(Clone, Copy)]
struct SharedSwizzleOperands {
    shift: ValId,
    mask: ValId,
}

impl SharedSwizzleOperands {
    fn emit_index(
        self,
        module: &mut AirGpuModule,
        index: ValId,
        uniformity: Uniformity,
    ) -> Result<(ValId, [NodeId; 3]), LowerGpuError> using alloc: Alloc<'_> {
        let mut emit = |op, lhs, rhs| -> Result<(ValId, NodeId), LowerGpuError> {
            let node = module.push_node(
                NodeKind::Binary { op, lhs, rhs },
                EffectMask::PURE,
                uniformity,
                NumericPolicy::STRICT,
                &[(AirGpuTy::U32, uniformity, EffectMask::PURE)],
            );
            let [value] = air_values::<1>(module.node_outputs(node))?;
            Ok((value, node))
        };
        let (shifted, shift_node) = emit(BinaryOp::Shr, index, self.shift)?;
        let (masked, mask_node) = emit(BinaryOp::And, shifted, self.mask)?;
        let (physical, xor_node) = emit(BinaryOp::Xor, index, masked)?;
        Ok((physical, [shift_node, mask_node, xor_node]))
    }
}

// OpEntryPoint encodes a NUL-terminated literal immediately before the interface IDs.
// An interior NUL can turn the remaining name words into interface IDs.
fn validate_entry_name(name: &str) -> Result<(), LowerGpuError> {
    // AirGpuModule::push_name records a RangeU32. This is the module's only name.
    if u32::try_from(name.len()).is_err() {
        return Err(LowerGpuError::Emit(blaze_gpu_emit::LowerGpuError::UnsupportedOperation {
            what: "GPU entry name exceeds the AIR name range",
        }));
    }
    if name.is_empty() || name.as_bytes().contains(&0) {
        return Err(LowerGpuError::Emit(blaze_gpu_emit::LowerGpuError::UnsupportedOperation {
            what: "GPU entry name must be nonempty and contain no NUL bytes",
        }));
    }
    Ok(())
}

#[test]
fn entry_name_cannot_terminate_before_the_interface() {
    assert!(validate_entry_name("kernel_0").is_ok());
    assert!(validate_entry_name("").is_err());
    assert!(validate_entry_name("dot\0more").is_err());
    assert!(validate_entry_name("dot\0").is_err());
}

/// Lowers a verified [`BoundKernel`] directly into a structured RVSDG [`AirGpuModule`] encoding:
/// - Global device buffer parameters `(A, B, C)` + constant uniform parameter (`dims/scale`) +
///   workgroup-shared SRAM tiles `(sh_a, sh_b)`.
/// - Global-to-shared cooperative tile staging + uniform workgroup barrier.
/// - Statically bounded `0..tile_k` structured `NodeKind::For` multiply-accumulate reduction loop
///   (0% loop-fuel overhead, zero Relooper).
/// - Convergent post-loop workgroup barrier + scaled output writeback.
pub fn lower_bound_kernel_to_gpu_air(
    kernel: &BoundKernel,
    entry_name: &'static str,
) -> Result<AirGpuModule, LowerGpuError> using alloc: Alloc<'_> {
    validate_entry_name(entry_name)?;
    let cfg = kernel.config();
    let target = kernel.target();
    if cfg.tile_m == 0
        || cfg.tile_n == 0
        || cfg.tile_k == 0
        || cfg.elem_bytes != ScalarTy::F32.byte_width()
    {
        return Err(LowerGpuError::InvalidKernel);
    }

    let layout_a = kernel.tile_a();
    let layout_b = kernel.tile_b();
    let tile_a = tile_annotation(layout_a, cfg.elem_bytes)?;
    let tile_b = tile_annotation(layout_b, cfg.elem_bytes)?;
    let total_slot_bytes = u64::from(tile_a.shared_bytes) + u64::from(tile_b.shared_bytes);
    if total_slot_bytes > u64::from(target.shared_mem_bytes) {
        return Err(LowerGpuError::InvalidKernel);
    }

    let wg = kernel.workgroup_size();
    // Each X lane stages one element into each operand tile. The K loop reads only these
    // initialized elements. A multidimensional group would stage the same X index twice.
    let [x, y, z] = wg;
    if y != 1
        || z != 1
        || cfg.tile_k > x
        || x > layout_a.size()
        || x > layout_b.size()
    {
        return Err(LowerGpuError::InvalidKernel);
    }
    let swizzle_bits = if let Some(swizzle) = tile_a.swizzle {
        let bits = u32::from(swizzle.bits);
        let base = u32::from(swizzle.base);
        let shift = u32::from(swizzle.shift);
        if bits == 0 || bits >= u32::BITS || base + shift + bits > u32::BITS {
            return Err(LowerGpuError::InvalidKernel);
        }
        Some((shift, ((1u32 << bits) - 1) << base))
    } else {
        None
    };
    let mut m = LinearGuard::new(AirGpuModule::new(), |module: AirGpuModule| module.drop_with(alloc));
    let root = m.create_region(
        RegionKind::FuncRoot,
        &[
            (
                AirGpuTy::Ptr { elem: ScalarTy::F32, space: AddrSpace::Global },
                Uniformity::Uniform,
                EffectMask::PURE,
            ),
            (
                AirGpuTy::Ptr { elem: ScalarTy::F32, space: AddrSpace::Global },
                Uniformity::Uniform,
                EffectMask::PURE,
            ),
            (
                AirGpuTy::Ptr { elem: ScalarTy::F32, space: AddrSpace::Global },
                Uniformity::Uniform,
                EffectMask::PURE,
            ),
            (
                AirGpuTy::Ptr { elem: ScalarTy::F32, space: AddrSpace::Constant },
                Uniformity::Uniform,
                EffectMask::PURE,
            ),
            (
                AirGpuTy::Ptr { elem: ScalarTy::F32, space: AddrSpace::Shared },
                Uniformity::Uniform,
                EffectMask::PURE,
            ),
            (
                AirGpuTy::Ptr { elem: ScalarTy::F32, space: AddrSpace::Shared },
                Uniformity::Uniform,
                EffectMask::PURE,
            ),
            (AirGpuTy::State, Uniformity::Uniform, EffectMask::PURE),
        ],
    );
    let [p_a, p_b, p_c, p_dims, sh_a, sh_b, s0] = air_values::<7>(m.region_params(root))?;
    m.shared_tiles.try_extend_from_slice(&[(sh_a, tile_a), (sh_b, tile_b)])
        .map_err(|error| LowerGpuError::Safety(GpuAirVerifyError::ScratchAllocation(error)))?;

    // Both verified operand layouts are dense row-major with the same swizzle. The root
    // annotations size their allocations, and indexed loads/stores take physical offsets.
    let swizzle = if let Some((shift, mask)) = swizzle_bits {
        let [shift_node, mask_node] = [shift, mask].map(|value| {
            m.push_node(
                NodeKind::ConstU32(value),
                EffectMask::PURE,
                Uniformity::Uniform,
                NumericPolicy::STRICT,
                &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
            )
        });
        let [shift] = air_values::<1>(m.node_outputs(shift_node))?;
        let [mask] = air_values::<1>(m.node_outputs(mask_node))?;
        Some((SharedSwizzleOperands { shift, mask }, [shift_node, mask_node]))
    } else {
        None
    };

    let gid_n = m.push_node(
        NodeKind::GpuThreadId { axis: 0 },
        EffectMask::PURE,
        Uniformity::Divergent,
        NumericPolicy::STRICT,
        &[(AirGpuTy::U32, Uniformity::Divergent, EffectMask::PURE)],
    );
    let [gx] = air_values::<1>(m.node_outputs(gid_n))?;

    let lid_n = m.push_node(
        NodeKind::GpuBuiltin { kind: GpuBuiltinKind::LocalId, axis: 0 },
        EffectMask::PURE,
        Uniformity::Divergent,
        NumericPolicy::STRICT,
        &[(AirGpuTy::U32, Uniformity::Divergent, EffectMask::PURE)],
    );
    let [lx] = air_values::<1>(m.node_outputs(lid_n))?;
    let (staged_index, stage_swizzle_nodes) = match swizzle {
        Some((swizzle, _)) => {
            let (index, nodes) = swizzle.emit_index(&mut m, lx, Uniformity::Divergent)?;
            (index, Some(nodes))
        }
        None => (lx, None),
    };

    let c0_n = m.push_node(
        NodeKind::ConstU32(0),
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let [c0] = air_values::<1>(m.node_outputs(c0_n))?;

    let c1_n = m.push_node(
        NodeKind::ConstU32(1),
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let [c1] = air_values::<1>(m.node_outputs(c1_n))?;

    let ck_n = m.push_node(
        NodeKind::ConstU32(cfg.tile_k),
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let [k_bound] = air_values::<1>(m.node_outputs(ck_n))?;

    let czf_n = m.push_node(
        NodeKind::ConstF32(0.0_f32.to_bits()),
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(AirGpuTy::F32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let [zero_f] = air_values::<1>(m.node_outputs(czf_n))?;

    let ld_scale = m.push_node(
        NodeKind::Load { buf: p_dims, idx: c0, state: s0 },
        EffectMask::READ_MEM,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[
            (AirGpuTy::F32, Uniformity::Uniform, EffectMask::PURE),
            (AirGpuTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
        ],
    );
    let [scale, s1] = air_values::<2>(m.node_outputs(ld_scale))?;

    let ld_a = m.push_node(
        NodeKind::Load { buf: p_a, idx: gx, state: s1 },
        EffectMask::READ_MEM,
        Uniformity::Divergent,
        NumericPolicy::STRICT,
        &[
            (AirGpuTy::F32, Uniformity::Divergent, EffectMask::PURE),
            (AirGpuTy::State, Uniformity::Divergent, EffectMask::READ_MEM),
        ],
    );
    let [a_tile, s2] = air_values::<2>(m.node_outputs(ld_a))?;

    let ld_b = m.push_node(
        NodeKind::Load { buf: p_b, idx: gx, state: s2 },
        EffectMask::READ_MEM,
        Uniformity::Divergent,
        NumericPolicy::STRICT,
        &[
            (AirGpuTy::F32, Uniformity::Divergent, EffectMask::PURE),
            (AirGpuTy::State, Uniformity::Divergent, EffectMask::READ_MEM),
        ],
    );
    let [b_tile, s3] = air_values::<2>(m.node_outputs(ld_b))?;

    let st_sh_a = m.push_node(
        NodeKind::Store { buf: sh_a, idx: staged_index, val: a_tile, state: s3 },
        EffectMask::WRITE_MEM,
        Uniformity::Divergent,
        NumericPolicy::STRICT,
        &[(AirGpuTy::State, Uniformity::Divergent, EffectMask::WRITE_MEM)],
    );
    let [s4] = air_values::<1>(m.node_outputs(st_sh_a))?;

    let st_sh_b = m.push_node(
        NodeKind::Store { buf: sh_b, idx: staged_index, val: b_tile, state: s4 },
        EffectMask::WRITE_MEM,
        Uniformity::Divergent,
        NumericPolicy::STRICT,
        &[(AirGpuTy::State, Uniformity::Divergent, EffectMask::WRITE_MEM)],
    );
    let [s5] = air_values::<1>(m.node_outputs(st_sh_b))?;

    // Uniform workgroup barrier separating global->SRAM tile staging from K-loop reads.
    let bar1 = m.push_node(
        NodeKind::Barrier { state: s5, scope: BarrierScope::Workgroup },
        EffectMask::BARRIER,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(AirGpuTy::State, Uniformity::Uniform, EffectMask::BARRIER)],
    );
    let [s6] = air_values::<1>(m.node_outputs(bar1))?;

    // Statically bounded structured K-loop (`0..tile_k`): 0% loop-fuel overhead.
    let for_body = m.create_region(
        RegionKind::ForBody,
        &[
            (AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE),
            (AirGpuTy::F32, Uniformity::Divergent, EffectMask::PURE),
            (AirGpuTy::State, Uniformity::Uniform, EffectMask::PURE),
        ],
    );
    let [k_iv, acc_in, loop_s0] = air_values::<3>(m.region_params(for_body))?;
    let (read_index, read_swizzle_nodes) = match swizzle {
        Some((swizzle, _)) => {
            let (index, nodes) = swizzle.emit_index(&mut m, k_iv, Uniformity::Uniform)?;
            (index, Some(nodes))
        }
        None => (k_iv, None),
    };

    let ld_ka = m.push_node(
        NodeKind::Load { buf: sh_a, idx: read_index, state: loop_s0 },
        EffectMask::READ_MEM,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[
            (AirGpuTy::F32, Uniformity::Uniform, EffectMask::PURE),
            (AirGpuTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
        ],
    );
    let [va, loop_s1] = air_values::<2>(m.node_outputs(ld_ka))?;

    let ld_kb = m.push_node(
        NodeKind::Load { buf: sh_b, idx: read_index, state: loop_s1 },
        EffectMask::READ_MEM,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[
            (AirGpuTy::F32, Uniformity::Uniform, EffectMask::PURE),
            (AirGpuTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
        ],
    );
    let [vb, loop_s2] = air_values::<2>(m.node_outputs(ld_kb))?;

    let prod_n = m.push_node(
        NodeKind::Binary { op: BinaryOp::Mul, lhs: va, rhs: vb },
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(AirGpuTy::F32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let [prod] = air_values::<1>(m.node_outputs(prod_n))?;

    let acc_next_n = m.push_node(
        NodeKind::Binary { op: BinaryOp::Add, lhs: acc_in, rhs: prod },
        EffectMask::PURE,
        Uniformity::Divergent,
        NumericPolicy::STRICT,
        &[(AirGpuTy::F32, Uniformity::Divergent, EffectMask::PURE)],
    );
    let [acc_next] = air_values::<1>(m.node_outputs(acc_next_n))?;

    let mut body_nodes = FixedVec::<NodeId, 7>::new();
    let Ok(()) = body_nodes
        .try_extend(read_swizzle_nodes.into_iter().flatten().chain([ld_ka, ld_kb, prod_n, acc_next_n]))
    else {
        return Err(LowerGpuError::InvalidKernel);
    };
    m.seal_region(for_body, body_nodes.as_slice(), &[acc_next, loop_s2]);
    // Failed pool appends leave invalid ranges, which the AIR readers expose as empty slices.
    if m.region_nodes(for_body).len() != body_nodes.len() || m.region_results(for_body).len() != 2 {
        return Err(LowerGpuError::Safety(GpuAirVerifyError::InvalidTypeOrTable {
            what: "incomplete GPU AIR loop body",
        }));
    }

    let for_inits = m.push_val_list(&[zero_f, s6]);
    if m.val_slice(for_inits).len() != 2 {
        return Err(LowerGpuError::Safety(GpuAirVerifyError::InvalidTypeOrTable {
            what: "missing GPU AIR loop initial values",
        }));
    }
    let for_n = m.push_node(
        NodeKind::For {
            start: c0,
            end: k_bound,
            step: c1,
            init_vals: for_inits,
            body_region: for_body,
            unroll_hint: 0,
        },
        EffectMask::READ_MEM,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[
            (AirGpuTy::F32, Uniformity::Divergent, EffectMask::PURE),
            (AirGpuTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
        ],
    );
    let [final_acc, s7] = air_values::<2>(m.node_outputs(for_n))?;

    let bar2 = m.push_node(
        NodeKind::Barrier { state: s7, scope: BarrierScope::Workgroup },
        EffectMask::BARRIER,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(AirGpuTy::State, Uniformity::Uniform, EffectMask::BARRIER)],
    );
    let [s8] = air_values::<1>(m.node_outputs(bar2))?;

    let scaled_n = m.push_node(
        NodeKind::Binary { op: BinaryOp::Mul, lhs: final_acc, rhs: scale },
        EffectMask::PURE,
        Uniformity::Divergent,
        NumericPolicy::STRICT,
        &[(AirGpuTy::F32, Uniformity::Divergent, EffectMask::PURE)],
    );
    let [scaled] = air_values::<1>(m.node_outputs(scaled_n))?;

    let st_c = m.push_node(
        NodeKind::Store { buf: p_c, idx: gx, val: scaled, state: s8 },
        EffectMask::WRITE_MEM,
        Uniformity::Divergent,
        NumericPolicy::STRICT,
        &[(AirGpuTy::State, Uniformity::Divergent, EffectMask::WRITE_MEM)],
    );
    let [s9] = air_values::<1>(m.node_outputs(st_c))?;

    let mut root_nodes = FixedVec::<NodeId, 21>::new();
    let Ok(()) = root_nodes
        .try_extend(
            [gid_n, lid_n]
                .into_iter()
                .chain(swizzle.into_iter().flat_map(|(_, nodes)| nodes))
                .chain(stage_swizzle_nodes.into_iter().flatten())
                .chain([
                    c0_n, c1_n, ck_n, czf_n, ld_scale, ld_a, ld_b, st_sh_a, st_sh_b, bar1, for_n,
                    bar2, scaled_n, st_c,
                ]),
        )
    else {
        return Err(LowerGpuError::InvalidKernel);
    };
    m.seal_region(root, root_nodes.as_slice(), &[s9]);
    if m.region_nodes(root).len() != root_nodes.len() || m.region_results(root).len() != 1 {
        return Err(LowerGpuError::Safety(GpuAirVerifyError::InvalidTypeOrTable {
            what: "incomplete GPU AIR root region",
        }));
    }
    let entry = m.push_func(entry_name, root, true, wg);
    if m.funcs.as_slice().get(entry).map(|func| m.func_name(func)) != Some(entry_name) {
        return Err(LowerGpuError::Safety(GpuAirVerifyError::InvalidTypeOrTable {
            what: "missing GPU AIR function or entry name",
        }));
    }
    Ok(LinearGuard::dismiss(m))
}

/// Lowers `kernel` directly to structured GPU AIR, verifies GPU safety once via
/// `blaze_gpu_emit::verify_safe_gpu_air` (Rule 74), and emits verified Metal 4 / MSL, WGSL,
/// structurally validated SPIR-V 1.6, and/or NVIDIA PTX 8.7 (`sm_90a`) carrying a real
/// deterministic BLAKE3 [`AirGpuSafetyCert`].
/// Backends that cannot preserve the explicit CuTe storage annotation return an emission error.
pub fn compile_bound_kernel_verified(
    kernel: &BoundKernel,
    entry_name: &'static str,
    target_backend: GpuBackendTarget,
) -> Result<CompiledGpuKernel, LowerGpuError> using alloc: Alloc<'_> {
    let module = LinearGuard::new(
        lower_bound_kernel_to_gpu_air(kernel, entry_name)?,
        |m: AirGpuModule| m.drop_with(alloc),
    );
    let verified = verify_module(&module).map_err(LowerGpuError::Safety)?;

    let policy = GpuSafetyPolicy {
        max_shared_bytes: kernel.target().shared_mem_bytes,
        ..GpuSafetyPolicy::default()
    };
    let safe =
        verify_safe_gpu_air(&module, &verified, 0, policy).map_err(LowerGpuError::Safety)?;
    let safety_cert = *safe.cert();
    let wg @ [x, y, z] = kernel.workgroup_size();
    let emit_opts = GpuEmitOpts::new()
        .with_entry_name(entry_name)
        .with_workgroup_size(x, y, z)
        .with_loop_fuel(safe.cert().loop_fuel)
        .with_msl_version(MslTargetVersion::V4_1);

    let want_msl = matches!(target_backend, GpuBackendTarget::Msl41 | GpuBackendTarget::All);
    let want_wgsl = matches!(target_backend, GpuBackendTarget::Wgsl | GpuBackendTarget::All);
    let want_spirv = matches!(target_backend, GpuBackendTarget::Spirv16 | GpuBackendTarget::All);
    let want_ptx = matches!(target_backend, GpuBackendTarget::Ptx | GpuBackendTarget::All);

    if want_ptx && safe.cert().loop_fuel.is_some() {
        return Err(LowerGpuError::Emit(blaze_gpu_emit::LowerGpuError::UnsupportedOperation {
            what: "PTX: certified loop fuel instrumentation is unsupported",
        }));
    }

    let msl = if want_msl {
        Some(
            emit_msl(&module, safe.verified(), safe.func_idx(), emit_opts)
                .map_err(LowerGpuError::Emit)?,
        )
    } else {
        None
    };
    let msl_guard = LinearGuard::new(msl, |opt: Option<String>| {
        if let Some(s) = opt {
            s.drop_with(alloc);
        }
    });

    let wgsl = if want_wgsl {
        Some(
            emit_wgsl(&module, safe.verified(), safe.func_idx(), emit_opts)
                .map_err(LowerGpuError::Emit)?,
        )
    } else {
        None
    };
    let wgsl_guard = LinearGuard::new(wgsl, |opt: Option<String>| {
        if let Some(s) = opt {
            s.drop_with(alloc);
        }
    });

    let (spirv, spirv_stats) = if want_spirv {
        let spv = emit_spirv(&module, safe.verified(), safe.func_idx(), emit_opts)
            .map_err(LowerGpuError::Emit)?;
        let spv_guard = LinearGuard::new(spv, |m: SpirvModule| m.drop_with(alloc));
        let stats =
            validate_spirv(spv_guard.as_words()).map_err(LowerGpuError::SpirvValidation)?;
        (Some(LinearGuard::dismiss(spv_guard)), Some(stats))
    } else {
        (None, None)
    };
    let spv_guard = LinearGuard::new(spirv, |opt: Option<SpirvModule>| {
        if let Some(m) = opt {
            m.drop_with(alloc);
        }
    });

    let ptx = if want_ptx {
        Some(
            emit_ptx(
                &module,
                safe.verified(),
                safe.func_idx(),
                PtxEmitOpts::new()
                    .with_entry_name(entry_name)
                    .with_target(PtxTarget::Sm90a)
                    .with_workgroup_size(x, y, z),
            )
            .map_err(LowerGpuError::Emit)?,
        )
    } else {
        None
    };

    let msl = LinearGuard::dismiss(msl_guard);
    let wgsl = LinearGuard::dismiss(wgsl_guard);
    let spirv = LinearGuard::dismiss(spv_guard);
    drop(module);

    Ok(CompiledGpuKernel {
        entry_name,
        workgroup_size: wg,
        safety_cert,
        msl,
        wgsl,
        spirv,
        spirv_stats,
        ptx,
    })
}
