//! Live `blaze-cir` → `blaze-hlir` production lowering bridge.
//!
//! Implements [`blaze_hlir::CirGraphSource`] directly for [`ComputeGraph`] so `blaze-cir`
//! operates as a front-end compute view into Blaze's unified RVSDG [`blaze_hlir::HlirModule`],
//! sharing `blaze-hlir`'s combinator fusion, verified CPU LIR lowering, and direct structured
//! MSL/WGSL emitters with zero duplicate backends.

use core::alloc::Allocator;

use blaze_hlir::{
    CirBridgeError, CirElemOp, CirGraphSource, CirMonoidOp, CirNodeDesc, CirNumericPolicy,
    CirOpDesc, CirScalarTy, CirShape, FuseError, FusionStats, GpuEmitOpts, HlirModule,
    LowerGpuError, LowerLirError, PtxEmitOpts, SpirvModule, SpirvStats, SpirvValidationError,
    VerifiedHlir, emit_msl, emit_ptx, emit_spirv, emit_wgsl, fuse_module, lower_cir_to_hlir,
    lower_func_to_lir, validate_spirv,
};
use blaze_lir::func::Func;
use blaze_own::{BrandedAlloc, DropWith, UnmanagedString};

use crate::ir::{ComputeGraph, ComputeOp, ElemOp, MonoidOp, NodeId, ScalarTy};

/// Typed error returned by the live `blaze-cir` → `blaze-hlir` lowering pipeline.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CirHlirError {
    Bridge(CirBridgeError),
    Fuse(FuseError),
    Lir(LowerLirError),
    Gpu(LowerGpuError),
    SpirvValidation(SpirvValidationError),
}

impl CirHlirError {
    /// Static human-readable description of this error variant without `core::fmt`.
    #[inline]
    pub const fn describe(&self) -> &'static str {
        match *self {
            Self::Bridge(_) => "cir-to-hlir bridge error",
            Self::Fuse(_) => "hlir fusion error",
            Self::Lir(_) => "hlir-to-lir lowering error",
            Self::Gpu(_) => "hlir GPU emission error",
            Self::SpirvValidation(_) => "SPIR-V validation error",
        }
    }
}

#[cfg(test)]
impl core::fmt::Debug for CirHlirError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.describe())
    }
}

fn map_scalar(ty: ScalarTy) -> Option<CirScalarTy> {
    Some(match ty {
        ScalarTy::F32 => CirScalarTy::F32,
        ScalarTy::F64 => CirScalarTy::F64,
        ScalarTy::I32 => CirScalarTy::I32,
        ScalarTy::U32 => CirScalarTy::U32,
        ScalarTy::Bool => CirScalarTy::Bool,
        ScalarTy::F16 | ScalarTy::Bf16 | ScalarTy::Fp8 => CirScalarTy::F32,
    })
}

fn map_elem_op(op: ElemOp) -> Option<CirElemOp> {
    Some(match op {
        ElemOp::Add => CirElemOp::Add,
        ElemOp::Sub => CirElemOp::Sub,
        ElemOp::Mul => CirElemOp::Mul,
        ElemOp::Scale(bits) => CirElemOp::Scale(bits),
        ElemOp::Exp => CirElemOp::Exp,
        ElemOp::Cast => CirElemOp::Cast,
        ElemOp::NegInfMask => return None,
    })
}

fn map_monoid(op: MonoidOp) -> CirMonoidOp {
    match op {
        MonoidOp::Add => CirMonoidOp::Add,
        MonoidOp::Mul => CirMonoidOp::Mul,
        MonoidOp::Min => CirMonoidOp::Min,
        MonoidOp::Max => CirMonoidOp::Max,
    }
}

impl CirGraphSource for ComputeGraph<'_> {
    fn cir_node_count(&self) -> usize {
        self.nodes().len()
    }

    fn cir_node(&self, idx: usize) -> Option<CirNodeDesc> {
        let Ok(raw_id) = u32::try_from(idx) else {
            return None;
        };
        let node_id = NodeId(raw_id);
        let node = self.node(node_id)?;
        let dead = self.is_dead(node_id);
        let op = match node.op {
            ComputeOp::Input { slot, .. } => CirOpDesc::Input { slot },
            ComputeOp::Map { inputs, arity, kind, .. } => CirOpDesc::Map {
                inputs: [inputs[0].0, inputs[1].0],
                arity,
                op: map_elem_op(kind)?,
            },
            ComputeOp::Reduce { input, op, axis } => {
                CirOpDesc::Reduce { input: input.0, op: map_monoid(op), axis }
            }
            ComputeOp::FusedMapReduce { input, map_op, reduce_op, axis } => {
                CirOpDesc::FusedMapReduce {
                    input: input.0,
                    map_op: map_elem_op(map_op)?,
                    reduce_op: map_monoid(reduce_op),
                    axis,
                }
            }
            ComputeOp::MatMul { lhs, rhs, m, n, k, transpose_rhs } => {
                CirOpDesc::MatMul { lhs: lhs.0, rhs: rhs.0, m, n, k, transpose_rhs }
            }
            ComputeOp::Softmax { .. }
            | ComputeOp::FusedFlashAttention { .. }
            | ComputeOp::Worklist { .. }
            | ComputeOp::Fft2d { .. }
            | ComputeOp::Stencil2d { .. }
            | ComputeOp::FusedMapStencil { .. } => return None,
        };
        Some(CirNodeDesc {
            op,
            shape: CirShape { dims: node.shape.dims, rank: node.shape.rank },
            ty: map_scalar(node.ty)?,
            policy: CirNumericPolicy {
                reassociate: node.policy.reassociate,
                contract_fma: node.policy.contract_fma,
                fast_exp_ulp: node.policy.fast_exp_ulp,
                deterministic: node.policy.deterministic,
            },
            dead,
        })
    }

    fn cir_primary_output(&self) -> Option<u32> {
        self.outputs().first().map(|id| id.0)
    }
}

/// Lowers `graph` directly into a verified RVSDG [`HlirModule`].
pub fn lower_graph_to_hlir<'id, A: Allocator>(
    graph: &ComputeGraph<'_>,
    name: &str,
    is_gpu_kernel: bool,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(HlirModule<'id>, VerifiedHlir), CirHlirError> {
    lower_cir_to_hlir(graph, name, is_gpu_kernel, alloc).map_err(CirHlirError::Bridge)
}

/// Lowers `graph` through `blaze-hlir` RVSDG + tree-level combinator fusion into a verified CPU
/// [`blaze_lir::Func`], returning `(func, fusion_stats)`.
pub fn lower_graph_via_hlir_to_lir<'id, A: Allocator, B: Allocator + Copy>(
    graph: &ComputeGraph<'_>,
    name: &str,
    branded: &BrandedAlloc<'id, A>,
    lir_alloc: B,
) -> Result<(Func<B>, FusionStats), CirHlirError> {
    let (hlir, ver) = lower_graph_to_hlir(graph, name, false, branded)?;
    let fused_res = fuse_module(&hlir, &ver, branded).map_err(CirHlirError::Fuse);
    hlir.drop_with(branded);
    let (fused, fused_ver, stats) = fused_res?;
    let func_res =
        lower_func_to_lir(&fused, &fused_ver, 0, branded, lir_alloc).map_err(CirHlirError::Lir);
    fused.drop_with(branded);
    let func = func_res?;
    Ok((func, stats))
}

/// Emits structured MSL directly from `graph` via `blaze-hlir` RVSDG + combinator fusion (zero Relooper).
pub fn emit_cir_msl_via_hlir<'id, A: Allocator>(
    graph: &ComputeGraph<'_>,
    name: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(UnmanagedString<'id>, FusionStats), CirHlirError> {
    let (hlir, ver) = lower_graph_to_hlir(graph, name, true, alloc)?;
    let fused_res = fuse_module(&hlir, &ver, alloc).map_err(CirHlirError::Fuse);
    hlir.drop_with(alloc);
    let (fused, fused_ver, stats) = fused_res?;
    let msl_res = emit_msl(&fused, &fused_ver, 0, GpuEmitOpts::new().with_entry_name(name), alloc)
        .map_err(CirHlirError::Gpu);
    fused.drop_with(alloc);
    let msl = msl_res?;
    Ok((msl, stats))
}

/// Emits structured WGSL directly from `graph` via `blaze-hlir` RVSDG + combinator fusion (zero Relooper).
pub fn emit_cir_wgsl_via_hlir<'id, A: Allocator>(
    graph: &ComputeGraph<'_>,
    name: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(UnmanagedString<'id>, FusionStats), CirHlirError> {
    let (hlir, ver) = lower_graph_to_hlir(graph, name, true, alloc)?;
    let fused_res = fuse_module(&hlir, &ver, alloc).map_err(CirHlirError::Fuse);
    hlir.drop_with(alloc);
    let (fused, fused_ver, stats) = fused_res?;
    let wgsl_res =
        emit_wgsl(&fused, &fused_ver, 0, GpuEmitOpts::new().with_entry_name(name), alloc)
            .map_err(CirHlirError::Gpu);
    fused.drop_with(alloc);
    let wgsl = wgsl_res?;
    Ok((wgsl, stats))
}

/// Emits and validates a SPIR-V 1.6 binary directly from `graph` via `blaze-hlir` RVSDG +
/// combinator fusion (zero Relooper).
pub fn emit_cir_spirv_via_hlir<'id, A: Allocator>(
    graph: &ComputeGraph<'_>,
    name: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(SpirvModule<'id>, SpirvStats, FusionStats), CirHlirError> {
    let (hlir, ver) = lower_graph_to_hlir(graph, name, true, alloc)?;
    let fused_res = fuse_module(&hlir, &ver, alloc).map_err(CirHlirError::Fuse);
    hlir.drop_with(alloc);
    let (fused, fused_ver, stats) = fused_res?;
    let spv_res =
        emit_spirv(&fused, &fused_ver, 0, GpuEmitOpts::new().with_entry_name(name), alloc)
            .map_err(CirHlirError::Gpu);
    fused.drop_with(alloc);
    let spv = spv_res?;
    match validate_spirv(spv.as_words(), alloc) {
        Ok(spv_stats) => Ok((spv, spv_stats, stats)),
        Err(e) => {
            spv.drop_with(alloc);
            Err(CirHlirError::SpirvValidation(e))
        }
    }
}

/// Emits NVIDIA PTX 8.4 / 8.7 directly from `graph` via `blaze-hlir` RVSDG + combinator fusion
/// (zero Relooper).
pub fn emit_cir_ptx_via_hlir<'id, A: Allocator>(
    graph: &ComputeGraph<'_>,
    name: &str,
    opts: PtxEmitOpts<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(UnmanagedString<'id>, FusionStats), CirHlirError> {
    let (hlir, ver) = lower_graph_to_hlir(graph, name, true, alloc)?;
    let fused_res = fuse_module(&hlir, &ver, alloc).map_err(CirHlirError::Fuse);
    hlir.drop_with(alloc);
    let (fused, fused_ver, stats) = fused_res?;
    let effective_opts = if opts.entry_name.is_some() { opts } else { opts.with_entry_name(name) };
    let ptx_res = emit_ptx(&fused, &fused_ver, 0, effective_opts, alloc).map_err(CirHlirError::Gpu);
    fused.drop_with(alloc);
    let ptx = ptx_res?;
    Ok((ptx, stats))
}
