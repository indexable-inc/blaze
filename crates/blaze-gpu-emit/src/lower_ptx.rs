//! Direct **NVIDIA PTX 8.4 / 8.7** emitter over verified RVSDG [`AirGpuModule`] — **ZERO Relooper**.
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, zero stored allocators:
//! - Emits `.version 8.4` (Ampere `sm_80`, Ada `sm_89`) or `.version 8.7` (Hopper `sm_90a`,
//!   Blackwell `sm_100a`) and `.address_size 64`.
//! - Exact IEEE-754 hex float literals (`0fXXXXXXXX`) with zero decimal rounding loss.
//! - [`NumericPolicy`]-aware floating-point lowering: contracts `a * b + c` into `fma.rn.f32`
//!   when `policy.contract_fma` is `true`, and preserves strictly separate `mul.rn.f32` +
//!   `add.rn.f32` when `policy.contract_fma` is `false`.
//! - Direct structured RVSDG lowering for [`NodeKind::If`], [`NodeKind::Switch`],
//!   [`NodeKind::For`], [`NodeKind::While`], and [`NodeKind::FusedPipeline`], plus `bar.sync 0`,
//!   `%ctaid`/`%ntid`/`%tid`/`%nctaid`, `ld.global`/`st.global`, and `ld.shared`/`st.shared`.

use core::alloc::Allocator;

use blaze_own::{BrandedAlloc, LinearGuard, UnmanagedString, UnmanagedVec};

use crate::lower_gpu::LowerGpuError;
use crate::numeric::{u64_low_u8, usize_to_u32_sat};
use crate::verify::{MAX_REGION_DEPTH, VerifiedGpuAir};
use blaze_air::gpu::{
    AddrSpace, AirGpuModule, AirGpuTy, BarrierScope, BinaryOp, FusedSink, FusedStage,
    GpuBuiltinKind, MonoidOp, NodeId, NodeKind, NumericPolicy, RangeU32, RegionId, ScalarTy,
    UnaryOp, ValDef, ValId,
};

/// IEEE-754 `f32` bits of `log2(e) = 1.44269504...` for `exp(x) = ex2(x * log2(e))`.
const LOG2_E_F32_BITS: u32 = 0x3FB8_AA3B;

/// Target NVIDIA GPU SM architecture for direct PTX emission.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub enum PtxTarget {
    /// NVIDIA Ampere (`sm_80`, PTX 8.4).
    #[default]
    Sm80,
    /// NVIDIA Ada Lovelace (`sm_89`, PTX 8.4).
    Sm89,
    /// NVIDIA Hopper (`sm_90a`, PTX 8.7).
    Sm90a,
    /// NVIDIA Blackwell (`sm_100a`, PTX 8.7).
    Sm100a,
}

impl PtxTarget {
    /// PTX ISA version string emitted in `.version <ver>`.
    #[inline]
    pub const fn ptx_version(self) -> &'static str {
        match self {
            Self::Sm80 | Self::Sm89 => "8.4",
            Self::Sm90a | Self::Sm100a => "8.7",
        }
    }

    /// Target architecture string emitted in `.target <arch>`.
    #[inline]
    pub const fn sm_arch(self) -> &'static str {
        match self {
            Self::Sm80 => "sm_80",
            Self::Sm89 => "sm_89",
            Self::Sm90a => "sm_90a",
            Self::Sm100a => "sm_100a",
        }
    }

    /// Returns `true` if this target supports Hopper-class warp-group MMA (`wgmma`).
    #[inline]
    pub const fn supports_wgmma(self) -> bool {
        matches!(self, Self::Sm90a | Self::Sm100a)
    }

    /// Returns `true` if this target supports Blackwell 5th-gen `tcgen05` MMA.
    #[inline]
    pub const fn supports_tcgen05(self) -> bool {
        matches!(self, Self::Sm100a)
    }
}

/// Options controlling direct PTX 8.4 / 8.7 emission.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PtxEmitOpts<'a> {
    /// Entry-point kernel name override (if `None`, uses the GPU AIR function's own name).
    pub entry_name: Option<&'a str>,
    /// Target NVIDIA GPU architecture (`sm_80` .. `sm_100a`).
    pub target: PtxTarget,
    /// Launch CTA dimensions `[x, y, z]` emitted via `.reqntid` when not overridden by kernel metadata.
    pub workgroup_size: [u32; 3],
}

impl<'a> PtxEmitOpts<'a> {
    pub const fn new() -> Self {
        Self { entry_name: None, target: PtxTarget::Sm80, workgroup_size: [64, 1, 1] }
    }

    pub const fn with_entry_name(mut self, name: &'a str) -> Self {
        self.entry_name = Some(name);
        self
    }

    pub const fn with_target(mut self, target: PtxTarget) -> Self {
        self.target = target;
        self
    }

    pub const fn with_workgroup_size(mut self, x: u32, y: u32, z: u32) -> Self {
        self.workgroup_size = [x, y, z];
        self
    }
}

impl Default for PtxEmitOpts<'_> {
    fn default() -> Self {
        Self::new()
    }
}

fn check_ptx_type(ty: AirGpuTy) -> Result<(), LowerGpuError> {
    match ty {
        AirGpuTy::Unit | AirGpuTy::State => Ok(()),
        AirGpuTy::Ptr { elem: ScalarTy::Bool, .. } => Err(LowerGpuError::UnsupportedType {
            ty: ScalarTy::Bool,
            target: "PTX buffer element",
        }),
        AirGpuTy::Scalar(elem)
        | AirGpuTy::Ptr { elem, .. }
        | AirGpuTy::Stream { elem, .. }
        | AirGpuTy::Tile { elem, .. } => ptx_reg_ty(elem).map(|_| ()),
        AirGpuTy::ZippedStream { lhs, rhs, .. } => {
            ptx_reg_ty(lhs)?;
            ptx_reg_ty(rhs)?;
            Ok(())
        }
        AirGpuTy::VecN { .. } | AirGpuTy::Tensor { .. } | AirGpuTy::Tuple { .. } => {
            Err(LowerGpuError::UnsupportedOperation {
                what: "PTX: vector, tensor, and tuple values require target-specific lowering",
            })
        }
    }
}

#[derive(Clone, Copy)]
enum PtxFinish {
    FuncRoot,
    IfThen {
        else_region: RegionId,
        label_id: u32,
        inputs: RangeU32,
        node_outputs: RangeU32,
    },
    IfElse {
        label_id: u32,
        node_outputs: RangeU32,
    },
    SwitchArm {
        arms: RangeU32,
        next_arm: usize,
        default_region: RegionId,
        label_id: u32,
        inputs: RangeU32,
        node_outputs: RangeU32,
    },
    SwitchDefault {
        label_id: u32,
        node_outputs: RangeU32,
    },
    ForBody {
        label_id: u32,
        iv_val: ValId,
        iv_scalar: ScalarTy,
        step_val: ValId,
        node_outputs: RangeU32,
    },
    WhileCond {
        body_region: RegionId,
        label_id: u32,
        node_outputs: RangeU32,
    },
    WhileBody {
        label_id: u32,
        node_outputs: RangeU32,
    },
    TileBody,
}

#[derive(Clone, Copy)]
struct PtxFrame {
    region: RegionId,
    next_node: usize,
    finish: PtxFinish,
}

/// Emits valid NVIDIA PTX 8.4 / 8.7 directly from verified RVSDG `module` (zero Relooper).
pub fn emit_ptx<'id, A: Allocator>(
    module: &AirGpuModule<'id>,
    verified: &VerifiedGpuAir,
    func_idx: usize,
    opts: PtxEmitOpts<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedString<'id>, LowerGpuError> {
    if !verified.matches_module(module) {
        return Err(LowerGpuError::ProofMismatch);
    }
    let Some(&func) = module.funcs.as_slice().get(func_idx) else {
        return Err(LowerGpuError::InvalidFuncIndex {
            index: func_idx,
            count: module.func_count(),
        });
    };

    let entry_name = opts.entry_name.unwrap_or_else(|| {
        let n = module.func_name(&func);
        if n.is_empty() { "air_gpu_kernel" } else { n }
    });
    let root = func.root_region;
    let root_params = module.region_params(root);
    let wg = if func.is_gpu_kernel { func.workgroup_size } else { opts.workgroup_size };

    // Collect fused pipeline node IDs for register declarations and check for unfused stream ops.
    let mut fused_nodes = LinearGuard::new(
        UnmanagedVec::new(),
        |v: UnmanagedVec<'id, (NodeId, ScalarTy, Option<ScalarTy>)>| v.free(alloc),
    );
    {
        let mut scan_stack =
            LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, RegionId>| v.free(alloc));
        scan_stack.push(alloc, root);
        while let Some(rid) = scan_stack.pop() {
            for &value in module.region_params(rid).iter().chain(module.region_results(rid)) {
                if let Some(ty) = module.val_ty(value) {
                    check_ptx_type(ty)?;
                }
            }
            for &nid in module.region_nodes(rid) {
                for &value in module.node_outputs(nid) {
                    if let Some(ty) = module.val_ty(value) {
                        check_ptx_type(ty)?;
                    }
                }
                let Some(&kind) = module.node_kinds().get(nid.index()) else { continue };
                match kind {
                    NodeKind::MatMulTile { .. } | NodeKind::AttentionTile { .. } => {
                        return Err(LowerGpuError::UnsupportedOperation {
                            what: "PTX: tensor tile operations require target-specific lowering",
                        });
                    }
                    NodeKind::Tile { cute_tile: Some(_), .. } => {
                        return Err(LowerGpuError::UnsupportedOperation {
                            what: "PTX: CuTe tile storage is unsupported",
                        });
                    }
                    NodeKind::If { then_region, else_region, .. } => {
                        scan_stack.push(alloc, then_region);
                        scan_stack.push(alloc, else_region);
                    }
                    NodeKind::Switch { arms, default_region, .. } => {
                        scan_stack.push(alloc, default_region);
                        for &arm in module.switch_arm_slice(arms) {
                            scan_stack.push(alloc, arm.region);
                        }
                    }
                    NodeKind::For { body_region, .. } | NodeKind::Tile { body_region, .. } => {
                        scan_stack.push(alloc, body_region);
                    }
                    NodeKind::While { cond_region, body_region, .. } => {
                        scan_stack.push(alloc, cond_region);
                        scan_stack.push(alloc, body_region);
                    }
                    NodeKind::FusedPipeline { elem, rhs_buf, stages, .. } => {
                        let rhs_s = rhs_buf.and_then(|rb| match module.val_ty(rb) {
                            Some(AirGpuTy::Ptr { elem: e, .. }) => Some(e),
                            Some(
                                AirGpuTy::Unit
                                | AirGpuTy::Scalar(_)
                                | AirGpuTy::VecN { .. }
                                | AirGpuTy::Tensor { .. }
                                | AirGpuTy::State
                                | AirGpuTy::Tuple { .. }
                                | AirGpuTy::Stream { .. }
                                | AirGpuTy::ZippedStream { .. }
                                | AirGpuTy::Tile { .. },
                            )
                            | None => None,
                        });
                        fused_nodes.push(alloc, (nid, elem, rhs_s));
                        for &st in module.fused_stage_slice(stages) {
                            let r = match st {
                                FusedStage::Map { region }
                                | FusedStage::ZipMap { region }
                                | FusedStage::Filter { region } => region,
                            };
                            scan_stack.push(alloc, r);
                        }
                    }
                    NodeKind::Source { .. }
                    | NodeKind::Map { .. }
                    | NodeKind::Filter { .. }
                    | NodeKind::Zip { .. }
                    | NodeKind::Reduce { .. }
                    | NodeKind::Scan { .. } => {
                        return Err(LowerGpuError::UnfusedStreamNode { node: nid });
                    }
                    NodeKind::ConstI32(_)
                    | NodeKind::ConstU32(_)
                    | NodeKind::ConstI64(_)
                    | NodeKind::ConstF32(_)
                    | NodeKind::ConstBool(_)
                    | NodeKind::Unary { .. }
                    | NodeKind::Binary { .. }
                    | NodeKind::Select { .. }
                    | NodeKind::Load { .. }
                    | NodeKind::Store { .. }
                    | NodeKind::AtomicAddU32 { .. }
                    | NodeKind::AtomicMinU32 { .. }
                    | NodeKind::AtomicAddU64 { .. }
                    | NodeKind::AtomicMinU64 { .. }
                    | NodeKind::AtomicCasU32 { .. }
                    | NodeKind::SoaField { .. }
                    | NodeKind::GpuThreadId { .. }
                    | NodeKind::GpuBuiltin { .. }
                    | NodeKind::Barrier { .. } => {}
                }
            }
        }
    }

    let mut out = LinearGuard::new(UnmanagedString::new(), |s: UnmanagedString<'id>| s.free(alloc));

    // PTX header
    out.push_str(alloc, "// Generated by blaze-gpu-emit from Stage A GPU AIR\n");
    out.push_str(alloc, ".version ");
    out.push_str(alloc, opts.target.ptx_version());
    out.push_str(alloc, "\n.target ");
    out.push_str(alloc, opts.target.sm_arch());
    out.push_str(alloc, "\n.address_size 64\n\n");

    // Kernel signature
    out.push_str(alloc, ".visible .entry ");
    out.push_str(alloc, entry_name);
    out.push_str(alloc, "(\n");
    let mut first_param = true;
    for &p in root_params {
        if module.shared_tile(p).is_some() {
            continue;
        }
        let ptx_ty = match module.val_ty(p) {
            Some(AirGpuTy::Ptr { .. }) => ".u64",
            Some(AirGpuTy::Scalar(s)) => ptx_param_ty(s)?,
            Some(
                AirGpuTy::Unit
                | AirGpuTy::VecN { .. }
                | AirGpuTy::Tensor { .. }
                | AirGpuTy::State
                | AirGpuTy::Tuple { .. }
                | AirGpuTy::Stream { .. }
                | AirGpuTy::ZippedStream { .. }
                | AirGpuTy::Tile { .. },
            )
            | None => continue,
        };
        if !first_param {
            out.push_str(alloc, ",\n");
        }
        first_param = false;
        out.push_str(alloc, "    .param ");
        out.push_str(alloc, ptx_ty);
        out.push_str(alloc, " p_v");
        push_u32(&mut out, alloc, p.0);
    }
    out.push_str(alloc, "\n)\n.reqntid ");
    push_u32(&mut out, alloc, wg[0].max(1));
    out.push_str(alloc, ", ");
    push_u32(&mut out, alloc, wg[1].max(1));
    out.push_str(alloc, ", ");
    push_u32(&mut out, alloc, wg[2].max(1));
    out.push_str(alloc, "\n{\n");

    for &p in root_params {
        if let (Some(tile), Some(AirGpuTy::Ptr { elem, .. })) =
            (module.shared_tile(p), module.val_ty(p))
        {
            out.push_str(alloc, "    .shared .align ");
            push_u32(&mut out, alloc, elem.byte_width());
            out.push_str(alloc, " .b8 shared_v");
            push_u32(&mut out, alloc, p.0);
            out.push_str(alloc, "[");
            push_u32(&mut out, alloc, tile.shared_bytes);
            out.push_str(alloc, "];\n");
        }
    }

    // Scratch registers
    out.push_str(alloc, "    .reg .pred %p_tmp;\n");
    out.push_str(alloc, "    .reg .u32 %r_cta, %r_ntid, %r_tid, %r_tmp;\n");
    out.push_str(alloc, "    .reg .u64 %rd_idx, %rd_off, %rd_addr;\n");
    out.push_str(alloc, "    .reg .f32 %f_tmp, %f_tmp2;\n");
    out.push_str(alloc, "    .reg .f64 %fd_tmp, %fd_tmp2;\n");

    // Typed register declarations for all value ports in this module.
    for v_idx in 0..module.val_count() {
        let vid = ValId(usize_to_u32_sat(v_idx));
        match module.val_ty(vid) {
            Some(AirGpuTy::Ptr { .. }) => {
                out.push_str(alloc, "    .reg .u64 %v");
                push_u32(&mut out, alloc, vid.0);
                out.push_str(alloc, ";\n");
            }
            Some(AirGpuTy::Scalar(s)) => {
                out.push_str(alloc, "    .reg ");
                out.push_str(alloc, ptx_reg_ty(s)?);
                out.push_str(alloc, " ");
                push_reg(&mut out, alloc, module, vid);
                out.push_str(alloc, ";\n");
            }
            Some(
                AirGpuTy::Unit
                | AirGpuTy::VecN { .. }
                | AirGpuTy::Tensor { .. }
                | AirGpuTy::State
                | AirGpuTy::Tuple { .. }
                | AirGpuTy::Stream { .. }
                | AirGpuTy::ZippedStream { .. }
                | AirGpuTy::Tile { .. },
            )
            | None => {}
        }
    }
    // Registers for fused pipelines.
    for &(nid, elem, rhs_s) in fused_nodes.as_slice() {
        out.push_str(alloc, "    .reg .u32 %f_i");
        push_u32(&mut out, alloc, nid.0);
        out.push_str(alloc, ";\n    .reg ");
        out.push_str(alloc, ptx_reg_ty(elem)?);
        out.push_str(alloc, " %f_cur");
        push_u32(&mut out, alloc, nid.0);
        out.push_str(alloc, ";\n");
        if let Some(rs) = rhs_s {
            out.push_str(alloc, "    .reg ");
            out.push_str(alloc, ptx_reg_ty(rs)?);
            out.push_str(alloc, " %f_rhs");
            push_u32(&mut out, alloc, nid.0);
            out.push_str(alloc, ";\n");
        }
    }
    out.push_str(alloc, "\n");

    // Load entry parameters into registers.
    for &p in root_params {
        if module.shared_tile(p).is_some() {
            out.push_str(alloc, "    mov.u64 %v");
            push_u32(&mut out, alloc, p.0);
            out.push_str(alloc, ", shared_v");
            push_u32(&mut out, alloc, p.0);
            out.push_str(alloc, ";\n");
            continue;
        }
        match module.val_ty(p) {
            Some(AirGpuTy::Ptr { .. }) => {
                out.push_str(alloc, "    ld.param.u64 %v");
                push_u32(&mut out, alloc, p.0);
                out.push_str(alloc, ", [p_v");
                push_u32(&mut out, alloc, p.0);
                out.push_str(alloc, "];\n");
            }
            Some(AirGpuTy::Scalar(ScalarTy::Bool)) => {
                out.push_str(alloc, "    ld.param.u32 %r_tmp, [p_v");
                push_u32(&mut out, alloc, p.0);
                out.push_str(alloc, "];\n    setp.ne.u32 ");
                push_reg(&mut out, alloc, module, p);
                out.push_str(alloc, ", %r_tmp, 0;\n");
            }
            Some(AirGpuTy::Scalar(s)) => {
                out.push_str(alloc, "    ld.param.");
                out.push_str(alloc, ptx_op_ty(s)?);
                out.push_str(alloc, " ");
                push_reg(&mut out, alloc, module, p);
                out.push_str(alloc, ", [p_v");
                push_u32(&mut out, alloc, p.0);
                out.push_str(alloc, "];\n");
            }
            Some(
                AirGpuTy::Unit
                | AirGpuTy::VecN { .. }
                | AirGpuTy::Tensor { .. }
                | AirGpuTy::State
                | AirGpuTy::Tuple { .. }
                | AirGpuTy::Stream { .. }
                | AirGpuTy::ZippedStream { .. }
                | AirGpuTy::Tile { .. },
            )
            | None => {}
        }
    }

    // Iterative RVSDG region emission.
    let mut stack =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, PtxFrame>| v.free(alloc));
    stack.push(alloc, PtxFrame { region: root, next_node: 0, finish: PtxFinish::FuncRoot });
    let mut next_label = 0u32;

    while let Some(top) = stack.as_mut_slice().last_mut() {
        let rid = top.region;
        let nodes = module.region_nodes(rid);

        if let Some(&nid) = nodes.get(top.next_node) {
            top.next_node += 1;
            let Some(&kind) = module.node_kinds().get(nid.index()) else { continue };
            let policy =
                module.node_policies().get(nid.index()).copied().unwrap_or(NumericPolicy::STRICT);
            let outs = module.node_outputs(nid);
            let out_range =
                module.node_output_ranges().get(nid.index()).copied().unwrap_or(RangeU32::EMPTY);

            match kind {
                NodeKind::If { cond, inputs, then_region, else_region } => {
                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_REGION_DEPTH });
                    }
                    let lbl = next_label;
                    next_label += 1;
                    out.push_str(alloc, "    @!");
                    push_reg(&mut out, alloc, module, cond);
                    out.push_str(alloc, " bra L_else_");
                    push_u32(&mut out, alloc, lbl);
                    out.push_str(alloc, ";\n");

                    emit_copy_regs(
                        module,
                        &mut out,
                        module.region_params(then_region),
                        module.val_slice(inputs),
                        alloc,
                    )?;
                    stack.push(
                        alloc,
                        PtxFrame {
                            region: then_region,
                            next_node: 0,
                            finish: PtxFinish::IfThen {
                                else_region,
                                label_id: lbl,
                                inputs,
                                node_outputs: out_range,
                            },
                        },
                    );
                }

                NodeKind::Switch { scrutinee, inputs, arms, default_region } => {
                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_REGION_DEPTH });
                    }
                    let lbl = next_label;
                    next_label += 1;
                    let arm_slice = module.switch_arm_slice(arms);
                    let sc_s = module
                        .val_ty(scrutinee)
                        .and_then(AirGpuTy::scalar)
                        .unwrap_or(ScalarTy::U32);
                    for (i, arm) in arm_slice.iter().enumerate() {
                        out.push_str(alloc, "    setp.eq.");
                        out.push_str(alloc, ptx_op_ty(sc_s)?);
                        out.push_str(alloc, " %p_tmp, ");
                        push_reg(&mut out, alloc, module, scrutinee);
                        out.push_str(alloc, ", ");
                        push_u64(&mut out, alloc, arm.value);
                        out.push_str(alloc, ";\n    @%p_tmp bra L_sw_arm_");
                        push_u32(&mut out, alloc, lbl);
                        out.push(alloc, '_');
                        push_u32(&mut out, alloc, usize_to_u32_sat(i));
                        out.push_str(alloc, ";\n");
                    }
                    out.push_str(alloc, "    bra L_sw_def_");
                    push_u32(&mut out, alloc, lbl);
                    out.push_str(alloc, ";\n");

                    if let Some(&first_arm) = arm_slice.first() {
                        out.push_str(alloc, "L_sw_arm_");
                        push_u32(&mut out, alloc, lbl);
                        out.push_str(alloc, "_0:\n");
                        emit_copy_regs(
                            module,
                            &mut out,
                            module.region_params(first_arm.region),
                            module.val_slice(inputs),
                            alloc,
                        )?;
                        stack.push(
                            alloc,
                            PtxFrame {
                                region: first_arm.region,
                                next_node: 0,
                                finish: PtxFinish::SwitchArm {
                                    arms,
                                    next_arm: 1,
                                    default_region,
                                    label_id: lbl,
                                    inputs,
                                    node_outputs: out_range,
                                },
                            },
                        );
                    } else {
                        out.push_str(alloc, "L_sw_def_");
                        push_u32(&mut out, alloc, lbl);
                        out.push_str(alloc, ":\n");
                        emit_copy_regs(
                            module,
                            &mut out,
                            module.region_params(default_region),
                            module.val_slice(inputs),
                            alloc,
                        )?;
                        stack.push(
                            alloc,
                            PtxFrame {
                                region: default_region,
                                next_node: 0,
                                finish: PtxFinish::SwitchDefault {
                                    label_id: lbl,
                                    node_outputs: out_range,
                                },
                            },
                        );
                    }
                }

                NodeKind::For { start, end, step, init_vals, body_region, .. } => {
                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_REGION_DEPTH });
                    }
                    let lbl = next_label;
                    next_label += 1;
                    let bp = module.region_params(body_region);
                    let iv_val = bp[0];
                    let iv_scalar =
                        module.val_ty(iv_val).and_then(AirGpuTy::scalar).unwrap_or(ScalarTy::U32);

                    emit_copy_regs(module, &mut out, outs, module.val_slice(init_vals), alloc)?;
                    emit_mov(module, &mut out, iv_val, start, alloc)?;

                    out.push_str(alloc, "L_for_hdr_");
                    push_u32(&mut out, alloc, lbl);
                    out.push_str(alloc, ":\n    setp.lt.");
                    out.push_str(alloc, ptx_op_ty(iv_scalar)?);
                    out.push_str(alloc, " %p_tmp, ");
                    push_reg(&mut out, alloc, module, iv_val);
                    out.push_str(alloc, ", ");
                    push_reg(&mut out, alloc, module, end);
                    out.push_str(alloc, ";\n    @!%p_tmp bra L_for_exit_");
                    push_u32(&mut out, alloc, lbl);
                    out.push_str(alloc, ";\n");

                    emit_copy_regs(module, &mut out, &bp[1..], outs, alloc)?;
                    stack.push(
                        alloc,
                        PtxFrame {
                            region: body_region,
                            next_node: 0,
                            finish: PtxFinish::ForBody {
                                label_id: lbl,
                                iv_val,
                                iv_scalar,
                                step_val: step,
                                node_outputs: out_range,
                            },
                        },
                    );
                }

                NodeKind::While { init_vals, cond_region, body_region } => {
                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_REGION_DEPTH });
                    }
                    let lbl = next_label;
                    next_label += 1;
                    emit_copy_regs(module, &mut out, outs, module.val_slice(init_vals), alloc)?;

                    out.push_str(alloc, "L_while_hdr_");
                    push_u32(&mut out, alloc, lbl);
                    out.push_str(alloc, ":\n");
                    emit_copy_regs(
                        module,
                        &mut out,
                        module.region_params(cond_region),
                        outs,
                        alloc,
                    )?;

                    stack.push(
                        alloc,
                        PtxFrame {
                            region: cond_region,
                            next_node: 0,
                            finish: PtxFinish::WhileCond {
                                body_region,
                                label_id: lbl,
                                node_outputs: out_range,
                            },
                        },
                    );
                }

                NodeKind::Tile { body_region, .. } => {
                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_REGION_DEPTH });
                    }
                    stack.push(
                        alloc,
                        PtxFrame { region: body_region, next_node: 0, finish: PtxFinish::TileBody },
                    );
                }

                NodeKind::FusedPipeline {
                    source_buf, rhs_buf, len, elem, stages, sink, ..
                } => {
                    let lbl = next_label;
                    next_label += 1;
                    emit_ptx_fused_pipeline(
                        module, &mut out, nid, lbl, source_buf, rhs_buf, len, elem, stages, sink,
                        policy, outs, alloc,
                    )?;
                }

                NodeKind::Source { .. }
                | NodeKind::Map { .. }
                | NodeKind::Filter { .. }
                | NodeKind::Zip { .. }
                | NodeKind::Reduce { .. }
                | NodeKind::Scan { .. } => {
                    return Err(LowerGpuError::UnfusedStreamNode { node: nid });
                }

                NodeKind::ConstI32(_)
                | NodeKind::ConstU32(_)
                | NodeKind::ConstI64(_)
                | NodeKind::ConstF32(_)
                | NodeKind::ConstBool(_)
                | NodeKind::Unary { .. }
                | NodeKind::Binary { .. }
                | NodeKind::Select { .. }
                | NodeKind::Load { .. }
                | NodeKind::Store { .. }
                | NodeKind::AtomicAddU32 { .. }
                | NodeKind::AtomicMinU32 { .. }
                | NodeKind::AtomicAddU64 { .. }
                | NodeKind::AtomicMinU64 { .. }
                | NodeKind::AtomicCasU32 { .. }
                | NodeKind::SoaField { .. }
                | NodeKind::GpuThreadId { .. }
                | NodeKind::GpuBuiltin { .. }
                | NodeKind::Barrier { .. }
                | NodeKind::MatMulTile { .. }
                | NodeKind::AttentionTile { .. } => {
                    emit_ptx_simple_node(module, &mut out, kind, policy, outs, alloc)?;
                }
            }
        } else {
            let Some(frame) = stack.pop() else {
                break;
            };
            let results = module.region_results(frame.region);
            match frame.finish {
                PtxFinish::FuncRoot => {
                    out.push_str(alloc, "    ret;\n}\n");
                }
                PtxFinish::IfThen { else_region, label_id, inputs, node_outputs } => {
                    emit_copy_regs(
                        module,
                        &mut out,
                        module.val_slice(node_outputs),
                        results,
                        alloc,
                    )?;
                    out.push_str(alloc, "    bra L_merge_");
                    push_u32(&mut out, alloc, label_id);
                    out.push_str(alloc, ";\nL_else_");
                    push_u32(&mut out, alloc, label_id);
                    out.push_str(alloc, ":\n");
                    emit_copy_regs(
                        module,
                        &mut out,
                        module.region_params(else_region),
                        module.val_slice(inputs),
                        alloc,
                    )?;
                    stack.push(
                        alloc,
                        PtxFrame {
                            region: else_region,
                            next_node: 0,
                            finish: PtxFinish::IfElse { label_id, node_outputs },
                        },
                    );
                }
                PtxFinish::IfElse { label_id, node_outputs }
                | PtxFinish::SwitchDefault { label_id, node_outputs } => {
                    emit_copy_regs(
                        module,
                        &mut out,
                        module.val_slice(node_outputs),
                        results,
                        alloc,
                    )?;
                    out.push_str(alloc, "L_merge_");
                    push_u32(&mut out, alloc, label_id);
                    out.push_str(alloc, ":\n");
                }
                PtxFinish::SwitchArm {
                    arms,
                    next_arm,
                    default_region,
                    label_id,
                    inputs,
                    node_outputs,
                } => {
                    emit_copy_regs(
                        module,
                        &mut out,
                        module.val_slice(node_outputs),
                        results,
                        alloc,
                    )?;
                    out.push_str(alloc, "    bra L_merge_");
                    push_u32(&mut out, alloc, label_id);
                    out.push_str(alloc, ";\n");
                    let arm_slice = module.switch_arm_slice(arms);
                    if let Some(&arm) = arm_slice.get(next_arm) {
                        out.push_str(alloc, "L_sw_arm_");
                        push_u32(&mut out, alloc, label_id);
                        out.push(alloc, '_');
                        push_u32(&mut out, alloc, usize_to_u32_sat(next_arm));
                        out.push_str(alloc, ":\n");
                        emit_copy_regs(
                            module,
                            &mut out,
                            module.region_params(arm.region),
                            module.val_slice(inputs),
                            alloc,
                        )?;
                        stack.push(
                            alloc,
                            PtxFrame {
                                region: arm.region,
                                next_node: 0,
                                finish: PtxFinish::SwitchArm {
                                    arms,
                                    next_arm: next_arm + 1,
                                    default_region,
                                    label_id,
                                    inputs,
                                    node_outputs,
                                },
                            },
                        );
                    } else {
                        out.push_str(alloc, "L_sw_def_");
                        push_u32(&mut out, alloc, label_id);
                        out.push_str(alloc, ":\n");
                        emit_copy_regs(
                            module,
                            &mut out,
                            module.region_params(default_region),
                            module.val_slice(inputs),
                            alloc,
                        )?;
                        stack.push(
                            alloc,
                            PtxFrame {
                                region: default_region,
                                next_node: 0,
                                finish: PtxFinish::SwitchDefault { label_id, node_outputs },
                            },
                        );
                    }
                }
                PtxFinish::ForBody { label_id, iv_val, iv_scalar, step_val, node_outputs } => {
                    emit_copy_regs(
                        module,
                        &mut out,
                        module.val_slice(node_outputs),
                        results,
                        alloc,
                    )?;
                    out.push_str(alloc, "    add.");
                    out.push_str(alloc, ptx_op_ty(iv_scalar)?);
                    out.push_str(alloc, " ");
                    push_reg(&mut out, alloc, module, iv_val);
                    out.push_str(alloc, ", ");
                    push_reg(&mut out, alloc, module, iv_val);
                    out.push_str(alloc, ", ");
                    push_reg(&mut out, alloc, module, step_val);
                    out.push_str(alloc, ";\n    bra L_for_hdr_");
                    push_u32(&mut out, alloc, label_id);
                    out.push_str(alloc, ";\nL_for_exit_");
                    push_u32(&mut out, alloc, label_id);
                    out.push_str(alloc, ":\n");
                }
                PtxFinish::WhileCond { body_region, label_id, node_outputs } => {
                    out.push_str(alloc, "    @!");
                    push_reg(&mut out, alloc, module, results[0]);
                    out.push_str(alloc, " bra L_while_exit_");
                    push_u32(&mut out, alloc, label_id);
                    out.push_str(alloc, ";\n");
                    emit_copy_regs(
                        module,
                        &mut out,
                        module.region_params(body_region),
                        module.val_slice(node_outputs),
                        alloc,
                    )?;
                    stack.push(
                        alloc,
                        PtxFrame {
                            region: body_region,
                            next_node: 0,
                            finish: PtxFinish::WhileBody { label_id, node_outputs },
                        },
                    );
                }
                PtxFinish::WhileBody { label_id, node_outputs } => {
                    emit_copy_regs(
                        module,
                        &mut out,
                        module.val_slice(node_outputs),
                        results,
                        alloc,
                    )?;
                    out.push_str(alloc, "    bra L_while_hdr_");
                    push_u32(&mut out, alloc, label_id);
                    out.push_str(alloc, ";\nL_while_exit_");
                    push_u32(&mut out, alloc, label_id);
                    out.push_str(alloc, ":\n");
                }
                PtxFinish::TileBody => {}
            }
        }
    }

    Ok(LinearGuard::dismiss(out))
}

fn emit_ptx_fused_pipeline<'id, A: Allocator>(
    module: &AirGpuModule<'id>,
    out: &mut UnmanagedString<'id>,
    nid: NodeId,
    lbl: u32,
    source_buf: ValId,
    rhs_buf: Option<ValId>,
    len: u32,
    elem: ScalarTy,
    stages: RangeU32,
    sink: FusedSink,
    policy: NumericPolicy,
    outs: &[ValId],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), LowerGpuError> {
    let acc_val = outs[0];
    let acc_scalar = module.val_ty(acc_val).and_then(AirGpuTy::scalar).unwrap_or(elem);

    match sink {
        FusedSink::Reduce { init, .. } | FusedSink::Scan { init, .. } => {
            emit_mov(module, out, acc_val, init, alloc)?;
        }
        FusedSink::Store { .. } => {
            out.push_str(alloc, "    mov.u32 ");
            push_reg(out, alloc, module, acc_val);
            out.push_str(alloc, ", 0;\n");
        }
    }

    out.push_str(alloc, "    mov.u32 %f_i");
    push_u32(out, alloc, nid.0);
    out.push_str(alloc, ", 0;\nL_fused_hdr_");
    push_u32(out, alloc, lbl);
    out.push_str(alloc, ":\n    setp.lt.u32 %p_tmp, %f_i");
    push_u32(out, alloc, nid.0);
    out.push_str(alloc, ", ");
    push_u32(out, alloc, len);
    out.push_str(alloc, ";\n    @!%p_tmp bra L_fused_exit_");
    push_u32(out, alloc, lbl);
    out.push_str(alloc, ";\n");

    // Load `source_buf[f_i]`.
    let src_space = ptr_addr_space(module, source_buf);
    emit_ptx_idx_addr_reg(out, alloc, source_buf, nid.0, elem.byte_width());
    out.push_str(alloc, "    ld.");
    out.push_str(alloc, ptx_space(src_space));
    out.push(alloc, '.');
    out.push_str(alloc, ptx_op_ty(elem)?);
    out.push_str(alloc, " %f_cur");
    push_u32(out, alloc, nid.0);
    out.push_str(alloc, ", [%rd_addr];\n");

    if let Some(rb) = rhs_buf {
        let re = match module.val_ty(rb) {
            Some(AirGpuTy::Ptr { elem: e, .. }) => e,
            _ => elem,
        };
        let r_space = ptr_addr_space(module, rb);
        emit_ptx_idx_addr_reg(out, alloc, rb, nid.0, re.byte_width());
        out.push_str(alloc, "    ld.");
        out.push_str(alloc, ptx_space(r_space));
        out.push(alloc, '.');
        out.push_str(alloc, ptx_op_ty(re)?);
        out.push_str(alloc, " %f_rhs");
        push_u32(out, alloc, nid.0);
        out.push_str(alloc, ", [%rd_addr];\n");
    }

    let mut cur_scalar = elem;
    for &stage in module.fused_stage_slice(stages) {
        match stage {
            FusedStage::Map { region } => {
                let p0 = module.region_params(region)[0];
                out.push_str(alloc, "    mov.");
                out.push_str(alloc, ptx_mov_ty(cur_scalar)?);
                out.push(alloc, ' ');
                push_reg(out, alloc, module, p0);
                out.push_str(alloc, ", %f_cur");
                push_u32(out, alloc, nid.0);
                out.push_str(alloc, ";\n");
                emit_ptx_pure_region(module, out, region, alloc)?;
                let res_v = module.region_results(region)[0];
                if let Some(ns) = module.val_ty(res_v).and_then(AirGpuTy::scalar) {
                    cur_scalar = ns;
                }
                out.push_str(alloc, "    mov.");
                out.push_str(alloc, ptx_mov_ty(cur_scalar)?);
                out.push_str(alloc, " %f_cur");
                push_u32(out, alloc, nid.0);
                out.push_str(alloc, ", ");
                push_reg(out, alloc, module, res_v);
                out.push_str(alloc, ";\n");
            }
            FusedStage::ZipMap { region } => {
                let ps = module.region_params(region);
                out.push_str(alloc, "    mov.");
                out.push_str(alloc, ptx_mov_ty(cur_scalar)?);
                out.push(alloc, ' ');
                push_reg(out, alloc, module, ps[0]);
                out.push_str(alloc, ", %f_cur");
                push_u32(out, alloc, nid.0);
                out.push_str(alloc, ";\n");
                let r_s = module.val_ty(ps[1]).and_then(AirGpuTy::scalar).unwrap_or(cur_scalar);
                out.push_str(alloc, "    mov.");
                out.push_str(alloc, ptx_mov_ty(r_s)?);
                out.push(alloc, ' ');
                push_reg(out, alloc, module, ps[1]);
                out.push_str(alloc, ", %f_rhs");
                push_u32(out, alloc, nid.0);
                out.push_str(alloc, ";\n");
                emit_ptx_pure_region(module, out, region, alloc)?;
                let res_v = module.region_results(region)[0];
                if let Some(ns) = module.val_ty(res_v).and_then(AirGpuTy::scalar) {
                    cur_scalar = ns;
                }
                out.push_str(alloc, "    mov.");
                out.push_str(alloc, ptx_mov_ty(cur_scalar)?);
                out.push_str(alloc, " %f_cur");
                push_u32(out, alloc, nid.0);
                out.push_str(alloc, ", ");
                push_reg(out, alloc, module, res_v);
                out.push_str(alloc, ";\n");
            }
            FusedStage::Filter { region } => {
                let p0 = module.region_params(region)[0];
                out.push_str(alloc, "    mov.");
                out.push_str(alloc, ptx_mov_ty(cur_scalar)?);
                out.push(alloc, ' ');
                push_reg(out, alloc, module, p0);
                out.push_str(alloc, ", %f_cur");
                push_u32(out, alloc, nid.0);
                out.push_str(alloc, ";\n");
                emit_ptx_pure_region(module, out, region, alloc)?;
                let pred = module.region_results(region)[0];
                out.push_str(alloc, "    @!");
                push_reg(out, alloc, module, pred);
                out.push_str(alloc, " bra L_fused_cont_");
                push_u32(out, alloc, lbl);
                out.push_str(alloc, ";\n");
            }
        }
    }

    match sink {
        FusedSink::Reduce { op, .. } => {
            emit_ptx_monoid_update(module, out, op, acc_scalar, policy, acc_val, nid.0, alloc)?;
        }
        FusedSink::Scan { op, out_buf, inclusive, .. } => {
            let dst_space = ptr_addr_space(module, out_buf);
            if !inclusive {
                emit_ptx_idx_addr_reg(out, alloc, out_buf, nid.0, cur_scalar.byte_width());
                out.push_str(alloc, "    st.");
                out.push_str(alloc, ptx_store_space(dst_space)?);
                out.push(alloc, '.');
                out.push_str(alloc, ptx_op_ty(cur_scalar)?);
                out.push_str(alloc, " [%rd_addr], ");
                push_reg(out, alloc, module, acc_val);
                out.push_str(alloc, ";\n");
            }
            emit_ptx_monoid_update(module, out, op, acc_scalar, policy, acc_val, nid.0, alloc)?;
            if inclusive {
                emit_ptx_idx_addr_reg(out, alloc, out_buf, nid.0, cur_scalar.byte_width());
                out.push_str(alloc, "    st.");
                out.push_str(alloc, ptx_store_space(dst_space)?);
                out.push(alloc, '.');
                out.push_str(alloc, ptx_op_ty(cur_scalar)?);
                out.push_str(alloc, " [%rd_addr], ");
                push_reg(out, alloc, module, acc_val);
                out.push_str(alloc, ";\n");
            }
        }
        FusedSink::Store { out_buf } => {
            let dst_space = ptr_addr_space(module, out_buf);
            emit_ptx_val_addr(module, out, alloc, out_buf, acc_val, cur_scalar.byte_width())?;
            out.push_str(alloc, "    st.");
            out.push_str(alloc, ptx_store_space(dst_space)?);
            out.push(alloc, '.');
            out.push_str(alloc, ptx_op_ty(cur_scalar)?);
            out.push_str(alloc, " [%rd_addr], %f_cur");
            push_u32(out, alloc, nid.0);
            out.push_str(alloc, ";\n    add.u32 ");
            push_reg(out, alloc, module, acc_val);
            out.push_str(alloc, ", ");
            push_reg(out, alloc, module, acc_val);
            out.push_str(alloc, ", 1;\n");
        }
    }

    out.push_str(alloc, "L_fused_cont_");
    push_u32(out, alloc, lbl);
    out.push_str(alloc, ":\n    add.u32 %f_i");
    push_u32(out, alloc, nid.0);
    out.push_str(alloc, ", %f_i");
    push_u32(out, alloc, nid.0);
    out.push_str(alloc, ", 1;\n    bra L_fused_hdr_");
    push_u32(out, alloc, lbl);
    out.push_str(alloc, ";\nL_fused_exit_");
    push_u32(out, alloc, lbl);
    out.push_str(alloc, ":\n");
    Ok(())
}

fn emit_ptx_monoid_update<'id, A: Allocator>(
    module: &AirGpuModule<'id>,
    out: &mut UnmanagedString<'id>,
    op: MonoidOp,
    scalar: ScalarTy,
    _policy: NumericPolicy,
    acc_val: ValId,
    nid: u32,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), LowerGpuError> {
    let mn = match (op, scalar.is_float()) {
        (MonoidOp::Add, true) => "add.rn.",
        (MonoidOp::Add, false) => "add.",
        (MonoidOp::Mul, true) => "mul.rn.",
        (MonoidOp::Mul, false) => "mul.lo.",
        (MonoidOp::Min, _) => "min.",
        (MonoidOp::Max, _) => "max.",
    };
    out.push_str(alloc, "    ");
    out.push_str(alloc, mn);
    out.push_str(alloc, ptx_op_ty(scalar)?);
    out.push(alloc, ' ');
    push_reg(out, alloc, module, acc_val);
    out.push_str(alloc, ", ");
    push_reg(out, alloc, module, acc_val);
    out.push_str(alloc, ", %f_cur");
    push_u32(out, alloc, nid);
    out.push_str(alloc, ";\n");
    Ok(())
}

fn emit_ptx_pure_region<'id, A: Allocator>(
    module: &AirGpuModule<'id>,
    out: &mut UnmanagedString<'id>,
    region: RegionId,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), LowerGpuError> {
    for &nid in module.region_nodes(region) {
        let Some(&kind) = module.node_kinds().get(nid.index()) else { continue };
        let policy =
            module.node_policies().get(nid.index()).copied().unwrap_or(NumericPolicy::STRICT);
        let outs = module.node_outputs(nid);
        emit_ptx_simple_node(module, out, kind, policy, outs, alloc)?;
    }
    Ok(())
}

fn emit_ptx_simple_node<'id, A: Allocator>(
    module: &AirGpuModule<'id>,
    out: &mut UnmanagedString<'id>,
    kind: NodeKind,
    policy: NumericPolicy,
    outs: &[ValId],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), LowerGpuError> {
    match kind {
        NodeKind::ConstI32(v) => {
            out.push_str(alloc, "    mov.s32 ");
            push_reg(out, alloc, module, outs[0]);
            out.push_str(alloc, ", ");
            push_i64(out, alloc, i64::from(v));
            out.push_str(alloc, ";\n");
        }
        NodeKind::ConstU32(v) => {
            out.push_str(alloc, "    mov.u32 ");
            push_reg(out, alloc, module, outs[0]);
            out.push_str(alloc, ", ");
            push_u32(out, alloc, v);
            out.push_str(alloc, ";\n");
        }
        NodeKind::ConstI64(v) => {
            out.push_str(alloc, "    mov.s64 ");
            push_reg(out, alloc, module, outs[0]);
            out.push_str(alloc, ", ");
            push_i64(out, alloc, v);
            out.push_str(alloc, ";\n");
        }
        NodeKind::ConstF32(bits) => {
            out.push_str(alloc, "    mov.f32 ");
            push_reg(out, alloc, module, outs[0]);
            out.push_str(alloc, ", ");
            push_ptx_f32_hex(out, alloc, bits);
            out.push_str(alloc, ";\n");
        }
        NodeKind::ConstBool(v) => {
            out.push_str(alloc, if v { "    setp.eq.u32 " } else { "    setp.ne.u32 " });
            push_reg(out, alloc, module, outs[0]);
            out.push_str(alloc, ", 0, 0;\n");
        }
        NodeKind::GpuThreadId { axis } => {
            emit_ptx_builtin(module, out, GpuBuiltinKind::GlobalId, axis, outs[0], alloc);
        }
        NodeKind::GpuBuiltin { kind: bk, axis } => {
            emit_ptx_builtin(module, out, bk, axis, outs[0], alloc);
        }
        NodeKind::Barrier { scope, .. } => {
            out.push_str(
                alloc,
                match scope {
                    BarrierScope::Workgroup => "    bar.sync 0;\n",
                    BarrierScope::Subgroup => "    bar.warp.sync 0xffffffff;\n",
                },
            );
        }
        NodeKind::MatMulTile { .. } | NodeKind::AttentionTile { .. } => {
            return Err(LowerGpuError::UnsupportedOperation {
                what: "PTX: tensor tile operations require target-specific lowering",
            });
        }
        NodeKind::Unary { op, arg } => {
            let dst = outs[0];
            let src_s = module.val_ty(arg).and_then(AirGpuTy::scalar).unwrap_or(ScalarTy::F32);
            let dst_s = module.val_ty(dst).and_then(AirGpuTy::scalar).unwrap_or(src_s);
            match op {
                UnaryOp::Neg => {
                    out.push_str(alloc, "    neg.");
                    out.push_str(alloc, ptx_op_ty(dst_s)?);
                    out.push(alloc, ' ');
                    push_reg(out, alloc, module, dst);
                    out.push_str(alloc, ", ");
                    push_reg(out, alloc, module, arg);
                    out.push_str(alloc, ";\n");
                }
                UnaryOp::Not => {
                    out.push_str(
                        alloc,
                        match src_s {
                            ScalarTy::Bool => "    not.pred ",
                            ScalarTy::I64 | ScalarTy::U64 => "    not.b64 ",
                            _ => "    not.b32 ",
                        },
                    );
                    push_reg(out, alloc, module, dst);
                    out.push_str(alloc, ", ");
                    push_reg(out, alloc, module, arg);
                    out.push_str(alloc, ";\n");
                }
                UnaryOp::Abs => {
                    if src_s.is_float() || src_s.is_signed_int() {
                        out.push_str(alloc, "    abs.");
                        out.push_str(alloc, ptx_op_ty(dst_s)?);
                        out.push(alloc, ' ');
                        push_reg(out, alloc, module, dst);
                        out.push_str(alloc, ", ");
                        push_reg(out, alloc, module, arg);
                        out.push_str(alloc, ";\n");
                    } else {
                        emit_mov(module, out, dst, arg, alloc)?;
                    }
                }
                UnaryOp::Sqrt => {
                    out.push_str(alloc, "    sqrt.rn.");
                    out.push_str(alloc, ptx_op_ty(dst_s)?);
                    out.push(alloc, ' ');
                    push_reg(out, alloc, module, dst);
                    out.push_str(alloc, ", ");
                    push_reg(out, alloc, module, arg);
                    out.push_str(alloc, ";\n");
                }
                UnaryOp::Rsqrt => {
                    out.push_str(alloc, "    rsqrt.approx.");
                    out.push_str(alloc, ptx_op_ty(dst_s)?);
                    out.push(alloc, ' ');
                    push_reg(out, alloc, module, dst);
                    out.push_str(alloc, ", ");
                    push_reg(out, alloc, module, arg);
                    out.push_str(alloc, ";\n");
                }
                UnaryOp::Exp => {
                    out.push_str(alloc, "    mul.rn.f32 %f_tmp, ");
                    push_reg(out, alloc, module, arg);
                    out.push_str(alloc, ", ");
                    push_ptx_f32_hex(out, alloc, LOG2_E_F32_BITS);
                    out.push_str(alloc, ";\n    ex2.approx.f32 ");
                    push_reg(out, alloc, module, dst);
                    out.push_str(alloc, ", %f_tmp;\n");
                }
                UnaryOp::Sin => {
                    out.push_str(alloc, "    sin.approx.f32 ");
                    push_reg(out, alloc, module, dst);
                    out.push_str(alloc, ", ");
                    push_reg(out, alloc, module, arg);
                    out.push_str(alloc, ";\n");
                }
                UnaryOp::Cos => {
                    out.push_str(alloc, "    cos.approx.f32 ");
                    push_reg(out, alloc, module, dst);
                    out.push_str(alloc, ", ");
                    push_reg(out, alloc, module, arg);
                    out.push_str(alloc, ";\n");
                }
                UnaryOp::Floor => {
                    out.push_str(alloc, "    cvt.rmi.");
                    out.push_str(alloc, ptx_op_ty(dst_s)?);
                    out.push(alloc, '.');
                    out.push_str(alloc, ptx_op_ty(src_s)?);
                    out.push(alloc, ' ');
                    push_reg(out, alloc, module, dst);
                    out.push_str(alloc, ", ");
                    push_reg(out, alloc, module, arg);
                    out.push_str(alloc, ";\n");
                }
                UnaryOp::Fract => {
                    let tmp = if dst_s == ScalarTy::F64 { "%fd_tmp" } else { "%f_tmp" };
                    out.push_str(alloc, "    cvt.rmi.");
                    out.push_str(alloc, ptx_op_ty(dst_s)?);
                    out.push(alloc, '.');
                    out.push_str(alloc, ptx_op_ty(src_s)?);
                    out.push(alloc, ' ');
                    out.push_str(alloc, tmp);
                    out.push_str(alloc, ", ");
                    push_reg(out, alloc, module, arg);
                    out.push_str(alloc, ";\n    sub.rn.");
                    out.push_str(alloc, ptx_op_ty(dst_s)?);
                    out.push(alloc, ' ');
                    push_reg(out, alloc, module, dst);
                    out.push_str(alloc, ", ");
                    push_reg(out, alloc, module, arg);
                    out.push_str(alloc, ", ");
                    out.push_str(alloc, tmp);
                    out.push_str(alloc, ";\n");
                }
                UnaryOp::Cast(_) => {
                    if src_s == dst_s {
                        emit_mov(module, out, dst, arg, alloc)?;
                    } else if src_s == ScalarTy::Bool {
                        out.push_str(alloc, "    selp.");
                        out.push_str(alloc, ptx_op_ty(dst_s)?);
                        out.push(alloc, ' ');
                        push_reg(out, alloc, module, dst);
                        out.push_str(
                            alloc,
                            match dst_s {
                                ScalarTy::F32 => ", 0f3F800000, 0f00000000, ",
                                ScalarTy::F64 => ", 0d3FF0000000000000, 0d0000000000000000, ",
                                _ => ", 1, 0, ",
                            },
                        );
                        push_reg(out, alloc, module, arg);
                        out.push_str(alloc, ";\n");
                    } else if dst_s == ScalarTy::Bool {
                        out.push_str(alloc, if src_s.is_float() { "    setp.neu." } else { "    setp.ne." });
                        out.push_str(alloc, ptx_op_ty(src_s)?);
                        out.push(alloc, ' ');
                        push_reg(out, alloc, module, dst);
                        out.push_str(alloc, ", ");
                        push_reg(out, alloc, module, arg);
                        out.push_str(
                            alloc,
                            match src_s {
                                ScalarTy::F32 => ", 0f00000000;\n",
                                ScalarTy::F64 => ", 0d0000000000000000;\n",
                                _ => ", 0;\n",
                            },
                        );
                    } else {
                        out.push_str(alloc, "    cvt.");
                        if dst_s.is_float() && !src_s.is_float() {
                            out.push_str(alloc, "rn.");
                        } else if !dst_s.is_float() && src_s.is_float() {
                            out.push_str(alloc, "rzi.");
                        } else if src_s == ScalarTy::F64 && dst_s == ScalarTy::F32 {
                            out.push_str(alloc, "rn.");
                        }
                        out.push_str(alloc, ptx_op_ty(dst_s)?);
                        out.push(alloc, '.');
                        out.push_str(alloc, ptx_op_ty(src_s)?);
                        out.push(alloc, ' ');
                        push_reg(out, alloc, module, dst);
                        out.push_str(alloc, ", ");
                        push_reg(out, alloc, module, arg);
                        out.push_str(alloc, ";\n");
                    }
                }
            }
        }
        NodeKind::Binary { op, lhs, rhs } => {
            let dst = outs[0];
            let s = module.val_ty(lhs).and_then(AirGpuTy::scalar).unwrap_or(ScalarTy::I32);

            // NumericPolicy-aware FMA contraction: when `contract_fma` is enabled and `Add`
            // consumes a float `Mul(a, b)`, emit `fma.rn.f32` / `fma.rn.f64`.
            if op == BinaryOp::Add && s.is_float() && policy.contract_fma {
                if let Some((a, b, c)) = match_fma_operands(module, lhs, rhs) {
                    out.push_str(alloc, "    fma.rn.");
                    out.push_str(alloc, ptx_op_ty(s)?);
                    out.push(alloc, ' ');
                    push_reg(out, alloc, module, dst);
                    out.push_str(alloc, ", ");
                    push_reg(out, alloc, module, a);
                    out.push_str(alloc, ", ");
                    push_reg(out, alloc, module, b);
                    out.push_str(alloc, ", ");
                    push_reg(out, alloc, module, c);
                    out.push_str(alloc, ";\n");
                    return Ok(());
                }
            }

            if s == ScalarTy::Bool {
                let mnemonic = match op {
                    BinaryOp::And => "    and.pred ",
                    BinaryOp::Or => "    or.pred ",
                    BinaryOp::Eq | BinaryOp::Ne | BinaryOp::Xor => "    xor.pred ",
                    _ => {
                        return Err(LowerGpuError::UnsupportedOperation {
                            what: "PTX: invalid boolean binary operation",
                        });
                    }
                };
                out.push_str(alloc, mnemonic);
                push_reg(out, alloc, module, dst);
                out.push_str(alloc, ", ");
                push_reg(out, alloc, module, lhs);
                out.push_str(alloc, ", ");
                push_reg(out, alloc, module, rhs);
                out.push_str(alloc, ";\n");
                if op == BinaryOp::Eq {
                    out.push_str(alloc, "    not.pred ");
                    push_reg(out, alloc, module, dst);
                    out.push_str(alloc, ", ");
                    push_reg(out, alloc, module, dst);
                    out.push_str(alloc, ";\n");
                }
                return Ok(());
            }

            if op.is_comparison() {
                let cmp = match op {
                    BinaryOp::Eq => "eq",
                    BinaryOp::Ne if s.is_float() => "neu",
                    BinaryOp::Ne => "ne",
                    BinaryOp::Lt => "lt",
                    BinaryOp::Le => "le",
                    BinaryOp::Gt => "gt",
                    BinaryOp::Ge => "ge",
                    _ => "eq",
                };
                out.push_str(alloc, "    setp.");
                out.push_str(alloc, cmp);
                out.push(alloc, '.');
                out.push_str(alloc, ptx_op_ty(s)?);
                out.push(alloc, ' ');
                push_reg(out, alloc, module, dst);
                out.push_str(alloc, ", ");
                push_reg(out, alloc, module, lhs);
                out.push_str(alloc, ", ");
                push_reg(out, alloc, module, rhs);
                out.push_str(alloc, ";\n");
                return Ok(());
            }

            if s.is_float() {
                match op {
                    BinaryOp::Pow => {
                        out.push_str(alloc, "    lg2.approx.f32 %f_tmp, ");
                        push_reg(out, alloc, module, lhs);
                        out.push_str(alloc, ";\n    mul.rn.f32 %f_tmp, %f_tmp, ");
                        push_reg(out, alloc, module, rhs);
                        out.push_str(alloc, ";\n    ex2.approx.f32 ");
                        push_reg(out, alloc, module, dst);
                        out.push_str(alloc, ", %f_tmp;\n");
                    }
                    BinaryOp::Atan2 => {
                        out.push_str(alloc, "    abs.f32 %f_tmp, ");
                        push_reg(out, alloc, module, lhs);
                        out.push_str(alloc, ";\n    abs.f32 %f_tmp2, ");
                        push_reg(out, alloc, module, rhs);
                        out.push_str(alloc, ";\n    add.rn.f32 %f_tmp, %f_tmp, %f_tmp2;\n    add.rn.f32 %f_tmp, %f_tmp, ");
                        push_ptx_f32_hex(out, alloc, 1e-6_f32.to_bits());
                        out.push_str(alloc, ";\n    div.rn.f32 ");
                        push_reg(out, alloc, module, dst);
                        out.push_str(alloc, ", ");
                        push_reg(out, alloc, module, lhs);
                        out.push_str(alloc, ", %f_tmp;\n");
                    }
                    _ => {
                        let mn = match op {
                            BinaryOp::Add => "add.rn.",
                            BinaryOp::Sub => "sub.rn.",
                            BinaryOp::Mul => "mul.rn.",
                            BinaryOp::Div => "div.rn.",
                            BinaryOp::Rem => "sub.rn.",
                            BinaryOp::Min => "min.",
                            BinaryOp::Max => "max.",
                            BinaryOp::And
                            | BinaryOp::Or
                            | BinaryOp::Xor
                            | BinaryOp::Shl
                            | BinaryOp::Shr
                            | BinaryOp::Eq
                            | BinaryOp::Ne
                            | BinaryOp::Lt
                            | BinaryOp::Le
                            | BinaryOp::Gt
                            | BinaryOp::Ge
                            | BinaryOp::Pow
                            | BinaryOp::Atan2 => {
                                return Err(LowerGpuError::UnsupportedOperation {
                                    what: "PTX: unsupported floating-point binary operation",
                                });
                            }
                        };
                        out.push_str(alloc, "    ");
                        out.push_str(alloc, mn);
                        out.push_str(alloc, ptx_op_ty(s)?);
                        out.push(alloc, ' ');
                        push_reg(out, alloc, module, dst);
                        out.push_str(alloc, ", ");
                        push_reg(out, alloc, module, lhs);
                        out.push_str(alloc, ", ");
                        push_reg(out, alloc, module, rhs);
                        out.push_str(alloc, ";\n");
                    }
                }
            } else {
                let b_ty = if s.byte_width() == 8 { "b64" } else { "b32" };
                let (mn, ty_str) = match op {
                    BinaryOp::Add => ("add.", ptx_op_ty(s)?),
                    BinaryOp::Sub => ("sub.", ptx_op_ty(s)?),
                    BinaryOp::Mul => ("mul.lo.", ptx_op_ty(s)?),
                    BinaryOp::Div => ("div.", ptx_op_ty(s)?),
                    BinaryOp::Rem => ("rem.", ptx_op_ty(s)?),
                    BinaryOp::Min => ("min.", ptx_op_ty(s)?),
                    BinaryOp::Max => ("max.", ptx_op_ty(s)?),
                    BinaryOp::And => ("and.", b_ty),
                    BinaryOp::Or => ("or.", b_ty),
                    BinaryOp::Xor => ("xor.", b_ty),
                    BinaryOp::Shl => ("shl.", b_ty),
                    BinaryOp::Shr => ("shr.", if s.is_signed_int() { ptx_op_ty(s)? } else { b_ty }),
                    BinaryOp::Pow
                    | BinaryOp::Atan2
                    | BinaryOp::Eq
                    | BinaryOp::Ne
                    | BinaryOp::Lt
                    | BinaryOp::Le
                    | BinaryOp::Gt
                    | BinaryOp::Ge => {
                        return Err(LowerGpuError::UnsupportedOperation {
                            what: "PTX: unsupported integer binary operation",
                        });
                    }
                };
                out.push_str(alloc, "    ");
                out.push_str(alloc, mn);
                out.push_str(alloc, ty_str);
                out.push(alloc, ' ');
                push_reg(out, alloc, module, dst);
                out.push_str(alloc, ", ");
                push_reg(out, alloc, module, lhs);
                out.push_str(alloc, ", ");
                push_reg(out, alloc, module, rhs);
                out.push_str(alloc, ";\n");
            }
        }
        NodeKind::Select { cond, if_true, if_false } => {
            let dst = outs[0];
            let dst_s = module.val_ty(dst).and_then(AirGpuTy::scalar).unwrap_or(ScalarTy::F32);
            if dst_s == ScalarTy::Bool {
                out.push_str(alloc, "    and.pred ");
                push_reg(out, alloc, module, dst);
                out.push_str(alloc, ", ");
                push_reg(out, alloc, module, cond);
                out.push_str(alloc, ", ");
                push_reg(out, alloc, module, if_true);
                out.push_str(alloc, ";\n    @!");
                push_reg(out, alloc, module, cond);
                out.push_str(alloc, " or.pred ");
                push_reg(out, alloc, module, dst);
                out.push_str(alloc, ", ");
                push_reg(out, alloc, module, if_false);
                out.push_str(alloc, ", ");
                push_reg(out, alloc, module, if_false);
                out.push_str(alloc, ";\n");
                return Ok(());
            }
            out.push_str(alloc, "    selp.");
            out.push_str(alloc, ptx_op_ty(dst_s)?);
            out.push(alloc, ' ');
            push_reg(out, alloc, module, dst);
            out.push_str(alloc, ", ");
            push_reg(out, alloc, module, if_true);
            out.push_str(alloc, ", ");
            push_reg(out, alloc, module, if_false);
            out.push_str(alloc, ", ");
            push_reg(out, alloc, module, cond);
            out.push_str(alloc, ";\n");
        }
        NodeKind::Load { buf, idx, .. } | NodeKind::SoaField { base: buf, idx, .. } => {
            let dst = outs[0];
            let (elem, space) = match module.val_ty(buf) {
                Some(AirGpuTy::Ptr { elem, space }) => (elem, space),
                Some(
                    AirGpuTy::Unit
                    | AirGpuTy::Scalar(_)
                    | AirGpuTy::VecN { .. }
                    | AirGpuTy::Tensor { .. }
                    | AirGpuTy::State
                    | AirGpuTy::Tuple { .. }
                    | AirGpuTy::Stream { .. }
                    | AirGpuTy::ZippedStream { .. }
                    | AirGpuTy::Tile { .. },
                )
                | None => {
                    return Err(LowerGpuError::UnsupportedOperation {
                        what: "PTX: load base operand must be a typed pointer",
                    });
                }
            };
            emit_ptx_val_addr(module, out, alloc, buf, idx, elem.byte_width())?;
            out.push_str(alloc, "    ld.");
            out.push_str(alloc, ptx_space(space));
            out.push(alloc, '.');
            out.push_str(alloc, ptx_op_ty(elem)?);
            out.push(alloc, ' ');
            push_reg(out, alloc, module, dst);
            out.push_str(alloc, ", [%rd_addr];\n");
        }
        NodeKind::Store { buf, idx, val, .. } => {
            let (elem, space) = match module.val_ty(buf) {
                Some(AirGpuTy::Ptr { elem, space }) => (elem, space),
                Some(
                    AirGpuTy::Unit
                    | AirGpuTy::Scalar(_)
                    | AirGpuTy::VecN { .. }
                    | AirGpuTy::Tensor { .. }
                    | AirGpuTy::State
                    | AirGpuTy::Tuple { .. }
                    | AirGpuTy::Stream { .. }
                    | AirGpuTy::ZippedStream { .. }
                    | AirGpuTy::Tile { .. },
                )
                | None => {
                    return Err(LowerGpuError::UnsupportedOperation {
                        what: "PTX: store base operand must be a typed pointer",
                    });
                }
            };
            emit_ptx_val_addr(module, out, alloc, buf, idx, elem.byte_width())?;
            out.push_str(alloc, "    st.");
            out.push_str(alloc, ptx_store_space(space)?);
            out.push(alloc, '.');
            out.push_str(alloc, ptx_op_ty(elem)?);
            out.push_str(alloc, " [%rd_addr], ");
            push_reg(out, alloc, module, val);
            out.push_str(alloc, ";\n");
        }
        NodeKind::AtomicAddU32 { buf, idx, val, .. } => {
            emit_ptx_atomic_rmw(
                module,
                out,
                alloc,
                PtxAtomicRmw { dst: outs[0], buf, idx, val, op_ty: "add.u32", elem_bytes: 4 },
            )?;
        }
        NodeKind::AtomicMinU32 { buf, idx, val, .. } => {
            emit_ptx_atomic_rmw(
                module,
                out,
                alloc,
                PtxAtomicRmw { dst: outs[0], buf, idx, val, op_ty: "min.u32", elem_bytes: 4 },
            )?;
        }
        NodeKind::AtomicAddU64 { buf, idx, val, .. } => {
            emit_ptx_atomic_rmw(
                module,
                out,
                alloc,
                PtxAtomicRmw { dst: outs[0], buf, idx, val, op_ty: "add.u64", elem_bytes: 8 },
            )?;
        }
        NodeKind::AtomicMinU64 { buf, idx, val, .. } => {
            emit_ptx_atomic_rmw(
                module,
                out,
                alloc,
                PtxAtomicRmw { dst: outs[0], buf, idx, val, op_ty: "min.u64", elem_bytes: 8 },
            )?;
        }
        NodeKind::AtomicCasU32 { buf, idx, expected, desired, .. } => {
            let space = ptx_atomic_space(module, buf)?;
            emit_ptx_val_addr(module, out, alloc, buf, idx, 4)?;
            out.push_str(alloc, "    atom.");
            out.push_str(alloc, space);
            out.push_str(alloc, ".cas.b32 ");
            push_reg(out, alloc, module, outs[0]);
            out.push_str(alloc, ", [%rd_addr], ");
            push_reg(out, alloc, module, expected);
            out.push_str(alloc, ", ");
            push_reg(out, alloc, module, desired);
            out.push_str(alloc, ";\n");
        }
        NodeKind::If { .. }
        | NodeKind::Switch { .. }
        | NodeKind::For { .. }
        | NodeKind::While { .. }
        | NodeKind::Source { .. }
        | NodeKind::Map { .. }
        | NodeKind::Filter { .. }
        | NodeKind::Zip { .. }
        | NodeKind::Reduce { .. }
        | NodeKind::Scan { .. }
        | NodeKind::Tile { .. }
        | NodeKind::FusedPipeline { .. } => {
            return Err(LowerGpuError::UnsupportedOperation {
                what: "PTX: structured or stream node reached simple node emitter",
            });
        }
    }
    Ok(())
}

fn ptx_atomic_space(
    module: &AirGpuModule<'_>,
    buf: ValId,
) -> Result<&'static str, LowerGpuError> {
    match module.val_ty(buf) {
        Some(AirGpuTy::Ptr { space: AddrSpace::Global, .. }) => Ok("global"),
        Some(AirGpuTy::Ptr { space: AddrSpace::Shared, .. }) => Ok("shared"),
        Some(
            AirGpuTy::Ptr { space: AddrSpace::Private | AddrSpace::Constant | AddrSpace::Uniform, .. }
            | AirGpuTy::Unit
            | AirGpuTy::Scalar(_)
            | AirGpuTy::VecN { .. }
            | AirGpuTy::Tensor { .. }
            | AirGpuTy::State
            | AirGpuTy::Tuple { .. }
            | AirGpuTy::Stream { .. }
            | AirGpuTy::ZippedStream { .. }
            | AirGpuTy::Tile { .. },
        )
        | None => Err(LowerGpuError::UnsupportedOperation {
            what: "PTX: atomic operations require global or shared address space",
        }),
    }
}

#[derive(Clone, Copy)]
struct PtxAtomicRmw {
    dst: ValId,
    buf: ValId,
    idx: ValId,
    val: ValId,
    op_ty: &'static str,
    elem_bytes: u32,
}

fn emit_ptx_atomic_rmw<'id, A: Allocator>(
    module: &AirGpuModule<'id>,
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    spec: PtxAtomicRmw,
) -> Result<(), LowerGpuError> {
    let space = ptx_atomic_space(module, spec.buf)?;
    emit_ptx_val_addr(module, out, alloc, spec.buf, spec.idx, spec.elem_bytes)?;
    out.push_str(alloc, "    atom.");
    out.push_str(alloc, space);
    out.push(alloc, '.');
    out.push_str(alloc, spec.op_ty);
    out.push(alloc, ' ');
    push_reg(out, alloc, module, spec.dst);
    out.push_str(alloc, ", [%rd_addr], ");
    push_reg(out, alloc, module, spec.val);
    out.push_str(alloc, ";\n");
    Ok(())
}

fn match_fma_operands(
    module: &AirGpuModule<'_>,
    lhs: ValId,
    rhs: ValId,
) -> Option<(ValId, ValId, ValId)> {
    if let Some(&ValDef::NodeOutput { node, output: 0 }) = module.val_defs().get(lhs.index())
        && let Some(NodeKind::Binary { op: BinaryOp::Mul, lhs: a, rhs: b }) = module.node_kind(node)
    {
        return Some((a, b, rhs));
    }
    if let Some(&ValDef::NodeOutput { node, output: 0 }) = module.val_defs().get(rhs.index())
        && let Some(NodeKind::Binary { op: BinaryOp::Mul, lhs: a, rhs: b }) = module.node_kind(node)
    {
        return Some((a, b, lhs));
    }
    None
}

fn emit_ptx_builtin<'id, A: Allocator>(
    module: &AirGpuModule<'id>,
    out: &mut UnmanagedString<'id>,
    kind: GpuBuiltinKind,
    axis: u8,
    dst: ValId,
    alloc: &BrandedAlloc<'id, A>,
) {
    let ax = match axis {
        0 => ".x",
        1 => ".y",
        _ => ".z",
    };
    match kind {
        GpuBuiltinKind::GlobalId => {
            out.push_str(alloc, "    mov.u32 %r_cta, %ctaid");
            out.push_str(alloc, ax);
            out.push_str(alloc, ";\n    mov.u32 %r_ntid, %ntid");
            out.push_str(alloc, ax);
            out.push_str(alloc, ";\n    mov.u32 %r_tid, %tid");
            out.push_str(alloc, ax);
            out.push_str(alloc, ";\n    mad.lo.u32 ");
            push_reg(out, alloc, module, dst);
            out.push_str(alloc, ", %r_cta, %r_ntid, %r_tid;\n");
        }
        GpuBuiltinKind::LocalId => {
            out.push_str(alloc, "    mov.u32 ");
            push_reg(out, alloc, module, dst);
            out.push_str(alloc, ", %tid");
            out.push_str(alloc, ax);
            out.push_str(alloc, ";\n");
        }
        GpuBuiltinKind::WorkgroupId => {
            out.push_str(alloc, "    mov.u32 ");
            push_reg(out, alloc, module, dst);
            out.push_str(alloc, ", %ctaid");
            out.push_str(alloc, ax);
            out.push_str(alloc, ";\n");
        }
        GpuBuiltinKind::NumWorkgroups => {
            out.push_str(alloc, "    mov.u32 ");
            push_reg(out, alloc, module, dst);
            out.push_str(alloc, ", %nctaid");
            out.push_str(alloc, ax);
            out.push_str(alloc, ";\n");
        }
    }
}

fn emit_ptx_idx_addr_reg<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    buf: ValId,
    nid: u32,
    elem_bytes: u32,
) {
    out.push_str(alloc, "    cvt.u64.u32 %rd_idx, %f_i");
    push_u32(out, alloc, nid);
    out.push_str(alloc, ";\n    mul.lo.u64 %rd_off, %rd_idx, ");
    push_u32(out, alloc, elem_bytes);
    out.push_str(alloc, ";\n    add.u64 %rd_addr, %v");
    push_u32(out, alloc, buf.0);
    out.push_str(alloc, ", %rd_off;\n");
}

fn emit_ptx_val_addr<'id, A: Allocator>(
    module: &AirGpuModule<'id>,
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    buf: ValId,
    idx: ValId,
    elem_bytes: u32,
) -> Result<(), LowerGpuError> {
    let idx_s = module.val_ty(idx).and_then(AirGpuTy::scalar).unwrap_or(ScalarTy::U32);
    if idx_s == ScalarTy::U64 {
        out.push_str(alloc, "    mov.u64 %rd_idx, ");
        push_reg(out, alloc, module, idx);
        out.push_str(alloc, ";\n");
    } else {
        out.push_str(alloc, "    cvt.u64.");
        out.push_str(alloc, ptx_op_ty(idx_s)?);
        out.push_str(alloc, " %rd_idx, ");
        push_reg(out, alloc, module, idx);
        out.push_str(alloc, ";\n");
    }
    out.push_str(alloc, "    mul.lo.u64 %rd_off, %rd_idx, ");
    push_u32(out, alloc, elem_bytes);
    out.push_str(alloc, ";\n    add.u64 %rd_addr, %v");
    push_u32(out, alloc, buf.0);
    out.push_str(alloc, ", %rd_off;\n");
    Ok(())
}

fn emit_copy_regs<'id, A: Allocator>(
    module: &AirGpuModule<'id>,
    out: &mut UnmanagedString<'id>,
    dsts: &[ValId],
    srcs: &[ValId],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), LowerGpuError> {
    for (&d, &s) in dsts.iter().zip(srcs.iter()) {
        if module.val_ty(d).and_then(AirGpuTy::scalar).is_some() {
            emit_mov(module, out, d, s, alloc)?;
        }
    }
    Ok(())
}

fn emit_mov<'id, A: Allocator>(
    module: &AirGpuModule<'id>,
    out: &mut UnmanagedString<'id>,
    dst: ValId,
    src: ValId,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), LowerGpuError> {
    let Some(s) = module.val_ty(dst).and_then(AirGpuTy::scalar) else {
        return Ok(());
    };
    out.push_str(alloc, "    mov.");
    out.push_str(alloc, ptx_mov_ty(s)?);
    out.push(alloc, ' ');
    push_reg(out, alloc, module, dst);
    out.push_str(alloc, ", ");
    push_reg(out, alloc, module, src);
    out.push_str(alloc, ";\n");
    Ok(())
}

#[inline]
fn ptr_addr_space(module: &AirGpuModule<'_>, buf: ValId) -> AddrSpace {
    match module.val_ty(buf) {
        Some(AirGpuTy::Ptr { space, .. }) => space,
        _ => AddrSpace::Global,
    }
}

#[inline]
fn ptx_space(space: AddrSpace) -> &'static str {
    match space {
        AddrSpace::Shared => "shared",
        AddrSpace::Constant | AddrSpace::Uniform => "const",
        AddrSpace::Private => "local",
        AddrSpace::Global => "global",
    }
}

#[inline]
fn ptx_store_space(space: AddrSpace) -> Result<&'static str, LowerGpuError> {
    Ok(match space {
        AddrSpace::Shared => "shared",
        AddrSpace::Global => "global",
        AddrSpace::Private => "local",
        AddrSpace::Constant | AddrSpace::Uniform => {
            return Err(LowerGpuError::UnsupportedOperation {
                what: "PTX: stores to constant or uniform memory are unsupported",
            });
        }
    })
}

#[inline]
fn ptx_reg_ty(s: ScalarTy) -> Result<&'static str, LowerGpuError> {
    Ok(match s {
        ScalarTy::Bool => ".pred",
        ScalarTy::I32 => ".s32",
        ScalarTy::U32 => ".u32",
        ScalarTy::I64 => ".s64",
        ScalarTy::U64 => ".u64",
        ScalarTy::F32 => ".f32",
        ScalarTy::F64 => ".f64",
        ScalarTy::I8
        | ScalarTy::I16
        | ScalarTy::U8
        | ScalarTy::U16
        | ScalarTy::Fp8
        | ScalarTy::F16
        | ScalarTy::Bf16 => {
            return Err(LowerGpuError::UnsupportedType { ty: s, target: "PTX" });
        }
    })
}

#[inline]
fn ptx_param_ty(s: ScalarTy) -> Result<&'static str, LowerGpuError> {
    Ok(match s {
        ScalarTy::Bool | ScalarTy::U32 => ".u32",
        ScalarTy::I32 => ".s32",
        ScalarTy::I64 => ".s64",
        ScalarTy::U64 => ".u64",
        ScalarTy::F32 => ".f32",
        ScalarTy::F64 => ".f64",
        ScalarTy::I8
        | ScalarTy::I16
        | ScalarTy::U8
        | ScalarTy::U16
        | ScalarTy::Fp8
        | ScalarTy::F16
        | ScalarTy::Bf16 => {
            return Err(LowerGpuError::UnsupportedType { ty: s, target: "PTX" });
        }
    })
}

#[inline]
fn ptx_op_ty(s: ScalarTy) -> Result<&'static str, LowerGpuError> {
    Ok(match s {
        ScalarTy::Bool => "pred",
        ScalarTy::I32 => "s32",
        ScalarTy::U32 => "u32",
        ScalarTy::I64 => "s64",
        ScalarTy::U64 => "u64",
        ScalarTy::F32 => "f32",
        ScalarTy::F64 => "f64",
        ScalarTy::I8
        | ScalarTy::I16
        | ScalarTy::U8
        | ScalarTy::U16
        | ScalarTy::Fp8
        | ScalarTy::F16
        | ScalarTy::Bf16 => {
            return Err(LowerGpuError::UnsupportedType { ty: s, target: "PTX" });
        }
    })
}

#[inline]
fn ptx_mov_ty(s: ScalarTy) -> Result<&'static str, LowerGpuError> {
    Ok(match s {
        ScalarTy::Bool => "pred",
        ScalarTy::I32 | ScalarTy::U32 => "u32",
        ScalarTy::I64 | ScalarTy::U64 => "u64",
        ScalarTy::F32 => "f32",
        ScalarTy::F64 => "f64",
        ScalarTy::I8
        | ScalarTy::I16
        | ScalarTy::U8
        | ScalarTy::U16
        | ScalarTy::Fp8
        | ScalarTy::F16
        | ScalarTy::Bf16 => {
            return Err(LowerGpuError::UnsupportedType { ty: s, target: "PTX" });
        }
    })
}

#[inline]
fn push_reg<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    module: &AirGpuModule<'id>,
    v: ValId,
) {
    if module.val_ty(v) == Some(AirGpuTy::BOOL) {
        out.push_str(alloc, "%p_v");
    } else {
        out.push_str(alloc, "%v");
    }
    push_u32(out, alloc, v.0);
}

#[inline]
const fn hex_char(nibble: u8) -> char {
    match nibble & 0xF {
        0 => '0',
        1 => '1',
        2 => '2',
        3 => '3',
        4 => '4',
        5 => '5',
        6 => '6',
        7 => '7',
        8 => '8',
        9 => '9',
        10 => 'A',
        11 => 'B',
        12 => 'C',
        13 => 'D',
        14 => 'E',
        _ => 'F',
    }
}

fn push_ptx_f32_hex<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    bits: u32,
) {
    out.push_str(alloc, "0f");
    for b in bits.to_be_bytes() {
        out.push(alloc, hex_char(b >> 4));
        out.push(alloc, hex_char(b));
    }
}

fn push_u64<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    mut v: u64,
) {
    if v == 0 {
        out.push(alloc, '0');
        return;
    }
    let mut buf = ['0'; 20];
    let mut len = 0usize;
    for slot in buf.iter_mut() {
        if v == 0 {
            break;
        }
        *slot = char::from(b'0' + u64_low_u8(v % 10));
        v /= 10;
        len += 1;
    }
    if let Some(digits) = buf.get(..len) {
        for &ch in digits.iter().rev() {
            out.push(alloc, ch);
        }
    }
}

#[inline]
fn push_u32<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    v: u32,
) {
    push_u64(out, alloc, u64::from(v));
}

fn push_i64<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    v: i64,
) {
    if v < 0 {
        out.push(alloc, '-');
    }
    push_u64(out, alloc, v.unsigned_abs());
}
