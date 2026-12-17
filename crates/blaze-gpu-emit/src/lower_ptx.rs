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

use blaze_own::cap::{CompactVec, String};
use blaze_own::{Alloc, DropWith, LinearGuard};

use crate::lower_gpu::LowerGpuError;
use crate::numeric::u64_low_u8;
use crate::verify::{MAX_REGION_DEPTH, VerifiedGpuAir};
use crate::gpu::{
    AddrSpace, AirGpuModule, AirGpuTy, BarrierScope, BinaryOp, FusedSink, FusedStage,
    GpuBuiltinKind, MonoidOp, NodeId, NodeKind, NumericPolicy, RangeU32, RegionId, ScalarTy,
    UnaryOp, ValDef, ValId,
};

/// IEEE-754 `f32` bits of `log2(e) = 1.44269504...` for `exp(x) = ex2(x * log2(e))`.
const LOG2_E_F32_BITS: u32 = 0x3FB8_AA3B;

/// Maximum static shared memory per CTA without dynamic-memory opt-in.
pub(crate) const MAX_STATIC_SMEM_BYTES: u32 = 49_152;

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
#[cfg_attr(not(blaze), derive(Clone, Copy, PartialEq, Eq))]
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
pub fn emit_ptx(
    module: &AirGpuModule,
    verified: &VerifiedGpuAir,
    func_idx: usize,
    opts: PtxEmitOpts<'_>,
) -> Result<String, LowerGpuError> using alloc: Alloc<'_> {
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
    if !crate::valid_gpu_identifier(entry_name) {
        return Err(LowerGpuError::UnsupportedOperation {
            what: "PTX: invalid kernel entry identifier",
        });
    }
    let root = func.root_region;
    let root_params = module.region_params(root);
    let [wg_x, wg_y, wg_z] =
        if func.is_gpu_kernel { func.workgroup_size } else { opts.workgroup_size };
    let threads = wg_x.checked_mul(wg_y).and_then(|xy| xy.checked_mul(wg_z));
    if wg_z > 64 || !matches!(threads, Some(1..=1024)) {
        return Err(LowerGpuError::UnsupportedOperation {
            what: "PTX: a block requires 1..=1024 threads and at most 64 z lanes",
        });
    }

    // The verifier gives each region one parent. Only params and node outputs
    // define registers. Region results alias these definitions.
    let mut registers = LinearGuard::new(
        CompactVec::new(),
        |v: CompactVec<ValId>| v.drop_with(alloc),
    );
    // Collect fused pipeline node IDs for register declarations and check for unfused stream ops.
    let mut fused_nodes = LinearGuard::new(
        CompactVec::new(),
        |v: CompactVec<(NodeId, ScalarTy, Option<ScalarTy>)>| v.drop_with(alloc),
    );
    {
        let mut scan_stack =
            LinearGuard::new(CompactVec::new(), |v: CompactVec<RegionId>| v.drop_with(alloc));
        scan_stack.push(root);
        while let Some(rid) = scan_stack.pop() {
            for &value in module.region_params(rid) {
                registers.push(value);
            }
            for &nid in module.region_nodes(rid) {
                for &value in module.node_outputs(nid) {
                    registers.push(value);
                }
                let kind = module.node_kind(nid).ok_or(LowerGpuError::ProofMismatch)?;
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
                        scan_stack.push(then_region);
                        scan_stack.push(else_region);
                    }
                    NodeKind::Switch { arms, default_region, .. } => {
                        scan_stack.push(default_region);
                        for &arm in module.switch_arm_slice(arms) {
                            scan_stack.push(arm.region);
                        }
                    }
                    NodeKind::Tile { body_region, .. } => {
                        // The inline tile path uses captures. Unlike For and If,
                        // it has no binding for formal parameters or outputs.
                        if !module.region_params(body_region).is_empty()
                            || !module.node_outputs(nid).is_empty()
                        {
                            return Err(LowerGpuError::UnsupportedOperation {
                                what: "PTX: tile parameters and outputs require explicit bindings",
                            });
                        }
                        scan_stack.push(body_region);
                    }
                    NodeKind::For { body_region, .. } => {
                        scan_stack.push(body_region);
                    }
                    NodeKind::While { cond_region, body_region, .. } => {
                        scan_stack.push(cond_region);
                        scan_stack.push(body_region);
                    }
                    NodeKind::FusedPipeline { elem, rhs_buf, stages, .. } => {
                        let rhs_s = match rhs_buf {
                            Some(rb) => Some(ptx_pointer(module, rb)?.0),
                            None => None,
                        };
                        fused_nodes.push((nid, elem, rhs_s));
                        for &st in module.fused_stage_slice(stages) {
                            let r = match st {
                                FusedStage::Map { region }
                                | FusedStage::ZipMap { region }
                                | FusedStage::Filter { region } => region,
                            };
                            scan_stack.push(r);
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

    let mut out = LinearGuard::new(String::new(), |s: String| s.drop_with(alloc));

    // PTX header
    out.push_str("// Generated by blaze-gpu-emit from Stage A GPU AIR\n");
    out.push_str(".version ");
    out.push_str(opts.target.ptx_version());
    out.push_str("\n.target ");
    out.push_str(opts.target.sm_arch());
    out.push_str("\n.address_size 64\n\n");

    // Kernel signature
    out.push_str(".visible .entry ");
    out.push_str(entry_name);
    out.push_str("(\n");
    let mut first_param = true;
    for &p in root_params {
        if module.shared_tile(p).is_some() {
            continue;
        }
        let ptx_ty = match module.val_ty(p) {
            Some(AirGpuTy::Ptr { space: AddrSpace::Private, .. }) => {
                return Err(LowerGpuError::UnsupportedOperation {
                    what: "PTX: private storage cannot be passed as a kernel argument",
                });
            }
            Some(AirGpuTy::Ptr { space: AddrSpace::Shared, .. }) => {
                return Err(LowerGpuError::UnsupportedOperation {
                    what: "PTX: shared kernel parameter requires a shared tile declaration",
                });
            }
            Some(AirGpuTy::Ptr {
                space: AddrSpace::Global | AddrSpace::Constant | AddrSpace::Uniform, ..
            }) => ".u64",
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
            out.push_str(",\n");
        }
        first_param = false;
        out.push_str("    .param ");
        out.push_str(ptx_ty);
        out.push_str(" p_v");
        push_u32(&mut out, p.0);
    }
    out.push_str("\n)\n.reqntid ");
    push_u32(&mut out, wg_x);
    out.push_str(", ");
    push_u32(&mut out, wg_y);
    out.push_str(", ");
    push_u32(&mut out, wg_z);
    out.push_str("\n{\n");

    let mut shared_bytes = 0u32;
    for &p in root_params {
        if let (Some(tile), Some(AirGpuTy::Ptr { elem, .. })) =
            (module.shared_tile(p), module.val_ty(p))
        {
            if crate::verify::add_shared_bytes(
                &mut shared_bytes,
                u64::from(tile.shared_bytes),
                elem.byte_width(),
                MAX_STATIC_SMEM_BYTES,
            ).is_err() {
                return Err(LowerGpuError::UnsupportedOperation {
                    what: "PTX: aligned static shared memory exceeds 48 KiB per block",
                });
            }
            out.push_str("    .shared .align ");
            push_u32(&mut out, elem.byte_width());
            out.push_str(" .b8 shared_v");
            push_u32(&mut out, p.0);
            out.push_str("[");
            push_u32(&mut out, tile.shared_bytes);
            out.push_str("];\n");
        }
    }

    // Scratch registers
    out.push_str("    .reg .pred %p_tmp, %p_nan;\n");
    out.push_str("    .reg .u32 %r_cta, %r_ntid, %r_tid, %r_tmp;\n");
    out.push_str("    .reg .u64 %rd_idx, %rd_off, %rd_addr;\n");
    out.push_str("    .reg .f32 %f_tmp;\n");
    out.push_str("    .reg .f64 %fd_tmp;\n");

    for &vid in registers.as_slice() {
        let ty = module.val_ty(vid).ok_or(LowerGpuError::ProofMismatch)?;
        check_ptx_type(ty)?;
        if let Some(s) = ptx_value_scalar(module, vid) {
            out.push_str("    .reg ");
            out.push_str(ptx_reg_ty(s)?);
            out.push(' ');
            push_reg(&mut out, module, vid);
            out.push_str(";\n");
        }
    }
    // Registers for fused pipelines.
    for &(nid, elem, rhs_s) in fused_nodes.as_slice() {
        out.push_str("    .reg .u32 %f_i");
        push_u32(&mut out, nid.0);
        out.push_str(";\n    .reg ");
        out.push_str(ptx_reg_ty(elem)?);
        out.push_str(" %f_cur");
        push_u32(&mut out, nid.0);
        out.push_str(";\n");
        if let Some(rs) = rhs_s {
            out.push_str("    .reg ");
            out.push_str(ptx_reg_ty(rs)?);
            out.push_str(" %f_rhs");
            push_u32(&mut out, nid.0);
            out.push_str(";\n");
        }
    }
    out.push_str("\n");

    // Load entry parameters into registers.
    for &p in root_params {
        if module.shared_tile(p).is_some() {
            out.push_str("    mov.u64 %v");
            push_u32(&mut out, p.0);
            out.push_str(", shared_v");
            push_u32(&mut out, p.0);
            out.push_str(";\n");
            continue;
        }
        match module.val_ty(p) {
            Some(AirGpuTy::Ptr { .. }) => {
                out.push_str("    ld.param.u64 %v");
                push_u32(&mut out, p.0);
                out.push_str(", [p_v");
                push_u32(&mut out, p.0);
                out.push_str("];\n");
            }
            Some(AirGpuTy::Scalar(ScalarTy::Bool)) => {
                out.push_str("    ld.param.u32 %r_tmp, [p_v");
                push_u32(&mut out, p.0);
                out.push_str("];\n    setp.ne.u32 ");
                push_reg(&mut out, module, p);
                out.push_str(", %r_tmp, 0;\n");
            }
            Some(AirGpuTy::Scalar(s)) => {
                out.push_str("    ld.param.");
                out.push_str(ptx_op_ty(s)?);
                out.push_str(" ");
                push_reg(&mut out, module, p);
                out.push_str(", [p_v");
                push_u32(&mut out, p.0);
                out.push_str("];\n");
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
        LinearGuard::new(CompactVec::new(), |v: CompactVec<PtxFrame>| v.drop_with(alloc));
    stack.push(PtxFrame { region: root, next_node: 0, finish: PtxFinish::FuncRoot });

    while let Some(top) = stack.as_mut_slice().last_mut() {
        let rid = top.region;
        let nodes = module.region_nodes(rid);

        if let Some(&nid) = nodes.get(top.next_node) {
            top.next_node += 1;
            let kind = module.node_kind(nid).ok_or(LowerGpuError::ProofMismatch)?;
            let policy =
                module.node_policies().get(nid.index()).copied().ok_or(LowerGpuError::ProofMismatch)?;
            let outs = module.node_outputs(nid);
            let out_range = *module.node_output_ranges().get(nid.index())
                .ok_or(LowerGpuError::ProofMismatch)?;
            // Verification rejects repeated nodes, so the node ID uniquely names its labels.
            let lbl = nid.0;

            match kind {
                NodeKind::If { cond, inputs, then_region, else_region } => {
                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_REGION_DEPTH });
                    }
                    out.push_str("    @!");
                    push_reg(&mut out, module, cond);
                    out.push_str(" bra L_else_");
                    push_u32(&mut out, lbl);
                    out.push_str(";\n");

                    emit_copy_regs(
                        module,
                        &mut out,
                        module.region_params(then_region),
                        module.val_slice(inputs),
                    )?;
                    stack.push(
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
                    let arm_slice = module.switch_arm_slice(arms);
                    let sc_s = module
                        .val_ty(scrutinee)
                        .and_then(AirGpuTy::scalar)
                        .ok_or(LowerGpuError::ProofMismatch)?;
                    for (i, arm) in arm_slice.iter().enumerate() {
                        out.push_str("    setp.eq.");
                        out.push_str(ptx_op_ty(sc_s)?);
                        out.push_str(" %p_tmp, ");
                        push_reg(&mut out, module, scrutinee);
                        out.push_str(", ");
                        push_u64(&mut out, arm.value);
                        out.push_str(";\n    @%p_tmp bra L_sw_arm_");
                        push_u32(&mut out, lbl);
                        out.push('_');
                        let Ok(arm_index) = u32::try_from(i) else {
                            return Err(LowerGpuError::ProofMismatch);
                        };
                        push_u32(&mut out, arm_index);
                        out.push_str(";\n");
                    }
                    out.push_str("    bra L_sw_def_");
                    push_u32(&mut out, lbl);
                    out.push_str(";\n");

                    if let Some(&first_arm) = arm_slice.first() {
                        out.push_str("L_sw_arm_");
                        push_u32(&mut out, lbl);
                        out.push_str("_0:\n");
                        emit_copy_regs(
                            module,
                            &mut out,
                            module.region_params(first_arm.region),
                            module.val_slice(inputs),
                        )?;
                        stack.push(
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
                        out.push_str("L_sw_def_");
                        push_u32(&mut out, lbl);
                        out.push_str(":\n");
                        emit_copy_regs(
                            module,
                            &mut out,
                            module.region_params(default_region),
                            module.val_slice(inputs),
                        )?;
                        stack.push(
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
                    let (&iv_val, carried) = module.region_params(body_region).split_first()
                        .ok_or(LowerGpuError::ProofMismatch)?;
                    let iv_scalar = module.val_ty(iv_val).and_then(AirGpuTy::scalar)
                        .ok_or(LowerGpuError::ProofMismatch)?;

                    emit_copy_regs(module, &mut out, outs, module.val_slice(init_vals))?;
                    emit_mov(module, &mut out, iv_val, start)?;

                    out.push_str("L_for_hdr_");
                    push_u32(&mut out, lbl);
                    out.push_str(":\n    setp.lt.");
                    out.push_str(ptx_op_ty(iv_scalar)?);
                    out.push_str(" %p_tmp, ");
                    push_reg(&mut out, module, iv_val);
                    out.push_str(", ");
                    push_reg(&mut out, module, end);
                    out.push_str(";\n    @!%p_tmp bra L_for_exit_");
                    push_u32(&mut out, lbl);
                    out.push_str(";\n");

                    emit_copy_regs(module, &mut out, carried, outs)?;
                    stack.push(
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
                    emit_copy_regs(module, &mut out, outs, module.val_slice(init_vals))?;

                    out.push_str("L_while_hdr_");
                    push_u32(&mut out, lbl);
                    out.push_str(":\n");
                    emit_copy_regs(
                        module,
                        &mut out,
                        module.region_params(cond_region),
                        outs,
                    )?;

                    stack.push(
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
                        PtxFrame { region: body_region, next_node: 0, finish: PtxFinish::TileBody },
                    );
                }

                NodeKind::FusedPipeline {
                    source_buf, rhs_buf, len, elem, stages, sink, ..
                } => {
                    emit_ptx_fused_pipeline(
                        module, &mut out, nid, source_buf, rhs_buf, len, elem, stages, sink, outs,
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
                    emit_ptx_simple_node(module, &mut out, kind, policy, outs)?;
                }
            }
        } else {
            let Some(frame) = stack.pop() else {
                break;
            };
            let results = module.region_results(frame.region);
            match frame.finish {
                PtxFinish::FuncRoot => {
                    out.push_str("    ret;\n}\n");
                }
                PtxFinish::IfThen { else_region, label_id, inputs, node_outputs } => {
                    emit_copy_regs(
                        module,
                        &mut out,
                        module.val_slice(node_outputs),
                        results,
                    )?;
                    out.push_str("    bra L_merge_");
                    push_u32(&mut out, label_id);
                    out.push_str(";\nL_else_");
                    push_u32(&mut out, label_id);
                    out.push_str(":\n");
                    emit_copy_regs(
                        module,
                        &mut out,
                        module.region_params(else_region),
                        module.val_slice(inputs),
                    )?;
                    stack.push(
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
                    )?;
                    out.push_str("L_merge_");
                    push_u32(&mut out, label_id);
                    out.push_str(":\n");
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
                    )?;
                    out.push_str("    bra L_merge_");
                    push_u32(&mut out, label_id);
                    out.push_str(";\n");
                    let arm_slice = module.switch_arm_slice(arms);
                    if let Some(&arm) = arm_slice.get(next_arm) {
                        out.push_str("L_sw_arm_");
                        push_u32(&mut out, label_id);
                        out.push('_');
                        let Ok(arm_index) = u32::try_from(next_arm) else {
                            return Err(LowerGpuError::ProofMismatch);
                        };
                        push_u32(&mut out, arm_index);
                        out.push_str(":\n");
                        emit_copy_regs(
                            module,
                            &mut out,
                            module.region_params(arm.region),
                            module.val_slice(inputs),
                        )?;
                        stack.push(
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
                        out.push_str("L_sw_def_");
                        push_u32(&mut out, label_id);
                        out.push_str(":\n");
                        emit_copy_regs(
                            module,
                            &mut out,
                            module.region_params(default_region),
                            module.val_slice(inputs),
                        )?;
                        stack.push(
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
                    )?;
                    out.push_str("    add.");
                    out.push_str(ptx_op_ty(iv_scalar)?);
                    out.push_str(" ");
                    push_reg(&mut out, module, iv_val);
                    out.push_str(", ");
                    push_reg(&mut out, module, iv_val);
                    out.push_str(", ");
                    push_reg(&mut out, module, step_val);
                    out.push_str(";\n    bra L_for_hdr_");
                    push_u32(&mut out, label_id);
                    out.push_str(";\nL_for_exit_");
                    push_u32(&mut out, label_id);
                    out.push_str(":\n");
                }
                PtxFinish::WhileCond { body_region, label_id, node_outputs } => {
                    out.push_str("    @!");
                    push_reg(&mut out, module, *results.first().ok_or(LowerGpuError::ProofMismatch)?);
                    out.push_str(" bra L_while_exit_");
                    push_u32(&mut out, label_id);
                    out.push_str(";\n");
                    emit_copy_regs(
                        module,
                        &mut out,
                        module.region_params(body_region),
                        module.val_slice(node_outputs),
                    )?;
                    stack.push(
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
                    )?;
                    out.push_str("    bra L_while_hdr_");
                    push_u32(&mut out, label_id);
                    out.push_str(";\nL_while_exit_");
                    push_u32(&mut out, label_id);
                    out.push_str(":\n");
                }
                PtxFinish::TileBody => {}
            }
        }
    }

    Ok(LinearGuard::dismiss(out))
}

fn emit_ptx_fused_pipeline(
    module: &AirGpuModule,
    out: &mut String,
    nid: NodeId,
    source_buf: ValId,
    rhs_buf: Option<ValId>,
    len: u32,
    elem: ScalarTy,
    stages: RangeU32,
    sink: FusedSink,
    outs: &[ValId],
) -> Result<(), LowerGpuError> using alloc: Alloc<'_> {
    let acc_val = *outs.first().ok_or(LowerGpuError::ProofMismatch)?;
    let acc_scalar = module.val_ty(acc_val).and_then(AirGpuTy::scalar)
        .ok_or(LowerGpuError::ProofMismatch)?;

    match sink {
        FusedSink::Reduce { init, .. } | FusedSink::Scan { init, .. } => {
            emit_mov(module, out, acc_val, init)?;
        }
        FusedSink::Store { .. } => {
            out.push_str("    mov.u32 ");
            push_reg(out, module, acc_val);
            out.push_str(", 0;\n");
        }
    }

    out.push_str("    mov.u32 %f_i");
    push_u32(out, nid.0);
    out.push_str(", 0;\nL_fused_hdr_");
    push_u32(out, nid.0);
    out.push_str(":\n    setp.lt.u32 %p_tmp, %f_i");
    push_u32(out, nid.0);
    out.push_str(", ");
    push_u32(out, len);
    out.push_str(";\n    @!%p_tmp bra L_fused_exit_");
    push_u32(out, nid.0);
    out.push_str(";\n");

    // Load `source_buf[f_i]`.
    let (_, src_space) = ptx_pointer(module, source_buf)?;
    emit_ptx_idx_addr_reg(out, source_buf, nid.0, elem.byte_width());
    out.push_str("    ld.");
    out.push_str(ptx_space(src_space));
    out.push('.');
    out.push_str(ptx_op_ty(elem)?);
    out.push_str(" %f_cur");
    push_u32(out, nid.0);
    out.push_str(", [%rd_addr];\n");

    if let Some(rb) = rhs_buf {
        let (re, r_space) = ptx_pointer(module, rb)?;
        emit_ptx_idx_addr_reg(out, rb, nid.0, re.byte_width());
        out.push_str("    ld.");
        out.push_str(ptx_space(r_space));
        out.push('.');
        out.push_str(ptx_op_ty(re)?);
        out.push_str(" %f_rhs");
        push_u32(out, nid.0);
        out.push_str(", [%rd_addr];\n");
    }

    // Only the source load uses %f_cur. A map may change width or produce
    // a predicate, so retain its already-typed SSA result through filters.
    let mut current = None;
    let mut cur_scalar = elem;
    for &stage in module.fused_stage_slice(stages) {
        let region = match stage {
            FusedStage::Map { region }
            | FusedStage::ZipMap { region }
            | FusedStage::Filter { region } => region,
        };
        let (&first, rest) = module.region_params(region).split_first()
            .ok_or(LowerGpuError::ProofMismatch)?;
        out.push_str("    mov.");
        out.push_str(ptx_mov_ty(cur_scalar)?);
        out.push(' ');
        push_reg(out, module, first);
        out.push_str(", ");
        push_fused_current(out, module, nid, current);
        out.push_str(";\n");
        if let FusedStage::ZipMap { .. } = stage {
            let rhs_param = *rest.first().ok_or(LowerGpuError::ProofMismatch)?;
            let rhs = module.val_ty(rhs_param).and_then(AirGpuTy::scalar)
                .ok_or(LowerGpuError::ProofMismatch)?;
            out.push_str("    mov.");
            out.push_str(ptx_mov_ty(rhs)?);
            out.push(' ');
            push_reg(out, module, rhs_param);
            out.push_str(", %f_rhs");
            push_u32(out, nid.0);
            out.push_str(";\n");
        }
        emit_ptx_pure_region(module, out, region)?;
        let result = *module.region_results(region).first().ok_or(LowerGpuError::ProofMismatch)?;
        if let FusedStage::Filter { .. } = stage {
            out.push_str("    @!");
            push_reg(out, module, result);
            out.push_str(" bra L_fused_cont_");
            push_u32(out, nid.0);
            out.push_str(";\n");
        } else {
            current = Some(result);
            cur_scalar = module.val_ty(result).and_then(AirGpuTy::scalar)
                .ok_or(LowerGpuError::ProofMismatch)?;
        }
    }

    match sink {
        FusedSink::Reduce { op, .. } => {
            emit_ptx_monoid_update(module, out, op, acc_scalar, acc_val, nid, current)?;
        }
        FusedSink::Scan { op, out_buf, inclusive, .. } => {
            let (_, dst_space) = ptx_pointer(module, out_buf)?;
            if !inclusive {
                emit_ptx_idx_addr_reg(out, out_buf, nid.0, cur_scalar.byte_width());
                out.push_str("    st.");
                out.push_str(ptx_store_space(dst_space)?);
                out.push('.');
                out.push_str(ptx_op_ty(cur_scalar)?);
                out.push_str(" [%rd_addr], ");
                push_reg(out, module, acc_val);
                out.push_str(";\n");
            }
            emit_ptx_monoid_update(module, out, op, acc_scalar, acc_val, nid, current)?;
            if inclusive {
                emit_ptx_idx_addr_reg(out, out_buf, nid.0, cur_scalar.byte_width());
                out.push_str("    st.");
                out.push_str(ptx_store_space(dst_space)?);
                out.push('.');
                out.push_str(ptx_op_ty(cur_scalar)?);
                out.push_str(" [%rd_addr], ");
                push_reg(out, module, acc_val);
                out.push_str(";\n");
            }
        }
        FusedSink::Store { out_buf } => {
            let (_, dst_space) = ptx_pointer(module, out_buf)?;
            emit_ptx_val_addr(module, out, out_buf, acc_val, cur_scalar.byte_width())?;
            out.push_str("    st.");
            out.push_str(ptx_store_space(dst_space)?);
            out.push('.');
            out.push_str(ptx_op_ty(cur_scalar)?);
            out.push_str(" [%rd_addr], ");
            push_fused_current(out, module, nid, current);
            out.push_str(";\n    add.u32 ");
            push_reg(out, module, acc_val);
            out.push_str(", ");
            push_reg(out, module, acc_val);
            out.push_str(", 1;\n");
        }
    }

    out.push_str("L_fused_cont_");
    push_u32(out, nid.0);
    out.push_str(":\n    add.u32 %f_i");
    push_u32(out, nid.0);
    out.push_str(", %f_i");
    push_u32(out, nid.0);
    out.push_str(", 1;\n    bra L_fused_hdr_");
    push_u32(out, nid.0);
    out.push_str(";\nL_fused_exit_");
    push_u32(out, nid.0);
    out.push_str(":\n");
    Ok(())
}

fn push_fused_current(
    out: &mut String,
    module: &AirGpuModule,
    nid: NodeId,
    current: Option<ValId>,
) using alloc: Alloc<'_> {
    if let Some(value) = current {
        push_reg(out, module, value);
    } else {
        out.push_str("%f_cur");
        push_u32(out, nid.0);
    }
}

fn emit_ptx_monoid_update(
    module: &AirGpuModule,
    out: &mut String,
    op: MonoidOp,
    scalar: ScalarTy,
    acc_val: ValId,
    nid: NodeId,
    current: Option<ValId>,
) -> Result<(), LowerGpuError> using alloc: Alloc<'_> {
    if scalar == ScalarTy::Bool {
        return Err(LowerGpuError::UnsupportedOperation {
            what: "PTX: arithmetic monoids cannot operate on predicates",
        });
    }
    let mn = match (op, scalar.is_float()) {
        (MonoidOp::Add, true) => "add.rn.",
        (MonoidOp::Add, false) => "add.",
        (MonoidOp::Mul, true) => "mul.rn.",
        (MonoidOp::Mul, false) => "mul.lo.",
        (MonoidOp::Min, false) => "min.",
        (MonoidOp::Max, false) => "max.",
        (MonoidOp::Min | MonoidOp::Max, true) => {
            // Like combine_f32, propagate either NaN and take the right
            // operand on ties (including -0 and +0 in either order).
            let ty = ptx_op_ty(scalar)?;
            let win = if op == MonoidOp::Min { "lt" } else { "gt" };
            for (cmp, pred) in [("nan", "%p_nan"), (win, "%p_tmp")] {
                out.push_str("    setp.");
                out.push_str(cmp);
                out.push('.');
                out.push_str(ty);
                out.push(' ');
                out.push_str(pred);
                out.push_str(", ");
                push_reg(out, module, acc_val);
                out.push_str(", ");
                push_fused_current(out, module, nid, current);
                out.push_str(";\n");
            }
            out.push_str("    selp.");
            out.push_str(ty);
            out.push(' ');
            push_reg(out, module, acc_val);
            out.push_str(", ");
            push_reg(out, module, acc_val);
            out.push_str(", ");
            push_fused_current(out, module, nid, current);
            out.push_str(", %p_tmp;\n    @%p_nan mov.");
            out.push_str(ty);
            out.push(' ');
            push_reg(out, module, acc_val);
            out.push_str(if scalar == ScalarTy::F64 {
                ", 0d7FF8000000000000;\n"
            } else {
                ", 0f7FC00000;\n"
            });
            return Ok(());
        }
    };
    out.push_str("    ");
    out.push_str(mn);
    out.push_str(ptx_op_ty(scalar)?);
    out.push(' ');
    push_reg(out, module, acc_val);
    out.push_str(", ");
    push_reg(out, module, acc_val);
    out.push_str(", ");
    push_fused_current(out, module, nid, current);
    out.push_str(";\n");
    Ok(())
}

fn emit_ptx_pure_region(
    module: &AirGpuModule,
    out: &mut String,
    region: RegionId,
) -> Result<(), LowerGpuError> using alloc: Alloc<'_> {
    for &nid in module.region_nodes(region) {
        let kind = module.node_kind(nid).ok_or(LowerGpuError::ProofMismatch)?;
        let policy =
            module.node_policies().get(nid.index()).copied().ok_or(LowerGpuError::ProofMismatch)?;
        let outs = module.node_outputs(nid);
        emit_ptx_simple_node(module, out, kind, policy, outs)?;
    }
    Ok(())
}

fn emit_ptx_simple_node(
    module: &AirGpuModule,
    out: &mut String,
    kind: NodeKind,
    policy: NumericPolicy,
    outs: &[ValId],
) -> Result<(), LowerGpuError> using alloc: Alloc<'_> {
    // Stores and barriers need no destination. Require one only on value-producing paths.
    let output = outs.first().copied().ok_or(LowerGpuError::ProofMismatch);
    match kind {
        NodeKind::ConstI32(v) => {
            out.push_str("    mov.s32 ");
            push_reg(out, module, output?);
            out.push_str(", ");
            push_i64(out, i64::from(v));
            out.push_str(";\n");
        }
        NodeKind::ConstU32(v) => {
            out.push_str("    mov.u32 ");
            push_reg(out, module, output?);
            out.push_str(", ");
            push_u32(out, v);
            out.push_str(";\n");
        }
        NodeKind::ConstI64(v) => {
            out.push_str("    mov.s64 ");
            push_reg(out, module, output?);
            out.push_str(", ");
            push_i64(out, v);
            out.push_str(";\n");
        }
        NodeKind::ConstF32(bits) => {
            out.push_str("    mov.f32 ");
            push_reg(out, module, output?);
            out.push_str(", ");
            push_ptx_f32_hex(out, bits);
            out.push_str(";\n");
        }
        NodeKind::ConstBool(v) => {
            out.push_str(if v { "    setp.eq.u32 " } else { "    setp.ne.u32 " });
            push_reg(out, module, output?);
            out.push_str(", 0, 0;\n");
        }
        NodeKind::GpuThreadId { axis } => {
            emit_ptx_builtin(module, out, GpuBuiltinKind::GlobalId, axis, output?);
        }
        NodeKind::GpuBuiltin { kind: bk, axis } => {
            emit_ptx_builtin(module, out, bk, axis, output?);
        }
        NodeKind::Barrier { scope, .. } => {
            // Both synchronizing forms order prior shared and global accesses
            // among participants. No device-wide rendezvous is requested.
            out.push_str(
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
            let dst = output?;
            let src_s = module.val_ty(arg).and_then(AirGpuTy::scalar)
                .ok_or(LowerGpuError::ProofMismatch)?;
            let dst_s = module.val_ty(dst).and_then(AirGpuTy::scalar)
                .ok_or(LowerGpuError::ProofMismatch)?;
            match op {
                UnaryOp::Neg => {
                    out.push_str("    neg.");
                    out.push_str(ptx_op_ty(dst_s)?);
                    out.push(' ');
                    push_reg(out, module, dst);
                    out.push_str(", ");
                    push_reg(out, module, arg);
                    out.push_str(";\n");
                }
                UnaryOp::Not => {
                    out.push_str(
                        match src_s {
                            ScalarTy::Bool => "    not.pred ",
                            ScalarTy::I64 | ScalarTy::U64 => "    not.b64 ",
                            ScalarTy::I8 | ScalarTy::I16 | ScalarTy::I32 | ScalarTy::U8
                            | ScalarTy::U16 | ScalarTy::U32 | ScalarTy::Fp8 | ScalarTy::F16
                            | ScalarTy::Bf16 | ScalarTy::F32 | ScalarTy::F64 => "    not.b32 ",
                        },
                    );
                    push_reg(out, module, dst);
                    out.push_str(", ");
                    push_reg(out, module, arg);
                    out.push_str(";\n");
                }
                UnaryOp::Abs => {
                    if src_s.is_float() || src_s.is_signed_int() {
                        out.push_str("    abs.");
                        out.push_str(ptx_op_ty(dst_s)?);
                        out.push(' ');
                        push_reg(out, module, dst);
                        out.push_str(", ");
                        push_reg(out, module, arg);
                        out.push_str(";\n");
                    } else {
                        emit_mov(module, out, dst, arg)?;
                    }
                }
                UnaryOp::Sqrt | UnaryOp::Rsqrt => {
                    out.push_str("    sqrt.rn.");
                    out.push_str(ptx_op_ty(dst_s)?);
                    out.push(' ');
                    push_reg(out, module, dst);
                    out.push_str(", ");
                    push_reg(out, module, arg);
                    out.push_str(";\n");
                    if op == UnaryOp::Rsqrt {
                        // Match the LIR's two rounded operations, including
                        // the sign of zero. rsqrt.approx loses f64 precision.
                        out.push_str("    div.rn.");
                        out.push_str(ptx_op_ty(dst_s)?);
                        out.push(' ');
                        push_reg(out, module, dst);
                        out.push_str(if dst_s == ScalarTy::F64 {
                            ", 0d3FF0000000000000, "
                        } else {
                            ", 0f3F800000, "
                        });
                        push_reg(out, module, dst);
                        out.push_str(";\n");
                    }
                }
                UnaryOp::Exp | UnaryOp::Sin | UnaryOp::Cos if src_s != ScalarTy::F32 => {
                    return Err(LowerGpuError::UnsupportedOperation {
                        what: "PTX: exp, sin and cos require f32 operands",
                    });
                }
                UnaryOp::Exp => {
                    if policy.fast_exp_ulp == 0 {
                        return Err(LowerGpuError::UnsupportedOperation {
                            what: "PTX: correctly rounded exp cannot use ex2.approx",
                        });
                    }
                    out.push_str("    mul.rn.f32 %f_tmp, ");
                    push_reg(out, module, arg);
                    out.push_str(", ");
                    push_ptx_f32_hex(out, LOG2_E_F32_BITS);
                    out.push_str(";\n    ex2.approx.f32 ");
                    push_reg(out, module, dst);
                    out.push_str(", %f_tmp;\n");
                }
                UnaryOp::Sin => {
                    out.push_str("    sin.approx.f32 ");
                    push_reg(out, module, dst);
                    out.push_str(", ");
                    push_reg(out, module, arg);
                    out.push_str(";\n");
                }
                UnaryOp::Cos => {
                    out.push_str("    cos.approx.f32 ");
                    push_reg(out, module, dst);
                    out.push_str(", ");
                    push_reg(out, module, arg);
                    out.push_str(";\n");
                }
                UnaryOp::Floor => {
                    out.push_str("    cvt.rmi.");
                    out.push_str(ptx_op_ty(dst_s)?);
                    out.push('.');
                    out.push_str(ptx_op_ty(src_s)?);
                    out.push(' ');
                    push_reg(out, module, dst);
                    out.push_str(", ");
                    push_reg(out, module, arg);
                    out.push_str(";\n");
                }
                UnaryOp::Fract => {
                    let tmp = if dst_s == ScalarTy::F64 { "%fd_tmp" } else { "%f_tmp" };
                    out.push_str("    cvt.rmi.");
                    out.push_str(ptx_op_ty(dst_s)?);
                    out.push('.');
                    out.push_str(ptx_op_ty(src_s)?);
                    out.push(' ');
                    out.push_str(tmp);
                    out.push_str(", ");
                    push_reg(out, module, arg);
                    out.push_str(";\n    sub.rn.");
                    out.push_str(ptx_op_ty(dst_s)?);
                    out.push(' ');
                    push_reg(out, module, dst);
                    out.push_str(", ");
                    push_reg(out, module, arg);
                    out.push_str(", ");
                    out.push_str(tmp);
                    out.push_str(";\n");
                }
                UnaryOp::Cast(_) => {
                    if src_s == dst_s {
                        emit_mov(module, out, dst, arg)?;
                    } else if src_s == ScalarTy::Bool {
                        out.push_str("    selp.");
                        out.push_str(ptx_op_ty(dst_s)?);
                        out.push(' ');
                        push_reg(out, module, dst);
                        out.push_str(
                            match dst_s {
                                ScalarTy::F32 => ", 0f3F800000, 0f00000000, ",
                                ScalarTy::F64 => ", 0d3FF0000000000000, 0d0000000000000000, ",
                                ScalarTy::Bool | ScalarTy::I8 | ScalarTy::I16
                                | ScalarTy::I32 | ScalarTy::I64 | ScalarTy::U8
                                | ScalarTy::U16 | ScalarTy::U32 | ScalarTy::U64
                                | ScalarTy::Fp8 | ScalarTy::F16 | ScalarTy::Bf16 => ", 1, 0, ",
                            },
                        );
                        push_reg(out, module, arg);
                        out.push_str(";\n");
                    } else if dst_s == ScalarTy::Bool {
                        out.push_str(if src_s.is_float() { "    setp.neu." } else { "    setp.ne." });
                        out.push_str(ptx_op_ty(src_s)?);
                        out.push(' ');
                        push_reg(out, module, dst);
                        out.push_str(", ");
                        push_reg(out, module, arg);
                        out.push_str(
                            match src_s {
                                ScalarTy::F32 => ", 0f00000000;\n",
                                ScalarTy::F64 => ", 0d0000000000000000;\n",
                                ScalarTy::Bool | ScalarTy::I8 | ScalarTy::I16
                                | ScalarTy::I32 | ScalarTy::I64 | ScalarTy::U8
                                | ScalarTy::U16 | ScalarTy::U32 | ScalarTy::U64
                                | ScalarTy::Fp8 | ScalarTy::F16 | ScalarTy::Bf16 => ", 0;\n",
                            },
                        );
                    } else {
                        out.push_str("    cvt.");
                        if dst_s.is_float() && !src_s.is_float() {
                            out.push_str("rn.");
                        } else if !dst_s.is_float() && src_s.is_float() {
                            out.push_str("rzi.");
                        } else if src_s == ScalarTy::F64 && dst_s == ScalarTy::F32 {
                            out.push_str("rn.");
                        }
                        out.push_str(ptx_op_ty(dst_s)?);
                        out.push('.');
                        out.push_str(ptx_op_ty(src_s)?);
                        out.push(' ');
                        push_reg(out, module, dst);
                        out.push_str(", ");
                        push_reg(out, module, arg);
                        out.push_str(";\n");
                        if src_s.is_float() && !dst_s.is_float() {
                            // AIR maps NaN to zero. PTX cvt can return an
                            // integer indefinite value for wide conversions.
                            out.push_str("    setp.nan.");
                            out.push_str(ptx_op_ty(src_s)?);
                            out.push_str(" %p_nan, ");
                            push_reg(out, module, arg);
                            out.push_str(", ");
                            push_reg(out, module, arg);
                            out.push_str(";\n    @%p_nan mov.");
                            out.push_str(ptx_mov_ty(dst_s)?);
                            out.push(' ');
                            push_reg(out, module, dst);
                            out.push_str(", 0;\n");
                        }
                    }
                }
            }
        }
        NodeKind::Binary { op, lhs, rhs } => {
            let dst = output?;
            let s = module.val_ty(lhs).and_then(AirGpuTy::scalar)
                .ok_or(LowerGpuError::ProofMismatch)?;

            // NumericPolicy-aware FMA contraction: when `contract_fma` is enabled and `Add`
            // consumes a float `Mul(a, b)`, emit `fma.rn.f32` / `fma.rn.f64`.
            if op == BinaryOp::Add && s.is_float() && policy.contract_fma {
                if let Some((a, b, c)) = match_fma_operands(module, lhs, rhs) {
                    out.push_str("    fma.rn.");
                    out.push_str(ptx_op_ty(s)?);
                    out.push(' ');
                    push_reg(out, module, dst);
                    out.push_str(", ");
                    push_reg(out, module, a);
                    out.push_str(", ");
                    push_reg(out, module, b);
                    out.push_str(", ");
                    push_reg(out, module, c);
                    out.push_str(";\n");
                    return Ok(());
                }
            }

            if s == ScalarTy::Bool {
                let mnemonic = match op {
                    BinaryOp::And => "    and.pred ",
                    BinaryOp::Or => "    or.pred ",
                    BinaryOp::Eq | BinaryOp::Ne | BinaryOp::Xor => "    xor.pred ",
                    BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div
                    | BinaryOp::Rem | BinaryOp::Min | BinaryOp::Max | BinaryOp::Shl
                    | BinaryOp::Shr | BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt
                    | BinaryOp::Ge | BinaryOp::Pow | BinaryOp::Atan2 => {
                        return Err(LowerGpuError::UnsupportedOperation {
                            what: "PTX: invalid boolean binary operation",
                        });
                    }
                };
                out.push_str(mnemonic);
                push_reg(out, module, dst);
                out.push_str(", ");
                push_reg(out, module, lhs);
                out.push_str(", ");
                push_reg(out, module, rhs);
                out.push_str(";\n");
                if op == BinaryOp::Eq {
                    out.push_str("    not.pred ");
                    push_reg(out, module, dst);
                    out.push_str(", ");
                    push_reg(out, module, dst);
                    out.push_str(";\n");
                }
                return Ok(());
            }

            let comparison = match op {
                BinaryOp::Eq => Some("eq"),
                BinaryOp::Ne if s.is_float() => Some("neu"),
                BinaryOp::Ne => Some("ne"),
                BinaryOp::Lt => Some("lt"),
                BinaryOp::Le => Some("le"),
                BinaryOp::Gt => Some("gt"),
                BinaryOp::Ge => Some("ge"),
                BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div
                | BinaryOp::Rem | BinaryOp::Min | BinaryOp::Max | BinaryOp::And
                | BinaryOp::Or | BinaryOp::Xor | BinaryOp::Shl | BinaryOp::Shr
                | BinaryOp::Pow | BinaryOp::Atan2 => None,
            };
            if let Some(cmp) = comparison {
                out.push_str("    setp.");
                out.push_str(cmp);
                out.push('.');
                out.push_str(ptx_op_ty(s)?);
                out.push(' ');
                push_reg(out, module, dst);
                out.push_str(", ");
                push_reg(out, module, lhs);
                out.push_str(", ");
                push_reg(out, module, rhs);
                out.push_str(";\n");
                return Ok(());
            }

            if s.is_float() {
                // PTX rem is integer-only. Neither lg2/exp2 on negative bases nor
                // a normalized ratio implements the full AIR pow/atan2 domain.
                let mn = match op {
                    BinaryOp::Add => "add.rn.",
                    BinaryOp::Sub => "sub.rn.",
                    BinaryOp::Mul => "mul.rn.",
                    BinaryOp::Div => "div.rn.",
                    BinaryOp::Min => "min.",
                    BinaryOp::Max => "max.",
                    BinaryOp::Rem | BinaryOp::Pow | BinaryOp::Atan2
                    | BinaryOp::And | BinaryOp::Or | BinaryOp::Xor
                    | BinaryOp::Shl | BinaryOp::Shr | BinaryOp::Eq | BinaryOp::Ne
                    | BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                        return Err(LowerGpuError::UnsupportedOperation {
                            what: "PTX: unsupported floating-point binary operation",
                        });
                    }
                };
                out.push_str("    ");
                out.push_str(mn);
                out.push_str(ptx_op_ty(s)?);
                out.push(' ');
                push_reg(out, module, dst);
                out.push_str(", ");
                push_reg(out, module, lhs);
                out.push_str(", ");
                push_reg(out, module, rhs);
                out.push_str(";\n");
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
                    BinaryOp::Shr => ("shr.", ptx_op_ty(s)?),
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
                // PTX clamps excess counts. AIR uses the low five or six
                // bits, and PTX requires a u32 count even for 64-bit data.
                let shift = matches!(op, BinaryOp::Shl | BinaryOp::Shr);
                if shift && s.byte_width() == 8 {
                    out.push_str("    cvt.u32.u64 %r_tmp, ");
                    push_reg(out, module, rhs);
                    out.push_str(";\n    and.b32 %r_tmp, %r_tmp, 63;\n");
                } else if shift {
                    out.push_str("    and.b32 %r_tmp, ");
                    push_reg(out, module, rhs);
                    out.push_str(", 31;\n");
                }
                out.push_str("    ");
                out.push_str(mn);
                out.push_str(ty_str);
                out.push(' ');
                push_reg(out, module, dst);
                out.push_str(", ");
                push_reg(out, module, lhs);
                out.push_str(", ");
                if shift {
                    out.push_str("%r_tmp");
                } else {
                    push_reg(out, module, rhs);
                }
                out.push_str(";\n");
            }
        }
        NodeKind::Select { cond, if_true, if_false } => {
            let dst = output?;
            let dst_s = ptx_value_scalar(module, dst).ok_or(LowerGpuError::UnsupportedOperation {
                what: "PTX: select requires a scalar or pointer result",
            })?;
            if dst_s == ScalarTy::Bool {
                out.push_str("    and.pred ");
                push_reg(out, module, dst);
                out.push_str(", ");
                push_reg(out, module, cond);
                out.push_str(", ");
                push_reg(out, module, if_true);
                out.push_str(";\n    @!");
                push_reg(out, module, cond);
                out.push_str(" or.pred ");
                push_reg(out, module, dst);
                out.push_str(", ");
                push_reg(out, module, if_false);
                out.push_str(", ");
                push_reg(out, module, if_false);
                out.push_str(";\n");
                return Ok(());
            }
            out.push_str("    selp.");
            out.push_str(ptx_op_ty(dst_s)?);
            out.push(' ');
            push_reg(out, module, dst);
            out.push_str(", ");
            push_reg(out, module, if_true);
            out.push_str(", ");
            push_reg(out, module, if_false);
            out.push_str(", ");
            push_reg(out, module, cond);
            out.push_str(";\n");
        }
        NodeKind::Load { buf, idx, .. } | NodeKind::SoaField { base: buf, idx, .. } => {
            let dst = output?;
            let (elem, space) = ptx_pointer(module, buf)?;
            emit_ptx_val_addr(module, out, buf, idx, elem.byte_width())?;
            out.push_str("    ld.");
            out.push_str(ptx_space(space));
            out.push('.');
            out.push_str(ptx_op_ty(elem)?);
            out.push(' ');
            push_reg(out, module, dst);
            out.push_str(", [%rd_addr];\n");
        }
        NodeKind::Store { buf, idx, val, .. } => {
            let (elem, space) = ptx_pointer(module, buf)?;
            emit_ptx_val_addr(module, out, buf, idx, elem.byte_width())?;
            out.push_str("    st.");
            out.push_str(ptx_store_space(space)?);
            out.push('.');
            out.push_str(ptx_op_ty(elem)?);
            out.push_str(" [%rd_addr], ");
            push_reg(out, module, val);
            out.push_str(";\n");
        }
        NodeKind::AtomicAddU32 { buf, idx, val, .. } => {
            emit_ptx_atomic_rmw(
                module,
                out,
                PtxAtomicRmw { dst: output?, buf, idx, val, op_ty: "add.u32", elem_bytes: 4 },
            )?;
        }
        NodeKind::AtomicMinU32 { buf, idx, val, .. } => {
            emit_ptx_atomic_rmw(
                module,
                out,
                PtxAtomicRmw { dst: output?, buf, idx, val, op_ty: "min.u32", elem_bytes: 4 },
            )?;
        }
        NodeKind::AtomicAddU64 { buf, idx, val, .. } => {
            emit_ptx_atomic_rmw(
                module,
                out,
                PtxAtomicRmw { dst: output?, buf, idx, val, op_ty: "add.u64", elem_bytes: 8 },
            )?;
        }
        NodeKind::AtomicMinU64 { buf, idx, val, .. } => {
            emit_ptx_atomic_rmw(
                module,
                out,
                PtxAtomicRmw { dst: output?, buf, idx, val, op_ty: "min.u64", elem_bytes: 8 },
            )?;
        }
        NodeKind::AtomicCasU32 { buf, idx, expected, desired, .. } => {
            let space = ptx_atomic_space(module, buf)?;
            emit_ptx_val_addr(module, out, buf, idx, 4)?;
            out.push_str("    atom.");
            out.push_str(space);
            out.push_str(".cas.b32 ");
            push_reg(out, module, output?);
            out.push_str(", [%rd_addr], ");
            push_reg(out, module, expected);
            out.push_str(", ");
            push_reg(out, module, desired);
            out.push_str(";\n");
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
    module: &AirGpuModule,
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

fn emit_ptx_atomic_rmw(
    module: &AirGpuModule,
    out: &mut String,
    spec: PtxAtomicRmw,
) -> Result<(), LowerGpuError> using alloc: Alloc<'_> {
    let space = ptx_atomic_space(module, spec.buf)?;
    emit_ptx_val_addr(module, out, spec.buf, spec.idx, spec.elem_bytes)?;
    out.push_str("    atom.");
    out.push_str(space);
    out.push('.');
    out.push_str(spec.op_ty);
    out.push(' ');
    push_reg(out, module, spec.dst);
    out.push_str(", [%rd_addr], ");
    push_reg(out, module, spec.val);
    out.push_str(";\n");
    Ok(())
}

fn match_fma_operands(
    module: &AirGpuModule,
    lhs: ValId,
    rhs: ValId,
) -> Option<(ValId, ValId, ValId)> {
    for (product, addend) in [(lhs, rhs), (rhs, lhs)] {
        if let Some(&ValDef::NodeOutput { node, output: 0 }) = module.val_defs().get(product.index()) {
            if let Some(NodeKind::Binary { op: BinaryOp::Mul, lhs: a, rhs: b }) = module.node_kind(node) {
                if module.node_policies().get(node.index()).is_some_and(|p| p.contract_fma) {
                    return Some((a, b, addend));
                }
            }
        }
    }
    None
}

fn emit_ptx_builtin(
    module: &AirGpuModule,
    out: &mut String,
    kind: GpuBuiltinKind,
    axis: u8,
    dst: ValId,
) using alloc: Alloc<'_> {
    let ax = match axis {
        0 => ".x",
        1 => ".y",
        _ => ".z",
    };
    match kind {
        GpuBuiltinKind::GlobalId => {
            out.push_str("    mov.u32 %r_cta, %ctaid");
            out.push_str(ax);
            out.push_str(";\n    mov.u32 %r_ntid, %ntid");
            out.push_str(ax);
            out.push_str(";\n    mov.u32 %r_tid, %tid");
            out.push_str(ax);
            // Match direct PTX grid coordinates. Excess lanes must not wrap to zero.
            out.push_str(";\n    cvt.u64.u32 %rd_idx, %r_tid;\n");
            out.push_str("    mad.wide.u32 %rd_idx, %r_cta, %r_ntid, %rd_idx;\n");
            out.push_str("    cvt.sat.u32.u64 ");
            push_reg(out, module, dst);
            out.push_str(", %rd_idx;\n");
        }
        GpuBuiltinKind::LocalId => {
            out.push_str("    mov.u32 ");
            push_reg(out, module, dst);
            out.push_str(", %tid");
            out.push_str(ax);
            out.push_str(";\n");
        }
        GpuBuiltinKind::WorkgroupId => {
            out.push_str("    mov.u32 ");
            push_reg(out, module, dst);
            out.push_str(", %ctaid");
            out.push_str(ax);
            out.push_str(";\n");
        }
        GpuBuiltinKind::NumWorkgroups => {
            out.push_str("    mov.u32 ");
            push_reg(out, module, dst);
            out.push_str(", %nctaid");
            out.push_str(ax);
            out.push_str(";\n");
        }
    }
}

fn emit_ptx_idx_addr_reg(
    out: &mut String,
    buf: ValId,
    nid: u32,
    elem_bytes: u32,
) using alloc: Alloc<'_> {
    out.push_str("    cvt.u64.u32 %rd_idx, %f_i");
    push_u32(out, nid);
    out.push_str(";\n    mul.lo.u64 %rd_off, %rd_idx, ");
    push_u32(out, elem_bytes);
    out.push_str(";\n    add.u64 %rd_addr, %v");
    push_u32(out, buf.0);
    out.push_str(", %rd_off;\n");
}

fn emit_ptx_val_addr(
    module: &AirGpuModule,
    out: &mut String,
    buf: ValId,
    idx: ValId,
    elem_bytes: u32,
) -> Result<(), LowerGpuError> using alloc: Alloc<'_> {
    let idx_s = module.val_ty(idx).and_then(AirGpuTy::scalar)
        .ok_or(LowerGpuError::ProofMismatch)?;
    if idx_s == ScalarTy::U64 {
        out.push_str("    mov.u64 %rd_idx, ");
        push_reg(out, module, idx);
        out.push_str(";\n");
    } else {
        out.push_str("    cvt.u64.");
        out.push_str(ptx_op_ty(idx_s)?);
        out.push_str(" %rd_idx, ");
        push_reg(out, module, idx);
        out.push_str(";\n");
    }
    out.push_str("    mul.lo.u64 %rd_off, %rd_idx, ");
    push_u32(out, elem_bytes);
    out.push_str(";\n    add.u64 %rd_addr, %v");
    push_u32(out, buf.0);
    out.push_str(", %rd_off;\n");
    Ok(())
}

fn emit_copy_regs(
    module: &AirGpuModule,
    out: &mut String,
    dsts: &[ValId],
    srcs: &[ValId],
) -> Result<(), LowerGpuError> using alloc: Alloc<'_> {
    if dsts.len() != srcs.len() {
        return Err(LowerGpuError::ProofMismatch);
    }
    for (&d, &s) in dsts.iter().zip(srcs.iter()) {
        emit_mov(module, out, d, s)?;
    }
    Ok(())
}

// Pointer ports carry the same 64-bit address through selects and region boundaries.
fn ptx_value_scalar(module: &AirGpuModule, value: ValId) -> Option<ScalarTy> {
    let ty = module.val_ty(value)?;
    if matches!(ty, AirGpuTy::Ptr { .. }) {
        return Some(ScalarTy::U64);
    }
    ty.scalar()
}

fn emit_mov(
    module: &AirGpuModule,
    out: &mut String,
    dst: ValId,
    src: ValId,
) -> Result<(), LowerGpuError> using alloc: Alloc<'_> {
    let Some(s) = ptx_value_scalar(module, dst) else {
        return Ok(());
    };
    out.push_str("    mov.");
    out.push_str(ptx_mov_ty(s)?);
    out.push(' ');
    push_reg(out, module, dst);
    out.push_str(", ");
    push_reg(out, module, src);
    out.push_str(";\n");
    Ok(())
}

#[inline]
fn ptx_pointer(module: &AirGpuModule, buf: ValId) -> Result<(ScalarTy, AddrSpace), LowerGpuError> {
    let Some(AirGpuTy::Ptr { elem, space }) = module.val_ty(buf) else {
        return Err(LowerGpuError::UnsupportedOperation {
            what: "PTX: buffer operand must be a typed pointer",
        });
    };
    Ok((elem, space))
}

#[inline]
fn ptx_space(space: AddrSpace) -> &'static str {
    match space {
        AddrSpace::Shared => "shared",
        // Read-only buffers arrive through the same device-pointer ABI as
        // writable ones. ld.const would interpret the pointer as a constant
        // bank offset, which requires a separately declared .const symbol.
        AddrSpace::Global | AddrSpace::Constant | AddrSpace::Uniform => "global",
        AddrSpace::Private => "local",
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
fn push_reg(
    out: &mut String,
    module: &AirGpuModule,
    v: ValId,
) using alloc: Alloc<'_> {
    if module.val_ty(v) == Some(AirGpuTy::BOOL) {
        out.push_str("%p_v");
    } else {
        out.push_str("%v");
    }
    push_u32(out, v.0);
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

fn push_ptx_f32_hex(
    out: &mut String,
    bits: u32,
) using alloc: Alloc<'_> {
    out.push_str("0f");
    for b in bits.to_be_bytes() {
        out.push(hex_char(b >> 4));
        out.push(hex_char(b));
    }
}

fn push_u64(
    out: &mut String,
    mut v: u64,
) using alloc: Alloc<'_> {
    if v == 0 {
        out.push('0');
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
            out.push(ch);
        }
    }
}

#[inline]
fn push_u32(
    out: &mut String,
    v: u32,
) using alloc: Alloc<'_> {
    push_u64(out, u64::from(v));
}

fn push_i64(
    out: &mut String,
    v: i64,
) using alloc: Alloc<'_> {
    if v < 0 {
        out.push('-');
    }
    push_u64(out, v.unsigned_abs());
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gpu::{EffectMask, RegionKind, Uniformity};
    use crate::verify::verify_module;
    use blaze_own::{Erased, testing::{Counting, TestHeap}};

    #[test]
    fn scalar_operations_preserve_width_or_refuse_unsupported_math() -> Result<(), &'static str> {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            for (ty, op, expected) in [
                (AirGpuTy::I64, BinaryOp::Shr, Some("shr.s64 %v2, %v0, %r_tmp;")),
                (AirGpuTy::U64, BinaryOp::Shr, Some("shr.u64 %v2, %v0, %r_tmp;")),
                (AirGpuTy::U32, BinaryOp::Shr, Some("shr.u32 %v2, %v0, %r_tmp;")),
                (AirGpuTy::I32, BinaryOp::Shr, Some("shr.s32 %v2, %v0, %r_tmp;")),
                (AirGpuTy::U64, BinaryOp::Shl, Some("shl.b64 %v2, %v0, %r_tmp;")),
                (AirGpuTy::F32, BinaryOp::Rem, None),
                (AirGpuTy::F32, BinaryOp::Pow, None),
                (AirGpuTy::F32, BinaryOp::Atan2, None),
            ] {
                let mut m_guard = LinearGuard::new(AirGpuModule::new(), |v| v.drop_with(alloc));
                let m = &mut *m_guard;
                let port = (ty, Uniformity::Uniform, EffectMask::PURE);
                let root = m.create_region(RegionKind::FuncRoot, &[port, port]);
                let lhs = m.region_params(root)[0];
                let rhs = m.region_params(root)[1];
                let node = m.push_node(
                    NodeKind::Binary { op, lhs, rhs },
                    EffectMask::PURE, Uniformity::Uniform, NumericPolicy::STRICT, &[port],
                );
                m.seal_region(root, &[node], &[]);
                m.push_func("binary", root, true, [1, 1, 1]);
                let verified = verify_module(&m).map_err(|e| e.describe())?;
                let emitted = emit_ptx(&m, &verified, 0, PtxEmitOpts::new());
                if let Some(instruction) = expected {
                    let ptx = emitted.map_err(|e| e.describe())?;
                    if ty == AirGpuTy::U64 || ty == AirGpuTy::I64 {
                        assert!(ptx.as_str().contains("cvt.u32.u64 %r_tmp, %v1;"));
                        assert!(ptx.as_str().contains("and.b32 %r_tmp, %r_tmp, 63;"));
                    } else {
                        assert!(ptx.as_str().contains("and.b32 %r_tmp, %v1, 31;"));
                    }
                    assert!(ptx.as_str().contains(instruction));
                    ptx.free();
                } else {
                    assert!(matches!(emitted, Err(LowerGpuError::UnsupportedOperation { .. })));
                }
            }
            for (ty, op) in [
                (AirGpuTy::F32, UnaryOp::Exp),
                (AirGpuTy::F64, UnaryOp::Exp),
                (AirGpuTy::F64, UnaryOp::Sin),
                (AirGpuTy::F64, UnaryOp::Cos),
            ] {
                let mut m_guard = LinearGuard::new(AirGpuModule::new(), |v| v.drop_with(alloc));
                let m = &mut *m_guard;
                let port = (ty, Uniformity::Uniform, EffectMask::PURE);
                let root = m.create_region(RegionKind::FuncRoot, &[port]);
                let arg = m.region_params(root)[0];
                let node = m.push_node(
                    NodeKind::Unary { op, arg },
                    EffectMask::PURE, Uniformity::Uniform, NumericPolicy::STRICT, &[port],
                );
                m.seal_region(root, &[node], &[]);
                m.push_func("unary", root, true, [1, 1, 1]);
                let verified = verify_module(&m).map_err(|e| e.describe())?;
                assert!(matches!(
                    emit_ptx(&m, &verified, 0, PtxEmitOpts::new()),
                    Err(LowerGpuError::UnsupportedOperation { .. })
                ));
            }
        }
        counting.assert_empty();
        Ok(())
    }

    #[test]
    fn static_shared_budget_includes_padding_before_wide_tiles() -> Result<(), &'static str> {
        use crate::gpu::{CuteLayoutAnnotation, CuteTileAnnotation};
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let mut m_guard = LinearGuard::new(AirGpuModule::new(), |v| v.drop_with(alloc));
            let m = &mut *m_guard;
            let port = |elem| (
                AirGpuTy::Ptr { elem, space: AddrSpace::Shared },
                Uniformity::Uniform,
                EffectMask::PURE,
            );
            let root = m.create_region(RegionKind::FuncRoot, &[
                port(ScalarTy::U32), port(ScalarTy::U64), port(ScalarTy::U32),
            ]);
            for (i, shared_bytes) in [4, 8, MAX_STATIC_SMEM_BYTES - 12].into_iter().enumerate() {
                let param = m.region_params(root)[i];
                m.shared_tiles.push((param, CuteTileAnnotation {
                    layout: CuteLayoutAnnotation::new_2d(1, 1, 1, 1),
                    swizzle: None,
                    shared_bytes,
                }));
            }
            m.seal_region(root, &[], &[]);
            m.push_func("padded", root, true, [1, 1, 1]);
            let verified = verify_module(&m).map_err(|e| e.describe())?;
            assert!(matches!(
                emit_ptx(&m, &verified, 0, PtxEmitOpts::new()),
                Err(LowerGpuError::UnsupportedOperation { .. })
            ));
        }
        counting.assert_empty();
        Ok(())
    }

    #[test]
    fn declarations_are_entry_local_and_require_addressable_storage() -> Result<(), &'static str> {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let mut m_guard = LinearGuard::new(AirGpuModule::new(), |v| v.drop_with(alloc));
            let m = &mut *m_guard;
            for (name, ty) in [
                ("chosen", AirGpuTy::U32),
                ("unrelated", AirGpuTy::Scalar(ScalarTy::F16)),
                ("private_ptr", AirGpuTy::Ptr { elem: ScalarTy::U32, space: AddrSpace::Private }),
                ("shared_ptr", AirGpuTy::Ptr { elem: ScalarTy::U32, space: AddrSpace::Shared }),
            ] {
                let root = m.create_region(
                    RegionKind::FuncRoot, &[(ty, Uniformity::Uniform, EffectMask::PURE)],
                );
                m.seal_region(root, &[], &[]);
                m.push_func(name, root, true, [1, 1, 1]);
            }
            let port = (AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE);
            let root = m.create_region(RegionKind::FuncRoot, &[port]);
            let input = m.region_params(root)[0];
            let body_region = m.create_region(RegionKind::TileBody, &[port]);
            m.seal_region(body_region, &[], &[m.region_params(body_region)[0]]);
            let tile = m.push_node(
                NodeKind::Tile {
                    input, tile_m: 1, tile_n: 1, tile_k: 1, body_region, cute_tile: None,
                },
                EffectMask::PURE, Uniformity::Uniform, NumericPolicy::STRICT, &[port],
            );
            m.seal_region(root, &[tile], &[m.node_outputs(tile)[0]]);
            m.push_func("tile_ports", root, true, [1, 1, 1]);
            let verified = verify_module(&m).map_err(|e| e.describe())?;
            let ptx = emit_ptx(&m, &verified, 0, PtxEmitOpts::new()).map_err(|e| e.describe())?;
            assert!(ptx.as_str().contains(".reg .u32 %v0;"));
            assert!(!ptx.as_str().contains(".reg .u64 %v"));
            ptx.free();
            for index in [2, 3, 4] {
                assert!(matches!(
                    emit_ptx(&m, &verified, index, PtxEmitOpts::new()),
                    Err(LowerGpuError::UnsupportedOperation { .. })
                ));
            }
        }
        counting.assert_empty();
        Ok(())
    }

    #[test]
    fn precision_boundaries_survive_ptx_lowering() -> Result<(), &'static str> {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            for policy in [NumericPolicy::STRICT, NumericPolicy::RELAXED] {
                let mut m_guard = LinearGuard::new(AirGpuModule::new(), |v| v.drop_with(alloc));
                let m = &mut *m_guard;
                let port = (AirGpuTy::F64, Uniformity::Uniform, EffectMask::PURE);
                let root = m.create_region(RegionKind::FuncRoot, &[port]);
                let arg = m.region_params(root)[0];
                let mul = m.push_node(
                    NodeKind::Binary { op: BinaryOp::Mul, lhs: arg, rhs: arg },
                    EffectMask::PURE, Uniformity::Uniform, policy, &[port],
                );
                let lhs = m.node_outputs(mul)[0];
                let add = m.push_node(
                    NodeKind::Binary { op: BinaryOp::Add, lhs, rhs: arg },
                    EffectMask::PURE, Uniformity::Uniform, NumericPolicy::RELAXED, &[port],
                );
                let rsqrt = m.push_node(
                    NodeKind::Unary { op: UnaryOp::Rsqrt, arg },
                    EffectMask::PURE, Uniformity::Uniform, NumericPolicy::STRICT, &[port],
                );
                let cast = m.push_node(
                    NodeKind::Unary { op: UnaryOp::Cast(ScalarTy::I64), arg },
                    EffectMask::PURE, Uniformity::Uniform, NumericPolicy::STRICT,
                    &[(AirGpuTy::I64, Uniformity::Uniform, EffectMask::PURE)],
                );
                m.seal_region(root, &[mul, add, rsqrt, cast], &[]);
                m.push_func("precision", root, true, [1, 1, 1]);
                let verified = verify_module(&m).map_err(|e| e.describe())?;
                let ptx = emit_ptx(&m, &verified, 0, PtxEmitOpts::new()).map_err(|e| e.describe())?;
                let src = ptx.as_str();
                assert_eq!(src.contains("fma.rn.f64 %v2"), policy.contract_fma);
                assert_eq!(src.contains("add.rn.f64 %v2"), !policy.contract_fma);
                assert!(src.contains("sqrt.rn.f64 %v3, %v0;"));
                assert!(src.contains("div.rn.f64 %v3, 0d3FF0000000000000, %v3;"));
                assert!(src.contains("setp.nan.f64 %p_nan, %v0, %v0;"));
                assert!(src.contains("@%p_nan mov.u64 %v4, 0;"));
                ptx.free();
            }
        }
        counting.assert_empty();
        Ok(())
    }

    #[test]
    fn fused_reduce_consumes_the_typed_map_result() -> Result<(), &'static str> {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            for (dst, op) in [
                (ScalarTy::U64, MonoidOp::Add),
                (ScalarTy::Bool, MonoidOp::Add),
                (ScalarTy::F32, MonoidOp::Min),
                (ScalarTy::F64, MonoidOp::Max),
            ] {
                let mut m_guard = LinearGuard::new(AirGpuModule::new(), |v| v.drop_with(alloc));
                let m = &mut *m_guard;
                let ptr = AirGpuTy::Ptr { elem: ScalarTy::U32, space: AddrSpace::Constant };
                let result = (AirGpuTy::Scalar(dst), Uniformity::Uniform, EffectMask::PURE);
                let root = m.create_region(RegionKind::FuncRoot, &[
                    (ptr, Uniformity::Uniform, EffectMask::PURE),
                    result,
                    (AirGpuTy::State, Uniformity::Uniform, EffectMask::PURE),
                ]);
                let source_buf = m.region_params(root)[0];
                let init = m.region_params(root)[1];
                let state = m.region_params(root)[2];
                let region = m.create_region(
                    RegionKind::Combinator, &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
                );
                let arg = m.region_params(region)[0];
                let cast = m.push_node(
                    NodeKind::Unary { op: UnaryOp::Cast(dst), arg },
                    EffectMask::PURE, Uniformity::Uniform, NumericPolicy::STRICT, &[result],
                );
                m.seal_region(region, &[cast], &[m.node_outputs(cast)[0]]);
                let stages = m.push_fused_stages(&[FusedStage::Map { region }]);
                let pipeline = m.push_node(
                    NodeKind::FusedPipeline {
                        source_buf, rhs_buf: None, len: 8, elem: ScalarTy::U32, state, stages,
                        sink: FusedSink::Reduce { op, init },
                    },
                    EffectMask::READ_MEM, Uniformity::Uniform, NumericPolicy::STRICT,
                    &[result, (AirGpuTy::State, Uniformity::Uniform, EffectMask::READ_MEM)],
                );
                m.seal_region(root, &[pipeline], &[m.node_outputs(pipeline)[1]]);
                m.push_func("mapped", root, true, [1, 1, 1]);
                let verified = verify_module(&m).map_err(|e| e.describe())?;
                let emitted = emit_ptx(&m, &verified, 0, PtxEmitOpts::new());
                if dst == ScalarTy::Bool {
                    assert!(matches!(emitted, Err(LowerGpuError::UnsupportedOperation { .. })));
                } else {
                    let ptx = emitted.map_err(|e| e.describe())?;
                    assert!(ptx.as_str().contains("ld.global.u32 %f_cur1, [%rd_addr];"));
                    if dst == ScalarTy::F32 {
                        assert!(ptx.as_str().contains("setp.lt.f32 %p_tmp, %v5, %v4;"));
                        assert!(ptx.as_str().contains("selp.f32 %v5, %v5, %v4, %p_tmp;"));
                        assert!(ptx.as_str().contains("@%p_nan mov.f32 %v5, 0f7FC00000;"));
                    } else if dst == ScalarTy::F64 {
                        assert!(ptx.as_str().contains("setp.nan.f64 %p_nan, %v5, %v4;"));
                        assert!(ptx.as_str().contains("setp.gt.f64 %p_tmp, %v5, %v4;"));
                        assert!(ptx.as_str().contains("@%p_nan mov.f64 %v5, 0d7FF8000000000000;"));
                    } else {
                        assert!(ptx.as_str().contains("add.u64 %v5, %v5, %v4;"));
                    }
                    assert!(!ptx.as_str().contains("mov.u64 %f_cur"));
                    ptx.free();
                }
            }
        }
        counting.assert_empty();
        Ok(())
    }

    #[test]
    fn pointer_select_and_branch_ports_keep_full_addresses() -> Result<(), &'static str> {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let mut m_guard = LinearGuard::new(AirGpuModule::new(), |v| v.drop_with(alloc));
            let m = &mut *m_guard;
            let ptr = (
                AirGpuTy::Ptr { elem: ScalarTy::F32, space: AddrSpace::Global },
                Uniformity::Uniform,
                EffectMask::PURE,
            );
            let flag = (AirGpuTy::BOOL, Uniformity::Uniform, EffectMask::PURE);
            let root = m.create_region(RegionKind::FuncRoot, &[flag, ptr, ptr]);
            let cond = m.region_params(root)[0];
            let if_true = m.region_params(root)[1];
            let if_false = m.region_params(root)[2];
            let select = m.push_node(
                NodeKind::Select { cond, if_true, if_false },
                EffectMask::PURE, Uniformity::Uniform, NumericPolicy::STRICT, &[ptr],
            );
            let inputs = m.push_val_list(&[m.node_outputs(select)[0]]);
            let then_region = m.create_region(RegionKind::IfThen, &[ptr]);
            let else_region = m.create_region(RegionKind::IfElse, &[ptr]);
            for region in [then_region, else_region] {
                m.seal_region(region, &[], &[m.region_params(region)[0]]);
            }
            let branch = m.push_node(
                NodeKind::If { cond, inputs, then_region, else_region },
                EffectMask::PURE, Uniformity::Uniform, NumericPolicy::STRICT, &[ptr],
            );
            m.seal_region(root, &[select, branch], &[]);
            m.push_func("addresses", root, true, [1, 1, 1]);
            let verified = verify_module(&m).map_err(|e| e.describe())?;
            let ptx = emit_ptx(&m, &verified, 0, PtxEmitOpts::new()).map_err(|e| e.describe())?;
            assert!(ptx.as_str().contains("selp.u64 %v3, %v1, %v2, %p_v0;"));
            assert!(ptx.as_str().contains("mov.u64 %v4, %v3;"));
            assert!(ptx.as_str().contains("mov.u64 %v5, %v3;"));
            assert!(ptx.as_str().contains("mov.u64 %v6, %v4;"));
            assert!(ptx.as_str().contains("mov.u64 %v6, %v5;"));
            ptx.free();
        }
        counting.assert_empty();
        Ok(())
    }
}
