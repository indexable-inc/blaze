//! Direct CPU lowering from verified RVSDG [`AirGpuModule`] into verified [`blaze_lir::Func`].
//!
//! - Erases RVSDG [`AirGpuTy::State`] tokens into sequential block/instruction order.
//! - Lowers structured [`NodeKind::If`], [`NodeKind::Switch`], [`NodeKind::For`],
//!   [`NodeKind::While`], and zero-allocation [`NodeKind::FusedPipeline`] loops directly via an
//!   explicit iterative work stack (zero recursion, zero stored allocators).
//! - Runs [`blaze_lir::verify_in`] on every generated function before returning.

use core::alloc::Allocator;

use blaze_lir::builder::{BuildError, Builder, Full, MemAttrs, Param, Variadic};
use blaze_lir::flags::{Flags, FloatCond, IntCond};
use blaze_lir::func::{Block, BlockKind, Conv, Func, Value};
use blaze_lir::op::Op;
use blaze_lir::ty::Ty;
use blaze_lir::verify::{VerifyError, verify_in};
use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, DropWith, LinearGuard};

use crate::verify::{MAX_REGION_DEPTH, VerifiedGpuAir};
use crate::gpu::{
    AirGpuModule, AirGpuTy, BinaryOp, FusedSink, FusedStage, MonoidOp, NodeId, NodeKind,
    NumericPolicy, RegionId, ScalarTy, UnaryOp, ValId,
};

/// Maximum parameters, returns, or carried values on one lowered LIR function/block.
const MAX_PORTS: usize = 64;
/// Maximum arms on one lowered LIR `Switch`.
const MAX_SWITCH_ARMS: usize = 32;

/// Typed error returned by [`lower_func_to_lir`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LowerLirError {
    /// Verification proof belongs to different AIR module contents.
    ProofMismatch,
    /// Function index is out of bounds.
    InvalidFuncIndex { index: usize, count: usize },
    /// An unfused stream node reached CPU LIR lowering (run [`crate::fuse::fuse_module`] first).
    UnfusedStreamNode { node: NodeId },
    /// Exceeded fixed lowering port or nesting limit.
    LimitExceeded { what: &'static str },
    /// Missing SSA value mapping during lowering.
    MissingValue { val: ValId },
    /// AIR value type has no representation in CPU LIR lowering.
    UnsupportedType { ty: AirGpuTy },
    /// AIR operation requires a target-specific lowering that is not implemented.
    UnsupportedFeature { what: &'static str },
    /// LIR builder returned an error.
    Build(BuildError),
    /// Generated LIR failed structural/type/dominance verification.
    Verify(VerifyError),
}

impl LowerLirError {
    /// Static human-readable description without `core::fmt`.
    #[inline]
    pub const fn describe(&self) -> &'static str {
        match *self {
            Self::ProofMismatch => "GPU AIR proof does not match module contents",
            Self::InvalidFuncIndex { .. } => "GPU AIR->LIR: invalid function index",
            Self::UnfusedStreamNode { .. } => {
                "GPU AIR->LIR: unfused stream node must be fused before LIR lowering"
            }
            Self::LimitExceeded { what } => what,
            Self::MissingValue { .. } => "GPU AIR->LIR: missing LIR value",
            Self::UnsupportedType { .. } => "GPU AIR->LIR: unsupported value type",
            Self::UnsupportedFeature { what } => what,
            Self::Build(_) => "GPU AIR->LIR builder error",
            Self::Verify(_) => "GPU AIR->LIR verification failed",
        }
    }
}

#[inline]
fn scalar_to_lir_ty(s: ScalarTy) -> Result<Ty, LowerLirError> {
    Ok(match s {
        ScalarTy::Bool => Ty::I1,
        ScalarTy::I8 | ScalarTy::U8 => Ty::I8,
        ScalarTy::I16 | ScalarTy::U16 => Ty::I16,
        ScalarTy::I32 | ScalarTy::U32 => Ty::I32,
        ScalarTy::I64 | ScalarTy::U64 => Ty::I64,
        ScalarTy::F32 => Ty::F32,
        ScalarTy::F64 => Ty::F64,
        ScalarTy::Fp8 | ScalarTy::F16 | ScalarTy::Bf16 => {
            return Err(LowerLirError::UnsupportedType { ty: AirGpuTy::Scalar(s) });
        }
    })
}

#[inline]
fn air_gpu_to_lir_ty(ty: AirGpuTy) -> Result<Option<Ty>, LowerLirError> {
    Ok(match ty {
        AirGpuTy::Scalar(s) => Some(scalar_to_lir_ty(s)?),
        AirGpuTy::Ptr { elem, .. } => {
            scalar_to_lir_ty(elem)?;
            Some(Ty::PTR)
        }
        AirGpuTy::Unit
        | AirGpuTy::State
        | AirGpuTy::Stream { .. }
        | AirGpuTy::ZippedStream { .. }
        | AirGpuTy::Tile { .. } => None,
        AirGpuTy::VecN { .. } | AirGpuTy::Tensor { .. } | AirGpuTy::Tuple { .. } => {
            return Err(LowerLirError::UnsupportedType { ty });
        }
    })
}

/// Continuation action executed when a lowered RVSDG region finishes its node list.
#[derive(Clone, Copy)]
enum RegionFinish {
    FuncReturn,
    IfThen {
        else_region: RegionId,
        else_bb: Block,
        merge_bb: Block,
        inputs: crate::gpu::RangeU32,
        node_outputs: crate::gpu::RangeU32,
    },
    IfElse {
        merge_bb: Block,
        node_outputs: crate::gpu::RangeU32,
    },
    SwitchArm {
        arms: crate::gpu::RangeU32,
        next_arm: usize,
        arm_blocks: [Block; MAX_SWITCH_ARMS],
        default_region: RegionId,
        default_bb: Block,
        merge_bb: Block,
        inputs: crate::gpu::RangeU32,
        node_outputs: crate::gpu::RangeU32,
    },
    SwitchDefault {
        merge_bb: Block,
        node_outputs: crate::gpu::RangeU32,
    },
    ForBody {
        hdr_bb: Block,
        exit_bb: Block,
        iv_lir: Value,
        step_lir: Value,
        carried_hdr: [Value; MAX_PORTS],
        carried_count: usize,
        node_outputs: crate::gpu::RangeU32,
    },
    WhileCond {
        body_region: RegionId,
        cond_bb: Block,
        body_bb: Block,
        exit_bb: Block,
        carried_hdr: [Value; MAX_PORTS],
        carried_count: usize,
        node_outputs: crate::gpu::RangeU32,
    },
    WhileBody {
        cond_bb: Block,
        exit_bb: Block,
        carried_hdr: [Value; MAX_PORTS],
        carried_count: usize,
        node_outputs: crate::gpu::RangeU32,
    },
    TileBody,
}

#[derive(Clone, Copy)]
struct LowerFrame {
    region: RegionId,
    next_node: usize,
    finish: RegionFinish,
}

/// Lowers function `func_idx` of verified `module` into a verified CPU [`blaze_lir::Func`].
pub fn lower_func_to_lir<B: Allocator + Copy>(
    module: &AirGpuModule,
    verified: &VerifiedGpuAir,
    func_idx: usize,
    lir_alloc: B,
) -> Result<Func<B>, LowerLirError> using alloc: Alloc<'_> {
    if !verified.matches_module(module) {
        return Err(LowerLirError::ProofMismatch);
    }
    let Some(&func) = module.funcs.as_slice().get(func_idx) else {
        return Err(LowerLirError::InvalidFuncIndex {
            index: func_idx,
            count: module.func_count(),
        });
    };

    let root = func.root_region;
    let root_params = module.region_params(root);
    let root_results = module.region_results(root);

    // Build LIR signature from non-State root params and results.
    let mut sig_params = [Param::of(Ty::I32); MAX_PORTS];
    let mut sp_len = 0usize;
    for &p in root_params {
        if let Some(lty) = module.val_ty(p).map(air_gpu_to_lir_ty).transpose()?.flatten() {
            let Some(slot) = sig_params.get_mut(sp_len) else {
                return Err(LowerLirError::LimitExceeded { what: "function params" });
            };
            *slot = Param::of(lty);
            sp_len = sp_len.strict_add(1);
        }
    }

    let mut sig_rets = [Param::of(Ty::I32); MAX_PORTS];
    let mut sr_len = 0usize;
    for &r in root_results {
        if let Some(lty) = module.val_ty(r).map(air_gpu_to_lir_ty).transpose()?.flatten() {
            let Some(slot) = sig_rets.get_mut(sr_len) else {
                return Err(LowerLirError::LimitExceeded { what: "function returns" });
            };
            *slot = Param::of(lty);
            sr_len = sr_len.strict_add(1);
        }
    }

    let mut b = Builder::<B, Full>::new_in(64, lir_alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        lir_prefix(&sig_params, sp_len)?,
        lir_prefix(&sig_rets, sr_len)?,
    );
    b.set_signature(sig);

    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);

    let mut val_map = LinearGuard::new(CompactVec::<Value>::new(), |v| v.drop_with(alloc));
    val_map.resize(module.val_count(), Value(u32::MAX));

    for &p in root_params {
        if let Some(lty) = module.val_ty(p).map(air_gpu_to_lir_ty).transpose()?.flatten() {
            let lv = b.param(lty);
            set_val(val_map.as_mut_slice(), p, lv)?;
        }
    }

    let mut stack = LinearGuard::new(CompactVec::<LowerFrame>::new(), |v| v.drop_with(alloc));
    stack.push(LowerFrame { region: root, next_node: 0, finish: RegionFinish::FuncReturn });

    while let Some(top) = stack.as_mut_slice().last_mut() {
        let rid = top.region;
        let nodes = module.region_nodes(rid);
        if let Some(&nid) = nodes.get(top.next_node) {
            top.next_node = top.next_node.strict_add(1);

            let &kind = module.node_kinds().get(nid.index()).ok_or(
                LowerLirError::UnsupportedFeature { what: "missing AIR node" },
            )?;
            let policy =
                module.node_policies().get(nid.index()).copied().unwrap_or(NumericPolicy::STRICT);
            let outputs = module.node_outputs(nid);
            for &value in outputs {
                if let Some(ty) = module.val_ty(value) {
                    air_gpu_to_lir_ty(ty)?;
                }
            }
            let &out_range = module.node_output_ranges().get(nid.index()).ok_or(
                LowerLirError::UnsupportedFeature { what: "missing AIR output range" },
            )?;

            match kind {
                NodeKind::If { cond, inputs, then_region, else_region } => {
                    let cond_v = lookup_val(val_map.as_slice(), cond)?;
                    let then_bb = b.create_block(BlockKind::Normal);
                    let else_bb = b.create_block(BlockKind::Normal);
                    let merge_bb = b.create_block(BlockKind::Normal);
                    b.br(Flags::NONE, cond_v, (then_bb, &[]), (else_bb, &[]));

                    // Enter `then_bb` and map `then_region` params to `inputs`.
                    b.begin(then_bb);
                    bind_region_inputs(module, then_region, inputs, val_map.as_mut_slice())?;

                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerLirError::LimitExceeded { what: "region nesting" });
                    }
                    stack.push(
                        LowerFrame {
                            region: then_region,
                            next_node: 0,
                            finish: RegionFinish::IfThen {
                                else_region,
                                else_bb,
                                merge_bb,
                                inputs,
                                node_outputs: out_range,
                            },
                        },
                    );
                }

                NodeKind::Switch { scrutinee, inputs, arms, default_region } => {
                    let sc_v = lookup_val(val_map.as_slice(), scrutinee)?;
                    let arm_slice = module.switch_arm_slice(arms);
                    if arm_slice.len() > MAX_SWITCH_ARMS {
                        return Err(LowerLirError::LimitExceeded { what: "switch arms" });
                    }
                    let mut arm_blocks = [Block(0); MAX_SWITCH_ARMS];
                    let mut cases: [(u128, (Block, &[Value])); MAX_SWITCH_ARMS] =
                        [(0, (Block(0), &[])); MAX_SWITCH_ARMS];
                    for ((arm, ab), cs) in
                        arm_slice.iter().zip(arm_blocks.iter_mut()).zip(cases.iter_mut())
                    {
                        let bb = b.create_block(BlockKind::Normal);
                        *ab = bb;
                        *cs = (u128::from(arm.value), (bb, &[]));
                    }
                    let default_bb = b.create_block(BlockKind::Normal);
                    let merge_bb = b.create_block(BlockKind::Normal);
                    b.switch(sc_v, (default_bb, &[]), lir_prefix(&cases, arm_slice.len())?);

                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerLirError::LimitExceeded { what: "region nesting" });
                    }
                    if let Some(first_arm) = arm_slice.first() {
                        let first_block = arm_blocks.first().ok_or(
                            LowerLirError::LimitExceeded { what: "switch arms" },
                        )?;
                        b.begin(*first_block);
                        bind_region_inputs(
                            module,
                            first_arm.region,
                            inputs,
                            val_map.as_mut_slice(),
                        )?;
                        stack.push(
                            LowerFrame {
                                region: first_arm.region,
                                next_node: 0,
                                finish: RegionFinish::SwitchArm {
                                    arms,
                                    next_arm: 1,
                                    arm_blocks,
                                    default_region,
                                    default_bb,
                                    merge_bb,
                                    inputs,
                                    node_outputs: out_range,
                                },
                            },
                        );
                    } else {
                        b.begin(default_bb);
                        bind_region_inputs(module, default_region, inputs, val_map.as_mut_slice())?;
                        stack.push(
                            LowerFrame {
                                region: default_region,
                                next_node: 0,
                                finish: RegionFinish::SwitchDefault {
                                    merge_bb,
                                    node_outputs: out_range,
                                },
                            },
                        );
                    }
                }

                NodeKind::For { start, end, step, init_vals, body_region, .. } => {
                    let start_v = lookup_val(val_map.as_slice(), start)?;
                    let end_v = lookup_val(val_map.as_slice(), end)?;
                    let step_v = lookup_val(val_map.as_slice(), step)?;
                    let iv_scalar =
                        module.val_ty(start).and_then(AirGpuTy::scalar).unwrap_or(ScalarTy::U32);
                    let iv_ty = scalar_to_lir_ty(iv_scalar)?;

                    let inits = module.val_slice(init_vals);
                    let mut jump_args = [start_v; MAX_PORTS + 1];
                    let mut arg_len = 1usize;

                    let mut carried_tys = [Ty::I32; MAX_PORTS];
                    let mut carried_count = 0usize;
                    for &iv in inits {
                        if let Some(lty) =
                            module.val_ty(iv).map(air_gpu_to_lir_ty).transpose()?.flatten()
                        {
                            let (Some(ja), Some(ct)) =
                                (jump_args.get_mut(arg_len), carried_tys.get_mut(carried_count))
                            else {
                                return Err(LowerLirError::LimitExceeded {
                                    what: "For carried values",
                                });
                            };
                            *ja = lookup_val(val_map.as_slice(), iv)?;
                            arg_len = arg_len.strict_add(1);
                            *ct = lty;
                            carried_count = carried_count.strict_add(1);
                        }
                    }

                    let hdr_bb = b.create_block(BlockKind::Normal);
                    let body_bb = b.create_block(BlockKind::Normal);
                    let exit_bb = b.create_block(BlockKind::Normal);
                    b.jump((hdr_bb, lir_prefix(&jump_args, arg_len)?));

                    b.begin(hdr_bb);
                    let iv_lir = b.param(iv_ty);
                    let mut carried_hdr = [Value(0); MAX_PORTS];
                    for (dst, &lty) in
                        carried_hdr.iter_mut().zip(carried_tys.iter()).take(carried_count)
                    {
                        *dst = b.param(lty);
                    }
                    let cmp_cond =
                        if iv_scalar.is_signed_int() { IntCond::Slt } else { IntCond::Ult };
                    let loop_cond = b.icmp(cmp_cond, iv_lir, end_v);
                    b.br(Flags::NONE, loop_cond, (body_bb, &[]), (exit_bb, &[]));

                    b.begin(body_bb);
                    let bp = module.region_params(body_region);
                    if let Some((&iv_param, rest_params)) = bp.split_first() {
                        set_val(val_map.as_mut_slice(), iv_param, iv_lir)?;
                        let mut ci = 0usize;
                        for &p in rest_params {
                            if module
                                .val_ty(p)
                                .map(air_gpu_to_lir_ty)
                                .transpose()?
                                .flatten()
                                .is_some()
                            {
                                if let Some(&hv) = carried_hdr.get(ci) {
                                    set_val(val_map.as_mut_slice(), p, hv)?;
                                    ci = ci.strict_add(1);
                                }
                            }
                        }
                    }

                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerLirError::LimitExceeded { what: "region nesting" });
                    }
                    stack.push(
                        LowerFrame {
                            region: body_region,
                            next_node: 0,
                            finish: RegionFinish::ForBody {
                                hdr_bb,
                                exit_bb,
                                iv_lir,
                                step_lir: step_v,
                                carried_hdr,
                                carried_count,
                                node_outputs: out_range,
                            },
                        },
                    );
                }

                NodeKind::While { init_vals, cond_region, body_region } => {
                    let inits = module.val_slice(init_vals);
                    let mut jump_args = [Value(0); MAX_PORTS];
                    let mut carried_tys = [Ty::I32; MAX_PORTS];
                    let mut carried_count = 0usize;
                    for &iv in inits {
                        if let Some(lty) =
                            module.val_ty(iv).map(air_gpu_to_lir_ty).transpose()?.flatten()
                        {
                            let (Some(ja), Some(ct)) = (
                                jump_args.get_mut(carried_count),
                                carried_tys.get_mut(carried_count),
                            ) else {
                                return Err(LowerLirError::LimitExceeded {
                                    what: "While carried values",
                                });
                            };
                            *ja = lookup_val(val_map.as_slice(), iv)?;
                            *ct = lty;
                            carried_count = carried_count.strict_add(1);
                        }
                    }

                    let cond_bb = b.create_block(BlockKind::Normal);
                    let body_bb = b.create_block(BlockKind::Normal);
                    let exit_bb = b.create_block(BlockKind::Normal);
                    b.jump((cond_bb, lir_prefix(&jump_args, carried_count)?));

                    b.begin(cond_bb);
                    let mut carried_hdr = [Value(0); MAX_PORTS];
                    for (dst, &lty) in
                        carried_hdr.iter_mut().zip(carried_tys.iter()).take(carried_count)
                    {
                        *dst = b.param(lty);
                    }
                    let cp = module.region_params(cond_region);
                    let mut ci = 0usize;
                    for &p in cp {
                        if module.val_ty(p).map(air_gpu_to_lir_ty).transpose()?.flatten().is_some()
                        {
                            if let Some(&hv) = carried_hdr.get(ci) {
                                set_val(val_map.as_mut_slice(), p, hv)?;
                                ci = ci.strict_add(1);
                            }
                        }
                    }

                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerLirError::LimitExceeded { what: "region nesting" });
                    }
                    stack.push(
                        LowerFrame {
                            region: cond_region,
                            next_node: 0,
                            finish: RegionFinish::WhileCond {
                                body_region,
                                cond_bb,
                                body_bb,
                                exit_bb,
                                carried_hdr,
                                carried_count,
                                node_outputs: out_range,
                            },
                        },
                    );
                }

                NodeKind::Tile { cute_tile: Some(_), .. } => {
                    return Err(LowerLirError::UnsupportedFeature {
                        what: "GPU AIR->LIR: CuTe tile storage is unsupported",
                    });
                }
                NodeKind::Tile { body_region, .. } => {
                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerLirError::LimitExceeded { what: "region nesting" });
                    }
                    stack.push(
                        LowerFrame {
                            region: body_region,
                            next_node: 0,
                            finish: RegionFinish::TileBody,
                        },
                    );
                }

                NodeKind::FusedPipeline {
                    source_buf, rhs_buf, len, elem, stages, sink, ..
                } => {
                    lower_fused_pipeline(
                        module,
                        &mut b,
                        val_map.as_mut_slice(),
                        source_buf,
                        rhs_buf,
                        len,
                        elem,
                        stages,
                        sink,
                        policy,
                        outputs,
                    )?;
                }

                NodeKind::Source { .. }
                | NodeKind::Map { .. }
                | NodeKind::Filter { .. }
                | NodeKind::Zip { .. }
                | NodeKind::Reduce { .. }
                | NodeKind::Scan { .. } => {
                    return Err(LowerLirError::UnfusedStreamNode { node: nid });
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
                    lower_simple_node(
                        module,
                        &mut b,
                        val_map.as_mut_slice(),
                        kind,
                        policy,
                        outputs,
                    )?;
                }
            }
        } else {
            let Some(frame) = stack.pop() else {
                break;
            };
            let results = module.region_results(frame.region);
            match frame.finish {
                RegionFinish::FuncReturn => {
                    let mut rets = [Value(0); MAX_PORTS];
                    let mut rc = 0usize;
                    for &rv in results {
                        if module.val_ty(rv).map(air_gpu_to_lir_ty).transpose()?.flatten().is_some()
                        {
                            let Some(slot) = rets.get_mut(rc) else {
                                return Err(LowerLirError::LimitExceeded {
                                    what: "function returns",
                                });
                            };
                            *slot = lookup_val(val_map.as_slice(), rv)?;
                            rc = rc.strict_add(1);
                        }
                    }
                    b.ret(lir_prefix(&rets, rc)?);
                }

                RegionFinish::IfThen { else_region, else_bb, merge_bb, inputs, node_outputs } => {
                    let mut edge_vals = [Value(0); MAX_PORTS];
                    let ec = collect_non_state_vals(
                        module,
                        results,
                        val_map.as_slice(),
                        &mut edge_vals,
                    )?;
                    b.jump((merge_bb, lir_prefix(&edge_vals, ec)?));

                    b.begin(else_bb);
                    bind_region_inputs(module, else_region, inputs, val_map.as_mut_slice())?;
                    stack.push(
                        LowerFrame {
                            region: else_region,
                            next_node: 0,
                            finish: RegionFinish::IfElse { merge_bb, node_outputs },
                        },
                    );
                }

                RegionFinish::IfElse { merge_bb, node_outputs }
                | RegionFinish::SwitchDefault { merge_bb, node_outputs } => {
                    let mut edge_vals = [Value(0); MAX_PORTS];
                    let ec = collect_non_state_vals(
                        module,
                        results,
                        val_map.as_slice(),
                        &mut edge_vals,
                    )?;
                    b.jump((merge_bb, lir_prefix(&edge_vals, ec)?));

                    b.begin(merge_bb);
                    for &ov in module.val_slice(node_outputs) {
                        if let Some(lty) =
                            module.val_ty(ov).map(air_gpu_to_lir_ty).transpose()?.flatten()
                        {
                            let pv = b.param(lty);
                            set_val(val_map.as_mut_slice(), ov, pv)?;
                        }
                    }
                }

                RegionFinish::SwitchArm {
                    arms,
                    next_arm,
                    arm_blocks,
                    default_region,
                    default_bb,
                    merge_bb,
                    inputs,
                    node_outputs,
                } => {
                    let mut edge_vals = [Value(0); MAX_PORTS];
                    let ec = collect_non_state_vals(
                        module,
                        results,
                        val_map.as_slice(),
                        &mut edge_vals,
                    )?;
                    b.jump((merge_bb, lir_prefix(&edge_vals, ec)?));

                    let arm_slice = module.switch_arm_slice(arms);
                    if let (Some(&arm), Some(&arm_bb)) =
                        (arm_slice.get(next_arm), arm_blocks.get(next_arm))
                    {
                        b.begin(arm_bb);
                        bind_region_inputs(module, arm.region, inputs, val_map.as_mut_slice())?;
                        stack.push(
                            LowerFrame {
                                region: arm.region,
                                next_node: 0,
                                finish: RegionFinish::SwitchArm {
                                    arms,
                                    next_arm: next_arm.strict_add(1),
                                    arm_blocks,
                                    default_region,
                                    default_bb,
                                    merge_bb,
                                    inputs,
                                    node_outputs,
                                },
                            },
                        );
                    } else {
                        b.begin(default_bb);
                        bind_region_inputs(module, default_region, inputs, val_map.as_mut_slice())?;
                        stack.push(
                            LowerFrame {
                                region: default_region,
                                next_node: 0,
                                finish: RegionFinish::SwitchDefault { merge_bb, node_outputs },
                            },
                        );
                    }
                }

                RegionFinish::ForBody {
                    hdr_bb,
                    exit_bb,
                    iv_lir,
                    step_lir,
                    carried_hdr,
                    carried_count,
                    node_outputs,
                } => {
                    let next_iv = b.binary(Op::Add, Flags::NONE, iv_lir, step_lir);
                    let mut back_args = [next_iv; MAX_PORTS + 1];
                    let ec = collect_non_state_vals(
                        module,
                        results,
                        val_map.as_slice(),
                        back_args.get_mut(1..).ok_or(LowerLirError::LimitExceeded {
                            what: "For carried values",
                        })?,
                    )?;
                    b.jump((hdr_bb, lir_prefix(&back_args, ec.strict_add(1))?));

                    b.begin(exit_bb);
                    let mut ci = 0usize;
                    for &ov in module.val_slice(node_outputs) {
                        if module.val_ty(ov).map(air_gpu_to_lir_ty).transpose()?.flatten().is_some()
                            && ci < carried_count
                        {
                            if let Some(&hv) = carried_hdr.get(ci) {
                                set_val(val_map.as_mut_slice(), ov, hv)?;
                                ci = ci.strict_add(1);
                            }
                        }
                    }
                }

                RegionFinish::WhileCond {
                    body_region,
                    cond_bb,
                    body_bb,
                    exit_bb,
                    carried_hdr,
                    carried_count,
                    node_outputs,
                } => {
                    let cond = results.first().ok_or(LowerLirError::UnsupportedFeature {
                        what: "while condition has no result",
                    })?;
                    let cond_v = lookup_val(val_map.as_slice(), *cond)?;
                    b.br(Flags::NONE, cond_v, (body_bb, &[]), (exit_bb, &[]));

                    b.begin(body_bb);
                    let bp = module.region_params(body_region);
                    let mut ci = 0usize;
                    for &p in bp {
                        if module.val_ty(p).map(air_gpu_to_lir_ty).transpose()?.flatten().is_some()
                            && ci < carried_count
                        {
                            if let Some(&hv) = carried_hdr.get(ci) {
                                set_val(val_map.as_mut_slice(), p, hv)?;
                                ci = ci.strict_add(1);
                            }
                        }
                    }
                    stack.push(
                        LowerFrame {
                            region: body_region,
                            next_node: 0,
                            finish: RegionFinish::WhileBody {
                                cond_bb,
                                exit_bb,
                                carried_hdr,
                                carried_count,
                                node_outputs,
                            },
                        },
                    );
                }

                RegionFinish::WhileBody {
                    cond_bb,
                    exit_bb,
                    carried_hdr,
                    carried_count,
                    node_outputs,
                } => {
                    let mut back_args = [Value(0); MAX_PORTS];
                    let ec = collect_non_state_vals(
                        module,
                        results,
                        val_map.as_slice(),
                        &mut back_args,
                    )?;
                    b.jump((cond_bb, lir_prefix(&back_args, ec)?));

                    b.begin(exit_bb);
                    let mut ci = 0usize;
                    for &ov in module.val_slice(node_outputs) {
                        if module.val_ty(ov).map(air_gpu_to_lir_ty).transpose()?.flatten().is_some()
                            && ci < carried_count
                        {
                            if let Some(&hv) = carried_hdr.get(ci) {
                                set_val(val_map.as_mut_slice(), ov, hv)?;
                                ci = ci.strict_add(1);
                            }
                        }
                    }
                }

                RegionFinish::TileBody => {}
            }
        }
    }

    let func = b.finish().map_err(LowerLirError::Build)?;
    let _verified = verify_in(func.view(), lir_alloc).map_err(LowerLirError::Verify)?;
    Ok(func)
}

#[inline]
fn lir_prefix<T>(table: &[T], len: usize) -> Result<&[T], LowerLirError> {
    table.get(..len).ok_or(LowerLirError::LimitExceeded { what: "LIR argument table" })
}

#[inline]
fn set_val(val_map: &mut [Value], v: ValId, lv: Value) -> Result<(), LowerLirError> {
    *val_map.get_mut(v.index()).ok_or(LowerLirError::MissingValue { val: v })? = lv;
    Ok(())
}

#[inline]
fn lookup_val(val_map: &[Value], v: ValId) -> Result<Value, LowerLirError> {
    let lv = val_map.get(v.index()).copied().unwrap_or(Value(u32::MAX));
    if lv.0 == u32::MAX { Err(LowerLirError::MissingValue { val: v }) } else { Ok(lv) }
}

fn bind_region_inputs(
    module: &AirGpuModule,
    region: RegionId,
    inputs: crate::gpu::RangeU32,
    val_map: &mut [Value],
) -> Result<(), LowerLirError> {
    let params = module.region_params(region);
    let in_vals = module.val_slice(inputs);
    for (p, &iv) in params.iter().zip(in_vals.iter()) {
        if module.val_ty(*p).map(air_gpu_to_lir_ty).transpose()?.flatten().is_some() {
            let lv = lookup_val(val_map, iv)?;
            set_val(val_map, *p, lv)?;
        }
    }
    Ok(())
}

fn collect_non_state_vals(
    module: &AirGpuModule,
    vals: &[ValId],
    val_map: &[Value],
    out: &mut [Value],
) -> Result<usize, LowerLirError> {
    let mut n = 0usize;
    for &v in vals {
        if module.val_ty(v).map(air_gpu_to_lir_ty).transpose()?.flatten().is_some() {
            let Some(slot) = out.get_mut(n) else {
                return Err(LowerLirError::LimitExceeded { what: "region edge arguments" });
            };
            *slot = lookup_val(val_map, v)?;
            n = n.strict_add(1);
        }
    }
    Ok(n)
}

fn lower_fused_pipeline<A: Allocator + Copy>(
    module: &AirGpuModule,
    b: &mut Builder<A, Full>,
    val_map: &mut [Value],
    source_buf: ValId,
    rhs_buf: Option<ValId>,
    len: u32,
    elem: ScalarTy,
    stages: crate::gpu::RangeU32,
    sink: FusedSink,
    policy: NumericPolicy,
    outputs: &[ValId],
) -> Result<(), LowerLirError> {
    let src_ptr = lookup_val(val_map, source_buf)?;
    let rhs_ptr = match rhs_buf {
        Some(rb) => Some(lookup_val(val_map, rb)?),
        None => None,
    };

    let c_zero_i64 = b.iconst(Ty::I64, 0);
    let c_one_i64 = b.iconst(Ty::I64, 1);
    let c_len = b.iconst(Ty::I64, u128::from(len));
    let c_stride = b.iconst(Ty::I64, u128::from(elem.byte_width()));

    let (init_acc, acc_ty) = match sink {
        FusedSink::Reduce { init, .. } | FusedSink::Scan { init, .. } => {
            let iv = lookup_val(val_map, init)?;
            let ty = module
                .val_ty(init)
                .map(air_gpu_to_lir_ty)
                .transpose()?
                .flatten()
                .unwrap_or(scalar_to_lir_ty(elem)?);
            (iv, ty)
        }
        FusedSink::Store { .. } => (b.iconst(Ty::I32, 0), Ty::I32),
    };

    let hdr_bb = b.create_block(BlockKind::Normal);
    let body_bb = b.create_block(BlockKind::Normal);
    let latch_bb = b.create_block(BlockKind::Normal);
    let exit_bb = b.create_block(BlockKind::Normal);

    b.jump((hdr_bb, &[c_zero_i64, init_acc]));

    b.begin(hdr_bb);
    let idx = b.param(Ty::I64);
    let acc = b.param(acc_ty);
    let cond = b.icmp(IntCond::Ult, idx, c_len);
    b.br(Flags::NONE, cond, (body_bb, &[]), (exit_bb, &[]));

    b.begin(body_bb);
    let byte_off = b.binary(Op::Mul, Flags::NONE, idx, c_stride);
    let elem_ptr = b.ptr_add(Flags::NONE, src_ptr, byte_off);
    let mut cur_val = b.load(
        scalar_to_lir_ty(elem)?,
        Flags::NONE,
        elem_ptr,
        0,
        MemAttrs::aligned(elem.align_log2()),
    );
    let mut cur_scalar = elem;

    let rhs_val = if let Some(rp) = rhs_ptr {
        let rp_elem = rhs_buf
            .and_then(|v| module.val_ty(v))
            .and_then(|t| match t {
                AirGpuTy::Ptr { elem: re, .. } => Some(re),
                AirGpuTy::Unit
                | AirGpuTy::Scalar(_)
                | AirGpuTy::VecN { .. }
                | AirGpuTy::Tensor { .. }
                | AirGpuTy::State
                | AirGpuTy::Tuple { .. }
                | AirGpuTy::Stream { .. }
                | AirGpuTy::ZippedStream { .. }
                | AirGpuTy::Tile { .. } => None,
            })
            .unwrap_or(elem);
        let r_stride = b.iconst(Ty::I64, u128::from(rp_elem.byte_width()));
        let r_off = b.binary(Op::Mul, Flags::NONE, idx, r_stride);
        let r_ptr = b.ptr_add(Flags::NONE, rp, r_off);
        Some(b.load(
            scalar_to_lir_ty(rp_elem)?,
            Flags::NONE,
            r_ptr,
            0,
            MemAttrs::aligned(rp_elem.align_log2()),
        ))
    } else {
        None
    };

    // Execute every fused `Map` / `ZipMap` / `Filter` stage inline inside this single loop!
    for &stage in module.fused_stage_slice(stages) {
        match stage {
            FusedStage::Map { region } => {
                let ps = module.region_params(region);
                if let Some(&p0) = ps.first() {
                    set_val(val_map, p0, cur_val)?;
                }
                let res_v = lower_pure_inline_region(module, b, val_map, region)?;
                cur_val = lookup_val(val_map, res_v)?;
                if let Some(s) = module.val_ty(res_v).and_then(AirGpuTy::scalar) {
                    cur_scalar = s;
                }
            }
            FusedStage::ZipMap { region } => {
                let ps = module.region_params(region);
                if let Some(&p0) = ps.first() {
                    set_val(val_map, p0, cur_val)?;
                }
                if let (Some(rv), Some(&p1)) = (rhs_val, ps.get(1)) {
                    set_val(val_map, p1, rv)?;
                }
                let res_v = lower_pure_inline_region(module, b, val_map, region)?;
                cur_val = lookup_val(val_map, res_v)?;
                if let Some(s) = module.val_ty(res_v).and_then(AirGpuTy::scalar) {
                    cur_scalar = s;
                }
            }
            FusedStage::Filter { region } => {
                let ps = module.region_params(region);
                if let Some(&p0) = ps.first() {
                    set_val(val_map, p0, cur_val)?;
                }
                let res_v = lower_pure_inline_region(module, b, val_map, region)?;
                let pred = lookup_val(val_map, res_v)?;
                let pass_bb = b.create_block(BlockKind::Normal);
                b.br(Flags::NONE, pred, (pass_bb, &[]), (latch_bb, &[acc]));
                b.begin(pass_bb);
            }
        }
    }

    let next_acc = match sink {
        FusedSink::Reduce { op, .. } => {
            emit_monoid_combine(b, op, cur_scalar, policy, acc, cur_val)
        }
        FusedSink::Scan { op, out_buf, inclusive, .. } => {
            let combined = emit_monoid_combine(b, op, cur_scalar, policy, acc, cur_val);
            let out_ptr = lookup_val(val_map, out_buf)?;
            let o_stride = b.iconst(Ty::I64, u128::from(cur_scalar.byte_width()));
            let o_off = b.binary(Op::Mul, Flags::NONE, idx, o_stride);
            let dst = b.ptr_add(Flags::NONE, out_ptr, o_off);
            let to_store = if inclusive { combined } else { acc };
            b.store(Flags::NONE, to_store, dst, 0, MemAttrs::aligned(cur_scalar.align_log2()));
            combined
        }
        FusedSink::Store { out_buf } => {
            let out_ptr = lookup_val(val_map, out_buf)?;
            let w_i64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, acc);
            let o_stride = b.iconst(Ty::I64, u128::from(cur_scalar.byte_width()));
            let o_off = b.binary(Op::Mul, Flags::NONE, w_i64, o_stride);
            let dst = b.ptr_add(Flags::NONE, out_ptr, o_off);
            b.store(Flags::NONE, cur_val, dst, 0, MemAttrs::aligned(cur_scalar.align_log2()));
            let one_i32 = b.iconst(Ty::I32, 1);
            b.binary(Op::Add, Flags::NONE, acc, one_i32)
        }
    };
    b.jump((latch_bb, &[next_acc]));

    b.begin(latch_bb);
    let latched_acc = b.param(acc_ty);
    let idx_next = b.binary(Op::Add, Flags::NONE, idx, c_one_i64);
    b.jump((hdr_bb, &[idx_next, latched_acc]));

    b.begin(exit_bb);
    if let Some(&ov) = outputs.first() {
        set_val(val_map, ov, acc)?;
    }
    Ok(())
}

fn lower_pure_inline_region<A: Allocator + Copy>(
    module: &AirGpuModule,
    b: &mut Builder<A, Full>,
    val_map: &mut [Value],
    region: RegionId,
) -> Result<ValId, LowerLirError> {
    for &nid in module.region_nodes(region) {
        let &kind = module.node_kinds().get(nid.index()).ok_or(
            LowerLirError::UnsupportedFeature { what: "missing AIR node" },
        )?;
        let policy =
            module.node_policies().get(nid.index()).copied().unwrap_or(NumericPolicy::STRICT);
        let outs = module.node_outputs(nid);
        lower_simple_node(module, b, val_map, kind, policy, outs)?;
    }
    module.region_results(region).first().copied().ok_or(LowerLirError::UnsupportedFeature {
        what: "fused stage has no result",
    })
}

#[inline]
fn float_flags(policy: NumericPolicy) -> Flags {
    let mut f = Flags::NONE;
    if policy.reassociate && !policy.deterministic {
        f = f | Flags::REASSOC;
    }
    if policy.contract_fma {
        f = f | Flags::CONTRACT;
    }
    if policy.fast_exp_ulp > 0 {
        f = f | Flags::AFN;
    }
    f
}

pub(crate) fn emit_monoid_combine<A: Allocator + Clone>(
    b: &mut Builder<A, Full>,
    op: MonoidOp,
    scalar: ScalarTy,
    policy: NumericPolicy,
    acc: Value,
    val: Value,
) -> Value {
    let ff = float_flags(policy);
    if scalar.is_float() {
        match op {
            MonoidOp::Add => b.binary(Op::Fadd, ff, acc, val),
            MonoidOp::Mul => b.binary(Op::Fmul, ff, acc, val),
            MonoidOp::Min | MonoidOp::Max => {
                // combine_f32 propagates either NaN and chooses the RHS on ties,
                // including opposite signed zeros. FminNum/FmaxNum lose this distinction.
                let cmp = if op == MonoidOp::Min { FloatCond::Olt } else { FloatCond::Ogt };
                let take_acc = b.fcmp(cmp, acc, val);
                let ordered = b.select(Flags::NONE, take_acc, acc, val);
                let unordered = b.fcmp(FloatCond::Uno, acc, val);
                // scalar_to_lir_ty admits only f32 and f64 floating operands.
                let nan = if scalar == ScalarTy::F64 {
                    b.fconst(Ty::F64, u128::from(f64::NAN.to_bits()))
                } else {
                    b.fconst(Ty::F32, u128::from(f32::NAN.to_bits()))
                };
                b.select(Flags::NONE, unordered, nan, ordered)
            }
        }
    } else {
        match op {
            MonoidOp::Add => b.binary(Op::Add, Flags::NONE, acc, val),
            MonoidOp::Mul => b.binary(Op::Mul, Flags::NONE, acc, val),
            MonoidOp::Min => {
                let op_i = if scalar.is_signed_int() { Op::Smin } else { Op::Umin };
                b.binary(op_i, Flags::NONE, acc, val)
            }
            MonoidOp::Max => {
                let op_i = if scalar.is_signed_int() { Op::Smax } else { Op::Umax };
                b.binary(op_i, Flags::NONE, acc, val)
            }
        }
    }
}

fn lower_simple_node<A: Allocator + Copy>(
    module: &AirGpuModule,
    b: &mut Builder<A, Full>,
    val_map: &mut [Value],
    kind: NodeKind,
    policy: NumericPolicy,
    outputs: &[ValId],
) -> Result<(), LowerLirError> {
    for &value in outputs {
        if let Some(ty) = module.val_ty(value) {
            air_gpu_to_lir_ty(ty)?;
        }
    }
    let ff = float_flags(policy);
    let out_v = match kind {
        NodeKind::ConstI32(v) => {
            Some(b.iconst(Ty::I32, u128::from(u32::from_ne_bytes(v.to_ne_bytes()))))
        }
        NodeKind::ConstU32(v) => Some(b.iconst(Ty::I32, u128::from(v))),
        NodeKind::ConstI64(v) => {
            Some(b.iconst(Ty::I64, u128::from(u64::from_ne_bytes(v.to_ne_bytes()))))
        }
        NodeKind::ConstF32(bits) => Some(b.fconst(Ty::F32, u128::from(bits))),
        NodeKind::ConstBool(v) => Some(b.iconst(Ty::I1, u128::from(u8::from(v)))),
        NodeKind::GpuThreadId { .. } | NodeKind::GpuBuiltin { .. } => Some(b.iconst(Ty::I32, 0)),
        NodeKind::Barrier { .. } => None,
        NodeKind::MatMulTile { .. } | NodeKind::AttentionTile { .. } => {
            return Err(LowerLirError::UnsupportedFeature {
                what: "GPU AIR->LIR: tensor tile lowering is unsupported",
            });
        }

        NodeKind::Unary { op, arg } => {
            let av = lookup_val(val_map, arg)?;
            let src_s = module.val_ty(arg).and_then(AirGpuTy::scalar).unwrap_or(ScalarTy::F32);
            let res = match op {
                UnaryOp::Neg => {
                    if src_s.is_float() {
                        b.unary(Op::Fneg, ff, av)
                    } else {
                        b.unary(Op::Neg, Flags::NONE, av)
                    }
                }
                UnaryOp::Not => b.unary(Op::Not, Flags::NONE, av),
                UnaryOp::Abs => {
                    if src_s.is_float() {
                        b.unary(Op::Fabs, ff, av)
                    } else if src_s.is_signed_int() {
                        let neg = b.unary(Op::Neg, Flags::NONE, av);
                        let zero = b.iconst(scalar_to_lir_ty(src_s)?, 0);
                        let is_neg = b.icmp(IntCond::Slt, av, zero);
                        b.select(Flags::NONE, is_neg, neg, av)
                    } else {
                        av
                    }
                }
                UnaryOp::Sqrt => b.unary(Op::Sqrt, ff, av),
                UnaryOp::Exp | UnaryOp::Sin | UnaryOp::Cos => {
                    return Err(LowerLirError::UnsupportedFeature {
                        what: "GPU AIR->LIR: exp, sin, and cos require a math lowering",
                    });
                }
                UnaryOp::Floor => b.unary(Op::Floor, ff, av),
                UnaryOp::Fract => {
                    let fl = b.unary(Op::Floor, ff, av);
                    b.binary(Op::Fsub, ff, av, fl)
                }
                UnaryOp::Rsqrt => {
                    let one = match src_s {
                        ScalarTy::F64 => b.fconst(Ty::F64, u128::from(1.0_f64.to_bits())),
                        ScalarTy::F32 => b.fconst(Ty::F32, u128::from(1.0_f32.to_bits())),
                        ScalarTy::Bool | ScalarTy::I8 | ScalarTy::I16 | ScalarTy::I32
                        | ScalarTy::I64 | ScalarTy::U8 | ScalarTy::U16 | ScalarTy::U32
                        | ScalarTy::U64 | ScalarTy::Fp8 | ScalarTy::F16 | ScalarTy::Bf16 => {
                            return Err(LowerLirError::UnsupportedType { ty: AirGpuTy::Scalar(src_s) });
                        }
                    };
                    let sq = b.unary(Op::Sqrt, ff, av);
                    b.binary(Op::Fdiv, ff, one, sq)
                }
                UnaryOp::Cast(dst) => emit_scalar_cast(b, src_s, dst, av)?,
            };
            Some(res)
        }

        NodeKind::Binary { op, lhs, rhs } => {
            let lv = lookup_val(val_map, lhs)?;
            let rv = lookup_val(val_map, rhs)?;
            let s = module.val_ty(lhs).and_then(AirGpuTy::scalar).unwrap_or(ScalarTy::I32);
            let res = if s.is_float() {
                match op {
                    BinaryOp::Add => b.binary(Op::Fadd, ff, lv, rv),
                    BinaryOp::Sub => b.binary(Op::Fsub, ff, lv, rv),
                    BinaryOp::Mul => b.binary(Op::Fmul, ff, lv, rv),
                    BinaryOp::Div => b.binary(Op::Fdiv, ff, lv, rv),
                    BinaryOp::Rem => b.binary(Op::Frem, ff, lv, rv),
                    BinaryOp::Min => b.binary(Op::FminNum, ff, lv, rv),
                    BinaryOp::Max => b.binary(Op::FmaxNum, ff, lv, rv),
                    BinaryOp::Pow | BinaryOp::Atan2 => {
                        return Err(LowerLirError::UnsupportedFeature {
                            what: "GPU AIR->LIR: pow and atan2 require a math lowering",
                        });
                    }
                    BinaryOp::Eq => b.fcmp(FloatCond::Oeq, lv, rv),
                    BinaryOp::Ne => b.fcmp(FloatCond::Une, lv, rv),
                    BinaryOp::Lt => b.fcmp(FloatCond::Olt, lv, rv),
                    BinaryOp::Le => b.fcmp(FloatCond::Ole, lv, rv),
                    BinaryOp::Gt => b.fcmp(FloatCond::Ogt, lv, rv),
                    BinaryOp::Ge => b.fcmp(FloatCond::Oge, lv, rv),
                    BinaryOp::And
                    | BinaryOp::Or
                    | BinaryOp::Xor
                    | BinaryOp::Shl
                    | BinaryOp::Shr => {
                        return Err(LowerLirError::UnsupportedFeature {
                            what: "GPU AIR->LIR: bitwise operations require integer operands",
                        });
                    }
                }
            } else {
                let signed = s.is_signed_int();
                match op {
                    BinaryOp::Add => b.binary(Op::Add, Flags::NONE, lv, rv),
                    BinaryOp::Sub => b.binary(Op::Sub, Flags::NONE, lv, rv),
                    BinaryOp::Mul => b.binary(Op::Mul, Flags::NONE, lv, rv),
                    BinaryOp::Pow | BinaryOp::Atan2 => {
                        return Err(LowerLirError::UnsupportedFeature {
                            what: "GPU AIR->LIR: pow and atan2 require floating-point operands",
                        });
                    }
                    BinaryOp::Div => {
                        b.binary(if signed { Op::Sdiv } else { Op::Udiv }, Flags::NONE, lv, rv)
                    }
                    BinaryOp::Rem => {
                        b.binary(if signed { Op::Srem } else { Op::Urem }, Flags::NONE, lv, rv)
                    }
                    BinaryOp::Min => {
                        b.binary(if signed { Op::Smin } else { Op::Umin }, Flags::NONE, lv, rv)
                    }
                    BinaryOp::Max => {
                        b.binary(if signed { Op::Smax } else { Op::Umax }, Flags::NONE, lv, rv)
                    }
                    BinaryOp::And => b.binary(Op::And, Flags::NONE, lv, rv),
                    BinaryOp::Or => b.binary(Op::Or, Flags::NONE, lv, rv),
                    BinaryOp::Xor => b.binary(Op::Xor, Flags::NONE, lv, rv),
                    BinaryOp::Shl | BinaryOp::Shr => {
                        let mask = b.iconst(scalar_to_lir_ty(s)?, u128::from(s.bit_width().strict_sub(1)));
                        let count = b.binary(Op::And, Flags::NONE, rv, mask);
                        let shift = if op == BinaryOp::Shl {
                            Op::Shl
                        } else if signed {
                            Op::Ashr
                        } else {
                            Op::Lshr
                        };
                        b.binary(shift, Flags::NONE, lv, count)
                    }
                    BinaryOp::Eq => b.icmp(IntCond::Eq, lv, rv),
                    BinaryOp::Ne => b.icmp(IntCond::Ne, lv, rv),
                    BinaryOp::Lt => {
                        b.icmp(if signed { IntCond::Slt } else { IntCond::Ult }, lv, rv)
                    }
                    BinaryOp::Le => {
                        b.icmp(if signed { IntCond::Sle } else { IntCond::Ule }, lv, rv)
                    }
                    BinaryOp::Gt => {
                        b.icmp(if signed { IntCond::Sgt } else { IntCond::Ugt }, lv, rv)
                    }
                    BinaryOp::Ge => {
                        b.icmp(if signed { IntCond::Sge } else { IntCond::Uge }, lv, rv)
                    }
                }
            };
            Some(res)
        }

        NodeKind::Select { cond, if_true, if_false } => {
            let cv = lookup_val(val_map, cond)?;
            let tv = lookup_val(val_map, if_true)?;
            let fv = lookup_val(val_map, if_false)?;
            Some(b.select(Flags::NONE, cv, tv, fv))
        }

        NodeKind::Load { buf, idx, .. } | NodeKind::SoaField { base: buf, idx, .. } => {
            let ptr = lookup_val(val_map, buf)?;
            let iv = lookup_val(val_map, idx)?;
            let elem = match module.val_ty(buf) {
                Some(AirGpuTy::Ptr { elem, .. }) => elem,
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
                    return Err(LowerLirError::UnsupportedFeature {
                        what: "GPU AIR->LIR: load base operand must be a typed pointer",
                    });
                }
            };
            let idx_s = module.val_ty(idx).and_then(AirGpuTy::scalar).unwrap_or(ScalarTy::U32);
            let idx64 = widen_idx_to_i64(b, idx_s, iv);
            let stride = b.iconst(Ty::I64, u128::from(elem.byte_width()));
            let off = b.binary(Op::Mul, Flags::NONE, idx64, stride);
            let addr = b.ptr_add(Flags::NONE, ptr, off);
            Some(b.load(
                scalar_to_lir_ty(elem)?,
                Flags::NONE,
                addr,
                0,
                MemAttrs::aligned(elem.align_log2()),
            ))
        }

        NodeKind::Store { buf, idx, val, .. } => {
            let ptr = lookup_val(val_map, buf)?;
            let iv = lookup_val(val_map, idx)?;
            let vv = lookup_val(val_map, val)?;
            let elem = match module.val_ty(buf) {
                Some(AirGpuTy::Ptr { elem, .. }) => elem,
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
                    return Err(LowerLirError::UnsupportedFeature {
                        what: "GPU AIR->LIR: store base operand must be a typed pointer",
                    });
                }
            };
            let idx_s = module.val_ty(idx).and_then(AirGpuTy::scalar).unwrap_or(ScalarTy::U32);
            let idx64 = widen_idx_to_i64(b, idx_s, iv);
            let stride = b.iconst(Ty::I64, u128::from(elem.byte_width()));
            let off = b.binary(Op::Mul, Flags::NONE, idx64, stride);
            let addr = b.ptr_add(Flags::NONE, ptr, off);
            b.store(Flags::NONE, vv, addr, 0, MemAttrs::aligned(elem.align_log2()));
            None
        }

        NodeKind::AtomicAddU32 { .. }
        | NodeKind::AtomicMinU32 { .. }
        | NodeKind::AtomicAddU64 { .. }
        | NodeKind::AtomicMinU64 { .. }
        | NodeKind::AtomicCasU32 { .. } => {
            return Err(LowerLirError::UnsupportedFeature {
                what: "GPU AIR->LIR: device atomic operations require a GPU target (MSL, PTX, or SPIR-V)",
            });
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
            return Err(LowerLirError::UnsupportedFeature {
                what: "GPU AIR->LIR: structured or stream node reached simple node emitter",
            });
        }
    };

    if let (Some(lv), Some(&ov)) = (out_v, outputs.first()) {
        set_val(val_map, ov, lv)?;
    }
    Ok(())
}

fn widen_idx_to_i64<A: Allocator + Copy>(
    b: &mut Builder<A, Full>,
    src: ScalarTy,
    v: Value,
) -> Value {
    match src {
        ScalarTy::I64 | ScalarTy::U64 => v,
        ScalarTy::I8 | ScalarTy::I16 | ScalarTy::I32 => {
            b.convert(Op::Sext, Flags::NONE, Ty::I64, v)
        }
        ScalarTy::U8 | ScalarTy::U16 | ScalarTy::U32 | ScalarTy::Bool => {
            b.convert(Op::Zext, Flags::NONE, Ty::I64, v)
        }
        ScalarTy::Fp8 | ScalarTy::F16 | ScalarTy::Bf16 | ScalarTy::F32 | ScalarTy::F64 => {
            b.convert(Op::FptoUi, Flags::NONE, Ty::I64, v)
        }
    }
}

fn emit_scalar_cast<A: Allocator + Copy>(
    b: &mut Builder<A, Full>,
    src: ScalarTy,
    dst: ScalarTy,
    v: Value,
) -> Result<Value, LowerLirError> {
    let dst_ty = scalar_to_lir_ty(dst)?;
    if scalar_to_lir_ty(src)? == dst_ty {
        return Ok(v);
    }
    if dst == ScalarTy::Bool {
        return Ok(if src.is_float() {
            let zero = b.fconst(scalar_to_lir_ty(src)?, 0);
            b.fcmp(FloatCond::Une, v, zero)
        } else {
            let zero = b.iconst(scalar_to_lir_ty(src)?, 0);
            b.icmp(IntCond::Ne, v, zero)
        });
    }
    Ok(match (src.is_float(), dst.is_float()) {
        (true, true) => {
            if src == ScalarTy::F32 {
                b.convert(Op::Fpext, Flags::NONE, dst_ty, v)
            } else {
                b.convert(Op::Fptrunc, Flags::NONE, dst_ty, v)
            }
        }
        (true, false) => {
            let op = if dst.is_signed_int() { Op::FptoSi } else { Op::FptoUi };
            b.convert(op, Flags::NONE, dst_ty, v)
        }
        (false, true) => {
            let op = if src.is_signed_int() { Op::SitoFp } else { Op::UitoFp };
            b.convert(op, Flags::NONE, dst_ty, v)
        }
        (false, false) => {
            if dst.byte_width() > src.byte_width() || src == ScalarTy::Bool {
                let op = if src.is_signed_int() { Op::Sext } else { Op::Zext };
                b.convert(op, Flags::NONE, dst_ty, v)
            } else {
                b.convert(Op::Trunc, Flags::NONE, dst_ty, v)
            }
        }
    })
}
