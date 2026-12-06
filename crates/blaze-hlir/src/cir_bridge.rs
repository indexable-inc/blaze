//! Live `blaze-cir` → `blaze-hlir` bridge.
//!
//! Unifies `blaze-cir` as a structured compute front-end view into `blaze-hlir`: any compute
//! graph implementing [`CirGraphSource`] (implemented directly for `blaze_cir::ComputeGraph` in
//! `crates/blaze-cir/src/hlir_bridge.rs`) lowers directly into a verified RVSDG [`HlirModule`],
//! eliminating duplicate CPU/GPU lowering backends.

use core::alloc::Allocator;

use blaze_own::{BrandedAlloc, LinearGuard, UnmanagedVec};

use crate::ir::{
    AddrSpace, BinaryOp, EffectMask, FusedSink, FusedStage, HlirModule, HlirTy, MonoidOp, NodeId,
    NodeKind, NumericPolicy, RegionKind, ScalarTy, UnaryOp, Uniformity, ValId, u32_to_usize,
    u64_from_u32, u64_low_u32, usize_to_u32_sat,
};
use crate::verify::{HlirVerifyError, VerifiedHlir, verify_module};

/// Maximum CIR input slots supported on one bridged HLIR kernel.
pub const MAX_CIR_INPUTS: usize = 32;

/// Tensor shape descriptor mirrored from `blaze-cir`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct CirShape {
    pub dims: [u32; 4],
    pub rank: u8,
}

impl CirShape {
    #[inline]
    pub const fn elem_count(self) -> u32 {
        let [d0, d1, d2, d3] = self.dims;
        let mut total: u64 = 1;
        if self.rank >= 1 {
            total = total.saturating_mul(u64_from_u32(d0));
        }
        if self.rank >= 2 {
            total = total.saturating_mul(u64_from_u32(d1));
        }
        if self.rank >= 3 {
            total = total.saturating_mul(u64_from_u32(d2));
        }
        if self.rank >= 4 {
            total = total.saturating_mul(u64_from_u32(d3));
        }
        if total > u64_from_u32(u32::MAX) { u32::MAX } else { u64_low_u32(total) }
    }
}

/// Scalar type descriptor bridged from `blaze-cir`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum CirScalarTy {
    F32,
    F64,
    I32,
    U32,
    Bool,
}

impl CirScalarTy {
    #[inline]
    pub const fn to_hlir(self) -> ScalarTy {
        match self {
            Self::F32 => ScalarTy::F32,
            Self::F64 => ScalarTy::F64,
            Self::I32 => ScalarTy::I32,
            Self::U32 => ScalarTy::U32,
            Self::Bool => ScalarTy::Bool,
        }
    }
}

/// Elementwise operator descriptor bridged from `blaze-cir`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum CirElemOp {
    Add,
    Sub,
    Mul,
    Scale(u32),
    Exp,
    Cast,
}

/// Associative reduction monoid descriptor bridged from `blaze-cir`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum CirMonoidOp {
    Add,
    Mul,
    Min,
    Max,
}

impl CirMonoidOp {
    #[inline]
    pub const fn to_hlir(self) -> MonoidOp {
        match self {
            Self::Add => MonoidOp::Add,
            Self::Mul => MonoidOp::Mul,
            Self::Min => MonoidOp::Min,
            Self::Max => MonoidOp::Max,
        }
    }

    #[inline]
    pub const fn identity_f32_bits(self) -> u32 {
        match self {
            Self::Add => 0.0_f32.to_bits(),
            Self::Mul => 1.0_f32.to_bits(),
            Self::Min => f32::INFINITY.to_bits(),
            Self::Max => f32::NEG_INFINITY.to_bits(),
        }
    }
}

/// Numeric policy descriptor bridged from `blaze-cir`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct CirNumericPolicy {
    pub reassociate: bool,
    pub contract_fma: bool,
    pub fast_exp_ulp: u8,
    pub deterministic: bool,
}

impl CirNumericPolicy {
    #[inline]
    pub const fn to_hlir(self) -> NumericPolicy {
        NumericPolicy {
            reassociate: self.reassociate,
            contract_fma: self.contract_fma,
            fast_exp_ulp: self.fast_exp_ulp,
            deterministic: self.deterministic,
        }
    }
}

/// Structured CIR compute operation bridged into RVSDG `blaze-hlir`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum CirOpDesc {
    Input { slot: u16 },
    Map { inputs: [u32; 2], arity: u8, op: CirElemOp },
    Reduce { input: u32, op: CirMonoidOp, axis: u8 },
    FusedMapReduce { input: u32, map_op: CirElemOp, reduce_op: CirMonoidOp, axis: u8 },
    MatMul { lhs: u32, rhs: u32, m: u32, n: u32, k: u32, transpose_rhs: bool },
}

/// One live CIR node handed to [`lower_cir_to_hlir`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct CirNodeDesc {
    pub op: CirOpDesc,
    pub shape: CirShape,
    pub ty: CirScalarTy,
    pub policy: CirNumericPolicy,
    pub dead: bool,
}

/// Zero-allocation read-only view over a `blaze-cir` compute graph.
pub trait CirGraphSource {
    /// Total number of node slots in the CIR graph.
    fn cir_node_count(&self) -> usize;
    /// Descriptor for node index `idx`, or `None` if unsupported or out of range.
    fn cir_node(&self, idx: usize) -> Option<CirNodeDesc>;
    /// Primary graph output node index, or `None` if the graph has no outputs.
    fn cir_primary_output(&self) -> Option<u32>;
}

/// Typed error returned by [`lower_cir_to_hlir`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CirBridgeError {
    /// CIR graph has no primary output node.
    EmptyGraph,
    /// CIR node index is out of bounds or unsupported by Slice 1 bridge.
    UnsupportedNode { node_idx: usize },
    /// Too many input slots for one HLIR kernel.
    TooManyInputs { max: usize },
    /// A consumer referenced an invalid or dead producer node.
    InvalidProducer { consumer: usize, producer: u32 },
    /// Generated HLIR failed RVSDG verification.
    Verify(HlirVerifyError),
}

impl CirBridgeError {
    /// Static human-readable description without `core::fmt`.
    #[inline]
    pub const fn describe(&self) -> &'static str {
        match *self {
            Self::EmptyGraph => "CIR->HLIR bridge: graph has no output",
            Self::UnsupportedNode { .. } => "CIR->HLIR bridge: node is missing or unsupported",
            Self::TooManyInputs { .. } => "CIR->HLIR bridge: exceeded max input buffers",
            Self::InvalidProducer { .. } => {
                "CIR->HLIR bridge: consumer references invalid producer"
            }
            Self::Verify(ref e) => e.describe(),
        }
    }
}

/// Translates any [`CirGraphSource`] into a verified RVSDG [`HlirModule`].
///
/// - `Input` nodes become `HlirTy::Ptr` function parameters + `NodeKind::Source` streams.
/// - `Map` / `Reduce` chains lower into RVSDG `Map` / `Zip` / `Reduce` nodes ready for
///   [`crate::fuse::fuse_module`].
/// - `FusedMapReduce` lowers directly into a zero-alloc [`NodeKind::FusedPipeline`].
/// - `MatMul` lowers into structured nested `For` RVSDG loops writing into the kernel output buffer.
pub fn lower_cir_to_hlir<'id, A: Allocator>(
    source: &dyn CirGraphSource,
    func_name: &str,
    is_gpu_kernel: bool,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(HlirModule<'id>, VerifiedHlir), CirBridgeError> {
    let n_count = source.cir_node_count();
    let Some(primary_out_u32) = source.cir_primary_output() else {
        return Err(CirBridgeError::EmptyGraph);
    };
    let primary_out = u32_to_usize(primary_out_u32);
    if primary_out >= n_count {
        return Err(CirBridgeError::UnsupportedNode { node_idx: primary_out });
    }

    // Collect live input slots and their scalar types.
    let mut input_slot_tys = [ScalarTy::F32; MAX_CIR_INPUTS];
    let mut max_slot: usize = 0;
    for idx in 0..n_count {
        let Some(desc) = source.cir_node(idx) else {
            return Err(CirBridgeError::UnsupportedNode { node_idx: idx });
        };
        if desc.dead {
            continue;
        }
        if let CirOpDesc::Input { slot } = desc.op {
            let s = usize::from(slot);
            let Some(slot_ty) = input_slot_tys.get_mut(s) else {
                return Err(CirBridgeError::TooManyInputs { max: MAX_CIR_INPUTS });
            };
            *slot_ty = desc.ty.to_hlir();
            max_slot = max_slot.max(s + 1);
        }
    }

    let Some(out_desc) = source.cir_node(primary_out) else {
        return Err(CirBridgeError::UnsupportedNode { node_idx: primary_out });
    };
    let out_elem_ty = out_desc.ty.to_hlir();
    let ptr_space = if is_gpu_kernel { AddrSpace::Device } else { AddrSpace::Generic };

    // Function params: (in0, ..., in_{K-1}, out_buf, state0)
    // Function returns: (result_scalar_or_u32, final_state)
    let mut param_specs = [(HlirTy::State, Uniformity::Uniform, EffectMask::PURE); MAX_CIR_INPUTS + 2];
    for (dst, &slot_ty) in param_specs.iter_mut().zip(input_slot_tys.iter()).take(max_slot) {
        *dst = (HlirTy::Ptr { elem: slot_ty, space: ptr_space }, Uniformity::Uniform, EffectMask::PURE);
    }
    let out_buf_param_idx = max_slot;
    if let Some(slot) = param_specs.get_mut(out_buf_param_idx) {
        *slot = (
            HlirTy::Ptr { elem: out_elem_ty, space: ptr_space },
            Uniformity::Uniform,
            EffectMask::PURE,
        );
    }
    let state_param_idx = max_slot + 1;
    if let Some(slot) = param_specs.get_mut(state_param_idx) {
        *slot = (HlirTy::State, Uniformity::Uniform, EffectMask::PURE);
    }

    let mut module = LinearGuard::new(HlirModule::new(), |m: HlirModule<'id>| m.free(alloc));
    let param_slice = param_specs.get(..=state_param_idx).unwrap_or(&param_specs);
    let root = module.create_region(alloc, RegionKind::FuncRoot, param_slice);
    let Some(&out_buf_val) = module.region_params(root).get(out_buf_param_idx) else {
        return Err(CirBridgeError::TooManyInputs { max: MAX_CIR_INPUTS });
    };
    let Some(&init_cur_state) = module.region_params(root).get(state_param_idx) else {
        return Err(CirBridgeError::TooManyInputs { max: MAX_CIR_INPUTS });
    };
    let mut cur_state = init_cur_state;

    let mut root_nodes = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, NodeId>| v.free(alloc));
    let mut node_vals = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, ValId>| v.free(alloc));
    node_vals.resize(alloc, n_count, ValId(u32::MAX));
    let mut node_buf_vals = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, ValId>| v.free(alloc));
    node_buf_vals.resize(alloc, n_count, ValId(u32::MAX));

    for idx in 0..n_count {
        let Some(desc) = source.cir_node(idx) else {
            return Err(CirBridgeError::UnsupportedNode { node_idx: idx });
        };
        if desc.dead {
            continue;
        }
        let policy = desc.policy.to_hlir();
        let elem = desc.ty.to_hlir();
        let len = desc.shape.elem_count().max(1);

        match desc.op {
            CirOpDesc::Input { slot } => {
                let Some(&ptr_val) = module.region_params(root).get(usize::from(slot)) else {
                    return Err(CirBridgeError::TooManyInputs { max: MAX_CIR_INPUTS });
                };
                if let Some(entry) = node_buf_vals.as_mut_slice().get_mut(idx) {
                    *entry = ptr_val;
                }
                // Only materialize a `Source` stream if a stream consumer will use it; always safe
                // when the input feeds `Map`/`Reduce`. For `MatMul`-only inputs we still record `ptr_val`.
                let used_by_stream = is_used_by_stream_op(source, usize_to_u32_sat(idx));
                if used_by_stream {
                    let src_n = module.push_node(
                        alloc,
                        NodeKind::Source { buf: ptr_val, len, elem, state: cur_state },
                        EffectMask::READ_MEM,
                        Uniformity::Uniform,
                        policy,
                        &[
                            (HlirTy::Stream { elem, len }, Uniformity::Uniform, EffectMask::PURE),
                            (HlirTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
                        ],
                    );
                    root_nodes.push(alloc, src_n);
                    if let Some(entry) = node_vals.as_mut_slice().get_mut(idx) {
                        *entry = module.node_outputs(src_n)[0];
                    }
                    cur_state = module.node_outputs(src_n)[1];
                } else if let Some(entry) = node_vals.as_mut_slice().get_mut(idx) {
                    *entry = ptr_val;
                }
            }

            CirOpDesc::Map { inputs, arity, op } => {
                let a_idx = u32_to_usize(inputs[0]);
                let a_val = node_vals.as_slice().get(a_idx).copied().unwrap_or(ValId(u32::MAX));
                if a_val.0 == u32::MAX {
                    return Err(CirBridgeError::InvalidProducer {
                        consumer: idx,
                        producer: inputs[0],
                    });
                }

                let (map_input, body_r) = if arity >= 2 && inputs[0] != inputs[1] {
                    let b_idx = u32_to_usize(inputs[1]);
                    let b_val = node_vals.as_slice().get(b_idx).copied().unwrap_or(ValId(u32::MAX));
                    if b_val.0 == u32::MAX {
                        return Err(CirBridgeError::InvalidProducer {
                            consumer: idx,
                            producer: inputs[1],
                        });
                    }
                    let zip_n = module.push_node(
                        alloc,
                        NodeKind::Zip { lhs: a_val, rhs: b_val },
                        EffectMask::PURE,
                        Uniformity::Uniform,
                        policy,
                        &[(
                            HlirTy::ZippedStream { lhs: elem, rhs: elem, len },
                            Uniformity::Uniform,
                            EffectMask::PURE,
                        )],
                    );
                    root_nodes.push(alloc, zip_n);
                    let r = build_binary_elem_region(&mut module, op, elem, policy, alloc);
                    (module.node_outputs(zip_n)[0], r)
                } else {
                    let r = build_unary_elem_region(&mut module, op, elem, policy, alloc);
                    (a_val, r)
                };

                let map_n = module.push_node(
                    alloc,
                    NodeKind::Map { input: map_input, body_region: body_r },
                    EffectMask::PURE,
                    Uniformity::Uniform,
                    policy,
                    &[(HlirTy::Stream { elem, len }, Uniformity::Uniform, EffectMask::PURE)],
                );
                root_nodes.push(alloc, map_n);
                if let Some(entry) = node_vals.as_mut_slice().get_mut(idx) {
                    *entry = module.node_outputs(map_n)[0];
                }
            }

            CirOpDesc::Reduce { input, op, .. } => {
                let in_val =
                    node_vals.as_slice().get(u32_to_usize(input)).copied().unwrap_or(ValId(u32::MAX));
                if in_val.0 == u32::MAX {
                    return Err(CirBridgeError::InvalidProducer { consumer: idx, producer: input });
                }
                let init_n = push_monoid_identity(&mut module, op, elem, policy, alloc);
                root_nodes.push(alloc, init_n);
                let init_v = module.node_outputs(init_n)[0];

                let red_n = module.push_node(
                    alloc,
                    NodeKind::Reduce { input: in_val, op: op.to_hlir(), init: init_v },
                    EffectMask::PURE,
                    Uniformity::Uniform,
                    policy,
                    &[(HlirTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
                );
                root_nodes.push(alloc, red_n);
                if let Some(entry) = node_vals.as_mut_slice().get_mut(idx) {
                    *entry = module.node_outputs(red_n)[0];
                }
            }

            CirOpDesc::FusedMapReduce { input, map_op, reduce_op, .. } => {
                let src_buf = node_buf_vals
                    .as_slice()
                    .get(u32_to_usize(input))
                    .copied()
                    .unwrap_or(ValId(u32::MAX));
                if src_buf.0 == u32::MAX {
                    return Err(CirBridgeError::InvalidProducer { consumer: idx, producer: input });
                }
                let in_len =
                    source.cir_node(u32_to_usize(input)).map_or(len, |d| d.shape.elem_count().max(1));
                let init_n = push_monoid_identity(&mut module, reduce_op, elem, policy, alloc);
                root_nodes.push(alloc, init_n);
                let init_v = module.node_outputs(init_n)[0];

                let map_r = build_unary_elem_region(&mut module, map_op, elem, policy, alloc);
                let stages = module.push_fused_stages(alloc, &[FusedStage::Map { region: map_r }]);
                let fused_n = module.push_node(
                    alloc,
                    NodeKind::FusedPipeline {
                        source_buf: src_buf,
                        rhs_buf: None,
                        len: in_len,
                        elem,
                        state: cur_state,
                        stages,
                        sink: FusedSink::Reduce { op: reduce_op.to_hlir(), init: init_v },
                    },
                    EffectMask::READ_MEM,
                    Uniformity::Uniform,
                    policy,
                    &[
                        (HlirTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE),
                        (HlirTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
                    ],
                );
                root_nodes.push(alloc, fused_n);
                if let Some(entry) = node_vals.as_mut_slice().get_mut(idx) {
                    *entry = module.node_outputs(fused_n)[0];
                }
                cur_state = module.node_outputs(fused_n)[1];
            }

            CirOpDesc::MatMul { lhs, rhs, m, n, k, transpose_rhs } => {
                let lhs_buf = node_buf_vals
                    .as_slice()
                    .get(u32_to_usize(lhs))
                    .copied()
                    .unwrap_or(ValId(u32::MAX));
                let rhs_buf = node_buf_vals
                    .as_slice()
                    .get(u32_to_usize(rhs))
                    .copied()
                    .unwrap_or(ValId(u32::MAX));
                if lhs_buf.0 == u32::MAX {
                    return Err(CirBridgeError::InvalidProducer { consumer: idx, producer: lhs });
                }
                if rhs_buf.0 == u32::MAX {
                    return Err(CirBridgeError::InvalidProducer { consumer: idx, producer: rhs });
                }
                let (mm_state, zero_val) = build_structured_matmul(
                    &mut module,
                    &mut root_nodes,
                    lhs_buf,
                    rhs_buf,
                    out_buf_val,
                    cur_state,
                    m,
                    n,
                    k,
                    transpose_rhs,
                    elem,
                    policy,
                    alloc,
                );
                cur_state = mm_state;
                if let Some(entry) = node_vals.as_mut_slice().get_mut(idx) {
                    *entry = zero_val;
                }
            }
        }
    }

    let Some(&primary_val) = node_vals.as_slice().get(primary_out) else {
        return Err(CirBridgeError::UnsupportedNode { node_idx: primary_out });
    };
    // If primary output is a scalar reduction result, also write it to `out_buf[0]` and return it.
    let final_res = if module.val_ty(primary_val).and_then(HlirTy::scalar).is_some()
        && !matches!(out_desc.op, CirOpDesc::MatMul { .. })
    {
        let zero_idx = module.push_node(
            alloc,
            NodeKind::ConstU32(0),
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        root_nodes.push(alloc, zero_idx);
        let idx0 = module.node_outputs(zero_idx)[0];
        let store_n = module.push_node(
            alloc,
            NodeKind::Store { buf: out_buf_val, idx: idx0, val: primary_val, state: cur_state },
            EffectMask::WRITE_MEM,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(HlirTy::State, Uniformity::Uniform, EffectMask::WRITE_MEM)],
        );
        root_nodes.push(alloc, store_n);
        cur_state = module.node_outputs(store_n)[0];
        primary_val
    } else {
        let zero_u = module.push_node(
            alloc,
            NodeKind::ConstU32(0),
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        root_nodes.push(alloc, zero_u);
        module.node_outputs(zero_u)[0]
    };

    module.seal_region(alloc, root, root_nodes.as_slice(), &[final_res, cur_state]);
    module.push_func(alloc, func_name, root, is_gpu_kernel, [64, 1, 1]);

    let verified = verify_module(&module, alloc).map_err(CirBridgeError::Verify)?;
    Ok((LinearGuard::dismiss(module), verified))
}

fn is_used_by_stream_op(source: &dyn CirGraphSource, target: u32) -> bool {
    let n = source.cir_node_count();
    for i in 0..n {
        let Some(desc) = source.cir_node(i) else {
            continue;
        };
        if desc.dead {
            continue;
        }
        match desc.op {
            CirOpDesc::Map { inputs, arity, .. } => {
                if (arity >= 1 && inputs[0] == target) || (arity >= 2 && inputs[1] == target) {
                    return true;
                }
            }
            CirOpDesc::Reduce { input, .. } if input == target => return true,
            CirOpDesc::Input { .. }
            | CirOpDesc::Reduce { .. }
            | CirOpDesc::FusedMapReduce { .. }
            | CirOpDesc::MatMul { .. } => {}
        }
    }
    false
}

fn push_monoid_identity<'id, A: Allocator>(
    module: &mut HlirModule<'id>,
    op: CirMonoidOp,
    elem: ScalarTy,
    policy: NumericPolicy,
    alloc: &BrandedAlloc<'id, A>,
) -> NodeId {
    let kind = match elem {
        ScalarTy::F32 | ScalarTy::F64 => NodeKind::ConstF32(op.identity_f32_bits()),
        ScalarTy::I32 => {
            let v = match op {
                CirMonoidOp::Add => 0i32,
                CirMonoidOp::Mul => 1,
                CirMonoidOp::Min => i32::MAX,
                CirMonoidOp::Max => i32::MIN,
            };
            NodeKind::ConstI32(v)
        }
        ScalarTy::U32 => {
            let v = match op {
                CirMonoidOp::Add => 0u32,
                CirMonoidOp::Mul => 1,
                CirMonoidOp::Min => u32::MAX,
                CirMonoidOp::Max => 0,
            };
            NodeKind::ConstU32(v)
        }
        ScalarTy::I64 | ScalarTy::U64 => NodeKind::ConstI64(match op {
            CirMonoidOp::Add => 0,
            CirMonoidOp::Mul => 1,
            CirMonoidOp::Min => i64::MAX,
            CirMonoidOp::Max => i64::MIN,
        }),
        ScalarTy::Bool => NodeKind::ConstBool(matches!(op, CirMonoidOp::Mul | CirMonoidOp::Min)),
    };
    let ty = match kind {
        NodeKind::ConstF32(_) => HlirTy::F32,
        NodeKind::ConstI32(_) => HlirTy::I32,
        NodeKind::ConstU32(_) => HlirTy::U32,
        NodeKind::ConstI64(_) => HlirTy::I64,
        NodeKind::ConstBool(_) => HlirTy::BOOL,
        _ => HlirTy::Scalar(elem),
    };
    module.push_node(
        alloc,
        kind,
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(ty, Uniformity::Uniform, EffectMask::PURE)],
    )
}

fn build_unary_elem_region<'id, A: Allocator>(
    module: &mut HlirModule<'id>,
    op: CirElemOp,
    elem: ScalarTy,
    policy: NumericPolicy,
    alloc: &BrandedAlloc<'id, A>,
) -> crate::ir::RegionId {
    let r = module.create_region(
        alloc,
        RegionKind::Combinator,
        &[(HlirTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
    );
    let x = module.region_params(r)[0];

    match op {
        CirElemOp::Scale(bits) => {
            let c = module.push_node(
                alloc,
                NodeKind::ConstF32(bits),
                EffectMask::PURE,
                Uniformity::Uniform,
                policy,
                &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)],
            );
            let cv = module.node_outputs(c)[0];
            let m = module.push_node(
                alloc,
                NodeKind::Binary { op: BinaryOp::Mul, lhs: x, rhs: cv },
                EffectMask::PURE,
                Uniformity::Uniform,
                policy,
                &[(HlirTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
            );
            let res = module.node_outputs(m)[0];
            module.seal_region(alloc, r, &[c, m], &[res]);
        }
        CirElemOp::Exp => {
            let e = module.push_node(
                alloc,
                NodeKind::Unary { op: UnaryOp::Exp, arg: x },
                EffectMask::PURE,
                Uniformity::Uniform,
                policy,
                &[(HlirTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
            );
            let res = module.node_outputs(e)[0];
            module.seal_region(alloc, r, &[e], &[res]);
        }
        CirElemOp::Add => {
            let n = module.push_node(
                alloc,
                NodeKind::Binary { op: BinaryOp::Add, lhs: x, rhs: x },
                EffectMask::PURE,
                Uniformity::Uniform,
                policy,
                &[(HlirTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
            );
            let res = module.node_outputs(n)[0];
            module.seal_region(alloc, r, &[n], &[res]);
        }
        CirElemOp::Mul => {
            let n = module.push_node(
                alloc,
                NodeKind::Binary { op: BinaryOp::Mul, lhs: x, rhs: x },
                EffectMask::PURE,
                Uniformity::Uniform,
                policy,
                &[(HlirTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
            );
            let res = module.node_outputs(n)[0];
            module.seal_region(alloc, r, &[n], &[res]);
        }
        CirElemOp::Sub => {
            let n = module.push_node(
                alloc,
                NodeKind::Binary { op: BinaryOp::Sub, lhs: x, rhs: x },
                EffectMask::PURE,
                Uniformity::Uniform,
                policy,
                &[(HlirTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
            );
            let res = module.node_outputs(n)[0];
            module.seal_region(alloc, r, &[n], &[res]);
        }
        CirElemOp::Cast => {
            let n = module.push_node(
                alloc,
                NodeKind::Unary { op: UnaryOp::Cast(elem), arg: x },
                EffectMask::PURE,
                Uniformity::Uniform,
                policy,
                &[(HlirTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
            );
            let res = module.node_outputs(n)[0];
            module.seal_region(alloc, r, &[n], &[res]);
        }
    }
    r
}

fn build_binary_elem_region<'id, A: Allocator>(
    module: &mut HlirModule<'id>,
    op: CirElemOp,
    elem: ScalarTy,
    policy: NumericPolicy,
    alloc: &BrandedAlloc<'id, A>,
) -> crate::ir::RegionId {
    let r = module.create_region(
        alloc,
        RegionKind::Combinator,
        &[
            (HlirTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE),
            (HlirTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE),
        ],
    );
    let a = module.region_params(r)[0];
    let b = module.region_params(r)[1];
    let bin_op = match op {
        CirElemOp::Add | CirElemOp::Scale(_) | CirElemOp::Exp | CirElemOp::Cast => BinaryOp::Add,
        CirElemOp::Sub => BinaryOp::Sub,
        CirElemOp::Mul => BinaryOp::Mul,
    };
    let n = module.push_node(
        alloc,
        NodeKind::Binary { op: bin_op, lhs: a, rhs: b },
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
    );
    let res = module.node_outputs(n)[0];
    module.seal_region(alloc, r, &[n], &[res]);
    r
}

fn build_structured_matmul<'id, A: Allocator>(
    module: &mut HlirModule<'id>,
    root_nodes: &mut UnmanagedVec<'id, NodeId>,
    lhs_buf: ValId,
    rhs_buf: ValId,
    out_buf: ValId,
    init_state: ValId,
    m: u32,
    n: u32,
    k: u32,
    transpose_rhs: bool,
    elem: ScalarTy,
    policy: NumericPolicy,
    alloc: &BrandedAlloc<'id, A>,
) -> (ValId, ValId) {
    let c0 = module.push_node(
        alloc,
        NodeKind::ConstU32(0),
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let c1 = module.push_node(
        alloc,
        NodeKind::ConstU32(1),
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let cm = module.push_node(
        alloc,
        NodeKind::ConstU32(m),
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let cn = module.push_node(
        alloc,
        NodeKind::ConstU32(n),
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let ck = module.push_node(
        alloc,
        NodeKind::ConstU32(k),
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let fzero = module.push_node(
        alloc,
        NodeKind::ConstF32(0.0_f32.to_bits()),
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
    );
    for &nid in &[c0, c1, cm, cn, ck, fzero] {
        root_nodes.push(alloc, nid);
    }
    let v0 = module.node_outputs(c0)[0];
    let v1 = module.node_outputs(c1)[0];
    let vm = module.node_outputs(cm)[0];
    let vn = module.node_outputs(cn)[0];
    let vk = module.node_outputs(ck)[0];
    let vfz = module.node_outputs(fzero)[0];

    // Outer loop i in 0..m
    let i_region = module.create_region(
        alloc,
        RegionKind::ForBody,
        &[
            (HlirTy::U32, Uniformity::Uniform, EffectMask::PURE),
            (HlirTy::State, Uniformity::Uniform, EffectMask::PURE),
        ],
    );
    let i_iv = module.region_params(i_region)[0];
    let i_state = module.region_params(i_region)[1];

    // Middle loop j in 0..n
    let j_region = module.create_region(
        alloc,
        RegionKind::ForBody,
        &[
            (HlirTy::U32, Uniformity::Uniform, EffectMask::PURE),
            (HlirTy::State, Uniformity::Uniform, EffectMask::PURE),
        ],
    );
    let j_iv = module.region_params(j_region)[0];
    let j_state = module.region_params(j_region)[1];

    // Inner dot loop kk in 0..k carrying (acc, state)
    let k_region = module.create_region(
        alloc,
        RegionKind::ForBody,
        &[
            (HlirTy::U32, Uniformity::Uniform, EffectMask::PURE),
            (HlirTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE),
            (HlirTy::State, Uniformity::Uniform, EffectMask::PURE),
        ],
    );
    let k_iv = module.region_params(k_region)[0];
    let k_acc = module.region_params(k_region)[1];
    let k_state = module.region_params(k_region)[2];

    let a_row = module.push_node(
        alloc,
        NodeKind::Binary { op: BinaryOp::Mul, lhs: i_iv, rhs: vk },
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let a_idx = module.push_node(
        alloc,
        NodeKind::Binary { op: BinaryOp::Add, lhs: module.node_outputs(a_row)[0], rhs: k_iv },
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let (b_row, b_idx) = if transpose_rhs {
        let br = module.push_node(
            alloc,
            NodeKind::Binary { op: BinaryOp::Mul, lhs: j_iv, rhs: vk },
            EffectMask::PURE,
            Uniformity::Uniform,
            policy,
            &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        let bi = module.push_node(
            alloc,
            NodeKind::Binary { op: BinaryOp::Add, lhs: module.node_outputs(br)[0], rhs: k_iv },
            EffectMask::PURE,
            Uniformity::Uniform,
            policy,
            &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        (br, bi)
    } else {
        let br = module.push_node(
            alloc,
            NodeKind::Binary { op: BinaryOp::Mul, lhs: k_iv, rhs: vn },
            EffectMask::PURE,
            Uniformity::Uniform,
            policy,
            &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        let bi = module.push_node(
            alloc,
            NodeKind::Binary { op: BinaryOp::Add, lhs: module.node_outputs(br)[0], rhs: j_iv },
            EffectMask::PURE,
            Uniformity::Uniform,
            policy,
            &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        (br, bi)
    };
    let la = module.push_node(
        alloc,
        NodeKind::Load { buf: lhs_buf, idx: module.node_outputs(a_idx)[0], state: k_state },
        EffectMask::READ_MEM,
        Uniformity::Uniform,
        policy,
        &[
            (HlirTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE),
            (HlirTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
        ],
    );
    let lb = module.push_node(
        alloc,
        NodeKind::Load {
            buf: rhs_buf,
            idx: module.node_outputs(b_idx)[0],
            state: module.node_outputs(la)[1],
        },
        EffectMask::READ_MEM,
        Uniformity::Uniform,
        policy,
        &[
            (HlirTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE),
            (HlirTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
        ],
    );
    let prod = module.push_node(
        alloc,
        NodeKind::Binary {
            op: BinaryOp::Mul,
            lhs: module.node_outputs(la)[0],
            rhs: module.node_outputs(lb)[0],
        },
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
    );
    let next_acc = module.push_node(
        alloc,
        NodeKind::Binary { op: BinaryOp::Add, lhs: k_acc, rhs: module.node_outputs(prod)[0] },
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE)],
    );
    module.seal_region(
        alloc,
        k_region,
        &[a_row, a_idx, b_row, b_idx, la, lb, prod, next_acc],
        &[module.node_outputs(next_acc)[0], module.node_outputs(lb)[1]],
    );

    let k_inits = module.push_val_list(alloc, &[vfz, j_state]);
    let k_for = module.push_node(
        alloc,
        NodeKind::For {
            start: v0,
            end: vk,
            step: v1,
            init_vals: k_inits,
            body_region: k_region,
            unroll_hint: 0,
        },
        EffectMask::READ_MEM,
        Uniformity::Uniform,
        policy,
        &[
            (HlirTy::Scalar(elem), Uniformity::Uniform, EffectMask::PURE),
            (HlirTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
        ],
    );
    let c_row = module.push_node(
        alloc,
        NodeKind::Binary { op: BinaryOp::Mul, lhs: i_iv, rhs: vn },
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let c_idx = module.push_node(
        alloc,
        NodeKind::Binary { op: BinaryOp::Add, lhs: module.node_outputs(c_row)[0], rhs: j_iv },
        EffectMask::PURE,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let store_c = module.push_node(
        alloc,
        NodeKind::Store {
            buf: out_buf,
            idx: module.node_outputs(c_idx)[0],
            val: module.node_outputs(k_for)[0],
            state: module.node_outputs(k_for)[1],
        },
        EffectMask::WRITE_MEM,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::State, Uniformity::Uniform, EffectMask::WRITE_MEM)],
    );
    module.seal_region(
        alloc,
        j_region,
        &[k_for, c_row, c_idx, store_c],
        &[module.node_outputs(store_c)[0]],
    );

    let j_inits = module.push_val_list(alloc, &[i_state]);
    let j_for = module.push_node(
        alloc,
        NodeKind::For {
            start: v0,
            end: vn,
            step: v1,
            init_vals: j_inits,
            body_region: j_region,
            unroll_hint: 0,
        },
        EffectMask::READ_MEM | EffectMask::WRITE_MEM,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::State, Uniformity::Uniform, EffectMask::READ_MEM | EffectMask::WRITE_MEM)],
    );
    module.seal_region(alloc, i_region, &[j_for], &[module.node_outputs(j_for)[0]]);

    let i_inits = module.push_val_list(alloc, &[init_state]);
    let i_for = module.push_node(
        alloc,
        NodeKind::For {
            start: v0,
            end: vm,
            step: v1,
            init_vals: i_inits,
            body_region: i_region,
            unroll_hint: 0,
        },
        EffectMask::READ_MEM | EffectMask::WRITE_MEM,
        Uniformity::Uniform,
        policy,
        &[(HlirTy::State, Uniformity::Uniform, EffectMask::READ_MEM | EffectMask::WRITE_MEM)],
    );
    root_nodes.push(alloc, i_for);
    (module.node_outputs(i_for)[0], v0)
}
