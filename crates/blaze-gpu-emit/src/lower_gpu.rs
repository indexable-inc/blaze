//! Direct structured GPU lowering from verified RVSDG [`AirGpuModule`] to **MSL** and **WGSL**.
//!
//! Because [`AirGpuModule`] preserves nested RVSDG [`NodeKind::If`], [`NodeKind::For`],
//! [`NodeKind::While`], [`NodeKind::Switch`], and [`NodeKind::FusedPipeline`] regions natively,
//! both emitters produce clean structured shaders directly with **ZERO Relooper** and **ZERO
//! `goto`/state-machine loops**.
//!
//! Strictly `#![no_std]`, zero stored allocators, zero recursion (`String` output).

use blaze_own::cap::{CompactVec, String};
use blaze_own::{Alloc, DropWith, LinearGuard};

use crate::numeric::{u32_to_usize, u64_low_u8};
use crate::verify::{MAX_REGION_DEPTH, VerifiedGpuAir};
use crate::gpu::{
    AddrSpace, AirGpuModule, AirGpuTy, BarrierScope, BinaryOp, CuteTileAnnotation, FusedSink,
    FusedStage, GpuBuiltinKind, MonoidOp, NodeId, NodeKind, NumericPolicy, RangeU32, RegionId,
    ScalarTy, Shape, UnaryOp, ValDef, ValId,
};

/// Target GPU shading language.
#[derive(Clone, Copy, PartialEq, Eq)]
enum GpuLang {
    Msl,
    Wgsl,
}

/// GPU kernel buffer/argument ABI convention.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum GpuAbiMode {
    /// Individual buffer / uniform bind slots (`[[buffer(0..N)]]` in MSL, `@binding(0..N)` in WGSL).
    #[default]
    BindSlots,
    /// Aaltonen single-root-pointer ABI (`constant Root& root [[buffer(0)]]` with typed `device T*`
    /// pointers in MSL, and root uniform struct in WGSL).
    RootPointer,
}

/// Target Metal Shading Language version for [`emit_msl`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum MslTargetVersion {
    /// Metal 3.2 (`-std=metal3.2`, default structured MSL lowering).
    #[default]
    V3_2,
    /// Metal 4.0 (`-std=metal4.0`, `metal::tensor` + `mpp::tensor_ops`).
    V4_0,
    /// Metal 4.1 (`-std=metal4.1`, direct register-resident `cooperative_tensor` chaining via
    /// `is_compatible_as_left_input` + `get_left_input_cooperative_tensor`).
    V4_1,
}

impl MslTargetVersion {
    /// Returns the Apple `metal` compiler `-std=...` flag for this target version.
    #[inline]
    pub const fn std_flag(self) -> &'static str {
        match self {
            Self::V3_2 => "-std=metal3.2",
            Self::V4_0 => "-std=metal4.0",
            Self::V4_1 => "-std=metal4.1",
        }
    }
}

/// Options controlling direct structured MSL/WGSL/SPIR-V emission.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct GpuEmitOpts<'a> {
    /// Entry-point function name override (if `None`, uses the AIR function's own name).
    pub entry_name: Option<&'a str>,
    /// Workgroup dimensions `[x, y, z]` for WGSL `@workgroup_size(...)` and SPIR-V `LocalSize`.
    pub workgroup_size: [u32; 3],
    /// Buffer argument ABI mode (`BindSlots` default, or `RootPointer`).
    pub abi_mode: GpuAbiMode,
    /// Optional per-thread GPU loop fuel budget (`Some(65_536)` emits `_bz_gpu_fuel` guards in loops).
    pub loop_fuel: Option<u32>,
    /// Target Metal Shading Language version (`MslTargetVersion::V3_2` default; `V4_1` enables
    /// direct register-resident `cooperative_tensor` chaining for chained `Tile` matmul pipelines).
    pub msl_version: MslTargetVersion,
}

impl<'a> GpuEmitOpts<'a> {
    pub const fn new() -> Self {
        Self {
            entry_name: None,
            workgroup_size: [64, 1, 1],
            abi_mode: GpuAbiMode::BindSlots,
            loop_fuel: None,
            msl_version: MslTargetVersion::V3_2,
        }
    }

    pub const fn with_entry_name(mut self, name: &'a str) -> Self {
        self.entry_name = Some(name);
        self
    }

    pub const fn with_workgroup_size(mut self, x: u32, y: u32, z: u32) -> Self {
        self.workgroup_size = [x, y, z];
        self
    }

    pub const fn with_abi_mode(mut self, abi_mode: GpuAbiMode) -> Self {
        self.abi_mode = abi_mode;
        self
    }

    pub const fn with_loop_fuel(mut self, loop_fuel: Option<u32>) -> Self {
        self.loop_fuel = loop_fuel;
        self
    }

    pub const fn with_msl_version(mut self, msl_version: MslTargetVersion) -> Self {
        self.msl_version = msl_version;
        self
    }
}

impl Default for GpuEmitOpts<'_> {
    fn default() -> Self {
        Self::new()
    }
}

/// Typed error returned by [`emit_msl`] and [`emit_wgsl`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LowerGpuError {
    /// Verification proof belongs to different AIR module contents.
    ProofMismatch,
    /// Function index is out of bounds.
    InvalidFuncIndex { index: usize, count: usize },
    /// An unfused stream node reached GPU emission (run stream fusion first).
    UnfusedStreamNode { node: NodeId },
    /// Nesting depth exceeded [`MAX_REGION_DEPTH`].
    NestingTooDeep { limit: usize },
    /// Scalar type has no representation in the chosen shading language (e.g. `f64` in WGSL).
    UnsupportedType { ty: ScalarTy, target: &'static str },
    /// A value shape or operation has no semantics-preserving representation on the target.
    UnsupportedOperation { what: &'static str },
    /// Metal 4.1 cooperative-tensor direct-chaining lowering refused an invalid target/pipeline.
    UnsupportedMslCoopChain { what: &'static str },
}

impl LowerGpuError {
    /// Static human-readable description without `core::fmt`.
    #[inline]
    pub const fn describe(&self) -> &'static str {
        match *self {
            Self::ProofMismatch => "GPU AIR proof does not match module contents",
            Self::InvalidFuncIndex { .. } => "AIR->GPU: invalid function index",
            Self::UnfusedStreamNode { .. } => {
                "AIR->GPU: unfused stream node must be fused before GPU emission"
            }
            Self::NestingTooDeep { .. } => "AIR->GPU: region nesting exceeded limit",
            Self::UnsupportedType { .. } => "AIR->GPU: scalar type is unsupported on target",
            Self::UnsupportedOperation { what } | Self::UnsupportedMslCoopChain { what } => what,
        }
    }
}

impl core::fmt::Display for LowerGpuError {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.describe())
    }
}

/// Maximum number of directly chained `NodeKind::Tile` matmul stages supported in one
/// Metal 4.1 register-resident cooperative-tensor pipeline.
pub const MAX_COOP_CHAIN_STAGES: usize = 4;

/// Register-resident elementwise/reduction bridge detected between two chained AIR [`NodeKind::Tile`]
/// matmul stages (applied in cooperative-tensor registers with zero `threadgroup` spills).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CoopBridgeOp {
    /// Direct cooperative-tensor handoff with no intermediate transform.
    Identity,
    /// In-register ReLU (`max(x, 0)`) over cooperative-tensor lanes.
    Relu,
    /// In-register scaled softmax (`exp(x * scale - row_max) / row_sum`) for fused `QK^T -> softmax -> PV`.
    ScaleSoftmax { scale_bits: u32 },
}

/// One detected [`NodeKind::Tile`] matmul stage inside a chained AIR pipeline.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct CoopMatmulStage {
    pub tile_node: NodeId,
    pub m: u32,
    pub n: u32,
    pub k: u32,
    pub input_elem: ScalarTy,
    pub output_elem: ScalarTy,
    pub bridge_after: CoopBridgeOp,
}

impl CoopMatmulStage {
    const EMPTY: Self = Self {
        tile_node: NodeId(0),
        m: 0,
        n: 0,
        k: 0,
        input_elem: ScalarTy::F32,
        output_elem: ScalarTy::F32,
        bridge_after: CoopBridgeOp::Identity,
    };
}

/// Detected chained AIR matmul-bridge-matmul pipeline eligible for Metal 4.1 register-resident
/// `cooperative_tensor` chaining (`is_compatible_as_left_input` + `get_left_input_cooperative_tensor`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct CoopMatmulChain {
    pub stage_count: usize,
    pub stages: [CoopMatmulStage; MAX_COOP_CHAIN_STAGES],
}

impl CoopMatmulChain {
    /// Returns the active slice of detected chained stages (`len >= 2`).
    #[inline]
    pub fn stages(&self) -> &[CoopMatmulStage] {
        self.stages.get(..self.stage_count).unwrap_or(&[])
    }
}

#[inline]
fn extract_elem_scalar(ty: AirGpuTy) -> Option<ScalarTy> {
    match ty {
        AirGpuTy::Scalar(s)
        | AirGpuTy::Ptr { elem: s, .. }
        | AirGpuTy::Stream { elem: s, .. }
        | AirGpuTy::Tile { elem: s, .. }
        | AirGpuTy::VecN { elem: s, .. }
        | AirGpuTy::Tensor { elem: s, .. } => Some(s),
        AirGpuTy::ZippedStream { lhs, .. } => Some(lhs),
        AirGpuTy::Unit | AirGpuTy::State | AirGpuTy::Tuple { .. } => None,
    }
}

#[inline]
fn is_zero_f32_node(module: &AirGpuModule, v: ValId) -> bool {
    let Some(ValDef::NodeOutput { node, .. }) = module.val_defs().get(v.index()).copied() else {
        return false;
    };
    matches!(module.node_kind(node), Some(NodeKind::ConstF32(0)))
}

#[inline]
fn const_f32_bits(module: &AirGpuModule, v: ValId) -> Option<u32> {
    let ValDef::NodeOutput { node, .. } = module.val_defs().get(v.index()).copied()? else {
        return None;
    };
    match module.node_kind(node)? {
        NodeKind::ConstF32(bits) => Some(bits),
        NodeKind::ConstI32(_)
        | NodeKind::ConstU32(_)
        | NodeKind::ConstI64(_)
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
        | NodeKind::If { .. }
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
        | NodeKind::MatMulTile { .. }
        | NodeKind::AttentionTile { .. }
        | NodeKind::FusedPipeline { .. } => None,
    }
}

/// Inspects a pure `Map` body region to classify a register-resident bridge (`Relu` or
/// `ScaleSoftmax`, or `Identity`).
fn classify_map_bridge_region(module: &AirGpuModule, body_region: RegionId) -> Option<CoopBridgeOp> {
    let mut has_relu = false;
    let mut has_exp = false;
    let mut scale_bits = 1.0_f32.to_bits();

    for &nid in module.region_nodes(body_region) {
        match module.node_kind(nid)? {
            NodeKind::Binary { op: BinaryOp::Max, lhs, rhs } => {
                if is_zero_f32_node(module, lhs) || is_zero_f32_node(module, rhs) {
                    has_relu = true;
                }
            }
            NodeKind::Select { if_true, if_false, .. } => {
                if is_zero_f32_node(module, if_true) || is_zero_f32_node(module, if_false) {
                    has_relu = true;
                }
            }
            NodeKind::Binary { op: BinaryOp::Mul, lhs, rhs } => {
                if let Some(bits) =
                    const_f32_bits(module, rhs).or_else(|| const_f32_bits(module, lhs))
                {
                    scale_bits = bits;
                }
            }
            NodeKind::Unary { op: UnaryOp::Exp, .. } => {
                has_exp = true;
            }
            NodeKind::ConstI32(_)
            | NodeKind::ConstU32(_)
            | NodeKind::ConstI64(_)
            | NodeKind::ConstF32(_)
            | NodeKind::ConstBool(_)
            | NodeKind::Unary { .. }
            | NodeKind::Binary { .. }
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
            | NodeKind::If { .. }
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
            | NodeKind::MatMulTile { .. }
            | NodeKind::AttentionTile { .. }
            | NodeKind::FusedPipeline { .. } => {}
        }
    }

    Some(if has_exp {
        CoopBridgeOp::ScaleSoftmax { scale_bits }
    } else if has_relu {
        CoopBridgeOp::Relu
    } else {
        CoopBridgeOp::Identity
    })
}

/// Walks from a `Tile`'s `input` backwards through zero or more pure bridge nodes (`Map` / `Unary` /
/// `Binary` / `Select`) until reaching `prev_out`, returning the classified [`CoopBridgeOp`].
fn trace_chain_bridge(
    module: &AirGpuModule,
    mut cur: ValId,
    prev_out: ValId,
) -> Option<CoopBridgeOp> {
    let mut bridge = CoopBridgeOp::Identity;
    for _ in 0..8 {
        if cur == prev_out {
            return Some(bridge);
        }
        let ValDef::NodeOutput { node, .. } = module.val_defs().get(cur.index()).copied()? else {
            return None;
        };
        match module.node_kind(node)? {
            NodeKind::Map { input, body_region } => {
                let detected = classify_map_bridge_region(module, body_region)?;
                if detected != CoopBridgeOp::Identity {
                    bridge = detected;
                }
                cur = input;
            }
            NodeKind::Unary { op: UnaryOp::Exp, arg } => {
                if !matches!(bridge, CoopBridgeOp::ScaleSoftmax { .. }) {
                    bridge = CoopBridgeOp::ScaleSoftmax { scale_bits: 1.0_f32.to_bits() };
                }
                cur = arg;
            }
            NodeKind::Binary { op: BinaryOp::Max, lhs, rhs } => {
                if is_zero_f32_node(module, rhs) {
                    bridge = CoopBridgeOp::Relu;
                    cur = lhs;
                } else if is_zero_f32_node(module, lhs) {
                    bridge = CoopBridgeOp::Relu;
                    cur = rhs;
                } else {
                    return None;
                }
            }
            NodeKind::Binary { op: BinaryOp::Mul, lhs, rhs } => {
                if let Some(bits) = const_f32_bits(module, rhs) {
                    if matches!(bridge, CoopBridgeOp::ScaleSoftmax { .. }) {
                        bridge = CoopBridgeOp::ScaleSoftmax { scale_bits: bits };
                    }
                    cur = lhs;
                } else if let Some(bits) = const_f32_bits(module, lhs) {
                    if matches!(bridge, CoopBridgeOp::ScaleSoftmax { .. }) {
                        bridge = CoopBridgeOp::ScaleSoftmax { scale_bits: bits };
                    }
                    cur = rhs;
                } else {
                    return None;
                }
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
            | NodeKind::If { .. }
            | NodeKind::Switch { .. }
            | NodeKind::For { .. }
            | NodeKind::While { .. }
            | NodeKind::Source { .. }
            | NodeKind::Filter { .. }
            | NodeKind::Zip { .. }
            | NodeKind::Reduce { .. }
            | NodeKind::Scan { .. }
            | NodeKind::Tile { .. }
            | NodeKind::MatMulTile { .. }
            | NodeKind::AttentionTile { .. }
            | NodeKind::FusedPipeline { .. } => return None,
        }
    }
    None
}

/// Detects a chained AIR `Tile` matmul-bridge-matmul pipeline (`len >= 2`) in function `func_idx`
/// eligible for Metal 4.1 direct register-resident `cooperative_tensor` chaining.
pub fn detect_coop_matmul_chain(
    module: &AirGpuModule,
    func_idx: usize,
) -> Option<CoopMatmulChain> {
    let func = module.funcs.as_slice().get(func_idx)?;
    let root_nodes = module.region_nodes(func.root_region);

    let mut stages = [CoopMatmulStage::EMPTY; MAX_COOP_CHAIN_STAGES];
    let mut stage_count = 0usize;
    let mut prev_out: Option<ValId> = None;

    for &nid in root_nodes {
        let kind = module.node_kind(nid)?;
        if matches!(
            kind,
            NodeKind::MatMulTile { .. }
                | NodeKind::AttentionTile { .. }
                | NodeKind::Tile { cute_tile: Some(_), .. }
        ) {
            return None;
        }
        let NodeKind::Tile { input, tile_m, tile_n, tile_k, cute_tile: None, .. } = kind
        else {
            continue;
        };
        let m = u32::from(tile_m);
        let n = u32::from(tile_n);
        let k = u32::from(tile_k);
        if m == 0 || n == 0 || k == 0 {
            return None;
        }
        let in_elem = module.val_ty(input).and_then(extract_elem_scalar)?;
        let out_val = module.first_output(nid)?;
        let out_elem = module.val_ty(out_val).and_then(extract_elem_scalar)?;
        // This AIR path uses the same type for both operands. MPP accepts
        // i32 as an i8 product destination, never as the next left operand.
        if in_elem != ScalarTy::F32 || out_elem != ScalarTy::F32 {
            return None;
        }

        if let Some(p_out) = prev_out {
            let bridge = trace_chain_bridge(module, input, p_out)?;
            if stage_count == 0 || stage_count >= MAX_COOP_CHAIN_STAGES {
                return None;
            }
            let prev = stages.get_mut(stage_count - 1)?;
            // Direct left-input handoff requires matching M and stage[s-1].N == stage[s].K.
            if prev.m != m || prev.n != k {
                return None;
            }
            prev.bridge_after = bridge;
        } else if stage_count >= MAX_COOP_CHAIN_STAGES {
            return None;
        }

        let slot = stages.get_mut(stage_count)?;
        *slot = CoopMatmulStage {
            tile_node: nid,
            m,
            n,
            k,
            input_elem: in_elem,
            output_elem: out_elem,
            bridge_after: CoopBridgeOp::Identity,
        };
        stage_count += 1;
        prev_out = Some(out_val);
    }

    if stage_count < 2 {
        return None;
    }

    Some(CoopMatmulChain { stage_count, stages })
}

/// Emits a live Metal 4.1 (`-std=metal4.1`) direct-chained `cooperative_tensor` kernel from a
/// verified AIR chained [`NodeKind::Tile`] matmul-bridge-matmul pipeline using
/// `is_compatible_as_left_input` + `get_left_input_cooperative_tensor` with zero `threadgroup` spills.
pub fn emit_msl41_coop_chain(
    module: &AirGpuModule,
    verified: &VerifiedGpuAir,
    func_idx: usize,
    opts: GpuEmitOpts<'_>,
) -> Result<String, LowerGpuError> using alloc: Alloc<'_> {
    if !verified.matches_module(module) {
        return Err(LowerGpuError::ProofMismatch);
    }
    if opts.msl_version != MslTargetVersion::V4_1 {
        return Err(LowerGpuError::UnsupportedMslCoopChain {
            what: "Metal 4.1 (MslTargetVersion::V4_1) required for direct cooperative_tensor chaining",
        });
    }
    let Some(&func) = module.funcs.as_slice().get(func_idx) else {
        return Err(LowerGpuError::InvalidFuncIndex {
            index: func_idx,
            count: module.func_count(),
        });
    };
    let Some(chain) = detect_coop_matmul_chain(module, func_idx) else {
        return Err(LowerGpuError::UnsupportedMslCoopChain {
            what: "function does not contain a valid chained AIR Tile matmul pipeline",
        });
    };

    let entry_name = opts.entry_name.unwrap_or_else(|| {
        let n = module.func_name(&func);
        if n.is_empty() { "air_msl41_coop_chain" } else { n }
    });
    let stages = chain.stages();
    let has_softmax =
        stages.iter().any(|st| matches!(st.bridge_after, CoopBridgeOp::ScaleSoftmax { .. }));

    let mut out = LinearGuard::new(String::new(), |s: String| s.drop_with(alloc));

    out.push_str(
        "// Generated directly by blaze-gpu-emit (Stage A AIR RVSDG -> Metal 4.1 cooperative_tensor chain, -std=metal4.1, zero shared-memory spills)\n",
    );
    out.push_str("#include <metal_stdlib>\n");
    out.push_str("#include <metal_tensor>\n");
    out.push_str("#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>\n");
    out.push_str("using namespace metal;\n\n");

    out.push_str("kernel void ");
    out.push_str(entry_name);
    out.push_str("(\n");
    out.push_str("    tensor<device float, dextents<int32_t, 2>> t_lhs [[buffer(0)]],\n");

    let mut buf_slot = 1u32;
    let mut rhs_idx_u32 = 0u32;
    for _ in stages.iter() {
        out.push_str("    tensor<device float, dextents<int32_t, 2>> t_rhs_");
        push_u32(&mut out, rhs_idx_u32);
        out.push_str(" [[buffer(");
        push_u32(&mut out, buf_slot);
        out.push_str(")]],\n");
        buf_slot += 1;
        rhs_idx_u32 += 1;
    }

    out.push_str("    tensor<device float, dextents<int32_t, 2>> t_out [[buffer(");
    push_u32(&mut out, buf_slot);
    out.push_str(")]],\n");
    buf_slot += 1;

    if has_softmax {
        out.push_str("    constant float& _bz_scale [[buffer(");
        push_u32(&mut out, buf_slot);
        out.push_str(")]],\n");
    }
    out.push_str("    uint2 _bz_gid [[threadgroup_position_in_grid]]\n");
    out.push_str(") {\n");
    out.push_str("    (void)_bz_gid;\n");

    let mut stage_idx_u32 = 0u32;
    for (idx, st) in stages.iter().enumerate() {
        let idx_u32 = stage_idx_u32;
        stage_idx_u32 += 1;
        let acc_ty = "float";
        out.push_str("    constexpr auto _bz_desc_");
        push_u32(&mut out, idx_u32);
        out.push_str(" = mpp::tensor_ops::matmul2d_descriptor(\n        ");
        push_u32(&mut out, st.m);
        out.push_str(", ");
        push_u32(&mut out, st.n);
        out.push_str(", ");
        push_u32(&mut out, st.k);
        out.push_str(
            ", false, false, false, mpp::tensor_ops::matmul2d_descriptor::mode::multiply);\n",
        );
        out.push_str("    mpp::tensor_ops::matmul2d<_bz_desc_");
        push_u32(&mut out, idx_u32);
        out.push_str(", metal::execution_simdgroup> _bz_mm_");
        push_u32(&mut out, idx_u32);
        out.push_str(";\n");

        if idx == 0 {
            out.push_str("    auto _bz_ct_0 = _bz_mm_0.get_destination_cooperative_tensor<decltype(t_lhs), decltype(t_rhs_0), ");
            out.push_str(acc_ty);
            out.push_str(">();\n");
            out.push_str("    _bz_mm_0.run(t_lhs, t_rhs_0, _bz_ct_0);\n");
        } else {
            let prev_u32 = idx_u32 - 1;
            // MPP's compatibility query is a runtime predicate. The three
            // operand types cannot be deduced from the producer tensor.
            out.push_str("    if (!_bz_mm_");
            push_u32(&mut out, idx_u32);
            out.push_str(".is_compatible_as_left_input<float, float, float>(_bz_ct_");
            push_u32(&mut out, prev_u32);
            out.push_str(")) { return; }\n");
            out.push_str("    auto _bz_ct_left_");
            push_u32(&mut out, idx_u32);
            out.push_str(" = _bz_mm_");
            push_u32(&mut out, idx_u32);
            out.push_str(".get_left_input_cooperative_tensor<float, float, float>(_bz_ct_");
            push_u32(&mut out, prev_u32);
            out.push_str(");\n");
            out.push_str("    auto _bz_ct_");
            push_u32(&mut out, idx_u32);
            out.push_str(" = _bz_mm_");
            push_u32(&mut out, idx_u32);
            out.push_str(".get_destination_cooperative_tensor<decltype(_bz_ct_left_");
            push_u32(&mut out, idx_u32);
            out.push_str("), decltype(t_rhs_");
            push_u32(&mut out, idx_u32);
            out.push_str("), ");
            out.push_str(acc_ty);
            out.push_str(">();\n");
            out.push_str("    _bz_mm_");
            push_u32(&mut out, idx_u32);
            out.push_str(".run(_bz_ct_left_");
            push_u32(&mut out, idx_u32);
            out.push_str(", t_rhs_");
            push_u32(&mut out, idx_u32);
            out.push_str(", _bz_ct_");
            push_u32(&mut out, idx_u32);
            out.push_str(");\n");
        }

        if idx + 1 < stages.len() {
            match st.bridge_after {
                CoopBridgeOp::Identity => {}
                CoopBridgeOp::Relu => {
                    out.push_str("    #pragma clang loop unroll(full)\n");
                    out.push_str("    for (int _bz_i = 0; _bz_i < _bz_ct_");
                    push_u32(&mut out, idx_u32);
                    out.push_str(".get_capacity(); ++_bz_i) {\n");
                    out.push_str("        _bz_ct_");
                    push_u32(&mut out, idx_u32);
                    out.push_str("[_bz_i] = metal::max(_bz_ct_");
                    push_u32(&mut out, idx_u32);
                    out.push_str("[_bz_i], ");
                    out.push_str(acc_ty);
                    out.push_str("(0));\n    }\n");
                }
                CoopBridgeOp::ScaleSoftmax { scale_bits } => {
                    crate::msl_coop::emit_row_softmax(
                        &mut out, Some(idx_u32), acc_ty, Some(scale_bits),
                    );
                }
            }
        }
    }

    let last_u32 = stage_idx_u32.saturating_sub(1);
    out.push_str("    _bz_ct_");
    push_u32(&mut out, last_u32);
    out.push_str(".store(t_out);\n");
    out.push_str("}\n");

    Ok(LinearGuard::dismiss(out))
}

/// Emits clean structured Metal Shading Language (**MSL**) directly from verified RVSDG `module`.
///
/// When `opts.msl_version == MslTargetVersion::V4_1` and the function contains a chained
/// [`NodeKind::Tile`] matmul-bridge-matmul pipeline, lowers directly through
/// [`emit_msl41_coop_chain`] into register-resident `get_left_input_cooperative_tensor`
/// Metal 4.1 MSL with zero `threadgroup` spills.
pub fn emit_msl(
    module: &AirGpuModule,
    verified: &VerifiedGpuAir,
    func_idx: usize,
    opts: GpuEmitOpts<'_>,
) -> Result<String, LowerGpuError> using alloc: Alloc<'_> {
    if opts.msl_version == MslTargetVersion::V4_1
        && detect_coop_matmul_chain(module, func_idx).is_some()
    {
        return emit_msl41_coop_chain(module, verified, func_idx, opts);
    }
    emit_gpu(module, verified, func_idx, opts, GpuLang::Msl)
}

/// Emits clean structured WebGPU Shading Language (**WGSL**) directly from verified RVSDG `module`.
pub fn emit_wgsl(
    module: &AirGpuModule,
    verified: &VerifiedGpuAir,
    func_idx: usize,
    opts: GpuEmitOpts<'_>,
) -> Result<String, LowerGpuError> using alloc: Alloc<'_> {
    emit_gpu(module, verified, func_idx, opts, GpuLang::Wgsl)
}

/// Action executed when a region finishes emitting its statements.
#[derive(Clone, Copy)]
enum EmitFinish {
    FuncRoot,
    IfThen {
        else_region: RegionId,
        inputs: RangeU32,
        node_outputs: RangeU32,
    },
    IfElse {
        node_outputs: RangeU32,
    },
    SwitchArm {
        selector: ScalarTy,
        arms: RangeU32,
        next_arm: usize,
        default_region: RegionId,
        inputs: RangeU32,
        node_outputs: RangeU32,
    },
    SwitchDefault {
        node_outputs: RangeU32,
    },
    ForBody {
        node_outputs: RangeU32,
    },
    WhileCond {
        body_region: RegionId,
        node_outputs: RangeU32,
    },
    WhileBody {
        node_outputs: RangeU32,
    },
    TileBody,
}

#[derive(Clone, Copy)]
struct EmitFrame {
    region: RegionId,
    next_node: usize,
    indent: u32,
    finish: EmitFinish,
}

fn required_output(outs: &[ValId]) -> Result<ValId, LowerGpuError> {
    outs.first().copied().ok_or(LowerGpuError::UnsupportedOperation {
        what: "AIR->GPU: missing node output",
    })
}

fn emit_gpu(
    module: &AirGpuModule,
    verified: &VerifiedGpuAir,
    func_idx: usize,
    opts: GpuEmitOpts<'_>,
    lang: GpuLang,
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
        if n.is_empty() { "air_kernel" } else { n }
    });
    let root = func.root_region;
    let root_params = module.region_params(root);
    // Both ABIs allocate at most one binding per parameter. The WGSL root
    // uniform replaces at least one scalar binding when present.
    u32::try_from(root_params.len()).map_err(|_| LowerGpuError::UnsupportedOperation {
        what: "AIR->GPU: parameter count exceeds 32-bit binding space",
    })?;
    let used_builtins = scan_used_gpu_builtins(module, root)?;

    // Kernel entry points return void. Tensor intermediates must reach an explicit Store;
    // inventing an extra output buffer here would change the caller's binding ABI.
    for &v in module.region_results(root) {
        if matches!(module.val_ty(v), Some(AirGpuTy::Tensor { .. })) {
            return Err(LowerGpuError::UnsupportedOperation {
                what: "AIR->GPU: tensor kernel results require explicit buffer stores",
            });
        }
    }
    for &p in root_params {
        match module.val_ty(p) {
            Some(ty)
                if lang == GpuLang::Wgsl && extract_elem_scalar(ty) == Some(ScalarTy::Bool) =>
            {
                return Err(LowerGpuError::UnsupportedOperation {
                    what: "AIR->GPU: WGSL buffer arguments must use host-shareable numeric types",
                });
            }
            Some(AirGpuTy::Ptr { space: AddrSpace::Shared, .. })
                if module.shared_tile(p).is_some() => {}
            Some(AirGpuTy::Ptr { space: AddrSpace::Shared | AddrSpace::Private, .. }) => {
                return Err(LowerGpuError::UnsupportedOperation {
                    what: "AIR->GPU: shared/private pointers cannot be kernel buffer arguments",
                });
            }
            Some(AirGpuTy::Ptr { space: AddrSpace::Uniform, .. }) if lang == GpuLang::Wgsl => {
                return Err(LowerGpuError::UnsupportedOperation {
                    what: "AIR->GPU: WGSL uniform buffers require a statically sized value type",
                });
            }
            Some(
                AirGpuTy::Tuple { .. }
                | AirGpuTy::Stream { .. }
                | AirGpuTy::ZippedStream { .. }
                | AirGpuTy::Tile { .. },
            ) => {
                return Err(LowerGpuError::UnsupportedOperation {
                    what: "AIR->GPU: kernel argument requires a scalar, native vector, tensor or buffer pointer",
                });
            }
            None => return Err(LowerGpuError::UnsupportedOperation {
                what: "AIR->GPU: missing kernel parameter type",
            }),
            Some(
                AirGpuTy::Unit | AirGpuTy::State | AirGpuTy::Scalar(_)
                | AirGpuTy::VecN { .. } | AirGpuTy::Tensor { .. }
                | AirGpuTy::Ptr { space: AddrSpace::Global | AddrSpace::Uniform | AddrSpace::Constant, .. },
            ) => {}
        }
    }

    let mut out = LinearGuard::new(String::new(), |s: String| s.drop_with(alloc));

    // Emit module header & entry signature.
    match lang {
        GpuLang::Msl => {
            out.push_str("// Generated directly by blaze-gpu-emit (Stage A AIR RVSDG -> MSL, zero Relooper)\n");
            out.push_str("#include <metal_stdlib>\nusing namespace metal;\n#pragma clang fp contract(off)\n\n");
            if opts.abi_mode == GpuAbiMode::RootPointer {
                out.push_str("struct Root {\n");
                for &p in root_params {
                    match module.val_ty(p) {
                        Some(AirGpuTy::Ptr { space: AddrSpace::Shared, .. }) => {}
                        Some(AirGpuTy::Ptr { elem, space }) => {
                            let ty_s = msl_scalar(elem)?;
                            let sp_s = match space {
                                AddrSpace::Shared => "threadgroup",
                                AddrSpace::Uniform => "constant",
                                AddrSpace::Global => "device",
                                AddrSpace::Private => "thread",
                                AddrSpace::Constant => "constant",
                            };
                            out.push_str("    ");
                            out.push_str(sp_s);
                            out.push_str(" ");
                            out.push_str(ty_s);
                            out.push_str("* v");
                            push_u32(&mut out, p.0);
                            out.push_str(";\n");
                        }
                        Some(ty @ AirGpuTy::Tensor { .. }) => {
                            out.push_str("    constant ");
                            emit_tensor_type(&mut out, ty, lang)?;
                            out.push_str("* v");
                            push_u32(&mut out, p.0);
                            out.push_str(";\n");
                        }
                        Some(ty @ (AirGpuTy::Scalar(_) | AirGpuTy::VecN { .. })) => {
                            let ty_s = lang_value_ty(GpuLang::Msl, ty)?;
                            out.push_str("    ");
                            out.push_str(ty_s);
                            out.push_str(" v");
                            push_u32(&mut out, p.0);
                            out.push_str(";\n");
                        }
                        None
                        | Some(
                            AirGpuTy::Unit | AirGpuTy::State | AirGpuTy::Tuple { .. }
                            | AirGpuTy::Stream { .. } | AirGpuTy::ZippedStream { .. }
                            | AirGpuTy::Tile { .. },
                        ) => {}
                    }
                }
                out.push_str("};\n\n");
            }
            out.push_str("kernel void ");
            out.push_str(entry_name);
            out.push_str("(\n");
            match opts.abi_mode {
                GpuAbiMode::BindSlots => {
                    let mut buf_slot = 0u32;
                    for &p in root_params {
                        match module.val_ty(p) {
                            Some(AirGpuTy::Ptr { space: AddrSpace::Shared, .. }) => {}
                            Some(AirGpuTy::Ptr { elem, space }) => {
                                let ty_s = msl_scalar(elem)?;
                                let sp_s = match space {
                                    AddrSpace::Shared => "threadgroup",
                                    AddrSpace::Uniform => "constant",
                                    AddrSpace::Global => "device",
                                    AddrSpace::Private => "thread",
                                    AddrSpace::Constant => "constant",
                                };
                                out.push_str("    ");
                                out.push_str(sp_s);
                                out.push_str(" ");
                                out.push_str(ty_s);
                                out.push_str("* v");
                                push_u32(&mut out, p.0);
                                out.push_str(" [[buffer(");
                                push_u32(&mut out, buf_slot);
                                out.push_str(")]],\n");
                                buf_slot += 1;
                            }
                            Some(ty @ AirGpuTy::Tensor { .. }) => {
                                out.push_str("    constant ");
                                emit_tensor_type(&mut out, ty, lang)?;
                                out.push_str("& v");
                                push_u32(&mut out, p.0);
                                out.push_str(" [[buffer(");
                                push_u32(&mut out, buf_slot);
                                out.push_str(")]],\n");
                                buf_slot += 1;
                            }
                            Some(ty @ (AirGpuTy::Scalar(_) | AirGpuTy::VecN { .. })) => {
                                let ty_s = lang_value_ty(GpuLang::Msl, ty)?;
                                out.push_str("    constant ");
                                out.push_str(ty_s);
                                out.push_str("& v");
                                push_u32(&mut out, p.0);
                                out.push_str(" [[buffer(");
                                push_u32(&mut out, buf_slot);
                                out.push_str(")]],\n");
                                buf_slot += 1;
                            }
                            None
                            | Some(
                                AirGpuTy::Unit | AirGpuTy::State | AirGpuTy::Tuple { .. }
                                | AirGpuTy::Stream { .. } | AirGpuTy::ZippedStream { .. }
                                | AirGpuTy::Tile { .. },
                            ) => {}
                        }
                    }
                }
                GpuAbiMode::RootPointer => {
                    out.push_str("    constant Root& root [[buffer(0)]],\n");
                }
            }
            if used_builtins.local_id {
                out.push_str("    uint3 lid [[thread_position_in_threadgroup]],\n");
            }
            if used_builtins.workgroup_id {
                out.push_str("    uint3 wgid [[threadgroup_position_in_grid]],\n");
            }
            if used_builtins.num_workgroups {
                out.push_str("    uint3 nwg [[threadgroups_per_grid]],\n");
            }
            out.push_str("    uint3 gid [[thread_position_in_grid]])\n{\n");
            for &p in root_params {
                if let (Some(tile), Some(AirGpuTy::Ptr { elem, .. })) =
                    (module.shared_tile(p), module.val_ty(p))
                {
                    out.push_str("    threadgroup ");
                    out.push_str(msl_scalar(elem)?);
                    out.push_str(" v");
                    push_u32(&mut out, p.0);
                    out.push_str("[");
                    push_u32(&mut out, tile.shared_bytes / elem.byte_width());
                    out.push_str("];\n");
                }
            }
            if opts.abi_mode == GpuAbiMode::RootPointer {
                for &p in root_params {
                    match module.val_ty(p) {
                        Some(AirGpuTy::Ptr { space: AddrSpace::Shared, .. }) => {}
                        Some(AirGpuTy::Ptr { elem, space }) => {
                            let ty_s = msl_scalar(elem)?;
                            let sp_s = match space {
                                AddrSpace::Shared => "threadgroup",
                                AddrSpace::Uniform => "constant",
                                AddrSpace::Global => "device",
                                AddrSpace::Private => "thread",
                                AddrSpace::Constant => "constant",
                            };
                            out.push_str("    ");
                            out.push_str(sp_s);
                            out.push_str(" ");
                            out.push_str(ty_s);
                            out.push_str("* v");
                            push_u32(&mut out, p.0);
                            out.push_str(" = root.v");
                            push_u32(&mut out, p.0);
                            out.push_str(";\n");
                        }
                        Some(ty @ AirGpuTy::Tensor { .. }) => {
                            out.push_str("    constant ");
                            emit_tensor_type(&mut out, ty, lang)?;
                            out.push_str("& v");
                            push_u32(&mut out, p.0);
                            out.push_str(" = *root.v");
                            push_u32(&mut out, p.0);
                            out.push_str(";\n");
                        }
                        Some(ty @ (AirGpuTy::Scalar(_) | AirGpuTy::VecN { .. })) => {
                            let ty_s = lang_value_ty(GpuLang::Msl, ty)?;
                            out.push_str("    const ");
                            out.push_str(ty_s);
                            out.push_str(" v");
                            push_u32(&mut out, p.0);
                            out.push_str(" = root.v");
                            push_u32(&mut out, p.0);
                            out.push_str(";\n");
                        }
                        None
                        | Some(
                            AirGpuTy::Unit | AirGpuTy::State | AirGpuTy::Tuple { .. }
                            | AirGpuTy::Stream { .. } | AirGpuTy::ZippedStream { .. }
                            | AirGpuTy::Tile { .. },
                        ) => {}
                    }
                }
            }
            if let Some(fuel) = opts.loop_fuel {
                out.push_str("    uint _bz_gpu_fuel = ");
                push_u32(&mut out, fuel);
                out.push_str("u;\n");
            }
        }
        GpuLang::Wgsl => {
            out.push_str("// Generated directly by blaze-gpu-emit (Stage A AIR RVSDG -> WGSL, zero Relooper)\n");
            // WGSL requires the f16 extension whenever an emitted type uses it.
            if used_builtins.needs_f16 {
                out.push_str("enable f16;\n");
            }
            let mut binding = 0u32;
            let has_root_scalars = opts.abi_mode == GpuAbiMode::RootPointer
                && root_params.iter().any(|&p| {
                    matches!(module.val_ty(p), Some(AirGpuTy::Scalar(_) | AirGpuTy::VecN { .. }))
                });
            if has_root_scalars {
                out.push_str("struct Root {\n");
                for &p in root_params {
                    if let Some(ty @ (AirGpuTy::Scalar(_) | AirGpuTy::VecN { .. })) =
                        module.val_ty(p)
                    {
                        let ty_s = lang_value_ty(GpuLang::Wgsl, ty)?;
                        out.push_str("    v");
                        push_u32(&mut out, p.0);
                        out.push_str(": ");
                        out.push_str(ty_s);
                        out.push_str(",\n");
                    }
                }
                out.push_str("};\n@group(0) @binding(0) var<uniform> root: Root;\n");
                binding = 1;
            }
            for &p in root_params {
                match module.val_ty(p) {
                    Some(AirGpuTy::Ptr { elem, space: AddrSpace::Shared }) => {
                        let tile = module.shared_tile(p).ok_or(LowerGpuError::UnsupportedOperation {
                            what: "AIR->WGSL: shared pointer requires a tile storage annotation",
                        })?;
                        out.push_str("var<workgroup> v");
                        push_u32(&mut out, p.0);
                        out.push_str(": array<");
                        out.push_str(wgsl_scalar(elem)?);
                        out.push_str(", ");
                        push_u32(&mut out, tile.shared_bytes / elem.byte_width());
                        out.push_str(">;\n");
                    }
                    Some(ty @ AirGpuTy::Tensor { .. }) => {
                        out.push_str("@group(0) @binding(");
                        push_u32(&mut out, binding);
                        out.push_str(") var<storage, read> v");
                        push_u32(&mut out, p.0);
                        out.push_str(": ");
                        emit_tensor_type(&mut out, ty, lang)?;
                        out.push_str(";\n");
                        binding += 1;
                    }
                    Some(AirGpuTy::Ptr { elem, space }) => {
                        let ty_s = wgsl_scalar(elem)?;
                        out.push_str("@group(0) @binding(");
                        push_u32(&mut out, binding);
                        out.push_str(
                            if space == AddrSpace::Constant {
                                ") var<storage, read> v"
                            } else {
                                ") var<storage, read_write> v"
                            },
                        );
                        push_u32(&mut out, p.0);
                        out.push_str(": array<");
                        out.push_str(ty_s);
                        out.push_str(">;\n");
                        binding += 1;
                    }
                    Some(ty @ (AirGpuTy::Scalar(_) | AirGpuTy::VecN { .. }))
                        if !has_root_scalars =>
                    {
                        let ty_s = lang_value_ty(GpuLang::Wgsl, ty)?;
                        out.push_str("@group(0) @binding(");
                        push_u32(&mut out, binding);
                        out.push_str(") var<uniform> v");
                        push_u32(&mut out, p.0);
                        out.push_str(": ");
                        out.push_str(ty_s);
                        out.push_str(";\n");
                        binding += 1;
                    }
                    None
                    | Some(
                        AirGpuTy::Unit | AirGpuTy::Scalar(_) | AirGpuTy::VecN { .. }
                        | AirGpuTy::State | AirGpuTy::Tuple { .. } | AirGpuTy::Stream { .. }
                        | AirGpuTy::ZippedStream { .. } | AirGpuTy::Tile { .. },
                    ) => {}
                }
            }
            let [x, y, z] =
                if func.is_gpu_kernel { func.workgroup_size } else { opts.workgroup_size };
            if x == 0 || y == 0 || z == 0
                || x.checked_mul(y).and_then(|xy| xy.checked_mul(z)).is_none()
            {
                return Err(LowerGpuError::UnsupportedOperation {
                    what: "AIR->WGSL: workgroup size must be nonzero and fit in u32",
                });
            }
            out.push_str("\n@compute @workgroup_size(");
            push_u32(&mut out, x);
            out.push_str(", ");
            push_u32(&mut out, y);
            out.push_str(", ");
            push_u32(&mut out, z);
            out.push_str(")\nfn ");
            out.push_str(entry_name);
            out.push_str("(@builtin(global_invocation_id) gid: vec3<u32>");
            if used_builtins.local_id {
                out.push_str(", @builtin(local_invocation_id) lid: vec3<u32>");
            }
            if used_builtins.workgroup_id {
                out.push_str(", @builtin(workgroup_id) wgid: vec3<u32>");
            }
            if used_builtins.num_workgroups {
                out.push_str(", @builtin(num_workgroups) nwg: vec3<u32>");
            }
            out.push_str(") {\n");
            if has_root_scalars {
                for &p in root_params {
                    if let Some(ty @ (AirGpuTy::Scalar(_) | AirGpuTy::VecN { .. })) =
                        module.val_ty(p)
                    {
                        let ty_s = lang_value_ty(GpuLang::Wgsl, ty)?;
                        out.push_str("    let v");
                        push_u32(&mut out, p.0);
                        out.push_str(": ");
                        out.push_str(ty_s);
                        out.push_str(" = root.v");
                        push_u32(&mut out, p.0);
                        out.push_str(";\n");
                    }
                }
            }
            if let Some(fuel) = opts.loop_fuel {
                out.push_str("    var _bz_gpu_fuel: u32 = ");
                push_u32(&mut out, fuel);
                out.push_str("u;\n");
            }
        }
    }

    let mut stack =
        LinearGuard::new(CompactVec::new(), |v: CompactVec<EmitFrame>| v.drop_with(alloc));
    stack.push(
        EmitFrame { region: root, next_node: 0, indent: 1, finish: EmitFinish::FuncRoot },
    );

    while let Some(top) = stack.as_mut_slice().last_mut() {
        let rid = top.region;
        let indent = top.indent;
        let nodes = module.region_nodes(rid);

        if let Some(&nid) = nodes.get(top.next_node) {
            top.next_node += 1;
            let kind = module.node_kind(nid).ok_or(LowerGpuError::ProofMismatch)?;
            let out_range = module.node_output_ranges().get(nid.index()).copied()
                .ok_or(LowerGpuError::ProofMismatch)?;
            let outs = module.val_slice(out_range);

            match kind {
                NodeKind::If { cond, inputs, then_region, else_region } => {
                    // Declare mutable outputs before the `if`.
                    emit_output_decls(module, &mut out, outs, indent, lang)?;
                    push_indent(&mut out, indent);
                    out.push_str("if (");
                    push_val(&mut out, cond);
                    out.push_str(") {\n");
                    emit_region_param_bindings(
                        module,
                        &mut out,
                        then_region,
                        inputs,
                        indent + 1,
                        lang,
                    )?;
                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_REGION_DEPTH });
                    }
                    stack.push(
                        EmitFrame {
                            region: then_region,
                            next_node: 0,
                            indent: indent + 1,
                            finish: EmitFinish::IfThen {
                                else_region,
                                inputs,
                                node_outputs: out_range,
                            },
                        },
                    );
                }

                NodeKind::Switch { scrutinee, inputs, arms, default_region } => {
                    let selector = module.val_ty(scrutinee).and_then(AirGpuTy::scalar)
                        .ok_or(LowerGpuError::UnsupportedOperation {
                            what: "AIR->GPU: expected scalar switch selector",
                        })?;
                    lang_scalar(lang, selector)?;
                    emit_output_decls(module, &mut out, outs, indent, lang)?;
                    push_indent(&mut out, indent);
                    out.push_str("switch (");
                    push_val(&mut out, scrutinee);
                    out.push_str(") {\n");

                    let arm_slice = module.switch_arm_slice(arms);
                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_REGION_DEPTH });
                    }
                    if let Some(&first_arm) = arm_slice.first() {
                        push_indent(&mut out, indent + 1);
                        emit_case_open(&mut out, lang, selector, first_arm.value);
                        emit_region_param_bindings(
                            module,
                            &mut out,
                            first_arm.region,
                            inputs,
                            indent + 2,
                            lang,
                        )?;
                        stack.push(
                            EmitFrame {
                                region: first_arm.region,
                                next_node: 0,
                                indent: indent + 2,
                                finish: EmitFinish::SwitchArm {
                                    selector,
                                    arms,
                                    next_arm: 1,
                                    default_region,
                                    inputs,
                                    node_outputs: out_range,
                                },
                            },
                        );
                    } else {
                        push_indent(&mut out, indent + 1);
                        out.push_str(lang_default_open(lang));
                        emit_region_param_bindings(
                            module,
                            &mut out,
                            default_region,
                            inputs,
                            indent + 2,
                            lang,
                        )?;
                        stack.push(
                            EmitFrame {
                                region: default_region,
                                next_node: 0,
                                indent: indent + 2,
                                finish: EmitFinish::SwitchDefault { node_outputs: out_range },
                            },
                        );
                    }
                }

                NodeKind::For { start, end, step, init_vals, body_region, .. } => {
                    // Initialize carried loop variables into the `For` node's output variables.
                    let inits = module.val_slice(init_vals);
                    for (&ov, &iv) in outs.iter().zip(inits.iter()) {
                        if matches!(
                            module.val_ty(ov),
                            Some(
                                AirGpuTy::Tensor { .. }
                                    | AirGpuTy::Tuple { .. }
                                    | AirGpuTy::Ptr { .. }
                            )
                        ) {
                            return Err(LowerGpuError::UnsupportedOperation {
                                what: "AIR->GPU: aggregate/pointer loop-carried values are unsupported",
                            });
                        }
                        if let Some(s) = module.val_ty(ov).and_then(register_ty) {
                            emit_var_init(&mut out, indent, lang, s, ov, iv)?;
                        }
                    }

                    let (&iv_val, carried) = module.region_params(body_region).split_first()
                        .ok_or(LowerGpuError::UnsupportedOperation {
                            what: "AIR->GPU: missing loop induction parameter",
                        })?;
                    let iv_scalar = module.val_ty(iv_val).and_then(AirGpuTy::scalar)
                        .ok_or(LowerGpuError::ProofMismatch)?;
                    let iv_ty_s = lang_scalar(lang, iv_scalar)?;

                    push_indent(&mut out, indent);
                    match lang {
                        GpuLang::Msl => {
                            out.push_str("for (");
                            out.push_str(iv_ty_s);
                            out.push_str(" ");
                            push_val(&mut out, iv_val);
                            out.push_str(" = ");
                            push_val(&mut out, start);
                            out.push_str("; ");
                            push_val(&mut out, iv_val);
                            out.push_str(" < ");
                            push_val(&mut out, end);
                            out.push_str("; ");
                            push_val(&mut out, iv_val);
                            out.push_str(" += ");
                            push_val(&mut out, step);
                            out.push_str(") {\n");
                        }
                        GpuLang::Wgsl => {
                            out.push_str("for (var ");
                            push_val(&mut out, iv_val);
                            out.push_str(": ");
                            out.push_str(iv_ty_s);
                            out.push_str(" = ");
                            push_val(&mut out, start);
                            out.push_str("; ");
                            push_val(&mut out, iv_val);
                            out.push_str(" < ");
                            push_val(&mut out, end);
                            out.push_str("; ");
                            push_val(&mut out, iv_val);
                            out.push_str(" = ");
                            push_val(&mut out, iv_val);
                            out.push_str(" + ");
                            push_val(&mut out, step);
                            out.push_str(") {\n");
                        }
                    }

                    if opts.loop_fuel.is_some() {
                        emit_fuel_check(&mut out, indent + 1, lang);
                    }

                    // Bind body's carried params to the loop output variables.
                    for (&p, &ov) in carried.iter().zip(outs.iter()) {
                        if let Some(s) = module.val_ty(p).and_then(register_ty) {
                            emit_const_alias(&mut out, indent + 1, lang, s, p, ov)?;
                        }
                    }

                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_REGION_DEPTH });
                    }
                    stack.push(
                        EmitFrame {
                            region: body_region,
                            next_node: 0,
                            indent: indent + 1,
                            finish: EmitFinish::ForBody { node_outputs: out_range },
                        },
                    );
                }

                NodeKind::While { init_vals, cond_region, body_region } => {
                    let inits = module.val_slice(init_vals);
                    for (&ov, &iv) in outs.iter().zip(inits.iter()) {
                        if let Some(s) = module.val_ty(ov).and_then(register_ty) {
                            emit_var_init(&mut out, indent, lang, s, ov, iv)?;
                        }
                    }
                    push_indent(&mut out, indent);
                    match lang {
                        GpuLang::Msl => out.push_str("while (true) {\n"),
                        GpuLang::Wgsl => out.push_str("loop {\n"),
                    }
                    if opts.loop_fuel.is_some() {
                        emit_fuel_check(&mut out, indent + 1, lang);
                    }
                    for (&p, &ov) in module.region_params(cond_region).iter().zip(outs.iter()) {
                        if let Some(s) = module.val_ty(p).and_then(register_ty) {
                            emit_const_alias(&mut out, indent + 1, lang, s, p, ov)?;
                        }
                    }
                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_REGION_DEPTH });
                    }
                    stack.push(
                        EmitFrame {
                            region: cond_region,
                            next_node: 0,
                            indent: indent + 1,
                            finish: EmitFinish::WhileCond { body_region, node_outputs: out_range },
                        },
                    );
                }

                NodeKind::MatMulTile { lhs, rhs, m, n, k, transpose_rhs, .. } => {
                    emit_matmul_tile(
                        module,
                        &mut out,
                        nid,
                        lhs,
                        rhs,
                        required_output(outs)?,
                        m,
                        n,
                        k,
                        transpose_rhs,
                        indent,
                        lang,
                    )?;
                }

                NodeKind::AttentionTile {
                    q, k, v, seq_len, head_dim, causal, scale_bits, ..
                } => {
                    emit_attention_tile(
                        module, &mut out, nid, q, k, v, required_output(outs)?, seq_len,
                        head_dim, causal, scale_bits, indent, lang,
                    )?;
                }

                NodeKind::Tile { body_region, .. } => {
                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_REGION_DEPTH });
                    }
                    stack.push(
                        EmitFrame {
                            region: body_region,
                            next_node: 0,
                            indent,
                            finish: EmitFinish::TileBody,
                        },
                    );
                }

                NodeKind::FusedPipeline {
                    source_buf, rhs_buf, len, elem, stages, sink, ..
                } => {
                    emit_fused_pipeline(
                        module, &mut out, nid, source_buf, rhs_buf, len, elem, stages, sink, outs,
                        indent, lang, opts.loop_fuel.is_some(),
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
                | NodeKind::Barrier { .. } => {
                    emit_simple_stmt(module, &mut out, kind, outs, indent, lang)?;
                }
            }
        } else {
            let Some(frame) = stack.pop() else {
                break;
            };
            let results = module.region_results(frame.region);
            match frame.finish {
                EmitFinish::FuncRoot => {
                    out.push_str("}\n");
                }

                EmitFinish::IfThen { else_region, inputs, node_outputs } => {
                    emit_assign_results(
                        module,
                        &mut out,
                        module.val_slice(node_outputs),
                        results,
                        frame.indent,
                    );
                    push_indent(&mut out, frame.indent - 1);
                    out.push_str("} else {\n");
                    emit_region_param_bindings(
                        module,
                        &mut out,
                        else_region,
                        inputs,
                        frame.indent,
                        lang,
                    )?;
                    stack.push(
                        EmitFrame {
                            region: else_region,
                            next_node: 0,
                            indent: frame.indent,
                            finish: EmitFinish::IfElse { node_outputs },
                        },
                    );
                }

                EmitFinish::IfElse { node_outputs } => {
                    emit_assign_results(
                        module,
                        &mut out,
                        module.val_slice(node_outputs),
                        results,
                        frame.indent,
                    );
                    push_indent(&mut out, frame.indent - 1);
                    out.push_str("}\n");
                }

                EmitFinish::SwitchArm {
                    selector, arms, next_arm, default_region, inputs, node_outputs,
                } => {
                    emit_assign_results(
                        module,
                        &mut out,
                        module.val_slice(node_outputs),
                        results,
                        frame.indent,
                    );
                    if lang == GpuLang::Msl {
                        push_indent(&mut out, frame.indent);
                        out.push_str("break;\n");
                    }
                    push_indent(&mut out, frame.indent - 1);
                    out.push_str("}\n");

                    let arm_slice = module.switch_arm_slice(arms);
                    if let Some(&arm) = arm_slice.get(next_arm) {
                        push_indent(&mut out, frame.indent - 1);
                        emit_case_open(&mut out, lang, selector, arm.value);
                        emit_region_param_bindings(
                            module,
                            &mut out,
                            arm.region,
                            inputs,
                            frame.indent,
                            lang,
                        )?;
                        stack.push(
                            EmitFrame {
                                region: arm.region,
                                next_node: 0,
                                indent: frame.indent,
                                finish: EmitFinish::SwitchArm {
                                    selector,
                                    arms,
                                    next_arm: next_arm + 1,
                                    default_region,
                                    inputs,
                                    node_outputs,
                                },
                            },
                        );
                    } else {
                        push_indent(&mut out, frame.indent - 1);
                        out.push_str(lang_default_open(lang));
                        emit_region_param_bindings(
                            module,
                            &mut out,
                            default_region,
                            inputs,
                            frame.indent,
                            lang,
                        )?;
                        stack.push(
                            EmitFrame {
                                region: default_region,
                                next_node: 0,
                                indent: frame.indent,
                                finish: EmitFinish::SwitchDefault { node_outputs },
                            },
                        );
                    }
                }

                EmitFinish::SwitchDefault { node_outputs } => {
                    emit_assign_results(
                        module,
                        &mut out,
                        module.val_slice(node_outputs),
                        results,
                        frame.indent,
                    );
                    if lang == GpuLang::Msl {
                        push_indent(&mut out, frame.indent);
                        out.push_str("break;\n");
                    }
                    push_indent(&mut out, frame.indent - 1);
                    out.push_str("}\n");
                    push_indent(&mut out, frame.indent - 2);
                    out.push_str("}\n");
                }

                EmitFinish::ForBody { node_outputs } | EmitFinish::WhileBody { node_outputs } => {
                    emit_assign_results(
                        module,
                        &mut out,
                        module.val_slice(node_outputs),
                        results,
                        frame.indent,
                    );
                    push_indent(&mut out, frame.indent - 1);
                    out.push_str("}\n");
                }

                EmitFinish::WhileCond { body_region, node_outputs } => {
                    push_indent(&mut out, frame.indent);
                    out.push_str("if (!(");
                    let [condition] = results else {
                        return Err(LowerGpuError::UnsupportedOperation {
                            what: "AIR->GPU: while condition requires one result",
                        });
                    };
                    push_val(&mut out, *condition);
                    out.push_str(")) { break; }\n");
                    let outs = module.val_slice(node_outputs);
                    for (&p, &ov) in module.region_params(body_region).iter().zip(outs.iter()) {
                        if let Some(s) = module.val_ty(p).and_then(register_ty) {
                            emit_const_alias(&mut out, frame.indent, lang, s, p, ov)?;
                        }
                    }
                    stack.push(
                        EmitFrame {
                            region: body_region,
                            next_node: 0,
                            indent: frame.indent,
                            finish: EmitFinish::WhileBody { node_outputs },
                        },
                    );
                }

                EmitFinish::TileBody => {}
            }
        }
    }

    Ok(LinearGuard::dismiss(out))
}

// The reference tensor schedule keeps arithmetic in private values. Node-level CuTe
// annotations describe optional staging; tensor-type annotations define storage addresses.
#[derive(Clone, Copy)]
struct TensorStorage {
    elem: ScalarTy,
    len: u32,
    cols: u32,
    tile: Option<CuteTileAnnotation>,
}

fn tensor_storage(ty: AirGpuTy) -> Result<TensorStorage, LowerGpuError> {
    let AirGpuTy::Tensor { elem, shape, tile } = ty else {
        return Err(LowerGpuError::UnsupportedOperation {
            what: "AIR->GPU: expected a statically sized tensor",
        });
    };
    if shape.rank > 4 || shape.elem_count() == 0 {
        return Err(LowerGpuError::UnsupportedOperation {
            what: "AIR->GPU: tensor shape must be nonempty and have rank at most four",
        });
    }
    let Ok(dense_len) = u32::try_from(shape.elem_count()) else {
        return Err(LowerGpuError::UnsupportedOperation {
            what: "AIR->GPU: tensor storage exceeds 32-bit indexing",
        });
    };
    let len = if let Some(t) = tile {
        if shape.rank != 2
            || t.layout.rank != 2
            || t.layout.shape[0] != shape.dims[0]
            || t.layout.shape[1] != shape.dims[1]
        {
            return Err(LowerGpuError::UnsupportedOperation {
                what: "AIR->GPU: CuTe tensor storage requires a matching rank-two layout",
            });
        }
        let max_offset = (shape.dims[0] - 1).checked_mul(t.layout.stride[0]).and_then(|r| {
            (shape.dims[1] - 1).checked_mul(t.layout.stride[1]).and_then(|c| r.checked_add(c))
        });
        let Some(mut max_offset) = max_offset else {
            return Err(LowerGpuError::UnsupportedOperation {
                what: "AIR->GPU: CuTe layout offsets overflow 32-bit indexing",
            });
        };
        if let Some(sw) = t.swizzle.filter(active_swizzle) {
            // A conservative upper bound for every XOR-swizzled in-bounds address.
            max_offset |= ((1u32 << sw.bits) - 1) << sw.base;
        }
        let len = t.shared_bytes / elem.byte_width();
        if max_offset >= len {
            return Err(LowerGpuError::UnsupportedOperation {
                what: "AIR->GPU: CuTe storage footprint does not cover its layout and swizzle",
            });
        }
        len
    } else {
        dense_len
    };
    Ok(TensorStorage { elem, len, cols: shape.dims[1], tile })
}

fn matrix_storage(
    module: &AirGpuModule,
    val: ValId,
    rows: u32,
    cols: u32,
) -> Result<TensorStorage, LowerGpuError> {
    match module.val_ty(val) {
        Some(ty @ AirGpuTy::Tensor { shape, .. }) if shape == Shape::d2(rows, cols) => {
            tensor_storage(ty)
        }
        Some(AirGpuTy::Ptr { elem, .. }) => {
            let Some(len) = rows.checked_mul(cols) else {
                return Err(LowerGpuError::UnsupportedOperation {
                    what: "AIR->GPU: matrix dimensions overflow 32-bit indexing",
                });
            };
            Ok(TensorStorage { elem, len, cols, tile: None })
        }
        None
        | Some(
            AirGpuTy::Unit | AirGpuTy::Scalar(_) | AirGpuTy::VecN { .. }
            | AirGpuTy::Tensor { .. } | AirGpuTy::State | AirGpuTy::Tuple { .. }
            | AirGpuTy::Stream { .. } | AirGpuTy::ZippedStream { .. }
            | AirGpuTy::Tile { .. },
        ) => Err(LowerGpuError::UnsupportedOperation {
            what: "AIR->GPU: matrix operands require matching rank-two tensors or scalar buffers",
        }),
    }
}

fn emit_tensor_type(
    out: &mut String,
    ty: AirGpuTy,
    lang: GpuLang,
) -> Result<(), LowerGpuError> using alloc: Alloc<'_> {
    let storage = tensor_storage(ty)?;
    out.push_str("array<");
    out.push_str(lang_scalar(lang, storage.elem)?);
    out.push_str(", ");
    push_u32(out, storage.len);
    out.push_str(">");
    Ok(())
}

#[derive(Clone, Copy)]
enum TensorCoord<'a> {
    Name(&'a str),
    Flat { idx: ValId, cols: u32, row: bool },
}

fn emit_tensor_coord(
    out: &mut String,
    coord: TensorCoord<'_>,
) using alloc: Alloc<'_> {
    match coord {
        TensorCoord::Name(name) => out.push_str(name),
        TensorCoord::Flat { idx, cols, row } => {
            out.push_str("(");
            push_val(out, idx);
            out.push_str(if row { " / " } else { " % " });
            push_u32(out, cols);
            out.push_str("u)");
        }
    }
}

fn emit_matrix_offset(
    out: &mut String,
    storage: TensorStorage,
    row: TensorCoord<'_>,
    col: TensorCoord<'_>,
) using alloc: Alloc<'_> {
    let (rs, cs) =
        storage.tile.map_or((storage.cols, 1), |t| (t.layout.stride[0], t.layout.stride[1]));
    out.push_str("(");
    emit_tensor_coord(out, row);
    out.push_str(" * ");
    push_u32(out, rs);
    out.push_str("u + ");
    emit_tensor_coord(out, col);
    out.push_str(" * ");
    push_u32(out, cs);
    out.push_str("u)");
}

fn active_swizzle(sw: &crate::gpu::CuteSwizzleAnnotation) -> bool {
    sw.bits > 0 && sw.bits < 32 && sw.shift > 0 && u32::from(sw.base) + u32::from(sw.shift) < 32
}

fn emit_matrix_access(
    out: &mut String,
    val: ValId,
    storage: TensorStorage,
    row: TensorCoord<'_>,
    col: TensorCoord<'_>,
) using alloc: Alloc<'_> {
    push_val(out, val);
    out.push_str("[");
    emit_matrix_offset(out, storage, row, col);
    if let Some(sw) = storage.tile.and_then(|t| t.swizzle).filter(active_swizzle) {
        out.push_str(" ^ (((");
        emit_matrix_offset(out, storage, row, col);
        out.push_str(" >> ");
        push_u32(out, u32::from(sw.base) + u32::from(sw.shift));
        out.push_str("u) & ");
        push_u32(out, (1u32 << sw.bits) - 1);
        out.push_str("u) << ");
        push_u32(out, u32::from(sw.base));
        out.push_str("u)");
    }
    out.push_str("]");
}

fn emit_tensor_output(
    module: &AirGpuModule,
    out: &mut String,
    val: ValId,
    lang: GpuLang,
    indent: u32,
) -> Result<TensorStorage, LowerGpuError> using alloc: Alloc<'_> {
    let Some(ty @ AirGpuTy::Tensor { shape, .. }) = module.val_ty(val) else {
        return Err(LowerGpuError::UnsupportedOperation {
            what: "AIR->GPU: tensor operations require a tensor output value",
        });
    };
    let storage = tensor_storage(ty)?;

    if let Some(t) = storage.tile {
        let (rs, cs) = (t.layout.stride[0], t.layout.stride[1]);
        let (rows, cols) = (shape.dims[0], shape.dims[1]);
        let mut a = rs;
        let mut b = cs;
        while b != 0 {
            let rem = a % b;
            a = b;
            b = rem;
        }
        if (rows > 1 && rs == 0)
            || (cols > 1 && cs == 0)
            || (rows > 1 && cols > 1 && a != 0 && cs / a < rows && rs / a < cols)
        {
            return Err(LowerGpuError::UnsupportedOperation {
                what: "AIR->GPU: matrix output layout aliases distinct logical elements",
            });
        }
    }
    push_indent(out, indent);
    if lang == GpuLang::Wgsl {
        out.push_str("var ");
        push_val(out, val);
        out.push_str(": ");
        emit_tensor_type(out, ty, lang)?;
    } else {
        emit_tensor_type(out, ty, lang)?;
        out.push_str(" ");
        push_val(out, val);
    }
    out.push_str(";\n");
    Ok(storage)
}

fn emit_named_var(
    out: &mut String,
    lang: GpuLang,
    indent: u32,
    name: &str,
    ty: &str,
    init: &str,
) using alloc: Alloc<'_> {
    push_indent(out, indent);
    match lang {
        GpuLang::Msl => {
            out.push_str(ty);
            out.push_str(" ");
            out.push_str(name);
        }
        GpuLang::Wgsl => {
            out.push_str("var ");
            out.push_str(name);
            out.push_str(": ");
            out.push_str(ty);
        }
    }
    out.push_str(" = ");
    out.push_str(init);
    out.push_str(";\n");
}

fn emit_tensor_loop(
    out: &mut String,
    lang: GpuLang,
    indent: u32,
    name: &str,
    bound: u32,
) using alloc: Alloc<'_> {
    push_indent(out, indent);
    out.push_str(if lang == GpuLang::Msl { "for (uint " } else { "for (var " });
    out.push_str(name);
    out.push_str(if lang == GpuLang::Msl { " = 0u; " } else { ": u32 = 0u; " });
    out.push_str(name);
    out.push_str(" < ");
    push_u32(out, bound);
    out.push_str("u; ");
    out.push_str(name);
    out.push_str(" = ");
    out.push_str(name);
    out.push_str(" + 1u) {\n");
}

fn close_tensor_block(
    out: &mut String,
    indent: u32,
) using alloc: Alloc<'_> {
    push_indent(out, indent);
    out.push_str("}\n");
}

fn tensor_accumulator(
    policy: NumericPolicy,
    inputs: &[ScalarTy],
    output: ScalarTy,
    lang: GpuLang,
) -> Result<&'static str, LowerGpuError> {
    if !policy.accum.is_at_least_f32()
        || !output.is_float()
        || inputs.iter().any(|ty| !ty.is_float())
    {
        return Err(LowerGpuError::UnsupportedOperation {
            what: "AIR->GPU: reference tensor arithmetic requires floating inputs/output and at least f32 accumulation",
        });
    }
    lang_scalar(lang, output)?;
    for &ty in inputs {
        lang_scalar(lang, ty)?;
    }
    lang_scalar(lang, policy.accum)
}

fn emit_dot_update(
    out: &mut String,
    indent: u32,
    policy: NumericPolicy,
) using alloc: Alloc<'_> {
    push_indent(out, indent);
    out.push_str(
        if policy.contract_fma {
            "_bz_acc = fma(_bz_a, _bz_b, _bz_acc);\n"
        } else {
            "_bz_acc = _bz_acc + _bz_a * _bz_b;\n"
        },
    );
}

fn emit_matmul_tile(
    module: &AirGpuModule,
    out: &mut String,
    node: NodeId,
    lhs: ValId,
    rhs: ValId,
    dst: ValId,
    m: u32,
    n: u32,
    k: u32,
    transpose_rhs: bool,
    indent: u32,
    lang: GpuLang,
) -> Result<(), LowerGpuError> using alloc: Alloc<'_> {
    if m == 0 || n == 0 || k == 0 {
        return Err(LowerGpuError::UnsupportedOperation {
            what: "AIR->GPU: matmul dimensions must be nonzero",
        });
    }
    let a = matrix_storage(module, lhs, m, k)?;
    let b = matrix_storage(
        module,
        rhs,
        if transpose_rhs { n } else { k },
        if transpose_rhs { k } else { n },
    )?;
    let c = matrix_storage(module, dst, m, n)?;
    let policy = module.node_policies().get(node.index()).copied()
        .ok_or(LowerGpuError::ProofMismatch)?;
    let acc_ty = tensor_accumulator(policy, &[a.elem, b.elem], c.elem, lang)?;
    emit_tensor_output(module, out, dst, lang, indent)?;
    push_indent(out, indent);
    out.push_str("{\n");
    emit_tensor_loop(out, lang, indent + 1, "_bz_r", m);
    emit_tensor_loop(out, lang, indent + 2, "_bz_c", n);
    emit_named_var(out, lang, indent + 3, "_bz_acc", acc_ty, "0.0");
    emit_tensor_loop(out, lang, indent + 3, "_bz_k", k);
    for (name, val, storage, row, col) in [
        ("_bz_a", lhs, a, "_bz_r", "_bz_k"),
        (
            "_bz_b",
            rhs,
            b,
            if transpose_rhs { "_bz_c" } else { "_bz_k" },
            if transpose_rhs { "_bz_k" } else { "_bz_c" },
        ),
    ] {
        emit_named_var(out, lang, indent + 4, name, acc_ty, "0.0");
        push_indent(out, indent + 4);
        out.push_str(name);
        out.push_str(" = ");
        out.push_str(acc_ty);
        out.push_str("(");
        emit_matrix_access(
            out,
            val,
            storage,
            TensorCoord::Name(row),
            TensorCoord::Name(col),
        );
        out.push_str(");\n");
    }
    emit_dot_update(out, indent + 4, policy);
    close_tensor_block(out, indent + 3);
    push_indent(out, indent + 3);
    emit_matrix_access(out, dst, c, TensorCoord::Name("_bz_r"), TensorCoord::Name("_bz_c"));
    out.push_str(" = ");
    out.push_str(lang_scalar(lang, c.elem)?);
    out.push_str("(_bz_acc);\n");
    close_tensor_block(out, indent + 2);
    close_tensor_block(out, indent + 1);
    close_tensor_block(out, indent);
    Ok(())
}

fn emit_causal_skip(
    out: &mut String,
    indent: u32,
    causal: bool,
) using alloc: Alloc<'_> {
    if causal {
        push_indent(out, indent);
        out.push_str("if (_bz_j > _bz_r) { continue; }\n");
    }
}

fn emit_attention_tile(
    module: &AirGpuModule,
    out: &mut String,
    node: NodeId,
    q: ValId,
    k: ValId,
    v: ValId,
    dst: ValId,
    seq_len: u32,
    head_dim: u32,
    causal: bool,
    scale_bits: u32,
    indent: u32,
    lang: GpuLang,
) -> Result<(), LowerGpuError> using alloc: Alloc<'_> {
    if seq_len == 0 || head_dim == 0 || !f32::from_bits(scale_bits).is_finite() {
        return Err(LowerGpuError::UnsupportedOperation {
            what: "AIR->GPU: attention requires nonzero dimensions and a finite scale",
        });
    }
    let qs = matrix_storage(module, q, seq_len, head_dim)?;
    let ks = matrix_storage(module, k, seq_len, head_dim)?;
    let vs = matrix_storage(module, v, seq_len, head_dim)?;
    let ds = matrix_storage(module, dst, seq_len, head_dim)?;
    let policy = module.node_policies().get(node.index()).copied()
        .ok_or(LowerGpuError::ProofMismatch)?;
    let acc_ty = tensor_accumulator(policy, &[qs.elem, ks.elem, vs.elem], ds.elem, lang)?;
    emit_tensor_output(module, out, dst, lang, indent)?;
    push_indent(out, indent);
    out.push_str("{\n");
    emit_tensor_loop(out, lang, indent + 1, "_bz_r", seq_len);
    push_indent(out, indent + 2);
    if lang == GpuLang::Wgsl {
        out.push_str("var _bz_scores: ");
    }
    out.push_str("array<");
    out.push_str(acc_ty);
    out.push_str(", ");
    push_u32(out, seq_len);
    out.push_str(">");
    if lang == GpuLang::Msl {
        out.push_str(" _bz_scores");
    }
    out.push_str(";\n");
    if lang == GpuLang::Wgsl {
        // Like ConstF32, materialize the bits before casting to avoid a non-finite
        // constant expression at shader creation.
        push_indent(out, indent + 2);
        out.push_str("let _bz_neg_inf_bits = 0xff800000u;\n");
    }
    emit_named_var(
        out,
        lang,
        indent + 2,
        "_bz_max",
        acc_ty,
        if lang == GpuLang::Msl { "-INFINITY" } else { "bitcast<f32>(_bz_neg_inf_bits)" },
    );
    emit_tensor_loop(out, lang, indent + 2, "_bz_j", seq_len);
    emit_causal_skip(out, indent + 3, causal);
    emit_named_var(out, lang, indent + 3, "_bz_acc", acc_ty, "0.0");
    emit_tensor_loop(out, lang, indent + 3, "_bz_k", head_dim);
    for (name, val, storage, row) in [("_bz_a", q, qs, "_bz_r"), ("_bz_b", k, ks, "_bz_j")] {
        emit_named_var(out, lang, indent + 4, name, acc_ty, "0.0");
        push_indent(out, indent + 4);
        out.push_str(name);
        out.push_str(" = ");
        out.push_str(acc_ty);
        out.push_str("(");
        emit_matrix_access(
            out,
            val,
            storage,
            TensorCoord::Name(row),
            TensorCoord::Name("_bz_k"),
        );
        out.push_str(");\n");
    }
    emit_dot_update(out, indent + 4, policy);
    close_tensor_block(out, indent + 3);
    push_indent(out, indent + 3);
    out.push_str("_bz_scores[_bz_j] = _bz_acc * ");
    out.push_str(acc_ty);
    out.push_str("(");
    push_f32_lit(out, f32::from_bits(scale_bits), lang);
    out.push_str(");\n");
    push_indent(out, indent + 3);
    out.push_str("_bz_max = max(_bz_max, _bz_scores[_bz_j]);\n");
    close_tensor_block(out, indent + 2);
    emit_named_var(out, lang, indent + 2, "_bz_sum", acc_ty, "0.0");
    emit_tensor_loop(out, lang, indent + 2, "_bz_j", seq_len);
    emit_causal_skip(out, indent + 3, causal);
    push_indent(out, indent + 3);
    out.push_str("_bz_scores[_bz_j] = exp(_bz_scores[_bz_j] - _bz_max);\n");
    push_indent(out, indent + 3);
    out.push_str("_bz_sum = _bz_sum + _bz_scores[_bz_j];\n");
    close_tensor_block(out, indent + 2);
    emit_tensor_loop(out, lang, indent + 2, "_bz_j", seq_len);
    emit_causal_skip(out, indent + 3, causal);
    push_indent(out, indent + 3);
    out.push_str("_bz_scores[_bz_j] = _bz_scores[_bz_j] / _bz_sum;\n");
    close_tensor_block(out, indent + 2);
    emit_tensor_loop(out, lang, indent + 2, "_bz_c", head_dim);
    emit_named_var(out, lang, indent + 3, "_bz_acc", acc_ty, "0.0");
    emit_tensor_loop(out, lang, indent + 3, "_bz_j", seq_len);
    emit_causal_skip(out, indent + 4, causal);
    emit_named_var(out, lang, indent + 4, "_bz_a", acc_ty, "_bz_scores[_bz_j]");
    emit_named_var(out, lang, indent + 4, "_bz_b", acc_ty, "0.0");
    push_indent(out, indent + 4);
    out.push_str("_bz_b = ");
    out.push_str(acc_ty);
    out.push_str("(");
    emit_matrix_access(out, v, vs, TensorCoord::Name("_bz_j"), TensorCoord::Name("_bz_c"));
    out.push_str(");\n");
    emit_dot_update(out, indent + 4, policy);
    close_tensor_block(out, indent + 3);
    push_indent(out, indent + 3);
    emit_matrix_access(out, dst, ds, TensorCoord::Name("_bz_r"), TensorCoord::Name("_bz_c"));
    out.push_str(" = ");
    out.push_str(lang_scalar(lang, ds.elem)?);
    out.push_str("(_bz_acc);\n");
    close_tensor_block(out, indent + 2);
    close_tensor_block(out, indent + 1);
    close_tensor_block(out, indent);
    Ok(())
}

fn emit_fused_pipeline(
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
    indent: u32,
    lang: GpuLang,
    fuel: bool,
) -> Result<(), LowerGpuError> using alloc: Alloc<'_> {
    let acc_val = required_output(outs)?;
    let acc_scalar = module.val_ty(acc_val).and_then(AirGpuTy::scalar)
        .ok_or(LowerGpuError::ProofMismatch)?;

    // Initialize accumulator before the single fused loop.
    match sink {
        FusedSink::Reduce { init, .. } | FusedSink::Scan { init, .. } => {
            emit_var_init(out, indent, lang, AirGpuTy::Scalar(acc_scalar), acc_val, init)?;
        }
        FusedSink::Store { .. } => {
            let ty_s = lang_scalar(lang, ScalarTy::U32)?;
            push_indent(out, indent);
            match lang {
                GpuLang::Msl => {
                    out.push_str(ty_s);
                    out.push_str(" ");
                    push_val(out, acc_val);
                    out.push_str(" = 0u;\n");
                }
                GpuLang::Wgsl => {
                    out.push_str("var ");
                    push_val(out, acc_val);
                    out.push_str(": u32 = 0u;\n");
                }
            }
        }
    }

    // Single zero-allocation structured `for` loop!
    push_indent(out, indent);
    match lang {
        GpuLang::Msl => {
            out.push_str("for (uint f_i");
            push_u32(out, nid.0);
            out.push_str(" = 0u; f_i");
            push_u32(out, nid.0);
            out.push_str(" < ");
            push_u32(out, len);
            out.push_str("u; f_i");
            push_u32(out, nid.0);
            out.push_str(" += 1u) {\n");
        }
        GpuLang::Wgsl => {
            out.push_str("for (var f_i");
            push_u32(out, nid.0);
            out.push_str(": u32 = 0u; f_i");
            push_u32(out, nid.0);
            out.push_str(" < ");
            push_u32(out, len);
            out.push_str("u; f_i");
            push_u32(out, nid.0);
            out.push_str(" = f_i");
            push_u32(out, nid.0);
            out.push_str(" + 1u) {\n");
        }
    }

    let body_indent = indent + 1;
    if fuel {
        emit_fuel_check(out, body_indent, lang);
    }
    let elem_ty_s = lang_scalar(lang, elem)?;
    push_indent(out, body_indent);
    match lang {
        GpuLang::Msl => {
            out.push_str(elem_ty_s);
            out.push_str(" f_cur");
            push_u32(out, nid.0);
            out.push_str(" = ");
        }
        GpuLang::Wgsl => {
            out.push_str("let f_cur");
            push_u32(out, nid.0);
            out.push_str(": ");
            out.push_str(elem_ty_s);
            out.push_str(" = ");
        }
    }
    push_val(out, source_buf);
    out.push_str("[f_i");
    push_u32(out, nid.0);
    out.push_str("];\n");

    if let Some(rb) = rhs_buf {
        let Some(AirGpuTy::Ptr { elem: re, .. }) = module.val_ty(rb) else {
            return Err(LowerGpuError::ProofMismatch);
        };
        let re_s = lang_scalar(lang, re)?;
        push_indent(out, body_indent);
        match lang {
            GpuLang::Msl => {
                out.push_str(re_s);
                out.push_str(" f_rhs");
                push_u32(out, nid.0);
                out.push_str(" = ");
            }
            GpuLang::Wgsl => {
                out.push_str("let f_rhs");
                push_u32(out, nid.0);
                out.push_str(": ");
                out.push_str(re_s);
                out.push_str(" = ");
            }
        }
        push_val(out, rb);
        out.push_str("[f_i");
        push_u32(out, nid.0);
        out.push_str("];\n");
    }

    let mut cur_indent = body_indent;
    let mut current = None;

    for &stage in module.fused_stage_slice(stages) {
        let region = match stage {
            FusedStage::Map { region }
            | FusedStage::ZipMap { region }
            | FusedStage::Filter { region } => region,
        };
        let (&p, rest) = module.region_params(region).split_first()
            .ok_or(LowerGpuError::ProofMismatch)?;
        let [result] = module.region_results(region) else {
            return Err(LowerGpuError::ProofMismatch);
        };
        emit_fused_input(module, out, p, nid, current, cur_indent, lang)?;
        if let FusedStage::ZipMap { .. } = stage {
            let [rhs] = rest else {
                return Err(LowerGpuError::ProofMismatch);
            };
            let ty = module.val_ty(*rhs).ok_or(LowerGpuError::ProofMismatch)?;
            push_indent(out, cur_indent);
            emit_decl_prefix(out, lang, lang_value_ty(lang, ty)?, *rhs, true);
            out.push_str("f_rhs");
            push_u32(out, nid.0);
            out.push_str(";\n");
        } else if !rest.is_empty() {
            return Err(LowerGpuError::ProofMismatch);
        }
        emit_pure_region_stmts(module, out, region, cur_indent, lang)?;
        match stage {
            FusedStage::Map { .. } | FusedStage::ZipMap { .. } => current = Some(*result),
            FusedStage::Filter { .. } => {
                if u32_to_usize(cur_indent - body_indent) >= MAX_REGION_DEPTH {
                    return Err(LowerGpuError::NestingTooDeep { limit: MAX_REGION_DEPTH });
                }
                push_indent(out, cur_indent);
                out.push_str("if (");
                push_val(out, *result);
                out.push_str(") {\n");
                cur_indent += 1;
            }
        }
    }

    // Emit terminal sink update inside the surviving block.
    match sink {
        FusedSink::Reduce { op, .. } => {
            push_indent(out, cur_indent);
            push_val(out, acc_val);
            out.push_str(" = ");
            emit_monoid_expr(out, op, acc_val, nid, current, acc_scalar, lang);
            out.push_str(";\n");
        }
        FusedSink::Scan { op, out_buf, inclusive, .. } => {
            if !inclusive {
                push_indent(out, cur_indent);
                push_val(out, out_buf);
                out.push_str("[f_i");
                push_u32(out, nid.0);
                out.push_str("] = ");
                push_val(out, acc_val);
                out.push_str(";\n");
            }
            push_indent(out, cur_indent);
            push_val(out, acc_val);
            out.push_str(" = ");
            emit_monoid_expr(out, op, acc_val, nid, current, acc_scalar, lang);
            out.push_str(";\n");
            if inclusive {
                push_indent(out, cur_indent);
                push_val(out, out_buf);
                out.push_str("[f_i");
                push_u32(out, nid.0);
                out.push_str("] = ");
                push_val(out, acc_val);
                out.push_str(";\n");
            }
        }
        FusedSink::Store { out_buf } => {
            push_indent(out, cur_indent);
            push_val(out, out_buf);
            out.push_str("[");
            push_val(out, acc_val);
            out.push_str("] = ");
            push_fused_value(out, nid, current);
            out.push_str(";\n");
            push_indent(out, cur_indent);
            push_val(out, acc_val);
            out.push_str(" = ");
            push_val(out, acc_val);
            out.push_str(" + 1u;\n");
        }
    }

    for depth in (body_indent..cur_indent).rev() {
        push_indent(out, depth);
        out.push_str("}\n");
    }

    push_indent(out, indent);
    out.push_str("}\n");
    Ok(())
}

fn emit_fused_input(
    module: &AirGpuModule,
    out: &mut String,
    param: ValId,
    nid: NodeId,
    current: Option<ValId>,
    indent: u32,
    lang: GpuLang,
) -> Result<(), LowerGpuError> using alloc: Alloc<'_> {
    let ty = module.val_ty(param).ok_or(LowerGpuError::UnsupportedOperation {
        what: "AIR->GPU: missing fused stage param type",
    })?;
    push_indent(out, indent);
    emit_decl_prefix(out, lang, lang_value_ty(lang, ty)?, param, true);
    push_fused_value(out, nid, current);
    out.push_str(";\n");
    Ok(())
}

fn push_fused_value(
    out: &mut String,
    nid: NodeId,
    current: Option<ValId>,
) using alloc: Alloc<'_> {
    if let Some(value) = current {
        push_val(out, value);
    } else {
        out.push_str("f_cur");
        push_u32(out, nid.0);
    }
}

fn emit_monoid_expr(
    out: &mut String,
    op: MonoidOp,
    acc: ValId,
    nid: NodeId,
    current: Option<ValId>,
    scalar: ScalarTy,
    lang: GpuLang,
) using alloc: Alloc<'_> {
    match op {
        MonoidOp::Add => {
            push_val(out, acc);
            out.push_str(" + ");
            push_fused_value(out, nid, current);
        }
        MonoidOp::Mul => {
            push_val(out, acc);
            out.push_str(" * ");
            push_fused_value(out, nid, current);
        }
        MonoidOp::Min | MonoidOp::Max if scalar == ScalarTy::F32 => {
            // MonoidOp::combine_f32 propagates NaNs and takes the right operand
            // on a tie. Select the bits so the sign of a tied zero survives.
            let (bits, float) = match lang {
                GpuLang::Msl => ("as_type<uint>(", "as_type<float>("),
                GpuLang::Wgsl => ("bitcast<u32>(", "bitcast<f32>("),
            };
            out.push_str(float);
            out.push_str("select(select(");
            out.push_str(bits);
            push_fused_value(out, nid, current);
            out.push_str("), ");
            out.push_str(bits);
            push_val(out, acc);
            out.push_str("), ");
            push_val(out, acc);
            out.push_str(if op == MonoidOp::Min { " < " } else { " > " });
            push_fused_value(out, nid, current);
            out.push_str("), 0x7fc00000u, (");
            out.push_str(bits);
            push_val(out, acc);
            out.push_str(") & 0x7fffffffu) > 0x7f800000u || (");
            out.push_str(bits);
            push_fused_value(out, nid, current);
            out.push_str(") & 0x7fffffffu) > 0x7f800000u))");
        }
        MonoidOp::Min | MonoidOp::Max => {
            out.push_str(if op == MonoidOp::Min { "min(" } else { "max(" });
            push_val(out, acc);
            out.push_str(", ");
            push_fused_value(out, nid, current);
            out.push_str(")");
        }
    }
}

fn emit_pure_region_stmts(
    module: &AirGpuModule,
    out: &mut String,
    region: RegionId,
    indent: u32,
    lang: GpuLang,
) -> Result<(), LowerGpuError> using alloc: Alloc<'_> {
    for &nid in module.region_nodes(region) {
        let kind = module.node_kind(nid).ok_or(LowerGpuError::ProofMismatch)?;
        let outs = module.node_outputs(nid);
        emit_simple_stmt(module, out, kind, outs, indent, lang)?;
    }
    Ok(())
}

fn emit_simple_stmt(
    module: &AirGpuModule,
    out: &mut String,
    kind: NodeKind,
    outs: &[ValId],
    indent: u32,
    lang: GpuLang,
) -> Result<(), LowerGpuError> using alloc: Alloc<'_> {
    match kind {
        NodeKind::ConstI32(v) => {
            let ov = required_output(outs)?;
            let ty_s = lang_scalar(lang, ScalarTy::I32)?;
            push_indent(out, indent);
            emit_decl_prefix(out, lang, ty_s, ov, true);
            push_signed_literal(out, lang, ScalarTy::I32, i64::from(v));
            out.push_str(";\n");
        }
        NodeKind::ConstU32(v) => {
            let ov = required_output(outs)?;
            let ty_s = lang_scalar(lang, ScalarTy::U32)?;
            push_indent(out, indent);
            emit_decl_prefix(out, lang, ty_s, ov, true);
            push_u32(out, v);
            out.push_str("u;\n");
        }
        NodeKind::ConstI64(v) => {
            let ov = required_output(outs)?;
            let ty_s = lang_scalar(lang, ScalarTy::I64)?;
            push_indent(out, indent);
            emit_decl_prefix(out, lang, ty_s, ov, true);
            push_signed_literal(out, lang, ScalarTy::I64, v);
            out.push_str(";\n");
        }
        NodeKind::ConstF32(bits) => {
            let ov = required_output(outs)?;
            let ty_s = lang_scalar(lang, ScalarTy::F32)?;
            let value = f32::from_bits(bits);
            let runtime_bits = lang == GpuLang::Wgsl && !value.is_finite();
            if runtime_bits {
                push_indent(out, indent);
                out.push_str("let ");
                push_val(out, ov);
                out.push_str("_bits = ");
                push_u32(out, bits);
                out.push_str("u;\n");
            }
            push_indent(out, indent);
            emit_decl_prefix(out, lang, ty_s, ov, true);
            if runtime_bits {
                // Keep the bitcast out of WGSL constant evaluation, where non-finite
                // results can cause a shader creation error.
                out.push_str("bitcast<f32>(");
                push_val(out, ov);
                out.push_str("_bits)");
            } else {
                push_f32_lit(out, value, lang);
            }
            out.push_str(";\n");
        }
        NodeKind::ConstBool(v) => {
            let ov = required_output(outs)?;
            let ty_s = lang_scalar(lang, ScalarTy::Bool)?;
            push_indent(out, indent);
            emit_decl_prefix(out, lang, ty_s, ov, true);
            out.push_str(if v { "true" } else { "false" });
            out.push_str(";\n");
        }
        NodeKind::GpuThreadId { axis } => {
            let ov = required_output(outs)?;
            let ty_s = lang_scalar(lang, ScalarTy::U32)?;
            push_indent(out, indent);
            emit_decl_prefix(out, lang, ty_s, ov, true);
            out.push_str(
                match axis {
                    0 => "gid.x",
                    1 => "gid.y",
                    _ => "gid.z",
                },
            );
            out.push_str(";\n");
        }
        NodeKind::GpuBuiltin { kind, axis } => {
            let ov = required_output(outs)?;
            let ty_s = lang_scalar(lang, ScalarTy::U32)?;
            push_indent(out, indent);
            emit_decl_prefix(out, lang, ty_s, ov, true);
            let var = match kind {
                GpuBuiltinKind::GlobalId => "gid",
                GpuBuiltinKind::LocalId => "lid",
                GpuBuiltinKind::WorkgroupId => "wgid",
                GpuBuiltinKind::NumWorkgroups => "nwg",
            };
            out.push_str(var);
            out.push_str(
                match axis {
                    0 => ".x",
                    1 => ".y",
                    _ => ".z",
                },
            );
            out.push_str(";\n");
        }
        NodeKind::Barrier { scope, .. } => {
            // AIR threads a single state through both global and shared accesses.
            push_indent(out, indent);
            match (lang, scope) {
                (GpuLang::Msl, BarrierScope::Workgroup) => {
                    out.push_str("threadgroup_barrier(mem_flags::mem_threadgroup | mem_flags::mem_device);\n")
                }
                (GpuLang::Msl, BarrierScope::Subgroup) => {
                    out.push_str("simdgroup_barrier(mem_flags::mem_threadgroup | mem_flags::mem_device);\n")
                }
                (GpuLang::Wgsl, BarrierScope::Workgroup) => {
                    out.push_str("workgroupBarrier();\n");
                    push_indent(out, indent);
                    out.push_str("storageBarrier();\n")
                }
                (GpuLang::Wgsl, BarrierScope::Subgroup) => {
                    return Err(LowerGpuError::UnsupportedOperation {
                        what: "AIR->GPU: WGSL has no portable subgroup execution barrier",
                    });
                }
            }
        }
        NodeKind::Unary { op, arg } => {
            let ov = required_output(outs)?;
            let dst_ty = module.val_ty(ov).ok_or(LowerGpuError::ProofMismatch)?;
            let ty_s = lang_value_ty(lang, dst_ty)?;
            push_indent(out, indent);
            emit_decl_prefix(out, lang, ty_s, ov, true);
            match op {
                UnaryOp::Neg => {
                    out.push_str("-");
                    push_val(out, arg);
                }
                UnaryOp::Not => {
                    out.push_str(
                        if extract_elem_scalar(dst_ty) == Some(ScalarTy::Bool) { "!" } else { "~" },
                    );
                    push_val(out, arg);
                }
                UnaryOp::Abs => {
                    out.push_str("abs(");
                    push_val(out, arg);
                    out.push_str(")");
                }
                UnaryOp::Sqrt => {
                    out.push_str("sqrt(");
                    push_val(out, arg);
                    out.push_str(")");
                }
                UnaryOp::Exp => {
                    out.push_str("exp(");
                    push_val(out, arg);
                    out.push_str(")");
                }
                UnaryOp::Sin => {
                    out.push_str("sin(");
                    push_val(out, arg);
                    out.push_str(")");
                }
                UnaryOp::Cos => {
                    out.push_str("cos(");
                    push_val(out, arg);
                    out.push_str(")");
                }
                UnaryOp::Floor => {
                    out.push_str("floor(");
                    push_val(out, arg);
                    out.push_str(")");
                }
                UnaryOp::Fract => {
                    out.push_str("fract(");
                    push_val(out, arg);
                    out.push_str(")");
                }
                UnaryOp::Rsqrt => {
                    out.push_str(
                        match lang {
                            GpuLang::Msl => "rsqrt(",
                            GpuLang::Wgsl => "inverseSqrt(",
                        },
                    );
                    push_val(out, arg);
                    out.push_str(")");
                }
                UnaryOp::Cast(dst) => {
                    let cast_ty = match dst_ty {
                        AirGpuTy::VecN { lanes, .. } => AirGpuTy::VecN { elem: dst, lanes },
                        AirGpuTy::Unit | AirGpuTy::Scalar(_) | AirGpuTy::Tensor { .. }
                        | AirGpuTy::State | AirGpuTy::Ptr { .. } | AirGpuTy::Tuple { .. }
                        | AirGpuTy::Stream { .. } | AirGpuTy::ZippedStream { .. }
                        | AirGpuTy::Tile { .. } => AirGpuTy::Scalar(dst),
                    };
                    let cast_s = lang_value_ty(lang, cast_ty)?;
                    let src = module.val_ty(arg).and_then(AirGpuTy::scalar);
                    if lang == GpuLang::Wgsl && src == Some(ScalarTy::Bool) {
                        if dst == ScalarTy::Bool {
                            push_val(out, arg);
                        } else {
                            out.push_str("select(");
                            out.push_str(cast_s);
                            out.push_str("(0), ");
                            out.push_str(cast_s);
                            out.push_str("(1), ");
                            push_val(out, arg);
                            out.push_str(")");
                        }
                    } else if lang == GpuLang::Wgsl && dst == ScalarTy::Bool {
                        let src = src.ok_or(LowerGpuError::UnsupportedOperation {
                            what: "AIR->WGSL: expected scalar input for bool conversion",
                        })?;
                        push_val(out, arg);
                        out.push_str(" != ");
                        out.push_str(lang_scalar(lang, src)?);
                        out.push_str("(0)");
                    } else {
                        out.push_str(cast_s);
                        out.push_str("(");
                        push_val(out, arg);
                        out.push_str(")");
                    }
                }
            }
            out.push_str(";\n");
        }
        NodeKind::Binary { op, lhs, rhs } => {
            let ov = required_output(outs)?;
            let dst_ty = module.val_ty(ov).ok_or(LowerGpuError::ProofMismatch)?;
            let boolean = dst_ty == AirGpuTy::BOOL;
            let ty_s = lang_value_ty(lang, dst_ty)?;
            push_indent(out, indent);
            emit_decl_prefix(out, lang, ty_s, ov, true);
            match op {
                BinaryOp::Min | BinaryOp::Max => {
                    // Unlike reductions, these follow LIR FminNum/FmaxNum.
                    // Test NaN bits in WGSL before selecting the numeric operand.
                    let numeric = dst_ty == AirGpuTy::F32;
                    if numeric {
                        out.push_str(match lang {
                            GpuLang::Msl => "f",
                            GpuLang::Wgsl => "select(select(",
                        });
                    }
                    out.push_str(if op == BinaryOp::Min { "min(" } else { "max(" });
                    push_val(out, lhs);
                    out.push_str(", ");
                    push_val(out, rhs);
                    out.push_str(")");
                    if numeric && lang == GpuLang::Wgsl {
                        for (value, other) in [(lhs, rhs), (rhs, lhs)] {
                            out.push_str(", ");
                            push_val(out, value);
                            out.push_str(", (bitcast<u32>(");
                            push_val(out, other);
                            out.push_str(") & 0x7fffffffu) > 0x7f800000u)");
                        }
                    }
                }
                BinaryOp::Rem
                    if lang == GpuLang::Msl
                        && extract_elem_scalar(dst_ty).is_some_and(ScalarTy::is_float) =>
                {
                    out.push_str("fmod(");
                    push_val(out, lhs);
                    out.push_str(", ");
                    push_val(out, rhs);
                    out.push_str(")");
                }
                BinaryOp::Pow => {
                    out.push_str("pow(");
                    push_val(out, lhs);
                    out.push_str(", ");
                    push_val(out, rhs);
                    out.push_str(")");
                }
                BinaryOp::Atan2 => {
                    out.push_str("atan2(");
                    push_val(out, lhs);
                    out.push_str(", ");
                    push_val(out, rhs);
                    out.push_str(")");
                }
                BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div
                | BinaryOp::Rem | BinaryOp::And | BinaryOp::Or | BinaryOp::Xor
                | BinaryOp::Shl | BinaryOp::Shr | BinaryOp::Eq | BinaryOp::Ne | BinaryOp::Lt
                | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                    let sym = match op {
                        BinaryOp::Add => " + ",
                        BinaryOp::Sub => " - ",
                        BinaryOp::Mul => " * ",
                        BinaryOp::Div => " / ",
                        BinaryOp::Rem => " % ",
                        BinaryOp::And if boolean => " && ",
                        BinaryOp::Or if boolean => " || ",
                        BinaryOp::Xor if boolean => " != ",
                        BinaryOp::And => " & ",
                        BinaryOp::Or => " | ",
                        BinaryOp::Xor => " ^ ",
                        BinaryOp::Shl => " << ",
                        BinaryOp::Shr => " >> ",
                        BinaryOp::Eq => " == ",
                        BinaryOp::Ne => " != ",
                        BinaryOp::Lt => " < ",
                        BinaryOp::Le => " <= ",
                        BinaryOp::Gt => " > ",
                        BinaryOp::Ge => " >= ",
                        BinaryOp::Min | BinaryOp::Max | BinaryOp::Pow | BinaryOp::Atan2 => " + ",
                    };
                    out.push_str("(");
                    push_val(out, lhs);
                    out.push_str(sym);
                    if lang == GpuLang::Wgsl && dst_ty == AirGpuTy::I32
                        && matches!(op, BinaryOp::Shl | BinaryOp::Shr)
                    {
                        // AIR requires equal operand types. WGSL requires a u32 shift count.
                        out.push_str("u32(");
                        push_val(out, rhs);
                        out.push_str(")");
                    } else {
                        push_val(out, rhs);
                    }
                    out.push_str(")");
                }
            }
            out.push_str(";\n");
        }
        NodeKind::Select { cond, if_true, if_false } => {
            let ov = required_output(outs)?;
            let dst_ty = module.val_ty(ov).ok_or(LowerGpuError::ProofMismatch)?;
            let ty_s = lang_value_ty(lang, dst_ty)?;
            push_indent(out, indent);
            emit_decl_prefix(out, lang, ty_s, ov, true);
            match lang {
                GpuLang::Msl if matches!(module.val_ty(cond), Some(AirGpuTy::VecN { .. })) => {
                    out.push_str("select(");
                    push_val(out, if_false);
                    out.push_str(", ");
                    push_val(out, if_true);
                    out.push_str(", ");
                    push_val(out, cond);
                    out.push_str(");\n");
                }
                GpuLang::Msl => {
                    out.push_str("(");
                    push_val(out, cond);
                    out.push_str(" ? ");
                    push_val(out, if_true);
                    out.push_str(" : ");
                    push_val(out, if_false);
                    out.push_str(");\n");
                }
                GpuLang::Wgsl => {
                    out.push_str("select(");
                    push_val(out, if_false);
                    out.push_str(", ");
                    push_val(out, if_true);
                    out.push_str(", ");
                    push_val(out, cond);
                    out.push_str(");\n");
                }
            }
        }
        NodeKind::Load { buf, idx, .. } | NodeKind::SoaField { base: buf, idx, .. } => {
            let ov = required_output(outs)?;
            let dst_ty = module.val_ty(ov).ok_or(LowerGpuError::ProofMismatch)?;
            let ty_s = lang_value_ty(lang, dst_ty)?;
            push_indent(out, indent);
            emit_decl_prefix(out, lang, ty_s, ov, true);
            if let Some(ty @ AirGpuTy::Tensor { .. }) = module.val_ty(buf) {
                let storage = tensor_storage(ty)?;
                if storage.tile.is_some() {
                    emit_matrix_access(
                        out,
                        buf,
                        storage,
                        TensorCoord::Flat { idx, cols: storage.cols, row: true },
                        TensorCoord::Flat { idx, cols: storage.cols, row: false },
                    );
                } else {
                    push_val(out, buf);
                    out.push_str("[");
                    push_val(out, idx);
                    out.push_str("]");
                }
            } else {
                push_val(out, buf);
                out.push_str("[");
                push_val(out, idx);
                out.push_str("]");
            }
            out.push_str(";\n");
        }
        NodeKind::Store { buf, idx, val, .. } => {
            push_indent(out, indent);
            push_val(out, buf);
            out.push_str("[");
            push_val(out, idx);
            out.push_str("] = ");
            push_val(out, val);
            out.push_str(";\n");
        }
        NodeKind::AtomicAddU32 { buf, idx, val, .. } => {
            emit_atomic_rmw(
                module,
                out,
                indent,
                lang,
                AtomicRmwSpec {
                    out_val: required_output(outs)?,
                    buf,
                    idx,
                    val,
                    msl_fn: "atomic_fetch_add_explicit",
                    is_u64: false,
                },
            )?;
        }
        NodeKind::AtomicMinU32 { buf, idx, val, .. } => {
            emit_atomic_rmw(
                module,
                out,
                indent,
                lang,
                AtomicRmwSpec {
                    out_val: required_output(outs)?,
                    buf,
                    idx,
                    val,
                    msl_fn: "atomic_fetch_min_explicit",
                    is_u64: false,
                },
            )?;
        }
        NodeKind::AtomicAddU64 { buf, idx, val, .. } => {
            emit_atomic_rmw(
                module,
                out,
                indent,
                lang,
                AtomicRmwSpec {
                    out_val: required_output(outs)?,
                    buf,
                    idx,
                    val,
                    msl_fn: "atomic_fetch_add_explicit",
                    is_u64: true,
                },
            )?;
        }
        NodeKind::AtomicMinU64 { buf, idx, val, .. } => {
            emit_atomic_rmw(
                module,
                out,
                indent,
                lang,
                AtomicRmwSpec {
                    out_val: required_output(outs)?,
                    buf,
                    idx,
                    val,
                    msl_fn: "atomic_fetch_min_explicit",
                    is_u64: true,
                },
            )?;
        }
        NodeKind::AtomicCasU32 { buf, idx, expected, desired, .. } => {
            match lang {
                GpuLang::Wgsl => {
                    return Err(LowerGpuError::UnsupportedOperation {
                        what: "AIR->WGSL: device atomic operations require MSL, PTX, or SPIR-V",
                    });
                }
                GpuLang::Msl => {
                    let sp_s = msl_atomic_addr_space(module, buf, false)?;
                    let ov = required_output(outs)?;
                    push_indent(out, indent);
                    out.push_str("uint _cas_v");
                    push_u32(out, ov.0);
                    out.push_str(" = ");
                    push_val(out, expected);
                    out.push_str(";\n");
                    push_indent(out, indent);
                    out.push_str("while (!atomic_compare_exchange_weak_explicit(reinterpret_cast<");
                    out.push_str(sp_s);
                    out.push_str(" atomic_uint*>(&");
                    push_val(out, buf);
                    out.push_str("[");
                    push_val(out, idx);
                    out.push_str("]), &_cas_v");
                    push_u32(out, ov.0);
                    out.push_str(", ");
                    push_val(out, desired);
                    out.push_str(", memory_order_relaxed, memory_order_relaxed) && _cas_v");
                    push_u32(out, ov.0);
                    out.push_str(" == ");
                    push_val(out, expected);
                    out.push_str(") {}\n");
                    push_indent(out, indent);
                    emit_decl_prefix(out, lang, "uint", ov, true);
                    out.push_str("_cas_v");
                    push_u32(out, ov.0);
                    out.push_str(";\n");
                }
            }
        }
        NodeKind::MatMulTile { .. } | NodeKind::AttentionTile { .. } => {
            return Err(LowerGpuError::UnsupportedOperation {
                what: "AIR->GPU: tensor arithmetic is unsupported inside a scalar combinator",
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
            return Err(LowerGpuError::UnsupportedOperation {
                what: "AIR->GPU: structured or stream node reached scalar statement emitter",
            });
        }
    }
    Ok(())
}

fn msl_atomic_addr_space(
    module: &AirGpuModule,
    buf: ValId,
    is_u64: bool,
) -> Result<&'static str, LowerGpuError> {
    match module.val_ty(buf) {
        Some(AirGpuTy::Ptr { space: AddrSpace::Global, .. }) => Ok("device"),
        Some(AirGpuTy::Ptr { space: AddrSpace::Shared, .. }) => {
            if is_u64 {
                Err(LowerGpuError::UnsupportedOperation {
                    what: "AIR->MSL: 64-bit atomics require device (global) address space",
                })
            } else {
                Ok("threadgroup")
            }
        }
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
            what: "AIR->MSL: atomic operations require global or shared address space",
        }),
    }
}

#[derive(Clone, Copy)]
struct AtomicRmwSpec {
    out_val: ValId,
    buf: ValId,
    idx: ValId,
    val: ValId,
    msl_fn: &'static str,
    is_u64: bool,
}

fn emit_atomic_rmw(
    module: &AirGpuModule,
    out: &mut String,
    indent: u32,
    lang: GpuLang,
    spec: AtomicRmwSpec,
) -> Result<(), LowerGpuError> using alloc: Alloc<'_> {
    match lang {
        GpuLang::Wgsl => {
            if spec.is_u64 {
                return Err(LowerGpuError::UnsupportedType { ty: ScalarTy::U64, target: "WGSL" });
            }
            return Err(LowerGpuError::UnsupportedOperation {
                what: "AIR->WGSL: device atomic operations require MSL, PTX, or SPIR-V",
            });
        }
        GpuLang::Msl => {
            let sp_s = msl_atomic_addr_space(module, spec.buf, spec.is_u64)?;
            let (ty_s, atomic_ty) =
                if spec.is_u64 { ("ulong", "atomic_ulong") } else { ("uint", "atomic_uint") };
            push_indent(out, indent);
            emit_decl_prefix(out, lang, ty_s, spec.out_val, true);
            out.push_str(spec.msl_fn);
            out.push_str("(reinterpret_cast<");
            out.push_str(sp_s);
            out.push_str(" ");
            out.push_str(atomic_ty);
            out.push_str("*>(&");
            push_val(out, spec.buf);
            out.push_str("[");
            push_val(out, spec.idx);
            out.push_str("]), ");
            push_val(out, spec.val);
            out.push_str(", memory_order_relaxed);\n");
        }
    }
    Ok(())
}

fn emit_output_decls(
    module: &AirGpuModule,
    out: &mut String,
    outs: &[ValId],
    indent: u32,
    lang: GpuLang,
) -> Result<(), LowerGpuError> using alloc: Alloc<'_> {
    for &ov in outs {
        if matches!(
            module.val_ty(ov),
            Some(AirGpuTy::Tensor { .. } | AirGpuTy::Tuple { .. } | AirGpuTy::Ptr { .. })
        ) {
            return Err(LowerGpuError::UnsupportedOperation {
                what: "AIR->GPU: aggregate/pointer control-flow results are unsupported",
            });
        }
        if let Some(s) = module.val_ty(ov).and_then(register_ty) {
            let ty_s = lang_value_ty(lang, s)?;
            push_indent(out, indent);
            match lang {
                GpuLang::Msl => {
                    out.push_str(ty_s);
                    out.push_str(" ");
                    push_val(out, ov);
                    out.push_str(";\n");
                }
                GpuLang::Wgsl => {
                    out.push_str("var ");
                    push_val(out, ov);
                    out.push_str(": ");
                    out.push_str(ty_s);
                    out.push_str(";\n");
                }
            }
        }
    }
    Ok(())
}

fn emit_region_param_bindings(
    module: &AirGpuModule,
    out: &mut String,
    region: RegionId,
    inputs: RangeU32,
    indent: u32,
    lang: GpuLang,
) -> Result<(), LowerGpuError> using alloc: Alloc<'_> {
    let params = module.region_params(region);
    let in_vals = module.val_slice(inputs);
    for (&p, &iv) in params.iter().zip(in_vals.iter()) {
        if matches!(
            module.val_ty(p),
            Some(AirGpuTy::Tensor { .. } | AirGpuTy::Tuple { .. } | AirGpuTy::Ptr { .. })
        ) {
            return Err(LowerGpuError::UnsupportedOperation {
                what: "AIR->GPU: aggregate/pointer region inputs are unsupported",
            });
        }
        if let Some(s) = module.val_ty(p).and_then(register_ty) {
            emit_const_alias(out, indent, lang, s, p, iv)?;
        }
    }
    Ok(())
}

fn emit_assign_results(
    module: &AirGpuModule,
    out: &mut String,
    outs: &[ValId],
    results: &[ValId],
    indent: u32,
) using alloc: Alloc<'_> {
    for (&ov, &rv) in outs.iter().zip(results.iter()) {
        if module.val_ty(ov).and_then(register_ty).is_some() {
            push_indent(out, indent);
            push_val(out, ov);
            out.push_str(" = ");
            push_val(out, rv);
            out.push_str(";\n");
        }
    }
}

fn emit_var_init(
    out: &mut String,
    indent: u32,
    lang: GpuLang,
    ty: AirGpuTy,
    dst: ValId,
    src: ValId,
) -> Result<(), LowerGpuError> using alloc: Alloc<'_> {
    let ty_s = lang_value_ty(lang, ty)?;
    push_indent(out, indent);
    emit_decl_prefix(out, lang, ty_s, dst, false);
    push_val(out, src);
    out.push_str(";\n");
    Ok(())
}

fn emit_const_alias(
    out: &mut String,
    indent: u32,
    lang: GpuLang,
    ty: AirGpuTy,
    dst: ValId,
    src: ValId,
) -> Result<(), LowerGpuError> using alloc: Alloc<'_> {
    let ty_s = lang_value_ty(lang, ty)?;
    push_indent(out, indent);
    emit_decl_prefix(out, lang, ty_s, dst, true);
    push_val(out, src);
    out.push_str(";\n");
    Ok(())
}

fn emit_decl_prefix(
    out: &mut String,
    lang: GpuLang,
    ty_s: &str,
    dst: ValId,
    immutable: bool,
) using alloc: Alloc<'_> {
    match lang {
        GpuLang::Msl => {
            if immutable {
                out.push_str("const ");
            }
            out.push_str(ty_s);
            out.push_str(" ");
            push_val(out, dst);
            out.push_str(" = ");
        }
        GpuLang::Wgsl => {
            out.push_str(if immutable { "let " } else { "var " });
            push_val(out, dst);
            out.push_str(": ");
            out.push_str(ty_s);
            out.push_str(" = ");
        }
    }
}

fn push_signed_literal(
    out: &mut String,
    lang: GpuLang,
    ty: ScalarTy,
    value: i64,
) using alloc: Alloc<'_> {
    // A literal suffix applies before unary minus, so spell minima using in-range operands.
    if value == i64::MIN {
        out.push_str("(-9223372036854775807l - 1l)");
    } else if lang == GpuLang::Wgsl && value == i64::from(i32::MIN) {
        out.push_str("(-2147483647i - 1i)");
    } else {
        push_i64(out, value);
        if lang == GpuLang::Wgsl {
            out.push('i');
        } else if ty == ScalarTy::I64 {
            out.push('l');
        }
    }
}

fn emit_case_open(
    out: &mut String,
    lang: GpuLang,
    selector: ScalarTy,
    bits: u64,
) using alloc: Alloc<'_> {
    // Verified integer selectors use the low bits of each AIR case at the selector width.
    let shift = 64 - selector.bit_width();
    out.push_str("case ");
    if selector.is_signed_int() {
        let signed = i64::from_le_bytes((bits << shift).to_le_bytes()) >> shift;
        push_signed_literal(out, lang, selector, signed);
    } else {
        push_u64(out, (bits << shift) >> shift);
        out.push_str(if selector == ScalarTy::U64 { "ul" } else { "u" });
    }
    out.push_str(": {\n");
}

#[inline]
fn lang_default_open(lang: GpuLang) -> &'static str {
    match lang {
        GpuLang::Msl => "default: {\n",
        GpuLang::Wgsl => "default: {\n",
    }
}

#[inline]
fn msl_scalar(s: ScalarTy) -> Result<&'static str, LowerGpuError> {
    Ok(match s {
        ScalarTy::Bool => "bool",
        ScalarTy::I8 => "char",
        ScalarTy::I16 => "short",
        ScalarTy::U8 => "uchar",
        ScalarTy::U16 => "ushort",
        ScalarTy::F16 => "half",
        ScalarTy::Bf16 => "bfloat",
        ScalarTy::I32 => "int",
        ScalarTy::U32 => "uint",
        ScalarTy::I64 => "long",
        ScalarTy::U64 => "ulong",
        ScalarTy::F32 => "float",
        ScalarTy::Fp8 | ScalarTy::F64 => {
            return Err(LowerGpuError::UnsupportedType { ty: s, target: "MSL" });
        }
    })
}

#[inline]
fn wgsl_scalar(s: ScalarTy) -> Result<&'static str, LowerGpuError> {
    Ok(match s {
        ScalarTy::Bool => "bool",
        ScalarTy::I32 => "i32",
        ScalarTy::U32 => "u32",
        ScalarTy::F16 => "f16",
        ScalarTy::F32 => "f32",
        ScalarTy::I8
        | ScalarTy::I16
        | ScalarTy::U8
        | ScalarTy::U16
        | ScalarTy::Fp8
        | ScalarTy::Bf16
        | ScalarTy::I64
        | ScalarTy::U64
        | ScalarTy::F64 => {
            return Err(LowerGpuError::UnsupportedType { ty: s, target: "WGSL" });
        }
    })
}

#[inline]
fn lang_scalar(lang: GpuLang, s: ScalarTy) -> Result<&'static str, LowerGpuError> {
    match lang {
        GpuLang::Msl => msl_scalar(s),
        GpuLang::Wgsl => wgsl_scalar(s),
    }
}

/// Types that can be copied directly between structured region ports.
fn register_ty(ty: AirGpuTy) -> Option<AirGpuTy> {
    match ty {
        AirGpuTy::Scalar(_) | AirGpuTy::VecN { .. } => Some(ty),
        AirGpuTy::Unit
        | AirGpuTy::Tensor { .. }
        | AirGpuTy::State
        | AirGpuTy::Ptr { .. }
        | AirGpuTy::Tuple { .. }
        | AirGpuTy::Stream { .. }
        | AirGpuTy::ZippedStream { .. }
        | AirGpuTy::Tile { .. } => None,
    }
}

fn lang_value_ty(lang: GpuLang, ty: AirGpuTy) -> Result<&'static str, LowerGpuError> {
    let (elem, lanes) = match ty {
        AirGpuTy::Scalar(s) => return lang_scalar(lang, s),
        AirGpuTy::VecN { elem, lanes } => (elem, lanes),
        AirGpuTy::Unit
        | AirGpuTy::Tensor { .. }
        | AirGpuTy::State
        | AirGpuTy::Ptr { .. }
        | AirGpuTy::Tuple { .. }
        | AirGpuTy::Stream { .. }
        | AirGpuTy::ZippedStream { .. }
        | AirGpuTy::Tile { .. } => {
            return Err(LowerGpuError::UnsupportedOperation {
                what: "AIR->GPU: expected a scalar or native vector value",
            });
        }
    };
    // Metal and WGSL native arithmetic vectors have 2, 3 or 4 lanes.
    let names = match lang {
        GpuLang::Msl => match elem {
            ScalarTy::Bool => ["bool2", "bool3", "bool4"],
            ScalarTy::I8 => ["char2", "char3", "char4"],
            ScalarTy::I16 => ["short2", "short3", "short4"],
            ScalarTy::I32 => ["int2", "int3", "int4"],
            ScalarTy::I64 => ["long2", "long3", "long4"],
            ScalarTy::U8 => ["uchar2", "uchar3", "uchar4"],
            ScalarTy::U16 => ["ushort2", "ushort3", "ushort4"],
            ScalarTy::U32 => ["uint2", "uint3", "uint4"],
            ScalarTy::U64 => ["ulong2", "ulong3", "ulong4"],
            ScalarTy::F16 => ["half2", "half3", "half4"],
            ScalarTy::Bf16 => ["bfloat2", "bfloat3", "bfloat4"],
            ScalarTy::F32 => ["float2", "float3", "float4"],
            ScalarTy::Fp8 | ScalarTy::F64 => {
                return Err(LowerGpuError::UnsupportedType { ty: elem, target: "MSL" });
            }
        },
        GpuLang::Wgsl => match elem {
            ScalarTy::Bool => ["vec2<bool>", "vec3<bool>", "vec4<bool>"],
            ScalarTy::I32 => ["vec2<i32>", "vec3<i32>", "vec4<i32>"],
            ScalarTy::U32 => ["vec2<u32>", "vec3<u32>", "vec4<u32>"],
            ScalarTy::F16 => ["vec2<f16>", "vec3<f16>", "vec4<f16>"],
            ScalarTy::F32 => ["vec2<f32>", "vec3<f32>", "vec4<f32>"],
            ScalarTy::I8
            | ScalarTy::I16
            | ScalarTy::I64
            | ScalarTy::U8
            | ScalarTy::U16
            | ScalarTy::U64
            | ScalarTy::Fp8
            | ScalarTy::Bf16
            | ScalarTy::F64 => return Err(LowerGpuError::UnsupportedType { ty: elem, target: "WGSL" }),
        },
    };
    match lanes {
        2 => Ok(names[0]),
        3 => Ok(names[1]),
        4 => Ok(names[2]),
        _ => Err(LowerGpuError::UnsupportedOperation {
            what: "AIR->GPU: native arithmetic vectors require 2, 3 or 4 lanes",
        }),
    }
}

#[inline]
fn push_indent(
    out: &mut String,
    depth: u32,
) using alloc: Alloc<'_> {
    for _ in 0..depth {
        out.push_str("    ");
    }
}

#[inline]
fn push_val(
    out: &mut String,
    v: ValId,
) using alloc: Alloc<'_> {
    out.push('v');
    push_u32(out, v.0);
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

#[derive(Clone, Copy, Default)]
struct UsedBuiltins {
    global_id: bool,
    local_id: bool,
    workgroup_id: bool,
    num_workgroups: bool,
    needs_f16: bool,
}

fn scan_used_gpu_builtins(
    module: &AirGpuModule,
    root: RegionId,
) -> Result<UsedBuiltins, LowerGpuError> using alloc: Alloc<'_> {
    let mut used = UsedBuiltins::default();
    let mut stack =
        LinearGuard::new(CompactVec::new(), |v: CompactVec<RegionId>| v.drop_with(alloc));
    stack.push(root);
    while let Some(rid) = stack.pop() {
        for &v in module.region_params(rid).iter().chain(module.region_results(rid)) {
            used.needs_f16 |= module.val_ty(v).and_then(extract_elem_scalar) == Some(ScalarTy::F16);
        }
        for &nid in module.region_nodes(rid) {
            for &v in module.node_outputs(nid) {
                used.needs_f16 |=
                    module.val_ty(v).and_then(extract_elem_scalar) == Some(ScalarTy::F16);
            }
            let kind = module.node_kind(nid).ok_or(LowerGpuError::ProofMismatch)?;
            match kind {
                NodeKind::GpuThreadId { .. } => {
                    used.global_id = true;
                }
                NodeKind::GpuBuiltin { kind: bk, .. } => match bk {
                    GpuBuiltinKind::GlobalId => used.global_id = true,
                    GpuBuiltinKind::LocalId => used.local_id = true,
                    GpuBuiltinKind::WorkgroupId => used.workgroup_id = true,
                    GpuBuiltinKind::NumWorkgroups => used.num_workgroups = true,
                },
                NodeKind::If { then_region, else_region, .. } => {
                    if stack.len() + 2 > MAX_REGION_DEPTH * 2 {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_REGION_DEPTH });
                    }
                    stack.push(then_region);
                    stack.push(else_region);
                }
                NodeKind::Switch { arms, default_region, .. } => {
                    stack.push(default_region);
                    for &arm in module.switch_arm_slice(arms) {
                        stack.push(arm.region);
                    }
                }
                NodeKind::For { body_region, .. } | NodeKind::Tile { body_region, .. } => {
                    stack.push(body_region);
                }
                NodeKind::While { cond_region, body_region, .. } => {
                    stack.push(cond_region);
                    stack.push(body_region);
                }
                NodeKind::FusedPipeline { stages, .. } => {
                    for &st in module.fused_stage_slice(stages) {
                        let r = match st {
                            FusedStage::Map { region }
                            | FusedStage::ZipMap { region }
                            | FusedStage::Filter { region } => region,
                        };
                        stack.push(r);
                    }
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
                | NodeKind::Barrier { .. }
                | NodeKind::Source { .. }
                | NodeKind::Map { .. }
                | NodeKind::Filter { .. }
                | NodeKind::Zip { .. }
                | NodeKind::Reduce { .. }
                | NodeKind::Scan { .. }
                | NodeKind::MatMulTile { .. }
                | NodeKind::AttentionTile { .. } => {}
            }
        }
    }
    Ok(used)
}

fn emit_fuel_check(
    out: &mut String,
    indent: u32,
    lang: GpuLang,
) using alloc: Alloc<'_> {
    push_indent(out, indent);
    match lang {
        GpuLang::Msl => {
            out.push_str("if (_bz_gpu_fuel == 0u) { break; } _bz_gpu_fuel -= 1u;\n");
        }
        GpuLang::Wgsl => {
            out.push_str(
                "if (_bz_gpu_fuel == 0u) { break; } _bz_gpu_fuel = _bz_gpu_fuel - 1u;\n",
            );
        }
    }
}

/// Computes `x * 10^exp` in `f64` using binary exponentiation without `std`/`core::fmt`.
fn scale_pow10_f64(x: f64, exp: i32) -> f64 {
    let mut e = exp.unsigned_abs();
    let mut base = 10.0_f64;
    let mut p = 1.0_f64;
    while e > 0 {
        if (e & 1) != 0 {
            p *= base;
        }
        e >>= 1;
        if e > 0 {
            base *= base;
        }
    }
    if exp >= 0 { x * p } else { x / p }
}

/// Extracts a 9-digit decimal integer `100_000_000 <= n <= 999_999_999` from `scaled` in `[1e8, 1e9)`
/// rounded to nearest integer, using zero `as` casts.
fn f64_to_u32_9digits(mut x: f64) -> u32 {
    x += 0.5;
    let places: [u32; 9] = [100_000_000, 10_000_000, 1_000_000, 100_000, 10_000, 1_000, 100, 10, 1];
    let mut acc = 0u32;
    for place in places {
        let pf = f64::from(place);
        let mut d = 0u32;
        for _ in 0..9 {
            if x >= pf {
                x -= pf;
                d += 1;
            } else {
                break;
            }
        }
        acc += d * place;
    }
    acc
}

/// Returns `(mantissa, exp10_of_msd)` where `mantissa` has no trailing zeros and is the shortest
/// decimal representation that rounds back to positive finite `v: f32`.
fn shortest_f32_decimal(v: f32) -> (u32, i32) {
    let bits = v.to_bits();
    let accept_bounds = (bits & 1) == 0;
    let xf = f64::from(v);
    let prev = f64::from(f32::from_bits(bits - 1));
    let lo = 0.5 * (prev + xf);
    let hi = if bits == f32::MAX.to_bits() {
        xf + 0.5 * (xf - prev)
    } else {
        0.5 * (xf + f64::from(f32::from_bits(bits + 1)))
    };

    // Find decimal exponent `e10` such that `1.0 <= xf * 10^(-e10) < 10.0`.
    let mut e10: i32 = 0;
    let mut norm = xf;
    while norm >= 1e8 {
        norm *= 1e-8;
        e10 += 8;
    }
    while norm < 1e-7 {
        norm *= 1e8;
        e10 -= 8;
    }
    while norm >= 10.0 {
        norm *= 0.1;
        e10 += 1;
    }
    while norm < 1.0 {
        norm *= 10.0;
        e10 -= 1;
    }

    let scaled = scale_pow10_f64(xf, 8 - e10);
    let mut mant = f64_to_u32_9digits(scaled);
    if mant >= 1_000_000_000 {
        mant /= 10;
        e10 += 1;
    }

    // Try progressively shorter prefixes (1..=9 digits), picking the shortest one inside the
    // rounding interval `(lo, hi)` (or `[lo, hi]` when `accept_bounds`).
    let divs: [(i32, u32); 9] = [
        (0, 100_000_000),
        (1, 10_000_000),
        (2, 1_000_000),
        (3, 100_000),
        (4, 10_000),
        (5, 1_000),
        (6, 100),
        (7, 10),
        (8, 1),
    ];
    for (idx, div) in divs {
        let q = mant / div;
        let exp_of_q = e10 - idx;
        let mut best: Option<(u32, f64)> = None;
        for cand in [q, q + 1] {
            if cand == 0 {
                continue;
            }
            let val = scale_pow10_f64(f64::from(cand), exp_of_q);
            let inside = if accept_bounds { val >= lo && val <= hi } else { val > lo && val < hi };
            if inside {
                let err = (val - xf).abs();
                let take = match best {
                    None => true,
                    Some((prev_c, prev_err)) => {
                        err < prev_err || (err == prev_err && (cand & 1) == 0 && (prev_c & 1) != 0)
                    }
                };
                if take {
                    best = Some((cand, err));
                }
            }
        }
        if let Some((cand, _)) = best {
            let mut m = cand;
            let mut e = e10;
            // Check if rounding carried into an extra digit (e.g. 999 -> 1000).
            let threshold = 1_000_000_000 / div;
            if m >= threshold {
                e += 1;
            }
            while m > 0 && m % 10 == 0 {
                m /= 10;
            }
            return (m, e);
        }
    }

    while mant > 0 && mant % 10 == 0 {
        mant /= 10;
    }
    (mant, e10)
}

/// Zero-alloc exact lossless IEEE-754 shortest round-trip formatter for `f32` literals
/// (plus `±INFINITY` / `NaN` guards), with zero `core::fmt`.
fn push_f32_lit(
    out: &mut String,
    v: f32,
    lang: GpuLang,
) using alloc: Alloc<'_> {
    // The shortest decimal for f32::MAX exceeds the WGSL abstract-float
    // conversion range, even though it rounds back to that finite value.
    if !v.is_finite() || (lang == GpuLang::Wgsl && v.abs() == f32::MAX) {
        out.push_str(match lang {
            GpuLang::Msl => "as_type<float>(",
            GpuLang::Wgsl => "bitcast<f32>(",
        });
        push_u32(out, v.to_bits());
        out.push_str("u)");
        return;
    }
    if v.is_sign_negative() {
        out.push('-');
    }
    let abs_v = v.abs();
    if abs_v == 0.0 {
        out.push_str("0.0");
        if lang == GpuLang::Msl {
            out.push('f');
        }
        return;
    }

    let (mant, e10) = shortest_f32_decimal(abs_v);
    let mut digits = ['0'; 10];
    let mut ndigits = 0usize;
    let mut tmp = mant;
    for slot in digits.iter_mut() {
        if tmp == 0 {
            break;
        }
        *slot = char::from(b'0' + u64_low_u8(u64::from(tmp % 10)));
        tmp /= 10;
        ndigits += 1;
    }
    if let Some(d) = digits.get_mut(..ndigits) {
        d.reverse();
    }
    let dslice = digits.get(..ndigits).unwrap_or(&[]);

    // Match Rust's Debug float notation: fixed for -4 <= e10 <= 6, scientific otherwise.
    if (-4..=6).contains(&e10) {
        if e10 < 0 {
            out.push_str("0.");
            let zeros = e10.unsigned_abs().saturating_sub(1);
            for _ in 0..zeros {
                out.push('0');
            }
            for &ch in dslice {
                out.push(ch);
            }
        } else {
            let int_digits = u32_to_usize(e10.unsigned_abs() + 1);
            if int_digits >= ndigits {
                for &ch in dslice {
                    out.push(ch);
                }
                for _ in ndigits..int_digits {
                    out.push('0');
                }
                out.push_str(".0");
            } else {
                for (i, &ch) in dslice.iter().enumerate() {
                    if i == int_digits {
                        out.push('.');
                    }
                    out.push(ch);
                }
            }
        }
    } else if let Some((&first, rest)) = dslice.split_first() {
        out.push(first);
        if !rest.is_empty() {
            out.push('.');
            for &ch in rest {
                out.push(ch);
            }
        }
        out.push('e');
        push_i64(out, i64::from(e10));
    }

    if lang == GpuLang::Msl {
        out.push('f');
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_own::{Alloc, Erased};

    use super::{
        CoopBridgeOp, GpuEmitOpts, LowerGpuError, MslTargetVersion, detect_coop_matmul_chain,
        emit_msl, emit_msl41_coop_chain,
    };
    use crate::verify::verify_module;
    use crate::gpu::{
        AddrSpace, AirGpuModule, AirGpuTy, BinaryOp, EffectMask, NodeKind, NumericPolicy,
        RegionKind, ScalarTy, UnaryOp, Uniformity,
    };

    #[test]
    fn switch_cases_use_the_selector_width_and_signedness() {
        use super::{GpuLang, String, emit_case_open};
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let mut out = String::new();
            for (lang, ty, bits, label) in [
                (GpuLang::Wgsl, ScalarTy::I32, 0xffff_ffff, "case -1i: {\n"),
                (GpuLang::Wgsl, ScalarTy::I32, 0x8000_0000, "case (-2147483647i - 1i): {\n"),
                (GpuLang::Wgsl, ScalarTy::U32, u64::MAX, "case 4294967295u: {\n"),
                (GpuLang::Msl, ScalarTy::I32, 0xffff_ffff, "case -1: {\n"),
                (GpuLang::Msl, ScalarTy::I64, 1u64 << 63, "case (-9223372036854775807l - 1l): {\n"),
                (GpuLang::Msl, ScalarTy::U64, u64::MAX, "case 18446744073709551615ul: {\n"),
            ] {
                emit_case_open(&mut out, lang, ty, bits);
                assert_eq!(out.as_str(), label);
                out.clear();
            }
            out.free();
        }
        assert_eq!(counting.live(), 0);
    }

    #[test]
    fn scalar_extrema_choose_the_numeric_operand() {
        use super::{GpuLang, String, emit_simple_stmt};
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let mut m = AirGpuModule::new();
            let f = (AirGpuTy::F32, Uniformity::Uniform, EffectMask::PURE);
            let root = m.create_region(RegionKind::FuncRoot, &[f, f, f]);
            let params = m.region_params(root);
            let mut out = String::new();
            for (op, expected) in [(BinaryOp::Min, "fmin("), (BinaryOp::Max, "fmax(")] {
                let kind = NodeKind::Binary { op, lhs: params[0], rhs: params[1] };
                emit_simple_stmt(&m, &mut out, kind, &[params[2]], 0, GpuLang::Msl)
                    .expect("Metal scalar extrema");
                assert!(out.as_str().contains(expected));
                out.clear();
                emit_simple_stmt(&m, &mut out, kind, &[params[2]], 0, GpuLang::Wgsl)
                    .expect("WGSL scalar extrema");
                assert!(out.as_str().contains("select(select("));
                assert_eq!(out.as_str().matches("& 0x7fffffffu) > 0x7f800000u").count(), 2);
                out.clear();
            }
            out.free();
            m.free();
        }
        assert_eq!(counting.live(), 0);
    }

    #[test]
    fn fused_extrema_propagate_nan_and_choose_right_bits_on_ties() {
        use super::{GpuLang, MonoidOp, NodeId, String, ValId, emit_monoid_expr};
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let mut out = String::new();
            for (lang, prefix, input, cmp, op) in [
                (GpuLang::Wgsl, "bitcast<f32>", None, "v1 < f_cur2", MonoidOp::Min),
                (GpuLang::Msl, "as_type<float>", Some(ValId(3)), "v1 > v3", MonoidOp::Max),
            ] {
                emit_monoid_expr(&mut out, op, ValId(1), NodeId(2), input, ScalarTy::F32, lang);
                assert!(out.as_str().starts_with(prefix));
                assert!(out.as_str().contains(cmp));
                assert!(out.as_str().contains("0x7fc00000u"));
                assert_eq!(out.as_str().matches("& 0x7fffffffu) > 0x7f800000u").count(), 2);
                out.clear();
            }
            out.free();
        }
        assert_eq!(counting.live(), 0);
    }

    #[test]
    fn barriers_order_shared_and_storage_memory() {
        use super::{BarrierScope, GpuLang, String, ValId, emit_simple_stmt};
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let m = AirGpuModule::new();
            let mut out = String::new();
            for scope in [BarrierScope::Workgroup, BarrierScope::Subgroup] {
                let barrier = NodeKind::Barrier { state: ValId(0), scope };
                emit_simple_stmt(&m, &mut out, barrier, &[ValId(1)], 0, GpuLang::Msl)
                    .expect("Metal barrier");
            }
            assert_eq!(out.as_str(), concat!(
                "threadgroup_barrier(mem_flags::mem_threadgroup | mem_flags::mem_device);\n",
                "simdgroup_barrier(mem_flags::mem_threadgroup | mem_flags::mem_device);\n",
            ));
            out.clear();
            let barrier = NodeKind::Barrier { state: ValId(0), scope: BarrierScope::Workgroup };
            emit_simple_stmt(&m, &mut out, barrier, &[ValId(1)], 0, GpuLang::Wgsl)
                .expect("WGSL barrier");
            assert_eq!(out.as_str(), "workgroupBarrier();\nstorageBarrier();\n");
            out.free();
            m.free();
        }
        assert_eq!(counting.live(), 0);
    }

    #[test]
    fn shader_constants_preserve_special_bits_and_signed_bounds() {
        use super::{GpuLang, String, ValId, emit_simple_stmt};
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let m = AirGpuModule::new();
            let mut out = String::new();
            for (bits, metal, wgsl) in [
                (0x7fc0_0001, "as_type<float>(2143289345u)", "let v0_bits = 2143289345u;"),
                (0x7f80_0000, "as_type<float>(2139095040u)", "let v0_bits = 2139095040u;"),
                (0xff80_0000, "as_type<float>(4286578688u)", "let v0_bits = 4286578688u;"),
            ] {
                let kind = NodeKind::ConstF32(bits);
                emit_simple_stmt(&m, &mut out, kind, &[ValId(0)], 0, GpuLang::Msl)
                    .expect("Metal special value");
                assert!(out.as_str().contains(metal));
                out.clear();
                emit_simple_stmt(&m, &mut out, kind, &[ValId(0)], 0, GpuLang::Wgsl)
                    .expect("WGSL special value");
                assert!(out.as_str().contains(wgsl));
                assert!(out.as_str().contains("bitcast<f32>(v0_bits)"));
                out.clear();
            }
            for bits in [f32::MAX.to_bits(), f32::MIN.to_bits()] {
                emit_simple_stmt(&m, &mut out, NodeKind::ConstF32(bits), &[ValId(0)], 0, GpuLang::Wgsl)
                    .expect("WGSL finite limit");
                let literal = if bits == f32::MAX.to_bits() {
                    "bitcast<f32>(2139095039u)"
                } else {
                    "bitcast<f32>(4286578687u)"
                };
                assert!(out.as_str().contains(literal));
                out.clear();
            }
            emit_simple_stmt(&m, &mut out, NodeKind::ConstI32(i32::MIN), &[ValId(0)], 0, GpuLang::Wgsl)
                .expect("WGSL i32 minimum");
            assert!(out.as_str().contains("(-2147483647i - 1i)"));
            out.clear();
            emit_simple_stmt(&m, &mut out, NodeKind::ConstI64(i64::MIN), &[ValId(0)], 0, GpuLang::Msl)
                .expect("MSL i64 minimum");
            assert!(out.as_str().contains("(-9223372036854775807l - 1l)"));
            out.free();
            m.free();
        }
        assert_eq!(counting.live(), 0);
    }

    #[test]
    fn wgsl_signed_shifts_only_convert_the_count() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let mut m = AirGpuModule::new();
            let spec = (AirGpuTy::I32, Uniformity::Uniform, EffectMask::PURE);
            let root = m.create_region(RegionKind::FuncRoot, &[spec, spec]);
            let lhs = m.region_params(root)[0];
            let rhs = m.region_params(root)[1];
            for op in [BinaryOp::Shl, BinaryOp::Shr] {
                let kind = NodeKind::Binary { op, lhs, rhs };
                let node = m.push_node(
                    kind, EffectMask::PURE, Uniformity::Uniform, NumericPolicy::STRICT, &[spec],
                );
                let mut out = super::String::new();
                super::emit_simple_stmt(&m, &mut out, kind, m.node_outputs(node), 0, super::GpuLang::Wgsl)
                    .expect("signed shift");
                let expr = if op == BinaryOp::Shl { "(v0 << u32(v1))" } else { "(v0 >> u32(v1))" };
                assert!(out.as_str().contains(expr));
                out.free();
            }
            m.free();
        }
        assert_eq!(counting.live(), 0);
    }

    fn build_chained_tile_matmul(
        use_softmax_bridge: bool,
    ) -> AirGpuModule using alloc: Alloc<'_> {
        let mut m = AirGpuModule::new();
        let root = m.create_region(
            RegionKind::FuncRoot,
            &[
                (
                    AirGpuTy::Ptr { elem: ScalarTy::F32, space: AddrSpace::Global },
                    Uniformity::Uniform,
                    EffectMask::PURE,
                ),
                (AirGpuTy::State, Uniformity::Uniform, EffectMask::PURE),
            ],
        );
        let in_buf = m.region_params(root)[0];
        let s0 = m.region_params(root)[1];

        let src = m.push_node(
            NodeKind::Source { buf: in_buf, len: 256, elem: ScalarTy::F32, state: s0 },
            EffectMask::READ_MEM,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[
                (
                    AirGpuTy::Stream { elem: ScalarTy::F32, len: 256 },
                    Uniformity::Uniform,
                    EffectMask::PURE,
                ),
                (AirGpuTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
            ],
        );
        let stream0 = m.node_outputs(src)[0];
        let s1 = m.node_outputs(src)[1];

        let tile0_body = m.create_region(RegionKind::TileBody, &[]);
        m.seal_region(tile0_body, &[], &[]);
        let tile0 = m.push_node(
            NodeKind::Tile {
                input: stream0,
                tile_m: 16,
                tile_n: 16,
                tile_k: 16,
                body_region: tile0_body,
                cute_tile: None,
            },
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(
                AirGpuTy::Stream { elem: ScalarTy::F32, len: 256 },
                Uniformity::Uniform,
                EffectMask::PURE,
            )],
        );
        let t0_out = m.node_outputs(tile0)[0];

        // Pure bridge `Map` region between stage 0 (`Tile(16, 16, 16)`) and stage 1 (`Tile(16, 16, 16)`).
        let bridge_r = m.create_region(
            RegionKind::Combinator,
            &[(AirGpuTy::F32, Uniformity::Uniform, EffectMask::PURE)],
        );
        let bx = m.region_params(bridge_r)[0];
        let bridge_val = if use_softmax_bridge {
            let scale_c = m.push_node(
                NodeKind::ConstF32(0.25_f32.to_bits()),
                EffectMask::PURE,
                Uniformity::Uniform,
                NumericPolicy::STRICT,
                &[(AirGpuTy::F32, Uniformity::Uniform, EffectMask::PURE)],
            );
            let scaled = m.push_node(
                NodeKind::Binary { op: BinaryOp::Mul, lhs: bx, rhs: m.node_outputs(scale_c)[0] },
                EffectMask::PURE,
                Uniformity::Uniform,
                NumericPolicy::STRICT,
                &[(AirGpuTy::F32, Uniformity::Uniform, EffectMask::PURE)],
            );
            let exp_n = m.push_node(
                NodeKind::Unary { op: UnaryOp::Exp, arg: m.node_outputs(scaled)[0] },
                EffectMask::PURE,
                Uniformity::Uniform,
                NumericPolicy::STRICT,
                &[(AirGpuTy::F32, Uniformity::Uniform, EffectMask::PURE)],
            );
            let res = m.node_outputs(exp_n)[0];
            m.seal_region(bridge_r, &[scale_c, scaled, exp_n], &[res]);
            res
        } else {
            let zero_c = m.push_node(
                NodeKind::ConstF32(0.0_f32.to_bits()),
                EffectMask::PURE,
                Uniformity::Uniform,
                NumericPolicy::STRICT,
                &[(AirGpuTy::F32, Uniformity::Uniform, EffectMask::PURE)],
            );
            let relu_n = m.push_node(
                NodeKind::Binary { op: BinaryOp::Max, lhs: bx, rhs: m.node_outputs(zero_c)[0] },
                EffectMask::PURE,
                Uniformity::Uniform,
                NumericPolicy::STRICT,
                &[(AirGpuTy::F32, Uniformity::Uniform, EffectMask::PURE)],
            );
            let res = m.node_outputs(relu_n)[0];
            m.seal_region(bridge_r, &[zero_c, relu_n], &[res]);
            res
        };
        let _ = bridge_val;

        let bridge_map = m.push_node(
            NodeKind::Map { input: t0_out, body_region: bridge_r },
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(
                AirGpuTy::Stream { elem: ScalarTy::F32, len: 256 },
                Uniformity::Uniform,
                EffectMask::PURE,
            )],
        );
        let bridged = m.node_outputs(bridge_map)[0];

        let tile1_body = m.create_region(RegionKind::TileBody, &[]);
        m.seal_region(tile1_body, &[], &[]);
        let tile1 = m.push_node(
            NodeKind::Tile {
                input: bridged,
                tile_m: 16,
                tile_n: 16,
                tile_k: 16,
                body_region: tile1_body,
                cute_tile: None,
            },
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(
                AirGpuTy::Stream { elem: ScalarTy::F32, len: 256 },
                Uniformity::Uniform,
                EffectMask::PURE,
            )],
        );
        let t1_out = m.node_outputs(tile1)[0];

        m.seal_region(root, &[src, tile0, bridge_map, tile1], &[t1_out, s1]);
        m.push_func(
            if use_softmax_bridge { "fused_attention_chain" } else { "fused_mlp_chain" },
            root,
            true,
            [32, 1, 1],
        );
        m
    }

    fn braces_balanced(s: &str) -> bool {
        let mut depth = 0i32;
        for b in s.bytes() {
            if b == b'{' {
                depth += 1;
            } else if b == b'}' {
                depth -= 1;
                if depth < 0 {
                    return false;
                }
            }
        }
        depth == 0
    }

    #[test]
    fn air_chained_matmul_lowers_to_msl41_direct_coop_tensor_without_threadgroup_spills() {
        let alloc_raw = Counting::new(TestHeap);
        let erased = Erased::new(&alloc_raw);
        with alloc = erased.handle() {

            // 1. Matmul -> ReLU -> Matmul chained AIR pipeline.
            let m_relu = build_chained_tile_matmul(false);
            let ver_relu = verify_module(&m_relu).expect("chained Tile AIR verifies");
            let chain = detect_coop_matmul_chain(&m_relu, 0)
                .expect("chained Tile matmul-bridge-matmul pipeline detected");
            assert_eq!(chain.stage_count, 2);
            assert!(chain.stages()[0].bridge_after == CoopBridgeOp::Relu);

            let opts41 = GpuEmitOpts::new().with_msl_version(MslTargetVersion::V4_1);
            let msl_direct = emit_msl41_coop_chain(&m_relu, &ver_relu, 0, opts41)
                .expect("direct MSL 4.1 coop chain emit succeeds");
            let msl_via_emit = emit_msl(&m_relu, &ver_relu, 0, opts41)
                .expect("emit_msl dispatches Metal 4.1 coop chain");
            assert_eq!(msl_direct.as_str(), msl_via_emit.as_str());

            let s = msl_via_emit.as_str();
            assert!(braces_balanced(s), "unbalanced braces in MSL 4.1:\n{s}");
            assert!(s.contains("-std=metal4.1"), "missing -std=metal4.1:\n{s}");
            assert!(s.contains("#include <metal_tensor>"), "missing metal_tensor:\n{s}");
            assert!(
                s.contains("#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>"),
                "missing MPP header:\n{s}"
            );
            assert!(s.contains("is_compatible_as_left_input"), "missing layout check:\n{s}");
            assert!(
                s.contains("get_left_input_cooperative_tensor"),
                "missing Metal 4.1 direct left-input chaining:\n{s}"
            );
            assert!(s.contains("metal::max("), "missing register-resident ReLU bridge:\n{s}");
            assert!(
                !s.contains("threadgroup "),
                "direct cooperative_tensor chaining must have ZERO threadgroup spills:\n{s}"
            );

            // Negative control: pre-Metal 4.1 refuses direct cooperative_tensor chaining loudly.
            match emit_msl41_coop_chain(&m_relu, &ver_relu, 0, GpuEmitOpts::new()) {
                Err(LowerGpuError::UnsupportedMslCoopChain { .. }) => {}
                Ok(unexpected) => {
                    unexpected.free();
                    panic!("pre-Metal 4.1 must refuse direct cooperative_tensor chaining");
                }
                Err(other) => {
                    panic!("expected UnsupportedMslCoopChain, got {other:?}");
                }
            }

            msl_direct.free();
            msl_via_emit.free();
            m_relu.free();

            // 2. Matmul -> ScaleSoftmax -> Matmul (fused QK^T -> softmax -> PV).
            let m_attn = build_chained_tile_matmul(true);
            let ver_attn = verify_module(&m_attn).expect("chained attention AIR verifies");
            let attn_msl = emit_msl(&m_attn, &ver_attn, 0, opts41)
                .expect("emit_msl lowers fused attention chain to MSL 4.1");
            let sa = attn_msl.as_str();
            assert!(braces_balanced(sa), "unbalanced braces in attention MSL 4.1:\n{sa}");
            assert!(sa.contains("metal::execution_simdgroup> _bz_mm_1"));
            assert!(sa.contains("if (!_bz_mm_1.is_compatible_as_left_input<float, float, float>(_bz_ct_0))"));
            assert!(sa.contains("get_left_input_cooperative_tensor<float, float, float>(_bz_ct_0)"));
            assert!(sa.contains("reduce_rows(scores, rows, reduction_operation::max"));
            assert!(sa.contains("reduce_rows(scores, rows, reduction_operation::sum"));
            assert!(sa.contains("decltype(t_lhs), decltype(t_rhs_0), Elem>()"));
            assert_eq!(sa.matches("rows.map_iterator(it)").count(), 2);
            assert!(!sa.contains("threadgroup "));

            attn_msl.free();
            m_attn.free();
        }
        assert_eq!(alloc_raw.live(), 0, "zero leaks");
    }
}
