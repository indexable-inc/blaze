//! Metal 4.0 / 4.1 (`MetalPerformancePrimitives`) cooperative-tensor `matmul2d` emitter.
//!
//! Supports Apple Silicon Metal 4.0 `mpp::tensor_ops::matmul2d` and WWDC26 Metal 4.1 direct
//! register-resident chaining (`is_compatible_as_left_input` + `get_left_input_cooperative_tensor`)
//! for fused `QK^T -> softmax -> PV` attention with zero `threadgroup`-memory spills.
//!
//! Strictly `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, zero stored allocators.

use core::fmt;

use blaze_own::cap::String;
use blaze_own::{Alloc, DropWith, LinearGuard};

/// Compiler language-standard flag for Apple's Metal 4.1 compiler (`xcrun -sdk macosx metal`).
pub const MSL_STD_FLAG: &str = "-std=metal4.1";

/// Typed error returned when [`emit_msl41_coop_matmul_chain`] refuses an unsupported version or
/// invalid cooperative-tensor specification (Rule 3: zero silent fallbacks).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MslCoopError {
    /// Invalid or unsupported cooperative-tensor specification or MSL version.
    InvalidSpec { what: &'static str },
}

impl fmt::Display for MslCoopError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::InvalidSpec { what } => write!(f, "MSL cooperative-tensor matmul refused: {what}"),
        }
    }
}

impl core::error::Error for MslCoopError {}

/// Target Metal Shading Language version controlling Metal 4 / 4.1 cooperative-tensor features.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum MslVersion {
    /// Metal 3.2 (pre-MetalPerformancePrimitives `matmul2d`).
    V3_2,
    /// Metal 4.0 (`MetalPerformancePrimitives` `matmul2d` & `cooperative_tensor`, no direct left-input chaining).
    V4_0,
    /// Metal 4.1 (WWDC26 direct register-resident chaining via `is_compatible_as_left_input`
    /// + `get_left_input_cooperative_tensor` with zero threadgroup-memory spills).
    V4_1,
}

impl MslVersion {
    /// Returns the Apple `metal` compiler `-std=...` flag for this MSL version.
    #[inline]
    pub const fn std_flag(self) -> &'static str {
        match self {
            Self::V3_2 => "-std=metal3.2",
            Self::V4_0 => "-std=metal4.0",
            Self::V4_1 => MSL_STD_FLAG,
        }
    }

    /// Returns whether this MSL version supports `MetalPerformancePrimitives` `mpp::tensor_ops::matmul2d`.
    #[inline]
    pub const fn supports_mpp_matmul2d(self) -> bool {
        matches!(self, Self::V4_0 | Self::V4_1)
    }

    /// Returns whether this MSL version supports WWDC26 direct `cooperative_tensor` chaining
    /// (`is_compatible_as_left_input` + `get_left_input_cooperative_tensor`).
    #[inline]
    pub const fn supports_direct_coop_chaining(self) -> bool {
        matches!(self, Self::V4_1)
    }
}

/// Element scalar type for Metal 4 / 4.1 `mpp::tensor_ops::matmul2d` cooperative tensors.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MslCoopElemTy {
    F16,
    BF16,
    F32,
    I8,
    I32,
}

impl MslCoopElemTy {
    /// Returns the MSL type keyword for this cooperative-tensor element type.
    #[inline]
    pub const fn msl_name(self) -> &'static str {
        match self {
            Self::F16 => "half",
            Self::BF16 => "bfloat",
            Self::F32 => "float",
            Self::I8 => "char",
            Self::I32 => "int",
        }
    }
}

/// Accumulation mode for `mpp::tensor_ops::matmul2d_descriptor`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MslCoopMatmulMode {
    /// Overwriting multiply (`C = A * B`).
    Multiply,
    /// Accumulating multiply (`C += A * B`).
    MultiplyAccumulate,
}

impl MslCoopMatmulMode {
    #[inline]
    const fn msl_name(self) -> &'static str {
        match self {
            Self::Multiply => "multiply",
            Self::MultiplyAccumulate => "multiply_accumulate",
        }
    }
}

/// Register-resident elementwise / reduction bridge applied to a `cooperative_tensor`
/// without spilling to `threadgroup` memory.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MslCoopBridgeOp {
    /// Pass the cooperative tensor straight through with no pointwise transform.
    None,
    /// In-register `max(x, 0)` ReLU over cooperative tensor lanes.
    Relu,
    /// In-register scaled softmax (`exp(x * scale - row_max) / row_sum`) for fused `QK^T -> softmax -> PV`.
    /// When present, `scale_bits` encodes an f32 multiplier for the runtime scale.
    ScaleSoftmax { scale_bits: Option<u32> },
}

/// Descriptor for one `mpp::tensor_ops::matmul2d` stage (`M × N × K`; `k == 0` emits `dynamic_length_v`).
#[cfg_attr(not(blaze), derive(Clone, Copy, PartialEq, Eq, Debug))]
pub struct MslCoopMatmulStage {
    pub m: u32,
    pub n: u32,
    pub k: u32,
    pub left_ty: MslCoopElemTy,
    pub right_ty: MslCoopElemTy,
    pub acc_ty: MslCoopElemTy,
    pub transpose_left: bool,
    pub transpose_right: bool,
    pub relaxed_precision: bool,
    pub mode: MslCoopMatmulMode,
}

impl MslCoopMatmulStage {
    /// Creates a row-major non-transposed `matmul2d` stage descriptor.
    #[inline]
    pub const fn new(
        m: u32,
        n: u32,
        k: u32,
        left_ty: MslCoopElemTy,
        right_ty: MslCoopElemTy,
        acc_ty: MslCoopElemTy,
    ) -> Self {
        Self {
            m,
            n,
            k,
            left_ty,
            right_ty,
            acc_ty,
            transpose_left: false,
            transpose_right: false,
            relaxed_precision: false,
            mode: MslCoopMatmulMode::Multiply,
        }
    }

    /// Configures `transpose_left` and `transpose_right` flags on `matmul2d_descriptor`.
    #[inline]
    pub const fn with_transpose(mut self, transpose_left: bool, transpose_right: bool) -> Self {
        self.transpose_left = transpose_left;
        self.transpose_right = transpose_right;
        self
    }

    /// Configures `relaxed_precision` on `matmul2d_descriptor`.
    #[inline]
    pub const fn with_relaxed_precision(mut self, relaxed_precision: bool) -> Self {
        self.relaxed_precision = relaxed_precision;
        self
    }

    /// Configures `matmul2d_descriptor::mode` (`multiply` vs `multiply_accumulate`).
    #[inline]
    pub const fn with_mode(mut self, mode: MslCoopMatmulMode) -> Self {
        self.mode = mode;
        self
    }
}

/// Specification for emitting a Metal 4 / 4.1 `MetalPerformancePrimitives` cooperative-tensor
/// `matmul2d` kernel, optionally direct-chaining a second `matmul2d` (`QK^T -> softmax -> PV`)
/// via WWDC26 `is_compatible_as_left_input` + `get_left_input_cooperative_tensor` with zero
/// threadgroup-memory spills.
#[cfg_attr(not(blaze), derive(Clone, Copy, PartialEq, Eq, Debug))]
pub struct MslCoopMatmulSpec<'a> {
    pub version: MslVersion,
    pub kernel_name: &'a str,
    pub simdgroups: u32,
    pub first: MslCoopMatmulStage,
    pub chained: Option<MslCoopMatmulStage>,
    pub bridge: MslCoopBridgeOp,
}

impl<'a> MslCoopMatmulSpec<'a> {
    /// Creates a single-stage Metal 4.1 `matmul2d` cooperative-tensor specification.
    #[inline]
    pub const fn single(kernel_name: &'a str, first: MslCoopMatmulStage) -> Self {
        Self {
            version: MslVersion::V4_1,
            kernel_name,
            simdgroups: 1,
            first,
            chained: None,
            bridge: MslCoopBridgeOp::None,
        }
    }

    /// Creates a Metal 4.1 direct-chained fused attention specification (`QK^T -> softmax -> PV`)
    /// using `execution_simdgroup`, `is_compatible_as_left_input`, and `get_left_input_cooperative_tensor`.
    #[inline]
    pub const fn chained_attention(
        kernel_name: &'a str,
        qk_stage: MslCoopMatmulStage,
        pv_stage: MslCoopMatmulStage,
    ) -> Self {
        Self {
            version: MslVersion::V4_1,
            kernel_name,
            simdgroups: 1,
            first: qk_stage,
            chained: Some(pv_stage),
            bridge: MslCoopBridgeOp::ScaleSoftmax { scale_bits: None },
        }
    }

    /// Sets the target MSL version (direct chaining requires [`MslVersion::V4_1`]).
    #[inline]
    pub const fn with_version(mut self, version: MslVersion) -> Self {
        self.version = version;
        self
    }

    /// Sets the number of participating SIMD-groups (`1` -> `execution_simdgroup`, `N > 1` -> `execution_simdgroups<N>`).
    #[inline]
    pub const fn with_simdgroups(mut self, simdgroups: u32) -> Self {
        self.simdgroups = simdgroups;
        self
    }

    /// Configures a register-resident pointwise bridge and optional direct-chained consumer stage.
    #[inline]
    pub const fn with_chained(mut self, second: MslCoopMatmulStage, bridge: MslCoopBridgeOp) -> Self {
        self.chained = Some(second);
        self.bridge = bridge;
        self
    }

    /// Sets the in-register bridge op applied to the first stage's destination `cooperative_tensor`.
    #[inline]
    pub const fn with_bridge(mut self, bridge: MslCoopBridgeOp) -> Self {
        self.bridge = bridge;
        self
    }
}

fn push_u32(
    out: &mut String,
    mut v: u32,
) using alloc: Alloc<'_> {
    // Every u32 fits in ten decimal places. Emit zero as one digit.
    let mut buf = [0u8; 10];
    for digit in buf.iter_mut().rev() {
        let [ones, ..] = (v % 10).to_le_bytes();
        *digit = b'0' + ones;
        v /= 10;
        if v == 0 {
            break;
        }
    }
    for digit in buf.into_iter().skip_while(|&byte| byte == 0) {
        out.push(char::from(digit));
    }
}

fn push_bool(
    out: &mut String,
    v: bool,
) using alloc: Alloc<'_> {
    out.push_str(if v { "true" } else { "false" });
}

fn emit_coop_matmul2d_decl(
    out: &mut String,
    desc_name: &str,
    op_name: &str,
    stage: &MslCoopMatmulStage,
    simdgroups: u32,
) using alloc: Alloc<'_> {
    out.push_str("  constexpr auto ");
    out.push_str(desc_name);
    out.push_str(" = mpp::tensor_ops::matmul2d_descriptor(\n    ");
    push_u32(out, stage.m);
    out.push_str(", ");
    push_u32(out, stage.n);
    out.push_str(", ");
    if stage.k == 0 {
        out.push_str("mpp::tensor_ops::dynamic_length_v<int>");
    } else {
        push_u32(out, stage.k);
    }
    out.push_str(", ");
    push_bool(out, stage.transpose_left);
    out.push_str(", ");
    push_bool(out, stage.transpose_right);
    out.push_str(", ");
    push_bool(out, stage.relaxed_precision);
    out.push_str(", mpp::tensor_ops::matmul2d_descriptor::mode::");
    out.push_str(stage.mode.msl_name());
    out.push_str(");\n  mpp::tensor_ops::matmul2d<");
    out.push_str(desc_name);
    if simdgroups == 1 {
        out.push_str(", execution_simdgroup> ");
    } else {
        out.push_str(", execution_simdgroups<");
        push_u32(out, simdgroups);
        out.push_str(">> ");
    }
    out.push_str(op_name);
    out.push_str(";\n");
}

// A lane can hold elements from multiple rows. The row tensor maps each
// score iterator to the matching reduction result, including partial tiles.
pub(crate) fn emit_row_softmax(
    out: &mut String,
    air_stage: Option<u32>,
    acc_ty: &str,
    scale_bits: Option<u32>,
) using alloc: Alloc<'_> {
    let stage = air_stage.unwrap_or(0);
    out.push_str("    {\n        using namespace mpp::tensor_ops;\n        auto& scores = _bz_ct_");
    push_u32(out, stage);
    out.push_str(";\n        using Elem = ");
    out.push_str(acc_ty);
    out.push_str(";\n        auto rows = _bz_mm_");
    push_u32(out, stage);
    out.push_str(".get_row_reduction_destination_cooperative_tensor<");
    match air_stage {
        None => out.push_str("decltype(t_a), decltype(t_b)"),
        Some(0) => out.push_str("decltype(t_lhs), decltype(t_rhs_0)"),
        Some(idx) => {
            out.push_str("decltype(_bz_ct_left_");
            push_u32(out, idx);
            out.push_str("), decltype(t_rhs_");
            push_u32(out, idx);
            out.push(')');
        }
    }
    out.push_str(", Elem>();\n        if (!is_iterator_compatible(scores, rows)) { return; }\n        const float scale = _bz_scale");
    if let Some(bits) = scale_bits {
        out.push_str(" * as_type<float>(");
        push_u32(out, bits);
        out.push_str("u)");
    }
    out.push_str(";
        for (auto it = scores.begin(); it != scores.end(); ++it) {
            *it = Elem(float(*it) * scale);
        }
        reduce_rows(scores, rows, reduction_operation::max, reduction_operation_identity<Elem>::max_identity);
        for (auto it = scores.begin(); it != scores.end(); ++it) {
            auto row = rows.map_iterator(it);
            *it = Elem(metal::exp(float(*it) - float(*row)));
        }
        reduce_rows(scores, rows, reduction_operation::sum, reduction_operation_identity<Elem>::sum_identity);
        for (auto it = scores.begin(); it != scores.end(); ++it) {
            auto row = rows.map_iterator(it);
            *it = Elem(float(*it) / float(*row));
        }
    }
");
}

fn emit_coop_bridge_in_registers(
    out: &mut String,
    ct_name: &str,
    acc_ty: MslCoopElemTy,
    bridge: MslCoopBridgeOp,
) using alloc: Alloc<'_> {
    match bridge {
        MslCoopBridgeOp::None => {}
        MslCoopBridgeOp::Relu => {
            out.push_str("  for (int _bz_i = 0; _bz_i < ");
            out.push_str(ct_name);
            out.push_str(".get_capacity(); ++_bz_i) {\n    ");
            out.push_str(ct_name);
            out.push_str("[_bz_i] = max(");
            out.push_str(ct_name);
            out.push_str("[_bz_i], ");
            out.push_str(acc_ty.msl_name());
            out.push_str("(0));\n  }\n");
        }
        MslCoopBridgeOp::ScaleSoftmax { scale_bits } => {
            emit_row_softmax(out, None, acc_ty.msl_name(), scale_bits);
        }
    }
}

/// Emits a Metal 4 / 4.1 `MetalPerformancePrimitives` `matmul2d` cooperative-tensor kernel,
/// supporting WWDC26 direct register-resident chaining (`is_compatible_as_left_input` +
/// `get_left_input_cooperative_tensor`) for `QK^T -> softmax -> PV` with zero threadgroup-memory spills.
///
/// Refuses cleanly (Rule 3, zero silent fallbacks):
/// - `< MslVersion::V4_0` for any `MetalPerformancePrimitives` `matmul2d` emission;
/// - `< MslVersion::V4_1` whenever `spec.chained` is `Some(...)`;
/// - `simdgroups != 1` when direct chaining (Metal 4.1 `get_left_input_cooperative_tensor`
///   requires `execution_simdgroup`);
/// - invalid or mismatched tile dimensions.
pub fn emit_msl41_coop_matmul_chain(
    spec: &MslCoopMatmulSpec<'_>,
) -> Result<String, MslCoopError> using alloc: Alloc<'_> {
    if !crate::valid_gpu_identifier(spec.kernel_name) {
        return Err(MslCoopError::InvalidSpec { what: "invalid cooperative matmul kernel name" });
    }
    if !spec.version.supports_mpp_matmul2d() {
        return Err(MslCoopError::InvalidSpec {
            what: "Metal 4.0+ (MslVersion::V4_0 or V4_1) required for MetalPerformancePrimitives matmul2d",
        });
    }
    // Each SIMD-group occupies 32 threads out of at most 1024 per threadgroup.
    if spec.simdgroups == 0 || spec.simdgroups > 32 {
        return Err(MslCoopError::InvalidSpec {
            what: "cooperative matmul requires 1 to 32 SIMD-groups",
        });
    }
    for stage in core::iter::once(spec.first).chain(spec.chained) {
        use MslCoopElemTy::{BF16, F16, F32, I8, I32};
        if stage.m == 0 || stage.n == 0
            || [stage.m, stage.n, stage.k].into_iter().any(|d| i32::try_from(d).is_err())
        {
            return Err(MslCoopError::InvalidSpec {
                what: "matmul2d dimensions must fit Metal int and M and N must be non-zero",
            });
        }
        // MPPTensorOpsMatMul2d.h admits i32 only for an i8 dot product.
        let pair = (stage.left_ty, stage.right_ty);
        let supported = match stage.acc_ty {
            I8 => false,
            I32 => pair == (I8, I8),
            F32 => !matches!(pair, (I32, _) | (_, I32) | (I8, I8)),
            F16 | BF16 => {
                !matches!(pair, (I32 | F32, _) | (_, I32 | F32))
                    && (stage.left_ty == stage.acc_ty || stage.right_ty == stage.acc_ty)
            }
        };
        if !supported {
            return Err(MslCoopError::InvalidSpec {
                what: "unsupported matmul2d operand and accumulator types",
            });
        }
    }
    if matches!(spec.bridge, MslCoopBridgeOp::ScaleSoftmax { .. })
        && (spec.version != MslVersion::V4_1 || spec.simdgroups != 1
            || matches!(spec.first.acc_ty, MslCoopElemTy::I8 | MslCoopElemTy::I32))
    {
        return Err(MslCoopError::InvalidSpec {
            what: "row softmax requires Metal 4.1, one SIMD-group and floating-point scores",
        });
    }
    if let Some(second) = spec.chained {
        if spec.first.mode == MslCoopMatmulMode::MultiplyAccumulate {
            return Err(MslCoopError::InvalidSpec {
                what: "intermediate multiply-accumulate requires an initial accumulator binding",
            });
        }
        if !spec.version.supports_direct_coop_chaining() {
            return Err(MslCoopError::InvalidSpec {
                what: "Metal 4.1 (MslVersion::V4_1) required for direct cooperative_tensor chaining (get_left_input_cooperative_tensor)",
            });
        }
        if spec.simdgroups != 1 {
            return Err(MslCoopError::InvalidSpec {
                what: "direct cooperative_tensor chaining requires execution_simdgroup (simdgroups == 1)",
            });
        }
        if second.transpose_left || second.left_ty != spec.first.acc_ty {
            return Err(MslCoopError::InvalidSpec {
                what: "cooperative left input requires the producer's element type without transposition",
            });
        }
        if second.m != spec.first.m {
            return Err(MslCoopError::InvalidSpec {
                what: "chained matmul2d M tile must match producer M tile",
            });
        }
        if second.k != spec.first.n || i32::try_from(second.k) == Ok(i32::MAX) {
            return Err(MslCoopError::InvalidSpec {
                what: "chained matmul2d K tile must be static and match producer N tile",
            });
        }
    }

    let mut out = LinearGuard::new(String::new(), |s: String| s.drop_with(alloc));

    out.push_str("// Generated by blaze-gpu-emit (");
    out.push_str(spec.version.std_flag());
    out.push_str(" / MetalPerformancePrimitives)\n");
    out.push_str(
        "#include <metal_stdlib>\n#include <metal_tensor>\n#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>\nusing namespace metal;\n\n",
    );

    // Kernel signature with typed Metal 4 `tensor<device T, dextents<int32_t, 2>, tensor_inline>` inputs.
    out.push_str("kernel void ");
    out.push_str(spec.kernel_name);
    out.push_str("(\n  tensor<device ");
    out.push_str(spec.first.left_ty.msl_name());
    out.push_str(", dextents<int32_t, 2>, tensor_inline> t_a [[buffer(0)]],\n  tensor<device ");
    out.push_str(spec.first.right_ty.msl_name());
    out.push_str(", dextents<int32_t, 2>, tensor_inline> t_b [[buffer(1)]],\n");

    let mut next_buf = 2u32;
    let out_elem = match spec.chained {
        Some(second) => {
            out.push_str("  tensor<device ");
            out.push_str(second.right_ty.msl_name());
            out.push_str(", dextents<int32_t, 2>, tensor_inline> t_v [[buffer(");
            push_u32(&mut out, next_buf);
            out.push_str(")]],\n");
            next_buf += 1;
            second.acc_ty
        }
        None => spec.first.acc_ty,
    };

    out.push_str("  tensor<device ");
    out.push_str(out_elem.msl_name());
    out.push_str(", dextents<int32_t, 2>, tensor_inline> t_out [[buffer(");
    push_u32(&mut out, next_buf);
    out.push_str(")]]");
    next_buf += 1;

    if matches!(spec.bridge, MslCoopBridgeOp::ScaleSoftmax { .. }) {
        out.push_str(",\n  constant float& _bz_scale [[buffer(");
        push_u32(&mut out, next_buf);
        out.push_str(")]]");
    }
    out.push_str("\n) {\n");

    // Stage 0: primary `mpp::tensor_ops::matmul2d` into register-resident `cooperative_tensor`.
    emit_coop_matmul2d_decl(&mut out, "_bz_desc_0", "_bz_mm_0", &spec.first, spec.simdgroups);
    out.push_str(
        "  auto _bz_ct_0 = _bz_mm_0.get_destination_cooperative_tensor<decltype(t_a), decltype(t_b), ",
    );
    out.push_str(spec.first.acc_ty.msl_name());
    out.push_str(">();\n");
    if spec.first.mode == MslCoopMatmulMode::MultiplyAccumulate {
        out.push_str("  _bz_ct_0.load(t_out);\n");
    }
    out.push_str("  _bz_mm_0.run(t_a, t_b, _bz_ct_0);\n");

    // Optional register-resident bridge (e.g. `QK^T -> softmax` or ReLU) with zero threadgroup spills.
    emit_coop_bridge_in_registers(&mut out, "_bz_ct_0", spec.first.acc_ty, spec.bridge);

    if let Some(second) = spec.chained {
        // Stage 1: WWDC26 Metal 4.1 direct register-resident chaining with zero threadgroup-memory spills.
        emit_coop_matmul2d_decl(&mut out, "_bz_desc_1", "_bz_mm_1", &second, spec.simdgroups);
        out.push_str("  if (_bz_mm_1.is_compatible_as_left_input<");
        out.push_str(second.left_ty.msl_name());
        out.push_str(", ");
        out.push_str(second.right_ty.msl_name());
        out.push_str(", ");
        out.push_str(second.acc_ty.msl_name());
        out.push_str(">(_bz_ct_0)) {\n");
        out.push_str("    auto _bz_ct_left_1 = _bz_mm_1.get_left_input_cooperative_tensor<");
        out.push_str(second.left_ty.msl_name());
        out.push_str(", ");
        out.push_str(second.right_ty.msl_name());
        out.push_str(", ");
        out.push_str(second.acc_ty.msl_name());
        out.push_str(">(_bz_ct_0);\n");
        out.push_str(
            "    auto _bz_ct_1 = _bz_mm_1.get_destination_cooperative_tensor<decltype(_bz_ct_left_1), decltype(t_v), ",
        );
        out.push_str(second.acc_ty.msl_name());
        out.push_str(">();\n");
        if second.mode == MslCoopMatmulMode::MultiplyAccumulate {
            out.push_str("    _bz_ct_1.load(t_out);\n");
        }
        out.push_str("    _bz_mm_1.run(_bz_ct_left_1, t_v, _bz_ct_1);\n");
        out.push_str("    _bz_ct_1.store(t_out);\n");
        out.push_str("  }\n");
    } else {
        out.push_str("  _bz_ct_0.store(t_out);\n");
    }

    out.push_str("}\n");
    Ok(LinearGuard::dismiss(out))
}

#[cfg(test)]
mod tests {
    use blaze_own::Erased;
    use blaze_own::testing::{Counting, TestHeap};

    use super::*;

    fn assert_balanced_braces(src: &str) {
        let mut depth = 0i32;
        for ch in src.chars() {
            if ch == '{' {
                depth += 1;
            } else if ch == '}' {
                depth -= 1;
                assert!(depth >= 0, "unmatched closing brace in MSL:\n{src}");
            }
        }
        assert_eq!(depth, 0, "unbalanced braces in MSL:\n{src}");
    }

    #[test]
    fn msl_version_capabilities_and_flags() {
        assert_eq!(MslVersion::V3_2.std_flag(), "-std=metal3.2");
        assert_eq!(MslVersion::V4_0.std_flag(), "-std=metal4.0");
        assert_eq!(MslVersion::V4_1.std_flag(), "-std=metal4.1");

        assert!(!MslVersion::V3_2.supports_mpp_matmul2d());
        assert!(MslVersion::V4_0.supports_mpp_matmul2d());
        assert!(MslVersion::V4_1.supports_mpp_matmul2d());

        assert!(!MslVersion::V3_2.supports_direct_coop_chaining());
        assert!(!MslVersion::V4_0.supports_direct_coop_chaining());
        assert!(MslVersion::V4_1.supports_direct_coop_chaining());
    }

    #[test]
    fn emit_msl41_single_coop_matmul2d_well_formed_zero_leaks() -> Result<(), MslCoopError> {
        let stage = MslCoopMatmulStage::new(64, 32, 0, MslCoopElemTy::F16, MslCoopElemTy::F16, MslCoopElemTy::F32)
            .with_mode(MslCoopMatmulMode::MultiplyAccumulate);
        let spec = MslCoopMatmulSpec::single("gemm_f16_f32", stage)
            .with_simdgroups(4)
            .with_bridge(MslCoopBridgeOp::Relu);

        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let msl = emit_msl41_coop_matmul_chain(&spec)?;
            let src = msl.as_str();

            assert_balanced_braces(src);
            assert!(src.contains("#include <metal_tensor>"), "{src}");
            assert!(
                src.contains("#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>"),
                "{src}"
            );
            assert!(src.contains("kernel void gemm_f16_f32("), "{src}");
            assert!(src.contains("mpp::tensor_ops::matmul2d_descriptor(\n    64, 32, mpp::tensor_ops::dynamic_length_v<int>"), "{src}");
            assert!(src.contains("mpp::tensor_ops::matmul2d_descriptor::mode::multiply_accumulate"), "{src}");
            assert!(src.contains("mpp::tensor_ops::matmul2d<_bz_desc_0, execution_simdgroups<4>> _bz_mm_0;"), "{src}");
            assert!(src.contains("get_destination_cooperative_tensor<decltype(t_a), decltype(t_b), float>()"), "{src}");
            assert!(src.contains("_bz_ct_0.load(t_out);\n  _bz_mm_0.run(t_a, t_b, _bz_ct_0);"), "{src}");
            assert!(src.contains("max(_bz_ct_0[_bz_i], float(0))"), "{src}");
            assert!(src.contains("_bz_ct_0.store(t_out);"), "{src}");
            assert!(!src.contains("get_left_input_cooperative_tensor"), "{src}");
            assert!(!src.contains("threadgroup "), "{src}");
            msl.free();
        }
        counting.assert_empty();
        Ok(())
    }

    #[test]
    fn emit_msl41_chained_attention_qk_softmax_pv_zero_spills() -> Result<(), MslCoopError> {
        let qk = MslCoopMatmulStage::new(32, 32, 64, MslCoopElemTy::F16, MslCoopElemTy::F16, MslCoopElemTy::F32)
            .with_transpose(false, true);
        let pv = MslCoopMatmulStage::new(32, 64, 32, MslCoopElemTy::F32, MslCoopElemTy::F16, MslCoopElemTy::F32)
            .with_mode(MslCoopMatmulMode::MultiplyAccumulate);
        let spec = MslCoopMatmulSpec::chained_attention("flash_attn_qk_pv", qk, pv);

        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let msl = emit_msl41_coop_matmul_chain(&spec)?;
            let src = msl.as_str();

            assert_balanced_braces(src);
            assert!(src.contains("-std=metal4.1"), "{src}");
            assert!(
                src.contains("#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>"),
                "{src}"
            );
            assert!(src.contains("kernel void flash_attn_qk_pv("), "{src}");
            assert!(src.contains("mpp::tensor_ops::matmul2d<_bz_desc_0, execution_simdgroup> _bz_mm_0;"), "{src}");
            assert!(src.contains("mpp::tensor_ops::matmul2d<_bz_desc_1, execution_simdgroup> _bz_mm_1;"), "{src}");
            assert!(src.contains("reduce_rows(scores, rows, reduction_operation::max"), "{src}");
            assert!(src.contains("if (!is_iterator_compatible(scores, rows))"), "{src}");
            assert!(src.contains("reduce_rows(scores, rows, reduction_operation::sum"), "{src}");
            assert_eq!(src.matches("rows.map_iterator(it)").count(), 2);
            assert!(!src.contains("_bz_ct_0.load(t_out)"));
            assert!(
                src.contains("if (_bz_mm_1.is_compatible_as_left_input<float, half, float>(_bz_ct_0))"),
                "{src}"
            );
            assert!(
                src.contains("auto _bz_ct_left_1 = _bz_mm_1.get_left_input_cooperative_tensor<float, half, float>(_bz_ct_0);"),
                "{src}"
            );
            assert!(src.contains("_bz_ct_1.load(t_out);\n    _bz_mm_1.run(_bz_ct_left_1, t_v, _bz_ct_1);"), "{src}");
            assert!(src.contains("_bz_ct_1.store(t_out);"), "{src}");
            assert!(
                !src.contains("threadgroup "),
                "direct-chained QK^T -> softmax -> PV must have zero threadgroup-memory spills:\n{src}"
            );
            msl.free();
        }
        counting.assert_empty();
        Ok(())
    }

    #[test]
    fn emit_msl41_coop_matmul_refuses_pre_v41_chaining_and_invalid_specs() -> Result<(), MslCoopError> {
        let qk = MslCoopMatmulStage::new(32, 32, 64, MslCoopElemTy::F16, MslCoopElemTy::F16, MslCoopElemTy::F32);
        let pv = MslCoopMatmulStage::new(32, 64, 32, MslCoopElemTy::F32, MslCoopElemTy::F16, MslCoopElemTy::F32);

        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let expect_invalid = |spec: &MslCoopMatmulSpec<'_>| match emit_msl41_coop_matmul_chain(spec) {
                Err(MslCoopError::InvalidSpec { .. }) => {}
                Ok(msl) => {
                    msl.free();
                    panic!("expected InvalidSpec for {}", spec.kernel_name);
                }
            };

            expect_invalid(&MslCoopMatmulSpec::single("bad\nname", qk));
            expect_invalid(&MslCoopMatmulSpec::single("oversized", qk).with_simdgroups(33));
            // Chaining on Metal 4.0 must be refused cleanly (Rule 3: zero silent fallbacks).
            let v40_chained = MslCoopMatmulSpec::chained_attention("attn_v40", qk, pv)
                .with_version(MslVersion::V4_0);
            expect_invalid(&v40_chained);

            // Chaining on Metal 3.2 must be refused cleanly.
            let v32_chained = MslCoopMatmulSpec::chained_attention("attn_v32", qk, pv)
                .with_version(MslVersion::V3_2);
            expect_invalid(&v32_chained);

            // Single matmul2d on Metal 3.2 must be refused cleanly (MPP requires Metal 4.0+).
            let v32_single = MslCoopMatmulSpec::single("gemm_v32", qk).with_version(MslVersion::V3_2);
            expect_invalid(&v32_single);

            // Single matmul2d on Metal 4.0 succeeds.
            let v40_single = MslCoopMatmulSpec::single("gemm_v40", qk).with_version(MslVersion::V4_0);
            expect_invalid(&v40_single.with_bridge(MslCoopBridgeOp::ScaleSoftmax { scale_bits: None }));
            expect_invalid(&MslCoopMatmulSpec::chained_attention(
                "missing_acc",
                qk.with_mode(MslCoopMatmulMode::MultiplyAccumulate),
                pv,
            ));
            let ok = emit_msl41_coop_matmul_chain(&v40_single)?;
            assert!(ok.as_str().contains("-std=metal4.0"));
            ok.free();

            // Multi-simdgroup direct chaining must be refused (`get_left_input_cooperative_tensor` requires `execution_simdgroup`).
            let bad_sg = MslCoopMatmulSpec::chained_attention("attn_sg4", qk, pv).with_simdgroups(4);
            expect_invalid(&bad_sg);

            // Mismatched chained M or K dimensions must be refused.
            for bad in [
                MslCoopMatmulStage { left_ty: MslCoopElemTy::F16, ..pv },
                MslCoopMatmulStage { k: 0, ..pv },
                pv.with_transpose(true, false),
            ] {
                expect_invalid(&MslCoopMatmulSpec::chained_attention("bad_handoff", qk, bad));
            }
            let bad_m = MslCoopMatmulStage { m: 16, ..pv };
            expect_invalid(&MslCoopMatmulSpec::chained_attention("attn_bad_m", qk, bad_m));

            let bad_k = MslCoopMatmulStage { k: 16, ..pv };
            expect_invalid(&MslCoopMatmulSpec::chained_attention("attn_bad_k", qk, bad_k));
        }
        counting.assert_empty();
        Ok(())
    }
}
