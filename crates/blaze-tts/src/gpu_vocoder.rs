//! Neural TTS vocoder compute pipeline using `bstd::gpu` and `blaze-gpu-emit`.
//!
//! [`VocoderComputeBackend`] executes the five DSP stages on the CPU. The Stage A
//! `AirGpuModule` programs exercise the shader binding ABI and bounded control flow.
//! Their certificates cover those probes only. Hardware inference is unsupported.
//! - Verifies every kernel once via `blaze_gpu_emit::{verify_module, verify_safe_gpu_air}`
//!   (lexical RVSDG scoping + linear state tokens + uniform barriers + Pod scalar checks +
//!   static/fuel-bounded loops), producing unforgeable `VerifiedSafeGpuAir` proof tokens,
//!   deterministic BLAKE3 `AirGpuSafetyCert`s, and direct zero-Relooper WGSL / MSL shader source.
//! - Seals each kernel into `bstd::gpu::SafeKernelRef::from_verified` using the exact
//!   `VerifiedSafeGpuAir::digest()` and `blaze_gpu_emit::hash_uniform_layout` schema hash.
//! - Stores quantized weights (Kokoro / VITS / Piper compatible `Int8PerChannel`, `Int4Group32`,
//!   `Fp32`) in a typed [`QuantizedWeightTable`] with deterministic BLAKE3 content digest.
//! - Executes the full 5-stage compute dispatch graph through `bstd::gpu::{Gpu, GpuBuf,
//!   DispatchEncoder, GpuDispatchNeed, GpuSubmission, GpuDispatchOutcome, GpuBackend}` (plus a
//!   `bstd::machine::Handler<GpuDispatchNeed>` implementation), and provides a bit-exact
//!   deterministic CPU reference executor (`run_vocoder_cpu_reference`) for dispatch parity.

use blaze_gpu_emit::gpu::{
    AddrSpace, AirGpuModule, AirGpuTy, BinaryOp, EffectMask, NodeKind, NumericPolicy, RegionKind,
    ScalarTy, UnaryOp, Uniformity,
};
use blaze_gpu_emit::{
    AirGpuSafetyCert, GpuEmitOpts, GpuSafetyPolicy, MslTargetVersion, ShaderId, ShaderStage,
    ShaderTarget, UniformFieldSpec, UniformSchemaHash, emit_msl, emit_wgsl, hash_uniform_layout,
    verify_module, verify_safe_gpu_air,
};
use blaze_own::{
    Alloc, DropWith, LinearGuard,
    cap::{CompactVec, String},
    pod::{bytes_of, try_pod_read_unaligned},
};
use bstd::{
    digest::Blake3,
    gpu::{
        AccelStructId, BindingAccess, Gpu, GpuBackend, GpuBufId, GpuDispatchKind, GpuDispatchNeed,
        GpuDispatchOutcome, GpuDispatchStatus, GpuError, GpuLimits, GpuSubmission, SafeKernelDesc,
        SafeKernelRef, SubmissionId,
    },
    machine::{Handler, Perform},
    math::{cosf, expf, sinf, sqrtf},
    sync::Lock,
};

use crate::{
    TtsError,
    frontend::ProsodyFrame,
    num::{
        PI_F32, TAU_F32, f32_clamp, f32_sanitize, gelu_f32, i32_to_f32, tanh_f32, u32_to_f32,
        u32_to_usize, usize_to_f32, usize_to_u32,
    },
    synth::formant_target,
};

/// Number of acoustic input channels extracted per prosody frame.
pub const VOCODER_IN_CHANNELS: usize = 8;
const MAX_SCRATCH: usize = 2048;

/// Maximum live VRAM buffers tracked by [`VocoderComputeBackend`].
const MAX_VOCODER_BUFFERS: usize = 48;

/// Maximum concurrent in-flight submissions tracked by [`VocoderComputeBackend`].
const MAX_VOCODER_SUBMISSIONS: usize = 32;

/// Inline `#![no_std]` zero-heap VRAM backing pool for deterministic compute execution (64 KiB).
const VOCODER_VRAM_POOL_BYTES: usize = 65_536;

/// Neural vocoder compute stage identifier.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum VocoderStage {
    Conv1D = 0,
    LayerNorm = 1,
    Gelu = 2,
    HarmonicOscillatorBank = 3,
    OverlapAddIstft = 4,
}

impl VocoderStage {
    /// Canonical shader entry point name.
    #[inline]
    pub const fn entry_name(self) -> &'static str {
        match self {
            Self::Conv1D => "vocoder_conv1d",
            Self::LayerNorm => "vocoder_layer_norm",
            Self::Gelu => "vocoder_gelu",
            Self::HarmonicOscillatorBank => "vocoder_harmonic_osc",
            Self::OverlapAddIstft => "vocoder_overlap_add_istft",
        }
    }

    /// Canonical item path for deterministic `ShaderId` derivation.
    #[inline]
    pub const fn canonical_path(self) -> &'static str {
        match self {
            Self::Conv1D => "blaze_tts::gpu_vocoder::vocoder_conv1d",
            Self::LayerNorm => "blaze_tts::gpu_vocoder::vocoder_layer_norm",
            Self::Gelu => "blaze_tts::gpu_vocoder::vocoder_gelu",
            Self::HarmonicOscillatorBank => "blaze_tts::gpu_vocoder::vocoder_harmonic_osc",
            Self::OverlapAddIstft => "blaze_tts::gpu_vocoder::vocoder_overlap_add_istft",
        }
    }

    /// Fixed workgroup size `[tx, ty, tz]` for this stage.
    #[inline]
    pub const fn workgroup_size(self) -> [u32; 3] {
        match self {
            Self::Conv1D => [32, 1, 1],
            Self::LayerNorm => [16, 1, 1],
            Self::Gelu => [64, 1, 1],
            Self::HarmonicOscillatorBank => [32, 1, 1],
            Self::OverlapAddIstft => [32, 1, 1],
        }
    }

    /// Deterministic `ShaderId` derived via `blaze_gpu_emit::ShaderId::derive`.
    #[inline]
    pub fn shader_id(self) -> ShaderId {
        ShaderId::derive(
            self.canonical_path(),
            ShaderStage::Compute,
            ShaderTarget::Wgsl,
            self.entry_name(),
        )
    }

    /// Resolves a stage from its derived `kernel_id`, if recognized.
    pub fn from_kernel_id(kernel_id: u128) -> Option<Self> {
        let all = [
            Self::Conv1D,
            Self::LayerNorm,
            Self::Gelu,
            Self::HarmonicOscillatorBank,
            Self::OverlapAddIstft,
        ];
        for stage in all {
            if stage.shader_id().as_u128() == kernel_id {
                return Some(stage);
            }
        }
        None
    }
}

// =================================================================================================
// 1. Uniform Structs & Deterministic Schema Hashes (`blaze_gpu_emit::hash_uniform_layout`)
// =================================================================================================

/// Uniform block for the `Conv1D` compute kernel.
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Conv1DUniform {
    pub in_channels: u32,
    pub out_channels: u32,
    pub seq_len: u32,
    pub kernel_size: u32,
}

impl From<Conv1DUniform> for [u32; 4] {
    fn from(value: Conv1DUniform) -> Self {
        let Conv1DUniform { in_channels, out_channels, seq_len, kernel_size } = value;
        [in_channels, out_channels, seq_len, kernel_size]
    }
}

impl From<[u32; 4]> for Conv1DUniform {
    fn from([in_channels, out_channels, seq_len, kernel_size]: [u32; 4]) -> Self {
        Self { in_channels, out_channels, seq_len, kernel_size }
    }
}

/// Uniform block for the `LayerNorm` compute kernel.
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LayerNormUniform {
    pub seq_len: u32,
    pub channels: u32,
    pub eps_bits: u32,
    pub pad0: u32,
}

impl From<LayerNormUniform> for [u32; 4] {
    fn from(value: LayerNormUniform) -> Self {
        let LayerNormUniform { seq_len, channels, eps_bits, pad0 } = value;
        [seq_len, channels, eps_bits, pad0]
    }
}

impl From<[u32; 4]> for LayerNormUniform {
    fn from([seq_len, channels, eps_bits, pad0]: [u32; 4]) -> Self {
        Self { seq_len, channels, eps_bits, pad0 }
    }
}

/// Uniform block for the `GELU` + residual add compute kernel.
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct GeluUniform {
    pub len: u32,
    pub residual_scale_bits: u32,
    pub pad0: u32,
    pub pad1: u32,
}

impl From<GeluUniform> for [u32; 4] {
    fn from(value: GeluUniform) -> Self {
        let GeluUniform { len, residual_scale_bits, pad0, pad1 } = value;
        [len, residual_scale_bits, pad0, pad1]
    }
}

impl From<[u32; 4]> for GeluUniform {
    fn from([len, residual_scale_bits, pad0, pad1]: [u32; 4]) -> Self {
        Self { len, residual_scale_bits, pad0, pad1 }
    }
}

/// Uniform block for the `HarmonicOscillatorBank` compute kernel.
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct HarmonicOscUniform {
    pub seq_len: u32,
    pub hop_len: u32,
    pub n_harmonics: u32,
    pub sample_rate_hz: u32,
}

impl From<HarmonicOscUniform> for [u32; 4] {
    fn from(value: HarmonicOscUniform) -> Self {
        let HarmonicOscUniform { seq_len, hop_len, n_harmonics, sample_rate_hz } = value;
        [seq_len, hop_len, n_harmonics, sample_rate_hz]
    }
}

impl From<[u32; 4]> for HarmonicOscUniform {
    fn from([seq_len, hop_len, n_harmonics, sample_rate_hz]: [u32; 4]) -> Self {
        Self { seq_len, hop_len, n_harmonics, sample_rate_hz }
    }
}

/// Uniform block for the `OverlapAddIstft` compute kernel.
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct IstftUniform {
    pub seq_len: u32,
    pub n_fft: u32,
    pub hop_len: u32,
    pub n_bins: u32,
}

impl From<IstftUniform> for [u32; 4] {
    fn from(value: IstftUniform) -> Self {
        let IstftUniform { seq_len, n_fft, hop_len, n_bins } = value;
        [seq_len, n_fft, hop_len, n_bins]
    }
}

impl From<[u32; 4]> for IstftUniform {
    fn from([seq_len, n_fft, hop_len, n_bins]: [u32; 4]) -> Self {
        Self { seq_len, n_fft, hop_len, n_bins }
    }
}

const U32_FIELD_TYPE_HASH: u128 = 0x0000_0000_0000_0000_0000_0000_0000_0032;

/// Computes the deterministic `blaze_gpu_emit::UniformSchemaHash` for a stage's 4x`u32` uniform
/// struct layout.
pub fn stage_uniform_schema_hash(stage: VocoderStage) -> UniformSchemaHash {
    let fields: [UniformFieldSpec<'static>; 4] = match stage {
        VocoderStage::Conv1D => [
            UniformFieldSpec {
                name: "in_channels",
                field_type_hash: U32_FIELD_TYPE_HASH,
                offset: 0,
                size: 4,
                align: 4,
            },
            UniformFieldSpec {
                name: "out_channels",
                field_type_hash: U32_FIELD_TYPE_HASH,
                offset: 4,
                size: 4,
                align: 4,
            },
            UniformFieldSpec {
                name: "seq_len",
                field_type_hash: U32_FIELD_TYPE_HASH,
                offset: 8,
                size: 4,
                align: 4,
            },
            UniformFieldSpec {
                name: "kernel_size",
                field_type_hash: U32_FIELD_TYPE_HASH,
                offset: 12,
                size: 4,
                align: 4,
            },
        ],
        VocoderStage::LayerNorm => [
            UniformFieldSpec {
                name: "seq_len",
                field_type_hash: U32_FIELD_TYPE_HASH,
                offset: 0,
                size: 4,
                align: 4,
            },
            UniformFieldSpec {
                name: "channels",
                field_type_hash: U32_FIELD_TYPE_HASH,
                offset: 4,
                size: 4,
                align: 4,
            },
            UniformFieldSpec {
                name: "eps_bits",
                field_type_hash: U32_FIELD_TYPE_HASH,
                offset: 8,
                size: 4,
                align: 4,
            },
            UniformFieldSpec {
                name: "pad0",
                field_type_hash: U32_FIELD_TYPE_HASH,
                offset: 12,
                size: 4,
                align: 4,
            },
        ],
        VocoderStage::Gelu => [
            UniformFieldSpec {
                name: "len",
                field_type_hash: U32_FIELD_TYPE_HASH,
                offset: 0,
                size: 4,
                align: 4,
            },
            UniformFieldSpec {
                name: "residual_scale_bits",
                field_type_hash: U32_FIELD_TYPE_HASH,
                offset: 4,
                size: 4,
                align: 4,
            },
            UniformFieldSpec {
                name: "pad0",
                field_type_hash: U32_FIELD_TYPE_HASH,
                offset: 8,
                size: 4,
                align: 4,
            },
            UniformFieldSpec {
                name: "pad1",
                field_type_hash: U32_FIELD_TYPE_HASH,
                offset: 12,
                size: 4,
                align: 4,
            },
        ],
        VocoderStage::HarmonicOscillatorBank => [
            UniformFieldSpec {
                name: "seq_len",
                field_type_hash: U32_FIELD_TYPE_HASH,
                offset: 0,
                size: 4,
                align: 4,
            },
            UniformFieldSpec {
                name: "hop_len",
                field_type_hash: U32_FIELD_TYPE_HASH,
                offset: 4,
                size: 4,
                align: 4,
            },
            UniformFieldSpec {
                name: "n_harmonics",
                field_type_hash: U32_FIELD_TYPE_HASH,
                offset: 8,
                size: 4,
                align: 4,
            },
            UniformFieldSpec {
                name: "sample_rate_hz",
                field_type_hash: U32_FIELD_TYPE_HASH,
                offset: 12,
                size: 4,
                align: 4,
            },
        ],
        VocoderStage::OverlapAddIstft => [
            UniformFieldSpec {
                name: "seq_len",
                field_type_hash: U32_FIELD_TYPE_HASH,
                offset: 0,
                size: 4,
                align: 4,
            },
            UniformFieldSpec {
                name: "n_fft",
                field_type_hash: U32_FIELD_TYPE_HASH,
                offset: 4,
                size: 4,
                align: 4,
            },
            UniformFieldSpec {
                name: "hop_len",
                field_type_hash: U32_FIELD_TYPE_HASH,
                offset: 8,
                size: 4,
                align: 4,
            },
            UniformFieldSpec {
                name: "n_bins",
                field_type_hash: U32_FIELD_TYPE_HASH,
                offset: 12,
                size: 4,
                align: 4,
            },
        ],
    };
    let type_path = match stage {
        VocoderStage::Conv1D => "blaze_tts::gpu_vocoder::Conv1DUniform",
        VocoderStage::LayerNorm => "blaze_tts::gpu_vocoder::LayerNormUniform",
        VocoderStage::Gelu => "blaze_tts::gpu_vocoder::GeluUniform",
        VocoderStage::HarmonicOscillatorBank => "blaze_tts::gpu_vocoder::HarmonicOscUniform",
        VocoderStage::OverlapAddIstft => "blaze_tts::gpu_vocoder::IstftUniform",
    };
    hash_uniform_layout(type_path, 16, 4, &fields)
}

// =================================================================================================
// 2. Stage A AIR Safe GPU Kernel Verification & `bstd::gpu::SafeKernelRef` Sealing
// =================================================================================================

/// Verified kernel metadata + Rule-74 proof certificate for one vocoder stage.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct VerifiedStageKernel {
    pub stage: VocoderStage,
    pub shader_id: ShaderId,
    pub uniform_schema_hash: UniformSchemaHash,
    pub safety_cert: AirGpuSafetyCert,
    pub kernel_ref: SafeKernelRef,
}

/// Five verified vocoder dispatch probes compiled through
/// `blaze_gpu_emit::{verify_module, verify_safe_gpu_air}` and sealed into `bstd::gpu::SafeKernelRef`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct VocoderKernelBundle {
    pub conv1d: VerifiedStageKernel,
    pub layer_norm: VerifiedStageKernel,
    pub gelu: VerifiedStageKernel,
    pub harmonic_osc: VerifiedStageKernel,
    pub istft: VerifiedStageKernel,
}

impl VocoderKernelBundle {
    /// Builds all five stage ABI probes in Stage A AIR and verifies them via
    /// `blaze-gpu-emit`, returning sealed `bstd::gpu::SafeKernelRef` tokens with `AirGpuSafetyCert` digests.
    pub fn compile_and_verify(
        max_gpu_fuel: u32,
    ) -> Result<Self, TtsError> using alloc: Alloc<'_> {
        let conv1d = compile_stage_kernel(VocoderStage::Conv1D, max_gpu_fuel)?;
        let layer_norm = compile_stage_kernel(VocoderStage::LayerNorm, max_gpu_fuel)?;
        let gelu = compile_stage_kernel(VocoderStage::Gelu, max_gpu_fuel)?;
        let harmonic_osc =
            compile_stage_kernel(VocoderStage::HarmonicOscillatorBank, max_gpu_fuel)?;
        let istft = compile_stage_kernel(VocoderStage::OverlapAddIstft, max_gpu_fuel)?;
        Ok(Self { conv1d, layer_norm, gelu, harmonic_osc, istft })
    }
}

/// Emitted structured WGSL & MSL shader source for a verified vocoder stage (zero Relooper).
#[blaze::linear]
pub struct EmittedStageShaders {
    pub stage: VocoderStage,
    pub safety_cert: AirGpuSafetyCert,
    pub wgsl: String,
    pub msl: String,
}

impl EmittedStageShaders {
    /// Releases shader source buffers back into `alloc`.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.wgsl.free();
        self.msl.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for EmittedStageShaders {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        with alloc = alloc { self.free() }
    }
}

/// Builds a structured Stage A RVSDG [`AirGpuModule`] compute kernel modeling `stage`'s device buffer
/// bindings, the first word of the uniform block, thread invocation ID, and a bounded `NodeKind::For`
/// accumulation loop (`static_iters`).
fn build_stage_air(
    m: &mut AirGpuModule,
    stage: VocoderStage,
) -> Result<(), TtsError> using alloc: Alloc<'_> {
    let buf = (
        AirGpuTy::Ptr { elem: ScalarTy::F32, space: AddrSpace::Global },
        Uniformity::Uniform,
        EffectMask::PURE,
    );
    // Both shader ABIs can bind a fixed-size uniform. Every stage uses only its first u32.
    let uniform = (AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE);
    let state = (AirGpuTy::State, Uniformity::Uniform, EffectMask::PURE);
    let three = [buf, buf, buf, uniform, state];
    let four = [buf, buf, buf, buf, uniform, state];
    let (specs, static_iters) = match stage {
        VocoderStage::Conv1D | VocoderStage::LayerNorm => (four.as_slice(), 8),
        VocoderStage::Gelu => (three.as_slice(), 1),
        VocoderStage::HarmonicOscillatorBank => (three.as_slice(), 8),
        VocoderStage::OverlapAddIstft => (four.as_slice(), 16),
    };
    let invalid = TtsError::KernelVerificationFailed { stage: stage.entry_name() };
    let root = m.create_region(RegionKind::FuncRoot, specs);
    let &[.., p_uniform, s0] = m.region_params(root) else { return Err(invalid) };
    let output = |module: &AirGpuModule, node| {
        module.node_outputs(node).first().copied().ok_or(invalid)
    };

    let gid = m.push_node(
        NodeKind::GpuThreadId { axis: 0 },
        EffectMask::PURE,
        Uniformity::Divergent,
        NumericPolicy::STRICT,
        &[(AirGpuTy::U32, Uniformity::Divergent, EffectMask::PURE)],
    );
    let c0 = m.push_node(
        NodeKind::ConstU32(0),
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let c1 = m.push_node(
        NodeKind::ConstU32(1),
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let c_bound = m.push_node(
        NodeKind::ConstU32(static_iters),
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let step_bits = (0.125_f32 * f32::from(stage_tag(stage) + 1)).to_bits();
    let step_scale = m.push_node(
        NodeKind::ConstF32(step_bits),
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(AirGpuTy::F32, Uniformity::Uniform, EffectMask::PURE)],
    );

    let uniform_as_float = m.push_node(
        NodeKind::Unary { op: UnaryOp::Cast(ScalarTy::F32), arg: p_uniform },
        EffectMask::PURE,
        Uniformity::Uniform,
        NumericPolicy::STRICT,
        &[(AirGpuTy::F32, Uniformity::Uniform, EffectMask::PURE)],
    );
    let u0 = output(m, uniform_as_float)?;

    // A rounded-up grid includes padding lanes. The first uniform word alone
    // cannot bound either storage buffer (their channel counts may differ).
    // Exercise the invocation ID directly, without dereferencing any binding.
    let lane = m.push_node(
        NodeKind::Unary { op: UnaryOp::Cast(ScalarTy::F32), arg: output(m, gid)? },
        EffectMask::PURE,
        Uniformity::Divergent,
        NumericPolicy::STRICT,
        &[(AirGpuTy::F32, Uniformity::Divergent, EffectMask::PURE)],
    );
    let x0 = output(m, lane)?;

    let init = m.push_node(
        NodeKind::Binary { op: BinaryOp::Add, lhs: x0, rhs: u0 },
        EffectMask::PURE,
        Uniformity::Divergent,
        NumericPolicy::STRICT,
        &[(AirGpuTy::F32, Uniformity::Divergent, EffectMask::PURE)],
    );

    let loop_body = m.create_region(
        RegionKind::ForBody,
        &[
            (AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE),
            (AirGpuTy::F32, Uniformity::Divergent, EffectMask::PURE),
        ],
    );
    let &[_, acc_in] = m.region_params(loop_body) else { return Err(invalid) };
    let acc_next = m.push_node(
        NodeKind::Binary { op: BinaryOp::Add, lhs: acc_in, rhs: output(m, step_scale)? },
        EffectMask::PURE,
        Uniformity::Divergent,
        NumericPolicy::STRICT,
        &[(AirGpuTy::F32, Uniformity::Divergent, EffectMask::PURE)],
    );
    m.seal_region(loop_body, &[acc_next], &[output(m, acc_next)?]);

    let for_inits = m.push_val_list(&[output(m, init)?]);
    let for_node = m.push_node(
        NodeKind::For {
            start: output(m, c0)?,
            end: output(m, c_bound)?,
            step: output(m, c1)?,
            init_vals: for_inits,
            body_region: loop_body,
            unroll_hint: 0,
        },
        EffectMask::PURE,
        Uniformity::Divergent,
        NumericPolicy::STRICT,
        &[(AirGpuTy::F32, Uniformity::Divergent, EffectMask::PURE)],
    );

    m.seal_region(
        root,
        &[gid, c0, c1, c_bound, step_scale, uniform_as_float, lane, init, for_node],
        &[s0],
    );
    // Both verification and emission require this kernel at function zero.
    if m.push_func(stage.entry_name(), root, true, stage.workgroup_size()) != 0 {
        return Err(invalid);
    }
    Ok(())
}

const fn stage_tag(stage: VocoderStage) -> u8 {
    match stage {
        VocoderStage::Conv1D => 0,
        VocoderStage::LayerNorm => 1,
        VocoderStage::Gelu => 2,
        VocoderStage::HarmonicOscillatorBank => 3,
        VocoderStage::OverlapAddIstft => 4,
    }
}

fn compile_stage_kernel(
    stage: VocoderStage,
    max_gpu_fuel: u32,
) -> Result<VerifiedStageKernel, TtsError> using alloc: Alloc<'_> {
    let mut module = LinearGuard::new(AirGpuModule::new(), |m| m.drop_with(alloc));
    build_stage_air(&mut module, stage)?;
    let verified = verify_module(&module)
        .map_err(|cause| TtsError::InvalidKernelAir { stage: stage.entry_name(), cause })?;
    let policy = GpuSafetyPolicy { loop_fuel: max_gpu_fuel, ..GpuSafetyPolicy::default() };
    let safe = verify_safe_gpu_air(&module, &verified, 0, policy)
        .map_err(|cause| TtsError::InvalidKernelAir { stage: stage.entry_name(), cause })?;
    let safety_cert = *safe.cert();

    let shader_id = stage.shader_id();
    let uniform_schema_hash = stage_uniform_schema_hash(stage);
    let kernel_ref = SafeKernelRef::from_verified(SafeKernelDesc {
        kernel_id: shader_id.as_u128(),
        safety_cert_digest: safe.digest(),
        uniform_schema_hash: uniform_schema_hash.as_u128(),
        workgroup_size: stage.workgroup_size(),
        max_gpu_fuel,
    })
    .map_err(TtsError::Gpu)?;

    Ok(VerifiedStageKernel { stage, shader_id, uniform_schema_hash, safety_cert, kernel_ref })
}

/// Emits the WGSL and MSL binding and loop probe for `stage`. This diagnostic
/// shader leaves all storage untouched and cannot synthesize audio.
pub fn emit_verified_stage_shaders(
    stage: VocoderStage,
    max_gpu_fuel: u32,
) -> Result<EmittedStageShaders, TtsError> using alloc: Alloc<'_> {
    let mut module = LinearGuard::new(AirGpuModule::new(), |m| m.drop_with(alloc));
    build_stage_air(&mut module, stage)?;
    let verified = verify_module(&module)
        .map_err(|cause| TtsError::InvalidKernelAir { stage: stage.entry_name(), cause })?;
    let policy = GpuSafetyPolicy { loop_fuel: max_gpu_fuel, ..GpuSafetyPolicy::default() };
    let safe = verify_safe_gpu_air(&module, &verified, 0, policy)
        .map_err(|cause| TtsError::InvalidKernelAir { stage: stage.entry_name(), cause })?;
    let safety_cert = *safe.cert();
    let [x, y, z] = stage.workgroup_size();
    let emit_opts = GpuEmitOpts::new()
        .with_entry_name(stage.entry_name())
        .with_workgroup_size(x, y, z)
        .with_loop_fuel(safety_cert.loop_fuel);

    let wgsl = emit_wgsl(&module, safe.verified(), safe.func_idx(), emit_opts)
        .map_err(|cause| TtsError::ShaderEmissionFailed { stage: stage.entry_name(), cause })?;
    let wgsl = LinearGuard::new(wgsl, |s| s.drop_with(alloc));
    let msl = emit_msl(
        &module,
        safe.verified(),
        safe.func_idx(),
        emit_opts.with_msl_version(MslTargetVersion::V3_2),
    )
    .map_err(|cause| TtsError::ShaderEmissionFailed { stage: stage.entry_name(), cause })?;
    Ok(EmittedStageShaders { stage, safety_cert, wgsl: LinearGuard::dismiss(wgsl), msl })
}

// =================================================================================================
// 3. Typed `QuantizedWeightTable` (Kokoro / VITS / Piper Compatible Layouts)
// =================================================================================================

/// Quantization storage format for neural TTS vocoder weights.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum QuantFormat {
    /// Symmetric signed 8-bit integer per tensor/channel (`val = (q - zero_point) * scale`).
    Int8PerChannel = 0,
    /// Packed 4-bit signed nibbles (2 values per byte, group-32 compatible).
    Int4Group32 = 1,
    /// Uncompressed little-endian `f32` weights.
    Fp32 = 2,
}

/// Metadata descriptor for one tensor inside [`QuantizedWeightTable`].
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct TensorDesc {
    /// Stable tensor name identifier (`"conv1d.w"`, `"ln.gamma"`, etc.).
    pub name: &'static str,
    /// Byte offset inside [`QuantizedWeightTable::payload`].
    pub offset_bytes: u32,
    /// Byte length inside [`QuantizedWeightTable::payload`].
    pub byte_len: u32,
    /// Logical tensor element count.
    pub elem_count: u32,
    /// Tensor dimensions `[d0, d1, d2, d3]`.
    pub shape: [u32; 4],
    /// Storage quantization format.
    pub quant: QuantFormat,
    /// Dequantization scale factor.
    pub scale: f32,
    /// Dequantization integer zero point.
    pub zero_point: i32,
}

/// Compact neural vocoder architecture dimensions (Kokoro / VITS / Piper style).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VocoderConfig {
    pub in_channels: u32,
    pub hidden_channels: u32,
    pub kernel_size: u32,
    pub n_harmonics: u32,
    pub n_fft: u32,
    pub hop_len: u32,
    pub sample_rate_hz: u32,
}

impl VocoderConfig {
    /// Default compact neural vocoder configuration suitable for fast deterministic inference.
    pub const COMPACT: Self = Self {
        in_channels: 8,
        hidden_channels: 8,
        kernel_size: 3,
        n_harmonics: 6,
        n_fft: 32,
        hop_len: 16,
        sample_rate_hz: 24_000,
    };

    // Both the acoustic extractor and the residual connection have exactly eight lanes.
    fn conv_elements(self) -> Result<usize, TtsError> {
        if u32_to_usize(self.in_channels) != Some(VOCODER_IN_CHANNELS)
            || self.hidden_channels != self.in_channels
            || self.kernel_size == 0 || self.n_harmonics == 0
            || self.sample_rate_hz == 0 || self.hop_len == 0 || self.hop_len > self.n_fft
            || self.n_fft < 8 || !self.n_fft.is_power_of_two()
            || u32_to_usize(self.n_fft).ok_or(TtsError::InvalidVocoderConfig)? > MAX_ISTFT_SIZE
            || u32_to_usize(self.n_harmonics).ok_or(TtsError::InvalidVocoderConfig)? > MAX_SCRATCH
        {
            return Err(TtsError::InvalidVocoderConfig);
        }
        u32_to_usize(self.kernel_size)
            .and_then(|k| k.checked_mul(VOCODER_IN_CHANNELS * VOCODER_IN_CHANNELS))
            .filter(|&count| count <= MAX_SCRATCH)
            .ok_or(TtsError::InvalidVocoderConfig)
    }

    /// Number of non-redundant real FFT frequency bins (`n_fft / 2 + 1`).
    #[inline]
    pub const fn n_bins(&self) -> u32 {
        (self.n_fft / 2) + 1
    }
}

/// Zero-stored-allocator typed table of quantized neural TTS vocoder weights.
#[derive(Debug)]
#[blaze::linear]
pub struct QuantizedWeightTable {
    pub config: VocoderConfig,
    pub tensors: CompactVec<TensorDesc>,
    pub payload: CompactVec<u8>,
    pub blake3_digest: [u8; 32],
}

struct VocoderLayout {
    seq_u32: u32,
    hidden_len_u32: u32,
    harmonic_len: usize,
    spectral_len: usize,
    hidden_len: usize,
    exc_len: usize,
    out_len: usize,
}

impl QuantizedWeightTable {
    /// Builds a deterministic quantized (`Int8PerChannel` + `Fp32` norms/biases) neural vocoder
    /// weight table matching `config`, compatible with Kokoro / VITS / Piper tensor layouts.
    pub fn build_deterministic(
        config: VocoderConfig,
    ) -> Result<Self, TtsError> using alloc: Alloc<'_> {
        let mut tensors = LinearGuard::new(CompactVec::new(), |v| v.drop_with(alloc));
        let mut payload = LinearGuard::new(CompactVec::new(), |v| v.drop_with(alloc));

        let in_c = u32_to_usize(config.in_channels).ok_or(TtsError::InvalidVocoderConfig)?;
        let hid_c = u32_to_usize(config.hidden_channels).ok_or(TtsError::InvalidVocoderConfig)?;
        let ksz = u32_to_usize(config.kernel_size).ok_or(TtsError::InvalidVocoderConfig)?;
        let conv_w_elems = config.conv_elements()?;
        // One byte per convolution weight and three f32 vectors of hidden width.
        tensors.try_reserve_exact(4).map_err(TtsError::Allocation)?;
        let payload_len = hid_c.checked_mul(12).and_then(|n| n.checked_add(conv_w_elems))
            .ok_or(TtsError::InvalidVocoderConfig)?;
        payload.try_reserve_exact(payload_len).map_err(TtsError::Allocation)?;
        let conv_w_off = usize_to_u32(payload.len()).ok_or(TtsError::InvalidVocoderConfig)?;
        let mut idx_seq: u32 = 0;
        for oc in 0..hid_c {
            for ic in 0..in_c {
                for k in 0..ksz {
                    // Deterministic structured band-pass / projection filter weights in [-64, 64].
                    let diag = if oc == ic && k == ksz / 2 { 48_i32 } else { 0_i32 };
                    let wave = sinf(0.73 * u32_to_f32(idx_seq) + 0.31 * usize_to_f32(oc));
                    let q_i32 = (diag + i32::from(crate::num::f32_to_i16_pcm(wave * 0.001_2)))
                        .clamp(-120, 120);
                    let Ok(q_i8) = i8::try_from(q_i32) else {
                        return Err(TtsError::InvalidVocoderConfig);
                    };
                    let [byte] = q_i8.to_le_bytes();
                    payload.try_push(byte).map_err(|e| TtsError::Allocation(e.why))?;
                    idx_seq += 1;
                }
            }
        }
        tensors.try_push(TensorDesc {
            name: "conv1d.weight",
            offset_bytes: conv_w_off,
            byte_len: usize_to_u32(conv_w_elems).ok_or(TtsError::InvalidVocoderConfig)?,
            elem_count: usize_to_u32(conv_w_elems).ok_or(TtsError::InvalidVocoderConfig)?,
            shape: [config.hidden_channels, config.in_channels, config.kernel_size, 1],
            quant: QuantFormat::Int8PerChannel,
            scale: 1.0 / 64.0,
            zero_point: 0,
        }).map_err(|e| TtsError::Allocation(e.why))?;

        // 2. Conv1D bias: [hidden_channels] (Fp32).
        let conv_b_off = usize_to_u32(payload.len()).ok_or(TtsError::InvalidVocoderConfig)?;
        for oc in 0..hid_c {
            let b = 0.02 * cosf(usize_to_f32(oc) * 0.9);
            payload.try_extend_from_slice(&b.to_le_bytes()).map_err(TtsError::Allocation)?;
        }
        tensors.try_push(TensorDesc {
            name: "conv1d.bias",
            offset_bytes: conv_b_off,
            byte_len: config.hidden_channels.saturating_mul(4),
            elem_count: config.hidden_channels,
            shape: [config.hidden_channels, 1, 1, 1],
            quant: QuantFormat::Fp32,
            scale: 1.0,
            zero_point: 0,
        }).map_err(|e| TtsError::Allocation(e.why))?;

        // 3. LayerNorm gamma: [hidden_channels] (Fp32).
        let ln_g_off = usize_to_u32(payload.len()).ok_or(TtsError::InvalidVocoderConfig)?;
        for oc in 0..hid_c {
            let g = 1.0 + 0.05 * sinf(usize_to_f32(oc));
            payload.try_extend_from_slice(&g.to_le_bytes()).map_err(TtsError::Allocation)?;
        }
        tensors.try_push(TensorDesc {
            name: "layernorm.gamma",
            offset_bytes: ln_g_off,
            byte_len: config.hidden_channels.saturating_mul(4),
            elem_count: config.hidden_channels,
            shape: [config.hidden_channels, 1, 1, 1],
            quant: QuantFormat::Fp32,
            scale: 1.0,
            zero_point: 0,
        }).map_err(|e| TtsError::Allocation(e.why))?;

        // 4. LayerNorm beta: [hidden_channels] (Fp32).
        let ln_b_off = usize_to_u32(payload.len()).ok_or(TtsError::InvalidVocoderConfig)?;
        for oc in 0..hid_c {
            let beta = 0.01 * cosf(usize_to_f32(oc));
            payload.try_extend_from_slice(&beta.to_le_bytes()).map_err(TtsError::Allocation)?;
        }
        tensors.try_push(TensorDesc {
            name: "layernorm.beta",
            offset_bytes: ln_b_off,
            byte_len: config.hidden_channels.saturating_mul(4),
            elem_count: config.hidden_channels,
            shape: [config.hidden_channels, 1, 1, 1],
            quant: QuantFormat::Fp32,
            scale: 1.0,
            zero_point: 0,
        }).map_err(|e| TtsError::Allocation(e.why))?;

        // Compute deterministic BLAKE3 digest covering config + metadata + payload bytes.
        let mut h = Blake3::new();
        h.update(&config.in_channels.to_le_bytes());
        h.update(&config.hidden_channels.to_le_bytes());
        h.update(&config.kernel_size.to_le_bytes());
        h.update(&config.n_harmonics.to_le_bytes());
        h.update(&config.n_fft.to_le_bytes());
        h.update(&config.hop_len.to_le_bytes());
        h.update(&config.sample_rate_hz.to_le_bytes());
        h.update(payload.as_slice());
        let blake3_digest = h.finalize();

        Ok(Self {
            config,
            tensors: LinearGuard::dismiss(tensors),
            payload: LinearGuard::dismiss(payload),
            blake3_digest,
        })
    }

    // Config and descriptors are public. Recheck their agreement before any allocation.
    fn layout(&self, seq: usize, limit: usize) -> Result<VocoderLayout, TtsError> {
        let cfg = self.config;
        let conv = cfg.conv_elements()?;
        let channels = [cfg.hidden_channels, 1, 1, 1];
        for (name, shape, count) in [
            ("conv1d.weight", [cfg.hidden_channels, cfg.in_channels, cfg.kernel_size, 1], conv),
            ("conv1d.bias", channels, VOCODER_IN_CHANNELS),
            ("layernorm.gamma", channels, VOCODER_IN_CHANNELS),
            ("layernorm.beta", channels, VOCODER_IN_CHANNELS),
        ] {
            let desc = self.find(name).ok_or(TtsError::MissingTensor { name })?;
            if desc.shape != shape || u32_to_usize(desc.elem_count) != Some(count) {
                return Err(TtsError::InvalidVocoderConfig);
            }
        }
        let too_large = TtsError::OutputLimitExceeded { what: "vocoder tensor elements", limit };
        let length = |width: u32| {
            u32_to_usize(width).and_then(|n| n.checked_mul(seq))
                .filter(|&n| n <= limit).ok_or(too_large)
        };
        let hidden_len = length(cfg.hidden_channels)?;
        let exc_len = length(cfg.hop_len)?;
        let harmonic_len = length(cfg.n_harmonics)?;
        let spectral_len = length(cfg.n_bins())?;
        let tail = u32_to_usize(cfg.n_fft - cfg.hop_len).ok_or(too_large)?;
        let out_len = exc_len.checked_add(tail).filter(|&n| n <= limit).ok_or(too_large)?;
        Ok(VocoderLayout {
            seq_u32: usize_to_u32(seq).ok_or(too_large)?,
            hidden_len_u32: usize_to_u32(hidden_len).ok_or(too_large)?,
            hidden_len,
            harmonic_len,
            spectral_len,
            exc_len,
            out_len,
        })
    }

    /// Looks up a tensor descriptor by exact name.
    pub fn find(&self, name: &str) -> Option<TensorDesc> {
        for &desc in self.tensors.as_slice() {
            if desc.name == name {
                return Some(desc);
            }
        }
        None
    }

    /// Dequantizes tensor `name` into a freshly allocated `CompactVec<f32>`.
    pub fn dequantize_tensor(
        &self,
        name: &'static str,
    ) -> Result<CompactVec<f32>, TtsError> using alloc: Alloc<'_> {
        let desc = self.find(name).ok_or(TtsError::MissingTensor { name })?;
        let off = u32_to_usize(desc.offset_bytes).ok_or(TtsError::InvalidVocoderConfig)?;
        let blen = u32_to_usize(desc.byte_len).ok_or(TtsError::InvalidVocoderConfig)?;
        let count = u32_to_usize(desc.elem_count).ok_or(TtsError::InvalidVocoderConfig)?;
        let end = off.checked_add(blen).ok_or(TtsError::InvalidVocoderConfig)?;
        let raw = self.payload.as_slice().get(off..end).ok_or(TtsError::InvalidVocoderConfig)?;

        let bytes = match desc.quant {
            QuantFormat::Int8PerChannel => count,
            QuantFormat::Int4Group32 => count / 2 + count % 2,
            QuantFormat::Fp32 => count.checked_mul(4).ok_or(TtsError::InvalidVocoderConfig)?,
        };
        let mut elements = 1u32;
        for dim in desc.shape {
            elements = elements.checked_mul(dim).ok_or(TtsError::InvalidVocoderConfig)?;
        }
        if elements != desc.elem_count || count == 0 || raw.len() != bytes
            || count > crate::synth::MAX_SYNTH_SAMPLES
            || (desc.quant != QuantFormat::Fp32 && !desc.scale.is_normal())
        {
            return Err(TtsError::InvalidVocoderConfig);
        }
        let out = CompactVec::try_with_capacity(count).map_err(TtsError::Allocation)?;
        let mut out = LinearGuard::new(out, |v| v.drop_with(alloc));
        match desc.quant {
            QuantFormat::Int8PerChannel => {
                for &b in raw {
                    let q = i8::from_le_bytes([b]);
                    let val = i32_to_f32(
                        i32::from(q).checked_sub(desc.zero_point).ok_or(TtsError::InvalidVocoderConfig)?,
                    ) * desc.scale;
                    if !val.is_finite() {
                        return Err(TtsError::InvalidVocoderConfig);
                    }
                    out.try_push(f32_sanitize(val)).map_err(|e| TtsError::Allocation(e.why))?;
                }
            }
            QuantFormat::Int4Group32 => {
                for i in 0..count {
                    let &byte = raw.get(i / 2).ok_or(TtsError::InvalidVocoderConfig)?;
                    let nib = if i % 2 == 0 { byte & 0x0F } else { (byte >> 4) & 0x0F };
                    let signed = if nib >= 8 { i32::from(nib) - 16 } else { i32::from(nib) };
                    let val = i32_to_f32(
                        signed.checked_sub(desc.zero_point).ok_or(TtsError::InvalidVocoderConfig)?,
                    ) * desc.scale;
                    if !val.is_finite() {
                        return Err(TtsError::InvalidVocoderConfig);
                    }
                    out.try_push(f32_sanitize(val)).map_err(|e| TtsError::Allocation(e.why))?;
                }
            }
            QuantFormat::Fp32 => {
                for chunk in raw.chunks_exact(4) {
                    let &[a, b, c, d] = chunk else { return Err(TtsError::InvalidVocoderConfig) };
                    let val = f32::from_le_bytes([a, b, c, d]);
                    if !val.is_finite() {
                        return Err(TtsError::InvalidVocoderConfig);
                    }
                    out.try_push(f32_sanitize(val)).map_err(|e| TtsError::Allocation(e.why))?;
                }
            }
        }
        Ok(LinearGuard::dismiss(out))
    }

    /// Releases all weight buffers back into `alloc`.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.tensors.free();
        self.payload.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for QuantizedWeightTable {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        with alloc = alloc { self.free() }
    }
}

// =================================================================================================
// 4. Shared Deterministic Kernel Math (Single Source of Truth for GPU Backend & CPU Reference!)
// =================================================================================================

/// Exact `Conv1D` kernel computation (`[seq_len, in_c]` -> `[seq_len, out_c]`).
/// Malformed dimensions or slice lengths return an error before writing output.
pub fn kernel_conv1d_exec(
    input: &[f32],
    weights: &[f32],
    bias: &[f32],
    output: &mut [f32],
    u: Conv1DUniform,
) -> Result<(), TtsError> {
    let in_c = u32_to_usize(u.in_channels).ok_or(TtsError::InvalidVocoderConfig)?;
    let out_c = u32_to_usize(u.out_channels).ok_or(TtsError::InvalidVocoderConfig)?;
    let seq = u32_to_usize(u.seq_len).ok_or(TtsError::InvalidVocoderConfig)?;
    let ksz = u32_to_usize(u.kernel_size).ok_or(TtsError::InvalidVocoderConfig)?;
    if in_c == 0 || out_c == 0 || seq == 0 || ksz == 0
        || seq.checked_mul(in_c) != Some(input.len())
        || seq.checked_mul(out_c) != Some(output.len())
        || out_c != bias.len()
        || out_c.checked_mul(in_c).and_then(|n| n.checked_mul(ksz)) != Some(weights.len())
    {
        return Err(TtsError::InvalidVocoderConfig);
    }
    let pad = ksz / 2;
    for (t, dst_row) in output.chunks_exact_mut(out_c).enumerate() {
        for (oc, (dst, &initial)) in dst_row.iter_mut().zip(bias).enumerate() {
            let mut acc = f32_sanitize(initial);
            // Only visit taps whose source frame lies inside the input.
            for k in pad.saturating_sub(t)..ksz.min(pad + (seq - t)) {
                let in_base = (t + k - pad) * in_c;
                for ic in 0..in_c {
                    let w_idx = (oc * in_c + ic) * ksz + k;
                    let &x = input.get(in_base + ic).ok_or(TtsError::InvalidVocoderConfig)?;
                    let &w = weights.get(w_idx).ok_or(TtsError::InvalidVocoderConfig)?;
                    // Flush before multiplication. A large weight can amplify a
                    // subnormal input into an audible, hardware-dependent value.
                    acc += f32_sanitize(x) * f32_sanitize(w);
                }
            }
            *dst = f32_sanitize(acc);
        }
    }
    Ok(())
}

/// Exact `LayerNorm` kernel computation over `[seq_len, channels]`.
/// Malformed dimensions or slice lengths return an error before writing output.
pub fn kernel_layer_norm_exec(
    input: &[f32],
    gamma: &[f32],
    beta: &[f32],
    output: &mut [f32],
    u: LayerNormUniform,
) -> Result<(), TtsError> {
    let seq = u32_to_usize(u.seq_len).ok_or(TtsError::InvalidVocoderConfig)?;
    let ch = u32_to_usize(u.channels).ok_or(TtsError::InvalidVocoderConfig)?;
    if seq == 0 || ch == 0 || seq.checked_mul(ch) != Some(input.len())
        || input.len() != output.len() || gamma.len() != ch || beta.len() != ch
    {
        return Err(TtsError::InvalidVocoderConfig);
    }
    let eps = f32::from_bits(u.eps_bits);
    if !eps.is_normal() || eps <= 0.0 {
        return Err(TtsError::InvalidVocoderConfig);
    }
    let inv_c = 1.0 / usize_to_f32(ch);
    for (row, dst_row) in input.chunks_exact(ch).zip(output.chunks_exact_mut(ch)) {
        // Scale unusually large rows before either reduction. Even u32::MAX
        // squared deviations of magnitude 2e12 fit in f32.
        let mut peak = 0.0_f32;
        let first = f32_sanitize(*row.first().ok_or(TtsError::InvalidVocoderConfig)?);
        let mut constant = true;
        for &x in row {
            let x = f32_sanitize(x);
            peak = peak.max(x.abs());
            constant &= x == first;
        }
        let scale = if peak > 1.0e12 { peak } else { 1.0 };
        // A rounded mean of a constant row can produce a false deviation
        // larger than epsilon, which normalization would amplify to unity.
        let mut mean = first / scale;
        if !constant {
            let mut sum = 0.0_f32;
            for &x in row {
                sum += f32_sanitize(x) / scale;
            }
            mean = sum * inv_c;
        }
        let mut var = 0.0_f32;
        for &x in row {
            let d = f32_sanitize(x) / scale - mean;
            var += d * d;
        }
        let denom = sqrtf(var * inv_c + (eps / scale) / scale);
        let inv_std = if denom > 0.0 { 1.0 / denom } else { 0.0 };
        for (((dst, &value), &gain), &offset) in dst_row.iter_mut().zip(row).zip(gamma).zip(beta) {
            let x = f32_sanitize(value) / scale;
            *dst = f32_sanitize((x - mean) * inv_std * f32_sanitize(gain) + f32_sanitize(offset));
        }
    }
    Ok(())
}

/// Exact `GELU` + residual add kernel computation over `[len]`.
/// Malformed dimensions or slice lengths return an error before writing output.
pub fn kernel_gelu_exec(input: &[f32], residual: &[f32], output: &mut [f32], u: GeluUniform) -> Result<(), TtsError> {
    let n = u32_to_usize(u.len).ok_or(TtsError::InvalidVocoderConfig)?;
    if n == 0 || input.len() != n || residual.len() != n || output.len() != n {
        return Err(TtsError::InvalidVocoderConfig);
    }
    let res_scale = f32::from_bits(u.residual_scale_bits);
    if !res_scale.is_finite() || res_scale.is_subnormal() {
        return Err(TtsError::InvalidVocoderConfig);
    }
    for ((dst, &x), &r) in output.iter_mut().zip(input).zip(residual) {
        *dst = f32_sanitize(gelu_f32(x) + res_scale * f32_sanitize(r));
    }
    Ok(())
}

/// Exact `HarmonicOscillatorBank` kernel computation producing voiced harmonic excitation.
/// Malformed dimensions or slice lengths return an error before writing output.
pub fn kernel_harmonic_osc_exec(
    frame_f0: &[f32],
    harmonic_amps: &[f32],
    output: &mut [f32],
    u: HarmonicOscUniform,
) -> Result<(), TtsError> {
    let seq = u32_to_usize(u.seq_len).ok_or(TtsError::InvalidVocoderConfig)?;
    let hop = u32_to_usize(u.hop_len).ok_or(TtsError::InvalidVocoderConfig)?;
    let nh = u32_to_usize(u.n_harmonics).ok_or(TtsError::InvalidVocoderConfig)?;
    if seq == 0 || hop == 0 || nh == 0 || u.sample_rate_hz == 0
        || frame_f0.len() != seq || seq.checked_mul(nh) != Some(harmonic_amps.len())
        || seq.checked_mul(hop) != Some(output.len())
    {
        return Err(TtsError::InvalidVocoderConfig);
    }
    let fs = u32_to_f32(u.sample_rate_hz);
    let nyq = 0.45 * fs;
    let inv_nh = 1.0 / usize_to_f32(nh);
    // Integrate pitch in cycles. Multiplying absolute time by the current
    // frame's pitch jumps at every pitch change and loses low bits on long runs.
    let mut phase = 0.0_f32;
    let mut correction = 0.0_f32;
    for ((&pitch, amps), samples) in frame_f0.iter().zip(harmonic_amps.chunks_exact(nh))
        .zip(output.chunks_exact_mut(hop))
    {
        let f0 = f32_sanitize(pitch);
        let step = if f0 > 40.0 && f0 < nyq { f0 / fs } else { 0.0 };
        for dst in samples {
            let mut sum = 0.0_f32;
            if step > 0.0 {
                for (h, &amplitude) in amps.iter().enumerate() {
                    let h_mul = usize_to_f32(h + 1);
                    let freq = f0 * h_mul;
                    if freq >= nyq {
                        break;
                    }
                    let a = f32_sanitize(amplitude);
                    sum += (a / h_mul) * sinf(TAU_F32 * (phase * h_mul));
                }
                // Compensate rounding even for a step smaller than one phase ulp.
                let delta = step - correction;
                let next = phase + delta;
                correction = (next - phase) - delta;
                phase = if next >= 1.0 { next - 1.0 } else { next };
            }
            *dst = f32_sanitize(sum * inv_nh * 2.0);
        }
    }
    Ok(())
}

const MAX_ISTFT_SIZE: usize = 2048;

/// Synthesize time-domain audio from a one-sided spectrum and harmonic excitation.
/// The transform size must be a power of two in 2..=2048.
/// Excitation covers exactly one hop per input frame.
/// Malformed dimensions or slice lengths return an error before writing output.
pub fn kernel_overlap_add_istft_exec(
    log_mag: &[f32],
    phase: &[f32],
    harmonic_exc: &[f32],
    output: &mut [f32],
    u: IstftUniform,
) -> Result<(), TtsError> {
    let (Some(seq), Some(n_fft), Some(hop), Some(n_bins)) = (
        u32_to_usize(u.seq_len),
        u32_to_usize(u.n_fft),
        u32_to_usize(u.hop_len),
        u32_to_usize(u.n_bins),
    ) else {
        return Err(TtsError::InvalidVocoderConfig);
    };
    if seq == 0 || !(2..=MAX_ISTFT_SIZE).contains(&n_fft) || !n_fft.is_power_of_two()
        || hop == 0 || hop > n_fft || n_bins != n_fft / 2 + 1
        || seq.checked_mul(n_bins) != Some(log_mag.len()) || phase.len() != log_mag.len()
        || seq.checked_mul(hop) != Some(harmonic_exc.len())
        || harmonic_exc.len().checked_add(n_fft - hop) != Some(output.len())
    {
        return Err(TtsError::InvalidVocoderConfig);
    }
    output.fill(0.0);
    let inv_n_fft = 1.0 / usize_to_f32(n_fft);
    let shift = usize::BITS - n_fft.trailing_zeros();
    let mut scratch = [[0.0_f32; 2]; MAX_ISTFT_SIZE];
    let spectrum = scratch.get_mut(..n_fft).ok_or(TtsError::InvalidVocoderConfig)?;

    for (t, (magnitudes, phases)) in log_mag.chunks_exact(n_bins).zip(phase.chunks_exact(n_bins)).enumerate() {
        // Load directly in bit-reversed order. The interior bins have a
        // conjugate partner; DC and Nyquist contribute only their real part.
        for (k, (&m, &p)) in magnitudes.iter().zip(phases).enumerate() {
            let mag = expf(f32_clamp(m, -8.0, 2.0));
            let ph = f32_sanitize(p) % TAU_F32;
            let re = mag * cosf(ph);
            let index = k.reverse_bits() >> shift;
            if k == 0 || k == n_fft / 2 {
                *spectrum.get_mut(index).ok_or(TtsError::InvalidVocoderConfig)? = [re, 0.0];
            } else {
                let im = mag * sinf(ph);
                *spectrum.get_mut(index).ok_or(TtsError::InvalidVocoderConfig)? = [re, im];
                let mirror = (n_fft - k).reverse_bits() >> shift;
                *spectrum.get_mut(mirror).ok_or(TtsError::InvalidVocoderConfig)? = [re, -im];
            }
        }

        // Radix-2 inverse butterflies share one twiddle across all blocks.
        let mut half = 1usize;
        while half < n_fft {
            let step = PI_F32 / usize_to_f32(half);
            for j in 0..half {
                let angle = step * usize_to_f32(j);
                let c = cosf(angle);
                let s = sinf(angle);
                for block in spectrum.chunks_exact_mut(2 * half) {
                    let mut halves = block.chunks_exact_mut(half);
                    let left = halves.next().ok_or(TtsError::InvalidVocoderConfig)?;
                    let right = halves.next().ok_or(TtsError::InvalidVocoderConfig)?;
                    let a = left.get_mut(j).ok_or(TtsError::InvalidVocoderConfig)?;
                    let b = right.get_mut(j).ok_or(TtsError::InvalidVocoderConfig)?;
                    let [ar, ai] = *a;
                    let [br, bi] = *b;
                    let re = br * c - bi * s;
                    let im = br * s + bi * c;
                    *a = [ar + re, ai + im];
                    *b = [ar - re, ai - im];
                }
            }
            half *= 2;
        }
        let out_base = t * hop;
        let window = output.get_mut(out_base..out_base + n_fft).ok_or(TtsError::InvalidVocoderConfig)?;
        for (n, (dst, &[real, _])) in window.iter_mut().zip(spectrum.iter()).enumerate() {
            let win = 0.5 * (1.0 - cosf(TAU_F32 * usize_to_f32(n) * inv_n_fft));
            *dst += real * inv_n_fft * win;
        }
    }

    // Blend harmonic excitation and apply deterministic soft limiter (`|y| <= 0.98`).
    for (i, dst) in output.iter_mut().enumerate() {
        // The trailing window extends past the final excitation hop.
        let exc = harmonic_exc.get(i).copied().map_or(0.0, f32_sanitize);
        let mixed = (*dst * 0.65) + (exc * 0.35);
        *dst = f32_sanitize(0.98 * tanh_f32(mixed));
    }
    Ok(())
}

// =================================================================================================
// 5. Real `bstd::gpu::GpuBackend` + `bstd::machine::Handler<GpuDispatchNeed>` Compute Executor
// =================================================================================================

#[derive(Clone, Copy)]
struct BufSlot {
    id: GpuBufId,
    byte_len: u64,
    offset: usize,
    len: usize,
}

#[derive(Clone, Copy)]
struct SubSlot {
    id: SubmissionId,
    need: GpuDispatchNeed,
}

struct BackendState {
    next_buf_id: u64,
    next_sub_id: u64,
    vram_bytes: u64,
    live_buffers: u32,
    in_flight_dma: u32,
    total_dispatches: u64,
    total_gpu_fuel_used: u64,
    total_vram_bytes_ms: u64,
    buffers: [Option<BufSlot>; MAX_VOCODER_BUFFERS],
    submissions: [Option<SubSlot>; MAX_VOCODER_SUBMISSIONS],
    pool: [u8; VOCODER_VRAM_POOL_BYTES],
    pool_used: usize,
}

impl BackendState {
    const fn new() -> Self {
        Self {
            next_buf_id: 1,
            next_sub_id: 1,
            vram_bytes: 0,
            live_buffers: 0,
            in_flight_dma: 0,
            total_dispatches: 0,
            total_gpu_fuel_used: 0,
            total_vram_bytes_ms: 0,
            buffers: [None; MAX_VOCODER_BUFFERS],
            submissions: [None; MAX_VOCODER_SUBMISSIONS],
            pool: [0u8; VOCODER_VRAM_POOL_BYTES],
            pool_used: 0,
        }
    }

    fn find_buf(&self, id: GpuBufId) -> Option<BufSlot> {
        self.buffers.iter().flatten().find(|s| s.id == id).copied()
    }

    // Validate the complete binding against the live allocation before exposing
    // a slice. A successful dispatch cannot truncate to the scratch capacity.
    fn binding(&self, need: &GpuDispatchNeed, slot: u8, access: BindingAccess) -> Option<BufSlot> {
        let b = need.bindings.iter().flatten().find(|b| b.slot == slot && b.access == access)?;
        let live = self.find_buf(b.buf_id)?;
        if live.byte_len != b.byte_len || live.len == 0 || live.len % 4 != 0 {
            return None;
        }
        Some(live)
    }

    fn read_f32_slice<'a>(
        &self,
        need: &GpuDispatchNeed,
        slot: u8,
        scratch: &'a mut [f32],
    ) -> Option<&'a [f32]> {
        let src = self.binding(need, slot, BindingAccess::ReadOnly)?;
        let dst = scratch.get_mut(..src.len / 4)?;
        let raw = self.pool.get(src.offset..)?.get(..src.len)?;
        for (out, chunk) in dst.iter_mut().zip(raw.chunks_exact(4)) {
            let Ok(val) = try_pod_read_unaligned::<f32>(chunk) else { return None };
            *out = val;
        }
        Some(dst)
    }
}

/// Deterministic `#![no_std]` compute backend implementing `bstd::gpu::GpuBackend` and
/// `bstd::machine::Handler<GpuDispatchNeed>` for verified neural TTS vocoder dispatches.
pub struct VocoderComputeBackend {
    limits: GpuLimits,
    fuel_per_workgroup: u64,
    state: Lock<BackendState>,
}

impl VocoderComputeBackend {
    /// Creates a new deterministic vocoder compute backend enforcing `limits`.
    pub const fn new(limits: GpuLimits) -> Self {
        Self {
            limits,
            fuel_per_workgroup: 64,
            #[blaze::lock_exception(
                tried = "claimed",
                why = "GPU dispatch and buffer operations share one VRAM pool through the GpuBackend shared-reference interface"
            )]
            state: Lock::new("blaze_tts.vocoder_backend", BackendState::new()),
        }
    }

    // Consuming a submission or buffer cannot be retried by its owner. Wait
    // through contention for these operations and for infallible snapshots.
    // No path holding the private state guard calls back into the backend.
    fn state_guard(&self) -> bstd::sync::LockGuard<'_, BackendState> {
        loop {
            if let Some(guard) = self.state.try_lock() {
                return guard;
            }
            core::hint::spin_loop();
        }
    }

    /// Total dispatches attempted on this backend, including rejected records.
    pub fn total_dispatches(&self) -> u64 {
        self.state_guard().total_dispatches
    }

    /// Total GPU fuel billed across all dispatches.
    pub fn total_gpu_fuel_used(&self) -> u64 {
        self.state_guard().total_gpu_fuel_used
    }

    /// Total VRAM byte-milliseconds billed across all dispatches.
    pub fn total_vram_bytes_ms(&self) -> u64 {
        self.state_guard().total_vram_bytes_ms
    }

    /// Executes a validated sans-IO `GpuDispatchNeed` directly and returns its deterministic
    /// `GpuDispatchOutcome` billing receipt.
    pub fn execute_need(&self, need: GpuDispatchNeed) -> Result<GpuDispatchOutcome, GpuError> {
        need.validate(&self.limits)?;
        let mut st = self
            .state
            .try_lock()
            .ok_or(GpuError::BackendTableFull { table: "vocoder_backend_lock", capacity: 1 })?;
        Ok(self.run_need_locked(&mut st, &need))
    }

    fn run_need_locked(&self, st: &mut BackendState, need: &GpuDispatchNeed) -> GpuDispatchOutcome {
        let receipt = match self.dispatch_stage_kernel(st, need) {
            Some(receipt) => receipt,
            None => GpuDispatchOutcome {
                gpu_fuel_used: 0,
                vram_bytes_ms: 0,
                status: GpuDispatchStatus::DeviceRejected,
            },
        };
        st.total_dispatches = st.total_dispatches.saturating_add(1);
        st.total_gpu_fuel_used = st.total_gpu_fuel_used.saturating_add(receipt.gpu_fuel_used);
        st.total_vram_bytes_ms = st.total_vram_bytes_ms.saturating_add(receipt.vram_bytes_ms);
        receipt
    }

    fn dispatch_stage_kernel(
        &self,
        st: &mut BackendState,
        need: &GpuDispatchNeed,
    ) -> Option<GpuDispatchOutcome> {
        let stage = VocoderStage::from_kernel_id(need.kernel_id)?;
        let out_slot = match stage {
            VocoderStage::Conv1D | VocoderStage::LayerNorm | VocoderStage::OverlapAddIstft => 3,
            VocoderStage::Gelu | VocoderStage::HarmonicOscillatorBank => 2,
        };
        if need.kind != GpuDispatchKind::Compute || need.binding_count != out_slot + 1
            || need.workgroup_size != stage.workgroup_size()
            || need.uniform_schema_hash != stage_uniform_schema_hash(stage).as_u128()
            || usize::from(need.uniform_len) != need.uniform_slice().len()
        {
            return None;
        }
        let dst = st.binding(need, out_slot, BindingAccess::ReadWrite)?;
        let mut bytes = 0u64;
        for b in need.bindings.iter().flatten() {
            if b.slot != out_slot && b.buf_id == dst.id {
                return None;
            }
            bytes = bytes.checked_add(b.byte_len)?;
        }
        if need.vram_bytes_bound != bytes {
            return None;
        }

        // Every operand is nonempty and fits in full. Read all inputs before
        // writing anything, even when rejecting malformed raw dispatch records.
        let mut a_buf = [0.0_f32; MAX_SCRATCH];
        let mut b_buf = [0.0_f32; MAX_SCRATCH];
        let mut c_buf = [0.0_f32; MAX_SCRATCH];
        let mut out_buf = [0.0_f32; MAX_SCRATCH];
        let a = st.read_f32_slice(need, 0, &mut a_buf)?;
        let b = st.read_f32_slice(need, 1, &mut b_buf)?;
        let c = if out_slot == 3 { st.read_f32_slice(need, 2, &mut c_buf)? } else { &[] };
        let out = out_buf.get_mut(..dst.len / 4)?;
        let groups = need.total_workgroups()?;
        let fuel = groups.checked_mul(self.fuel_per_workgroup)?;
        let vram_bytes_ms = bytes.checked_mul(groups)?;
        if fuel > need.gpu_fuel_budget {
            return Some(GpuDispatchOutcome {
                gpu_fuel_used: need.gpu_fuel_budget,
                vram_bytes_ms,
                status: GpuDispatchStatus::FuelExhausted,
            });
        }

        let grid_matches = |n: u32| need.grid == dispatch_grid(n, need.workgroup_size);
        let Ok(words) = try_pod_read_unaligned::<[u32; 4]>(need.uniform_slice()) else {
            return None;
        };
        // The kernels validate all dimensions and operands before writing.
        // Only publish scratch output after a successful kernel invocation.
        let result = match stage {
            VocoderStage::Conv1D => {
                let u = Conv1DUniform::from(words);
                if !grid_matches(u.seq_len.checked_mul(u.out_channels)?) {
                    return None;
                }
                kernel_conv1d_exec(a, b, c, out, u)
            }
            VocoderStage::LayerNorm => {
                let u = LayerNormUniform::from(words);
                if !grid_matches(u.seq_len) {
                    return None;
                }
                kernel_layer_norm_exec(a, b, c, out, u)
            }
            VocoderStage::Gelu => {
                let u = GeluUniform::from(words);
                if !grid_matches(u.len) {
                    return None;
                }
                kernel_gelu_exec(a, b, out, u)
            }
            VocoderStage::HarmonicOscillatorBank => {
                let u = HarmonicOscUniform::from(words);
                if !grid_matches(u.seq_len.checked_mul(u.hop_len)?) {
                    return None;
                }
                kernel_harmonic_osc_exec(a, b, out, u)
            }
            VocoderStage::OverlapAddIstft => {
                let u = IstftUniform::from(words);
                if !grid_matches(u.seq_len) {
                    return None;
                }
                kernel_overlap_add_istft_exec(a, b, c, out, u)
            }
        };
        if result.is_err() {
            return None;
        }
        let raw = st.pool.get_mut(dst.offset..)?.get_mut(..dst.len)?;
        for (chunk, val) in raw.chunks_exact_mut(4).zip(out.iter()) {
            chunk.copy_from_slice(bytes_of(val));
        }
        Some(GpuDispatchOutcome {
            gpu_fuel_used: fuel,
            vram_bytes_ms,
            status: GpuDispatchStatus::Completed,
        })
    }
}

impl GpuBackend for VocoderComputeBackend {
    fn alloc_vram(&self, byte_len: u64, max_buffer_bytes: u64) -> Result<GpuBufId, GpuError> {
        let mut st = self
            .state
            .try_lock()
            .ok_or(GpuError::BackendTableFull { table: "vocoder_backend_lock", capacity: 1 })?;
        let quota = self.limits.max_buffer_bytes.min(max_buffer_bytes);
        let next_vram =
            st.vram_bytes.checked_add(byte_len).ok_or(GpuError::BufferQuotaExceeded {
                limit: quota,
                used: st.vram_bytes,
                asked: byte_len,
            })?;
        if next_vram > quota {
            return Err(GpuError::BufferQuotaExceeded {
                limit: quota,
                used: st.vram_bytes,
                asked: byte_len,
            });
        }
        let state = &mut *st;
        let free = state.buffers.iter_mut().find(|s| s.is_none()).ok_or(GpuError::BackendTableFull {
            table: "vocoder_buffers",
            capacity: MAX_VOCODER_BUFFERS,
        })?;
        let Ok(len_usize) = usize::try_from(byte_len) else {
            return Err(GpuError::OutOfMemory { asked: byte_len });
        };
        if len_usize > VOCODER_VRAM_POOL_BYTES.saturating_sub(state.pool_used) {
            return Err(GpuError::OutOfMemory { asked: byte_len });
        }

        let next_id = state.next_buf_id.checked_add(1).ok_or(GpuError::BackendTableFull {
            table: "vocoder_buffer_ids",
            capacity: MAX_VOCODER_BUFFERS,
        })?;
        let start = state.pool_used;
        let end = start.checked_add(len_usize).ok_or(GpuError::OutOfMemory { asked: byte_len })?;
        let id = GpuBufId::from_raw(state.next_buf_id);
        state.pool.get_mut(start..end).ok_or(GpuError::OutOfMemory { asked: byte_len })?.fill(0);
        *free = Some(BufSlot { id, byte_len, offset: start, len: len_usize });
        state.pool_used = end;
        state.next_buf_id = next_id;
        state.vram_bytes = next_vram;
        state.live_buffers = state.live_buffers.saturating_add(1);
        Ok(id)
    }

    fn free_vram(&self, id: GpuBufId, byte_len: u64) -> Result<(), GpuError> {
        let mut st = self.state_guard();
        let used = st.pool_used;
        let entry = st.buffers.iter_mut().find(|s| matches!(s, Some(buf) if buf.id == id))
            .ok_or(GpuError::UnknownBuffer { buf_id: id })?;
        let slot = (*entry).ok_or(GpuError::UnknownBuffer { buf_id: id })?;
        if byte_len != slot.byte_len {
            return Err(GpuError::LengthMismatch {
                expected: slot.len,
                actual: usize::try_from(byte_len).unwrap_or(usize::MAX),
            });
        }
        let end = slot.offset.checked_add(slot.len)
            .filter(|&end| end <= used && used <= VOCODER_VRAM_POOL_BYTES)
            .ok_or(GpuError::UnknownBuffer { buf_id: id })?;
        *entry = None;
        if slot.len > 0 {
            st.pool.copy_within(end..used, slot.offset);
            st.pool_used -= slot.len;
            for other in st.buffers.iter_mut().flatten() {
                if other.offset >= end {
                    other.offset -= slot.len;
                }
            }
        }
        st.live_buffers -= 1;
        st.vram_bytes -= slot.byte_len;
        Ok(())
    }

    fn write_vram(&self, id: GpuBufId, bytes: &[u8]) -> Result<(), GpuError> {
        let mut st = self
            .state
            .try_lock()
            .ok_or(GpuError::BackendTableFull { table: "vocoder_backend_lock", capacity: 1 })?;
        let slot = st.find_buf(id).ok_or(GpuError::UnknownBuffer { buf_id: id })?;
        if bytes.len() != slot.len {
            return Err(GpuError::LengthMismatch { expected: slot.len, actual: bytes.len() });
        }
        st.pool.get_mut(slot.offset..).and_then(|tail| tail.get_mut(..slot.len))
            .ok_or(GpuError::UnknownBuffer { buf_id: id })?.copy_from_slice(bytes);
        Ok(())
    }

    fn read_vram(&self, id: GpuBufId, dst: &mut [u8]) -> Result<(), GpuError> {
        let st = self
            .state
            .try_lock()
            .ok_or(GpuError::BackendTableFull { table: "vocoder_backend_lock", capacity: 1 })?;
        let slot = st.find_buf(id).ok_or(GpuError::UnknownBuffer { buf_id: id })?;
        if dst.len() != slot.len {
            return Err(GpuError::LengthMismatch { expected: slot.len, actual: dst.len() });
        }
        let src = st.pool.get(slot.offset..).and_then(|tail| tail.get(..slot.len))
            .ok_or(GpuError::UnknownBuffer { buf_id: id })?;
        dst.copy_from_slice(src);
        Ok(())
    }

    fn build_accel_struct(
        &self,
        _geometry_id: GpuBufId,
        _primitive_count: u32,
        _max_buffer_bytes: u64,
    ) -> Result<(AccelStructId, u64), GpuError> {
        Err(GpuError::RayTracingUnsupported)
    }

    fn free_accel_struct(&self, id: AccelStructId, _byte_len: u64) -> Result<(), GpuError> {
        Err(GpuError::UnknownAccelStruct { accel_id: id })
    }

    fn submit_need(&self, need: GpuDispatchNeed) -> Result<SubmissionId, GpuError> {
        need.validate(&self.limits)?;
        if need.kind != GpuDispatchKind::Compute {
            return Err(GpuError::RayTracingUnsupported);
        }
        let mut st = self
            .state
            .try_lock()
            .ok_or(GpuError::BackendTableFull { table: "vocoder_backend_lock", capacity: 1 })?;
        let state = &mut *st;
        let free = state.submissions.iter_mut().find(|s| s.is_none()).ok_or(GpuError::BackendTableFull {
            table: "vocoder_submissions",
            capacity: MAX_VOCODER_SUBMISSIONS,
        })?;
        let id = SubmissionId::from_raw(state.next_sub_id);
        let next_id = state.next_sub_id.checked_add(1).ok_or(GpuError::BackendTableFull {
            table: "vocoder_submission_ids",
            capacity: MAX_VOCODER_SUBMISSIONS,
        })?;
        *free = Some(SubSlot { id, need });
        state.next_sub_id = next_id;
        state.in_flight_dma = state.in_flight_dma.saturating_add(1);
        Ok(id)
    }

    fn complete_submission(&self, id: SubmissionId) -> Result<GpuDispatchOutcome, GpuError> {
        let mut st = self.state_guard();
        let slot = st
            .submissions
            .iter_mut()
            .find(|s| matches!(s, Some(slot) if slot.id == id))
            .and_then(|entry| entry.take())
            .ok_or(GpuError::UnknownSubmission { sub_id: id })?;
        let outcome = self.run_need_locked(&mut st, &slot.need);
        st.in_flight_dma = st.in_flight_dma.saturating_sub(1);
        Ok(outcome)
    }

    fn vram_bytes(&self) -> u64 {
        self.state_guard().vram_bytes
    }

    fn live_buffers(&self) -> u32 {
        self.state_guard().live_buffers
    }

    fn live_accel_structs(&self) -> u32 {
        0
    }

    fn in_flight_dma(&self) -> u32 {
        self.state_guard().in_flight_dma
    }
}

impl Handler<GpuDispatchNeed> for VocoderComputeBackend {
    type Error = GpuError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: GpuDispatchNeed,
        #[blaze::consumes] deliver: impl FnOnce(Perform<GpuDispatchOutcome>) -> Out,
    ) -> Result<Out, Self::Error> {
        let outcome = self.execute_need(request)?;
        Ok(deliver(Perform::Answered(outcome)))
    }
}

// =================================================================================================
// 6. End-to-End GPU Vocoder Dispatch Graph & Bit-Exact CPU Reference Executor
// =================================================================================================

/// Result of running the 5-stage neural TTS vocoder through `bstd::gpu`.
#[derive(Debug)]
#[blaze::linear]
pub struct VocoderGpuResult {
    /// Synthesized mono `f32` audio downloaded from the final `GpuBuf<f32>`.
    pub samples: CompactVec<f32>,
    /// All 5 validated sans-IO `GpuDispatchNeed` records produced by `DispatchEncoder`.
    pub dispatch_needs: [GpuDispatchNeed; 5],
    /// Deterministic `GpuDispatchOutcome` billing receipts from `GpuSubmission::wait`.
    pub outcomes: [GpuDispatchOutcome; 5],
    /// Total GPU fuel consumed across all 5 dispatches.
    pub total_gpu_fuel: u64,
    /// Total VRAM byte-milliseconds accrued across all 5 dispatches.
    pub total_vram_bytes_ms: u64,
}

impl VocoderGpuResult {
    /// Releases the output sample buffer back into `alloc`.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.samples.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for VocoderGpuResult {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        with alloc = alloc { self.free() }
    }
}

/// Extracts `VOCODER_IN_CHANNELS` (`8`) normalized acoustic features + `f0_hz` per prosody frame.
/// Returns `OutputLimitExceeded` if the feature matrix exceeds the synthesis element limit.
pub fn extract_acoustic_features(
    frames: &[ProsodyFrame],
) -> Result<(CompactVec<f32>, CompactVec<f32>), TtsError> using alloc: Alloc<'_> {
    let limit = crate::synth::MAX_SYNTH_SAMPLES;
    if frames.len() > limit / VOCODER_IN_CHANNELS {
        return Err(TtsError::OutputLimitExceeded { what: "acoustic feature elements", limit });
    }
    let mut feats = LinearGuard::new(CompactVec::new(), |v| v.drop_with(alloc));
    feats.try_reserve_exact(frames.len() * VOCODER_IN_CHANNELS).map_err(TtsError::Allocation)?;
    let f0s = CompactVec::try_with_capacity(frames.len()).map_err(TtsError::Allocation)?;
    let mut f0s = LinearGuard::new(f0s, |v| v.drop_with(alloc));
    for frame in frames {
        let frame = frame.bounded();
        let t = formant_target(frame.phoneme).at_progress(frame.progress);
        let features: [f32; VOCODER_IN_CHANNELS] = [
            t.f1_hz / 1000.0, t.f2_hz / 2500.0, t.f3_hz / 3500.0,
            f32_sanitize(frame.f0_hz / 300.0), frame.energy, t.voicing, t.aspiration, t.frication,
        ];
        feats.try_extend_from_slice(&features).map_err(TtsError::Allocation)?;
        f0s.try_push(frame.f0_hz).map_err(|e| TtsError::Allocation(e.why))?;
    }
    Ok((LinearGuard::dismiss(feats), LinearGuard::dismiss(f0s)))
}

/// Projects hidden vocoder activations `[seq_len, hidden_channels]` into harmonic amplitudes,
/// ISTFT log-magnitudes, and ISTFT phases deterministically.
fn project_vocoder_heads(
    hidden: &[f32],
    layout: &VocoderLayout,
) -> Result<(CompactVec<f32>, CompactVec<f32>, CompactVec<f32>), TtsError> using alloc: Alloc<'_> {
    let hid_c = VOCODER_IN_CHANNELS;
    let seq_len = layout.hidden_len / hid_c;
    if seq_len == 0 || hidden.len() != layout.hidden_len || hidden.len() % hid_c != 0 {
        return Err(TtsError::InvalidVocoderConfig);
    }
    let nh = layout.harmonic_len / seq_len;
    let n_bins = layout.spectral_len / seq_len;

    let mut harm_amps = LinearGuard::new(CompactVec::new(), |v| v.drop_with(alloc));
    let mut log_mag = LinearGuard::new(CompactVec::new(), |v| v.drop_with(alloc));
    harm_amps.try_reserve_exact(layout.harmonic_len).map_err(TtsError::Allocation)?;
    log_mag.try_reserve_exact(layout.spectral_len).map_err(TtsError::Allocation)?;
    let phase = CompactVec::try_with_capacity(layout.spectral_len).map_err(TtsError::Allocation)?;
    let mut phase = LinearGuard::new(phase, |v| v.drop_with(alloc));

    for row in hidden.chunks_exact(hid_c) {
        for &v in row.iter().cycle().take(nh) {
            let amp = f32_clamp(0.5 + 0.45 * tanh_f32(v), 0.0, 1.0);
            harm_amps.try_push(amp).map_err(|e| TtsError::Allocation(e.why))?;
        }
        let pairs = row.iter().cycle().zip(row.iter().cycle().skip(3));
        for (k, (&v0, &v1)) in pairs.take(n_bins).enumerate() {
            let rolloff = -0.14 * usize_to_f32(k);
            let lm = f32_clamp(-1.8 + 0.85 * tanh_f32(v0) + rolloff, -6.0, 0.5);
            let ph = PI_F32 * tanh_f32(v1 * 0.75);
            log_mag.try_push(lm).map_err(|e| TtsError::Allocation(e.why))?;
            phase.try_push(ph).map_err(|e| TtsError::Allocation(e.why))?;
        }
    }
    Ok((LinearGuard::dismiss(harm_amps), LinearGuard::dismiss(log_mag), LinearGuard::dismiss(phase)))
}

const fn dispatch_grid(n: u32, workgroup_size: [u32; 3]) -> [u32; 3] {
    let [width, _, _] = workgroup_size;
    let groups = if width == 0 || n == 0 { 1 } else { ((n - 1) / width) + 1 };
    [groups, 1, 1]
}

/// Runs the full 5-stage neural TTS vocoder (`Conv1D` -> `LayerNorm` -> `GELU` ->
/// `HarmonicOscillatorBank` -> `OverlapAddIstft`) using Blaze's CPU `bstd::gpu` capability,
/// linear `GpuBuf<f32>` VRAM handles, borrow-checked `DispatchEncoder`, and `GpuSubmission::wait`.
/// The backend must implement the five stage IDs as [`VocoderComputeBackend`] does.
/// Hardware execution is rejected because the emitted shaders only probe the ABI.
pub fn run_vocoder_gpu<B: GpuBackend>(
    gpu: &Gpu,
    backend: &B,
    kernels: &VocoderKernelBundle,
    weights: &QuantizedWeightTable,
    frames: &[ProsodyFrame],
) -> Result<VocoderGpuResult, TtsError> using alloc: Alloc<'_> {
    if frames.is_empty() {
        return Err(TtsError::EmptyInput);
    }
    if gpu.backend() != bstd::gpu::Backend::Cpu {
        return Err(TtsError::InvalidVocoderConfig);
    }
    // The public bundle can be rearranged after verification. A stage and its
    // own schema can agree with each other while occupying the wrong slot.
    for (stage, slot) in [
        (VocoderStage::Conv1D, &kernels.conv1d),
        (VocoderStage::LayerNorm, &kernels.layer_norm),
        (VocoderStage::Gelu, &kernels.gelu),
        (VocoderStage::HarmonicOscillatorBank, &kernels.harmonic_osc),
        (VocoderStage::OverlapAddIstft, &kernels.istft),
    ] {
        if slot.stage != stage
            || slot.shader_id != stage.shader_id()
            || slot.kernel_ref.kernel_id() != slot.shader_id.as_u128()
            || slot.uniform_schema_hash != stage_uniform_schema_hash(stage)
            || slot.kernel_ref.uniform_schema_hash() != slot.uniform_schema_hash.as_u128()
            || slot.kernel_ref.workgroup_size() != stage.workgroup_size()
            || slot.kernel_ref.safety_cert_digest() != slot.safety_cert.digest
        {
            return Err(TtsError::KernelVerificationFailed { stage: stage.entry_name() });
        }
    }
    let cfg = weights.config;
    let seq_usize = frames.len();
    let layout = weights.layout(seq_usize, MAX_SCRATCH)?;
    let VocoderLayout { seq_u32, hidden_len_u32, hidden_len, exc_len, out_len, .. } = layout;

    let (feats_raw, f0s_raw) = extract_acoustic_features(frames)?;
    let feats = LinearGuard::new(feats_raw, |v| v.drop_with(alloc));
    let f0s = LinearGuard::new(f0s_raw, |v| v.drop_with(alloc));
    let conv_w =
        LinearGuard::new(weights.dequantize_tensor("conv1d.weight")?, |v| v.drop_with(alloc));
    let conv_b =
        LinearGuard::new(weights.dequantize_tensor("conv1d.bias")?, |v| v.drop_with(alloc));
    let ln_gamma =
        LinearGuard::new(weights.dequantize_tensor("layernorm.gamma")?, |v| v.drop_with(alloc));
    let ln_beta =
        LinearGuard::new(weights.dequantize_tensor("layernorm.beta")?, |v| v.drop_with(alloc));

    // Guards release buffers on early returns. Normal releases propagate backend errors.
    let release = |buf: bstd::gpu::GpuBuf<f32>| buf.drop_with((gpu, backend));

    // Stage 1: Conv1D on GPU
    let buf_in = LinearGuard::new(
        gpu.alloc_buf_from_slice(backend, feats.as_slice()).map_err(TtsError::Gpu)?,
        release,
    );
    let buf_cw = LinearGuard::new(
        gpu.alloc_buf_from_slice(backend, conv_w.as_slice()).map_err(TtsError::Gpu)?,
        release,
    );
    let buf_cb = LinearGuard::new(
        gpu.alloc_buf_from_slice(backend, conv_b.as_slice()).map_err(TtsError::Gpu)?,
        release,
    );
    let mut buf_conv_out = LinearGuard::new(
        gpu.alloc_buf::<f32, B>(backend, hidden_len).map_err(TtsError::Gpu)?,
        release,
    );

    let u_conv = Conv1DUniform {
        in_channels: cfg.in_channels,
        out_channels: cfg.hidden_channels,
        seq_len: seq_u32,
        kernel_size: cfg.kernel_size,
    };
    let (need_conv, out_conv) = {
        let mut enc = bstd::gpu::DispatchEncoder::new(&kernels.conv1d.kernel_ref);
        enc.bind_ro(0, &buf_in).map_err(TtsError::Gpu)?;
        enc.bind_ro(1, &buf_cw).map_err(TtsError::Gpu)?;
        enc.bind_ro(2, &buf_cb).map_err(TtsError::Gpu)?;
        enc.bind_rw(3, &mut buf_conv_out).map_err(TtsError::Gpu)?;
        enc.bind_uniform(kernels.conv1d.uniform_schema_hash.as_u128(), &<[u32; 4]>::from(u_conv))
            .map_err(TtsError::Gpu)?;
        let grid = dispatch_grid(
            seq_u32.saturating_mul(cfg.hidden_channels),
            kernels.conv1d.kernel_ref.workgroup_size(),
        );
        let sub = enc
            .submit(gpu, backend, grid, u64::from(kernels.conv1d.kernel_ref.max_gpu_fuel()))
            .map_err(TtsError::Gpu)?;
        let need = *sub.need();
        let outcome = GpuSubmission::wait(sub, gpu, backend).map_err(TtsError::Gpu)?;
        if outcome.status != GpuDispatchStatus::Completed {
            return Err(TtsError::VocoderDispatchFailed {
                stage: VocoderStage::Conv1D.entry_name(),
                status: outcome.status,
            });
        }
        (need, outcome)
    };
    LinearGuard::dismiss(buf_cw).free(gpu, backend).map_err(TtsError::Gpu)?;
    LinearGuard::dismiss(buf_cb).free(gpu, backend).map_err(TtsError::Gpu)?;

    // Stage 2: LayerNorm on GPU
    let buf_lg = LinearGuard::new(
        gpu.alloc_buf_from_slice(backend, ln_gamma.as_slice()).map_err(TtsError::Gpu)?,
        release,
    );
    let buf_lb = LinearGuard::new(
        gpu.alloc_buf_from_slice(backend, ln_beta.as_slice()).map_err(TtsError::Gpu)?,
        release,
    );
    let mut buf_ln_out = LinearGuard::new(
        gpu.alloc_buf::<f32, B>(backend, hidden_len).map_err(TtsError::Gpu)?,
        release,
    );

    let u_ln = LayerNormUniform {
        seq_len: seq_u32,
        channels: cfg.hidden_channels,
        eps_bits: 1.0e-5_f32.to_bits(),
        pad0: 0,
    };
    let (need_ln, out_ln) = {
        let mut enc = bstd::gpu::DispatchEncoder::new(&kernels.layer_norm.kernel_ref);
        enc.bind_ro(0, &buf_conv_out).map_err(TtsError::Gpu)?;
        enc.bind_ro(1, &buf_lg).map_err(TtsError::Gpu)?;
        enc.bind_ro(2, &buf_lb).map_err(TtsError::Gpu)?;
        enc.bind_rw(3, &mut buf_ln_out).map_err(TtsError::Gpu)?;
        enc.bind_uniform(kernels.layer_norm.uniform_schema_hash.as_u128(), &<[u32; 4]>::from(u_ln))
            .map_err(TtsError::Gpu)?;
        let grid = dispatch_grid(seq_u32, kernels.layer_norm.kernel_ref.workgroup_size());
        let sub = enc
            .submit(gpu, backend, grid, u64::from(kernels.layer_norm.kernel_ref.max_gpu_fuel()))
            .map_err(TtsError::Gpu)?;
        let need = *sub.need();
        let outcome = GpuSubmission::wait(sub, gpu, backend).map_err(TtsError::Gpu)?;
        if outcome.status != GpuDispatchStatus::Completed {
            return Err(TtsError::VocoderDispatchFailed {
                stage: VocoderStage::LayerNorm.entry_name(),
                status: outcome.status,
            });
        }
        (need, outcome)
    };
    LinearGuard::dismiss(buf_lg).free(gpu, backend).map_err(TtsError::Gpu)?;
    LinearGuard::dismiss(buf_lb).free(gpu, backend).map_err(TtsError::Gpu)?;
    LinearGuard::dismiss(buf_conv_out).free(gpu, backend).map_err(TtsError::Gpu)?;

    // Stage 3: GELU + Residual on GPU
    let mut buf_gelu_out = LinearGuard::new(
        gpu.alloc_buf::<f32, B>(backend, hidden_len).map_err(TtsError::Gpu)?,
        release,
    );
    let u_gelu = GeluUniform {
        len: hidden_len_u32,
        residual_scale_bits: 0.25_f32.to_bits(),
        pad0: 0,
        pad1: 0,
    };
    let (need_gelu, out_gelu) = {
        let mut enc = bstd::gpu::DispatchEncoder::new(&kernels.gelu.kernel_ref);
        enc.bind_ro(0, &buf_ln_out).map_err(TtsError::Gpu)?;
        enc.bind_ro(1, &buf_in).map_err(TtsError::Gpu)?;
        enc.bind_rw(2, &mut buf_gelu_out).map_err(TtsError::Gpu)?;
        enc.bind_uniform(kernels.gelu.uniform_schema_hash.as_u128(), &<[u32; 4]>::from(u_gelu))
            .map_err(TtsError::Gpu)?;
        let grid = dispatch_grid(u_gelu.len, kernels.gelu.kernel_ref.workgroup_size());
        let sub = enc
            .submit(gpu, backend, grid, u64::from(kernels.gelu.kernel_ref.max_gpu_fuel()))
            .map_err(TtsError::Gpu)?;
        let need = *sub.need();
        let outcome = GpuSubmission::wait(sub, gpu, backend).map_err(TtsError::Gpu)?;
        if outcome.status != GpuDispatchStatus::Completed {
            return Err(TtsError::VocoderDispatchFailed {
                stage: VocoderStage::Gelu.entry_name(),
                status: outcome.status,
            });
        }
        (need, outcome)
    };
    LinearGuard::dismiss(buf_ln_out).free(gpu, backend).map_err(TtsError::Gpu)?;
    LinearGuard::dismiss(buf_in).free(gpu, backend).map_err(TtsError::Gpu)?;

    // Download hidden activations to feed harmonic & ISTFT heads.
    let mut hidden_host = LinearGuard::new(alloc_zero_f32(hidden_len)?, |v| v.drop_with(alloc));
    buf_gelu_out.download(gpu, backend, hidden_host.as_mut_slice()).map_err(TtsError::Gpu)?;
    LinearGuard::dismiss(buf_gelu_out).free(gpu, backend).map_err(TtsError::Gpu)?;

    let (harm_raw, mag_raw, phase_raw) =
        project_vocoder_heads(hidden_host.as_slice(), &layout)?;
    drop(hidden_host);
    let harm_amps = LinearGuard::new(harm_raw, |v| v.drop_with(alloc));
    let log_mag = LinearGuard::new(mag_raw, |v| v.drop_with(alloc));
    let phase = LinearGuard::new(phase_raw, |v| v.drop_with(alloc));

    // Stage 4: HarmonicOscillatorBank on GPU
    let buf_f0 = LinearGuard::new(
        gpu.alloc_buf_from_slice(backend, f0s.as_slice()).map_err(TtsError::Gpu)?,
        release,
    );
    let buf_amps = LinearGuard::new(
        gpu.alloc_buf_from_slice(backend, harm_amps.as_slice()).map_err(TtsError::Gpu)?,
        release,
    );
    let mut buf_exc =
        LinearGuard::new(gpu.alloc_buf::<f32, B>(backend, exc_len).map_err(TtsError::Gpu)?, release);
    let u_harm = HarmonicOscUniform {
        seq_len: seq_u32,
        hop_len: cfg.hop_len,
        n_harmonics: cfg.n_harmonics,
        sample_rate_hz: cfg.sample_rate_hz,
    };
    let (need_harm, out_harm) = {
        let mut enc = bstd::gpu::DispatchEncoder::new(&kernels.harmonic_osc.kernel_ref);
        enc.bind_ro(0, &buf_f0).map_err(TtsError::Gpu)?;
        enc.bind_ro(1, &buf_amps).map_err(TtsError::Gpu)?;
        enc.bind_rw(2, &mut buf_exc).map_err(TtsError::Gpu)?;
        enc.bind_uniform(kernels.harmonic_osc.uniform_schema_hash.as_u128(), &<[u32; 4]>::from(u_harm))
            .map_err(TtsError::Gpu)?;
        let grid = dispatch_grid(
            seq_u32.saturating_mul(cfg.hop_len),
            kernels.harmonic_osc.kernel_ref.workgroup_size(),
        );
        let sub = enc
            .submit(gpu, backend, grid, u64::from(kernels.harmonic_osc.kernel_ref.max_gpu_fuel()))
            .map_err(TtsError::Gpu)?;
        let need = *sub.need();
        let outcome = GpuSubmission::wait(sub, gpu, backend).map_err(TtsError::Gpu)?;
        if outcome.status != GpuDispatchStatus::Completed {
            return Err(TtsError::VocoderDispatchFailed {
                stage: VocoderStage::HarmonicOscillatorBank.entry_name(),
                status: outcome.status,
            });
        }
        (need, outcome)
    };
    LinearGuard::dismiss(buf_f0).free(gpu, backend).map_err(TtsError::Gpu)?;
    LinearGuard::dismiss(buf_amps).free(gpu, backend).map_err(TtsError::Gpu)?;

    // Stage 5: OverlapAddIstft on GPU
    let buf_mag = LinearGuard::new(
        gpu.alloc_buf_from_slice(backend, log_mag.as_slice()).map_err(TtsError::Gpu)?,
        release,
    );
    let buf_ph = LinearGuard::new(
        gpu.alloc_buf_from_slice(backend, phase.as_slice()).map_err(TtsError::Gpu)?,
        release,
    );
    let mut buf_audio =
        LinearGuard::new(gpu.alloc_buf::<f32, B>(backend, out_len).map_err(TtsError::Gpu)?, release);
    let u_istft = IstftUniform {
        seq_len: seq_u32,
        n_fft: cfg.n_fft,
        hop_len: cfg.hop_len,
        n_bins: cfg.n_bins(),
    };
    let (need_istft, out_istft) = {
        let mut enc = bstd::gpu::DispatchEncoder::new(&kernels.istft.kernel_ref);
        enc.bind_ro(0, &buf_mag).map_err(TtsError::Gpu)?;
        enc.bind_ro(1, &buf_ph).map_err(TtsError::Gpu)?;
        enc.bind_ro(2, &buf_exc).map_err(TtsError::Gpu)?;
        enc.bind_rw(3, &mut buf_audio).map_err(TtsError::Gpu)?;
        enc.bind_uniform(kernels.istft.uniform_schema_hash.as_u128(), &<[u32; 4]>::from(u_istft))
            .map_err(TtsError::Gpu)?;
        let grid = dispatch_grid(seq_u32, kernels.istft.kernel_ref.workgroup_size());
        let sub = enc
            .submit(gpu, backend, grid, u64::from(kernels.istft.kernel_ref.max_gpu_fuel()))
            .map_err(TtsError::Gpu)?;
        let need = *sub.need();
        let outcome = GpuSubmission::wait(sub, gpu, backend).map_err(TtsError::Gpu)?;
        if outcome.status != GpuDispatchStatus::Completed {
            return Err(TtsError::VocoderDispatchFailed {
                stage: VocoderStage::OverlapAddIstft.entry_name(),
                status: outcome.status,
            });
        }
        (need, outcome)
    };

    let mut samples = LinearGuard::new(alloc_zero_f32(out_len)?, |v| v.drop_with(alloc));
    buf_audio.download(gpu, backend, samples.as_mut_slice()).map_err(TtsError::Gpu)?;
    // A caller-provided backend can report completion for arbitrary bytes.
    for sample in samples.as_mut_slice() {
        *sample = f32_clamp(f32_sanitize(*sample), -0.98, 0.98);
    }

    // Explicitly free every remaining linear GPU buffer and host staging buffer.
    LinearGuard::dismiss(buf_audio).free(gpu, backend).map_err(TtsError::Gpu)?;
    LinearGuard::dismiss(buf_mag).free(gpu, backend).map_err(TtsError::Gpu)?;
    LinearGuard::dismiss(buf_ph).free(gpu, backend).map_err(TtsError::Gpu)?;
    LinearGuard::dismiss(buf_exc).free(gpu, backend).map_err(TtsError::Gpu)?;

    drop(harm_amps);
    drop(log_mag);
    drop(phase);
    drop(feats);
    drop(f0s);
    drop(conv_w);
    drop(conv_b);
    drop(ln_gamma);
    drop(ln_beta);

    let outcomes = [out_conv, out_ln, out_gelu, out_harm, out_istft];
    let mut total_gpu_fuel = 0u64;
    let mut total_vram_bytes_ms = 0u64;
    for o in outcomes {
        total_gpu_fuel = total_gpu_fuel.saturating_add(o.gpu_fuel_used);
        total_vram_bytes_ms = total_vram_bytes_ms.saturating_add(o.vram_bytes_ms);
    }

    Ok(VocoderGpuResult {
        samples: LinearGuard::dismiss(samples),
        dispatch_needs: [need_conv, need_ln, need_gelu, need_harm, need_istft],
        outcomes,
        total_gpu_fuel,
        total_vram_bytes_ms,
    })
}

/// Bit-exact deterministic CPU reference executor over the exact same 5 vocoder stages and
/// quantized weight table (used to prove GPU-dispatch ↔ CPU-reference parity).
pub fn run_vocoder_cpu_reference(
    weights: &QuantizedWeightTable,
    frames: &[ProsodyFrame],
) -> Result<CompactVec<f32>, TtsError> using alloc: Alloc<'_> {
    if frames.is_empty() {
        return Err(TtsError::EmptyInput);
    }
    let cfg = weights.config;
    let seq_usize = frames.len();
    let layout = weights.layout(seq_usize, crate::synth::MAX_SYNTH_SAMPLES)?;
    let VocoderLayout { seq_u32, hidden_len_u32, hidden_len, exc_len, out_len, .. } = layout;

    let (feats_raw, f0s_raw) = extract_acoustic_features(frames)?;
    let feats = LinearGuard::new(feats_raw, |v| v.drop_with(alloc));
    let f0s = LinearGuard::new(f0s_raw, |v| v.drop_with(alloc));
    let conv_w =
        LinearGuard::new(weights.dequantize_tensor("conv1d.weight")?, |v| v.drop_with(alloc));
    let conv_b =
        LinearGuard::new(weights.dequantize_tensor("conv1d.bias")?, |v| v.drop_with(alloc));
    let ln_gamma =
        LinearGuard::new(weights.dequantize_tensor("layernorm.gamma")?, |v| v.drop_with(alloc));
    let ln_beta =
        LinearGuard::new(weights.dequantize_tensor("layernorm.beta")?, |v| v.drop_with(alloc));

    let mut conv_out = LinearGuard::new(alloc_zero_f32(hidden_len)?, |v| v.drop_with(alloc));
    kernel_conv1d_exec(
        feats.as_slice(),
        conv_w.as_slice(),
        conv_b.as_slice(),
        conv_out.as_mut_slice(),
        Conv1DUniform {
            in_channels: cfg.in_channels,
            out_channels: cfg.hidden_channels,
            seq_len: seq_u32,
            kernel_size: cfg.kernel_size,
        },
    )?;

    let mut ln_out = LinearGuard::new(alloc_zero_f32(hidden_len)?, |v| v.drop_with(alloc));
    kernel_layer_norm_exec(
        conv_out.as_slice(),
        ln_gamma.as_slice(),
        ln_beta.as_slice(),
        ln_out.as_mut_slice(),
        LayerNormUniform {
            seq_len: seq_u32,
            channels: cfg.hidden_channels,
            eps_bits: 1.0e-5_f32.to_bits(),
            pad0: 0,
        },
    )?;
    drop(conv_out);

    let mut gelu_out = LinearGuard::new(alloc_zero_f32(hidden_len)?, |v| v.drop_with(alloc));
    kernel_gelu_exec(
        ln_out.as_slice(),
        feats.as_slice(),
        gelu_out.as_mut_slice(),
        GeluUniform {
            len: hidden_len_u32,
            residual_scale_bits: 0.25_f32.to_bits(),
            pad0: 0,
            pad1: 0,
        },
    )?;
    drop(ln_out);

    let (harm_raw, mag_raw, phase_raw) =
        project_vocoder_heads(gelu_out.as_slice(), &layout)?;
    drop(gelu_out);
    let harm_amps = LinearGuard::new(harm_raw, |v| v.drop_with(alloc));
    let log_mag = LinearGuard::new(mag_raw, |v| v.drop_with(alloc));
    let phase = LinearGuard::new(phase_raw, |v| v.drop_with(alloc));

    let mut exc = LinearGuard::new(alloc_zero_f32(exc_len)?, |v| v.drop_with(alloc));
    kernel_harmonic_osc_exec(
        f0s.as_slice(),
        harm_amps.as_slice(),
        exc.as_mut_slice(),
        HarmonicOscUniform {
            seq_len: seq_u32,
            hop_len: cfg.hop_len,
            n_harmonics: cfg.n_harmonics,
            sample_rate_hz: cfg.sample_rate_hz,
        },
    )?;

    let mut audio = LinearGuard::new(alloc_zero_f32(out_len)?, |v| v.drop_with(alloc));
    kernel_overlap_add_istft_exec(
        log_mag.as_slice(),
        phase.as_slice(),
        exc.as_slice(),
        audio.as_mut_slice(),
        IstftUniform {
            seq_len: seq_u32,
            n_fft: cfg.n_fft,
            hop_len: cfg.hop_len,
            n_bins: cfg.n_bins(),
        },
    )?;

    drop(exc);
    drop(harm_amps);
    drop(log_mag);
    drop(phase);
    drop(feats);
    drop(f0s);
    drop(conv_w);
    drop(conv_b);
    drop(ln_gamma);
    drop(ln_beta);

    Ok(LinearGuard::dismiss(audio))
}

fn alloc_zero_f32(len: usize) -> Result<CompactVec<f32>, TtsError> using alloc: Alloc<'_> {
    CompactVec::try_from_elem(0.0_f32, len).map_err(TtsError::Allocation)
}
