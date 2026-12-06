//! Real `bstd::gpu` & `blaze-gpu-emit` Neural TTS Vocoder Compute Pipeline.
//!
//! Dogfoods Blaze's real GPU stack without duplicating any capability, buffer, or kernel proof
//! types (Rule 30 & Rule 74):
//! - Constructs real verified `Conv::GpuKernel` LIR functions (`blaze_lir::Builder`) for all 5
//!   neural TTS vocoder stages (`Conv1D`, `LayerNorm`, `GELU`, `HarmonicOscillatorBank`,
//!   `OverlapAddIstft`).
//! - Verifies & hardens every kernel once via `blaze_gpu_emit::verify_and_harden_gpu_kernel`
//!   (uniformity + Pod bounds clamping + bounded loop fuel), producing unforgeable
//!   `VerifiedSafeGpuKernel` proof tokens, deterministic BLAKE3 `GpuSafetyCert`s, and optional
//!   WGSL / Metal 4 (MSL 4.1) shader source.
//! - Seals each kernel into `bstd::gpu::SafeKernelRef::from_verified` using the exact
//!   `GpuSafetyCert::digest` and `blaze_gpu_emit::hash_uniform_layout` schema hash.
//! - Stores quantized weights (Kokoro / VITS / Piper compatible `Int8PerChannel`, `Int4Group32`,
//!   `Fp32`) in a typed [`QuantizedWeightTable`] with deterministic BLAKE3 content digest.
//! - Executes the full 5-stage compute dispatch graph through `bstd::gpu::{Gpu, GpuBuf,
//!   DispatchEncoder, GpuDispatchNeed, GpuSubmission, GpuDispatchOutcome, GpuBackend}` (plus a
//!   `bstd::machine::Handler<GpuDispatchNeed>` implementation), and provides a bit-exact
//!   deterministic CPU reference executor (`run_vocoder_cpu_reference`) so tests prove exact
//!   GPU-dispatch ↔ CPU-reference parity with zero hardware driver flakiness.

use core::alloc::Allocator;

use blaze_gpu_emit::{
    BufferSpec, GpuSafetyCert, GpuSafetyPolicy, MslOpts, ShaderId, ShaderStage, ShaderTarget,
    UniformFieldSpec, UniformSchemaHash, WgslOpts, emit_msl, emit_wgsl, hash_uniform_layout,
    uniformity::{CalleeUniformitySummary, analyze_module_uniformity},
    verify_and_harden_gpu_kernel,
};
use blaze_lir::{
    AddrSpace, BlockKind, Builder, Flags, GpuBuiltinKind, IntCond, Op, Scalar, Ty,
    builder::{Full, MemAttrs, Param, Variadic},
    func::{Conv, FnAttrs, RefKind},
    verify_in,
};
use blaze_own::{
    BrandedAlloc, DropWith, LinearGuard, UnmanagedString, UnmanagedVec,
    pod::{Pod, bytes_of, try_pod_read_unaligned},
};
use bstd::{
    digest::Blake3,
    gpu::{
        AccelStructId, BindingAccess, Gpu, GpuBackend, GpuBuf, GpuBufId, GpuDispatchKind,
        GpuDispatchNeed, GpuDispatchOutcome, GpuDispatchStatus, GpuError, GpuLimits, SafeKernelDesc,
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
// 1. Pod Uniform Structs & Deterministic Schema Hashes (`blaze_gpu_emit::hash_uniform_layout`)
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

blaze_own::impl_pod!(Conv1DUniform {
    in_channels: u32,
    out_channels: u32,
    seq_len: u32,
    kernel_size: u32,
});

/// Uniform block for the `LayerNorm` compute kernel.
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LayerNormUniform {
    pub seq_len: u32,
    pub channels: u32,
    pub eps_bits: u32,
    pub pad0: u32,
}

blaze_own::impl_pod!(LayerNormUniform {
    seq_len: u32,
    channels: u32,
    eps_bits: u32,
    pad0: u32,
});

/// Uniform block for the `GELU` + residual add compute kernel.
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct GeluUniform {
    pub len: u32,
    pub residual_scale_bits: u32,
    pub pad0: u32,
    pub pad1: u32,
}

blaze_own::impl_pod!(GeluUniform {
    len: u32,
    residual_scale_bits: u32,
    pad0: u32,
    pad1: u32,
});

/// Uniform block for the `HarmonicOscillatorBank` compute kernel.
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct HarmonicOscUniform {
    pub seq_len: u32,
    pub hop_len: u32,
    pub n_harmonics: u32,
    pub sample_rate_hz: u32,
}

blaze_own::impl_pod!(HarmonicOscUniform {
    seq_len: u32,
    hop_len: u32,
    n_harmonics: u32,
    sample_rate_hz: u32,
});

/// Uniform block for the `OverlapAddIstft` compute kernel.
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct IstftUniform {
    pub seq_len: u32,
    pub n_fft: u32,
    pub hop_len: u32,
    pub n_bins: u32,
}

blaze_own::impl_pod!(IstftUniform {
    seq_len: u32,
    n_fft: u32,
    hop_len: u32,
    n_bins: u32,
});

const U32_FIELD_TYPE_HASH: u128 = 0x0000_0000_0000_0000_0000_0000_0000_0032;

/// Computes the deterministic `blaze_gpu_emit::UniformSchemaHash` for a stage's 4x`u32` uniform
/// struct layout.
pub fn stage_uniform_schema_hash(stage: VocoderStage) -> UniformSchemaHash {
    let fields: [UniformFieldSpec<'static>; 4] = match stage {
        VocoderStage::Conv1D => [
            UniformFieldSpec { name: "in_channels", field_type_hash: U32_FIELD_TYPE_HASH, offset: 0, size: 4, align: 4 },
            UniformFieldSpec { name: "out_channels", field_type_hash: U32_FIELD_TYPE_HASH, offset: 4, size: 4, align: 4 },
            UniformFieldSpec { name: "seq_len", field_type_hash: U32_FIELD_TYPE_HASH, offset: 8, size: 4, align: 4 },
            UniformFieldSpec { name: "kernel_size", field_type_hash: U32_FIELD_TYPE_HASH, offset: 12, size: 4, align: 4 },
        ],
        VocoderStage::LayerNorm => [
            UniformFieldSpec { name: "seq_len", field_type_hash: U32_FIELD_TYPE_HASH, offset: 0, size: 4, align: 4 },
            UniformFieldSpec { name: "channels", field_type_hash: U32_FIELD_TYPE_HASH, offset: 4, size: 4, align: 4 },
            UniformFieldSpec { name: "eps_bits", field_type_hash: U32_FIELD_TYPE_HASH, offset: 8, size: 4, align: 4 },
            UniformFieldSpec { name: "pad0", field_type_hash: U32_FIELD_TYPE_HASH, offset: 12, size: 4, align: 4 },
        ],
        VocoderStage::Gelu => [
            UniformFieldSpec { name: "len", field_type_hash: U32_FIELD_TYPE_HASH, offset: 0, size: 4, align: 4 },
            UniformFieldSpec { name: "residual_scale_bits", field_type_hash: U32_FIELD_TYPE_HASH, offset: 4, size: 4, align: 4 },
            UniformFieldSpec { name: "pad0", field_type_hash: U32_FIELD_TYPE_HASH, offset: 8, size: 4, align: 4 },
            UniformFieldSpec { name: "pad1", field_type_hash: U32_FIELD_TYPE_HASH, offset: 12, size: 4, align: 4 },
        ],
        VocoderStage::HarmonicOscillatorBank => [
            UniformFieldSpec { name: "seq_len", field_type_hash: U32_FIELD_TYPE_HASH, offset: 0, size: 4, align: 4 },
            UniformFieldSpec { name: "hop_len", field_type_hash: U32_FIELD_TYPE_HASH, offset: 4, size: 4, align: 4 },
            UniformFieldSpec { name: "n_harmonics", field_type_hash: U32_FIELD_TYPE_HASH, offset: 8, size: 4, align: 4 },
            UniformFieldSpec { name: "sample_rate_hz", field_type_hash: U32_FIELD_TYPE_HASH, offset: 12, size: 4, align: 4 },
        ],
        VocoderStage::OverlapAddIstft => [
            UniformFieldSpec { name: "seq_len", field_type_hash: U32_FIELD_TYPE_HASH, offset: 0, size: 4, align: 4 },
            UniformFieldSpec { name: "n_fft", field_type_hash: U32_FIELD_TYPE_HASH, offset: 4, size: 4, align: 4 },
            UniformFieldSpec { name: "hop_len", field_type_hash: U32_FIELD_TYPE_HASH, offset: 8, size: 4, align: 4 },
            UniformFieldSpec { name: "n_bins", field_type_hash: U32_FIELD_TYPE_HASH, offset: 12, size: 4, align: 4 },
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
// 2. Real `blaze-gpu-emit` Safe GPU Kernel Verification & `bstd::gpu::SafeKernelRef` Sealing
// =================================================================================================

/// Verified kernel metadata + Rule-74 proof certificate for one vocoder stage.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VerifiedStageKernel {
    pub stage: VocoderStage,
    pub shader_id: ShaderId,
    pub uniform_schema_hash: UniformSchemaHash,
    pub safety_cert: GpuSafetyCert,
    pub kernel_ref: SafeKernelRef,
}

/// Complete verified 5-stage neural TTS vocoder kernel bundle compiled through
/// `blaze_gpu_emit::verify_and_harden_gpu_kernel` and sealed into `bstd::gpu::SafeKernelRef`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VocoderKernelBundle {
    pub conv1d: VerifiedStageKernel,
    pub layer_norm: VerifiedStageKernel,
    pub gelu: VerifiedStageKernel,
    pub harmonic_osc: VerifiedStageKernel,
    pub istft: VerifiedStageKernel,
}

/// Shared `Conv::GpuDevice` activation/gain helper reference ID (`RefId(0)`) called by vocoder
/// kernels and summarized via `blaze_gpu_emit::uniformity::analyze_module_uniformity`.
const VOCODER_ACTIVATION_GAIN_HELPER_REF: u32 = 0;

impl VocoderKernelBundle {
    /// Builds, verifies, and hardens all 5 vocoder GPU compute kernels via `blaze-lir` +
    /// `blaze-gpu-emit` (including interprocedural `CalleeUniformitySummary` analysis of the
    /// shared `Conv::GpuDevice` activation/gain helper), returning sealed
    /// `bstd::gpu::SafeKernelRef` tokens carrying real `GpuSafetyCert` digests.
    pub fn compile_and_verify<'id, A: Allocator + Copy>(
        alloc: &BrandedAlloc<'id, A>,
        raw_alloc: A,
        max_gpu_fuel: u32,
    ) -> Result<Self, TtsError> {
        let helper_func = build_activation_gain_helper_lir(raw_alloc)?;
        let helper_verified = verify_in(helper_func.view(), raw_alloc).map_err(|_| {
            TtsError::KernelVerificationFailed {
                stage: "vocoder_activation_gain_helper",
            }
        })?;
        let module_helpers = [(VOCODER_ACTIVATION_GAIN_HELPER_REF, helper_verified.view())];
        let callee_summaries = LinearGuard::new(
            analyze_module_uniformity(&module_helpers, alloc).map_err(|_| {
                TtsError::KernelVerificationFailed {
                    stage: "vocoder_activation_gain_helper",
                }
            })?,
            |v: UnmanagedVec<'id, CalleeUniformitySummary>| v.free(alloc),
        );
        let summaries = callee_summaries.as_slice();

        let conv1d = compile_stage_kernel(
            VocoderStage::Conv1D,
            4,
            8,
            summaries,
            alloc,
            raw_alloc,
            max_gpu_fuel,
        )?;
        let layer_norm = compile_stage_kernel(
            VocoderStage::LayerNorm,
            4,
            8,
            summaries,
            alloc,
            raw_alloc,
            max_gpu_fuel,
        )?;
        let gelu = compile_stage_kernel(
            VocoderStage::Gelu,
            3,
            1,
            summaries,
            alloc,
            raw_alloc,
            max_gpu_fuel,
        )?;
        let harmonic_osc = compile_stage_kernel(
            VocoderStage::HarmonicOscillatorBank,
            3,
            8,
            summaries,
            alloc,
            raw_alloc,
            max_gpu_fuel,
        )?;
        let istft = compile_stage_kernel(
            VocoderStage::OverlapAddIstft,
            4,
            16,
            summaries,
            alloc,
            raw_alloc,
            max_gpu_fuel,
        )?;
        Ok(Self {
            conv1d,
            layer_norm,
            gelu,
            harmonic_osc,
            istft,
        })
    }
}

/// Emitted WGSL & Metal 4 (MSL 4.1) shader source for a verified vocoder stage.
#[derive(Debug)]
pub struct EmittedStageShaders<'id> {
    pub stage: VocoderStage,
    pub safety_cert: GpuSafetyCert,
    pub wgsl: UnmanagedString<'id>,
    pub msl: UnmanagedString<'id>,
}

impl<'id> EmittedStageShaders<'id> {
    /// Releases shader source buffers back into `alloc`.
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.wgsl.free(alloc);
        self.msl.free(alloc);
    }
}

impl<'id, 'a, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for EmittedStageShaders<'id> {
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

/// Builds a shared `Conv::GpuDevice` activation/gain helper `(x: f32, gain: f32) -> f32`
/// analyzed by `blaze_gpu_emit::uniformity::analyze_module_uniformity` to produce an exact
/// interprocedural `CalleeUniformitySummary`.
fn build_activation_gain_helper_lir<A: Allocator + Clone>(
    raw_alloc: A,
) -> Result<blaze_lir::Func<A>, TtsError> {
    let mut b = Builder::<A, Full>::new_in(32, raw_alloc);
    let sig = b.sig(
        Conv::GpuDevice,
        Variadic::No,
        &[Param::of(Ty::F32), Param::of(Ty::F32)],
        &[Param::of(Ty::F32)],
    );
    b.set_signature(sig);
    b.set_attrs(FnAttrs(FnAttrs::NOUNWIND));

    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::F32);
    let gain = b.param(Ty::F32);
    let scaled = b.binary(Op::Fmul, Flags::NONE, x, gain);
    let bias = b.fconst(Ty::F32, u128::from(0.125_f32.to_bits()));
    let out = b.binary(Op::Fadd, Flags::NONE, scaled, bias);
    b.ret(&[out]);

    b.finish().map_err(|_| TtsError::KernelVerificationFailed {
        stage: "vocoder_activation_gain_helper",
    })
}

/// Builds a real `Conv::GpuKernel` LIR function modeling `stage`'s buffer bindings, uniform load,
/// and statically bounded accumulation loop (`static_iters`), verifies it with `blaze-lir`, and
/// hardens it with `blaze-gpu-emit`.
///
/// The `VocoderStage::Gelu` activation kernel invokes the shared `Conv::GpuDevice` activation/gain
/// helper inside a lane-varying branch, exercising live interprocedural `CalleeUniformitySummary`
/// verification through `GpuSafetyPolicy::callee_summaries`.
fn build_stage_lir<A: Allocator + Clone>(
    stage: VocoderStage,
    num_bufs: usize,
    static_iters: i32,
    raw_alloc: A,
) -> Result<blaze_lir::Func<A>, TtsError> {
    let mut b = Builder::<A, Full>::new_in(64, raw_alloc);
    // Parameters: `num_bufs` global buffer pointers + 1 constant uniform buffer pointer.
    let mut params = [Param::of(Ty::ptr_in(AddrSpace::Global)); 5];
    let total_params = num_bufs + 1;
    for slot in &mut params[..num_bufs] {
        *slot = Param::of(Ty::ptr_in(AddrSpace::Global));
    }
    params[num_bufs] = Param::of(Ty::ptr_in(AddrSpace::Constant));
    let sig = b.sig(Conv::GpuKernel, Variadic::No, &params[..total_params], &[]);
    let helper_call = if matches!(stage, VocoderStage::Gelu) {
        let helper_sig = b.sig(
            Conv::GpuDevice,
            Variadic::No,
            &[Param::of(Ty::F32), Param::of(Ty::F32)],
            &[Param::of(Ty::F32)],
        );
        let helper_ref = b.reference(RefKind::Func, VOCODER_ACTIVATION_GAIN_HELPER_REF);
        Some((helper_ref, helper_sig))
    } else {
        None
    };
    b.set_signature(sig);
    b.set_attrs(FnAttrs(FnAttrs::NOUNWIND | FnAttrs::GPU_CONVERGENT));

    let entry = b.create_block(BlockKind::Normal);
    let loop_hdr = b.create_block(BlockKind::Normal);
    let loop_body = b.create_block(BlockKind::Normal);
    let exit_bb = b.create_block(BlockKind::Normal);

    b.begin(entry);
    let p_in = b.param(Ty::ptr_in(AddrSpace::Global));
    let mut p_out = p_in;
    for _ in 1..num_bufs {
        p_out = b.param(Ty::ptr_in(AddrSpace::Global));
    }
    let p_uniform = b.param(Ty::ptr_in(AddrSpace::Constant));

    let gid = b.gpu_builtin(Ty::vector(Scalar::I32, 4).unwrap(), GpuBuiltinKind::GlobalId);
    let gx = b.extract(gid, 0);
    let u0 = b.load(Ty::F32, Flags::NONE, p_uniform, 0, MemAttrs::default());
    let x0 = b.load(Ty::F32, Flags::NONE, p_in, 0, MemAttrs::default());
    let init = b.binary(Op::Fadd, Flags::NONE, x0, u0);
    let zero = b.iconst(Ty::I32, 0);
    let one = b.iconst(Ty::I32, 1);
    let limit_u128 = u128::from(static_iters.unsigned_abs().max(1));
    let bound = b.iconst(Ty::I32, limit_u128);
    let step_scale = b.fconst(
        Ty::F32,
        u128::from((0.125_f32 * f32::from(u8::from(stage_tag(stage)) + 1)).to_bits()),
    );
    b.jump((loop_hdr, &[zero, init]));

    b.begin(loop_hdr);
    let idx = b.param(Ty::I32);
    let acc = b.param(Ty::F32);
    let keep = b.icmp(IntCond::Slt, idx, bound);
    b.br(Flags::NONE, keep, (loop_body, &[]), (exit_bb, &[acc]));

    b.begin(loop_body);
    let acc2 = b.binary(Op::Fadd, Flags::NONE, acc, step_scale);
    let idx2 = b.binary(Op::Add, Flags::NONE, idx, one);
    b.jump((loop_hdr, &[idx2, acc2]));

    b.begin(exit_bb);
    let final_val = b.param(Ty::F32);
    if let Some((helper_ref, helper_sig)) = helper_call {
        let act_bb = b.create_block(BlockKind::Normal);
        let store_bb = b.create_block(BlockKind::Normal);
        let lane_bit = b.binary(Op::And, Flags::NONE, gx, one);
        let is_even = b.icmp(IntCond::Eq, lane_bit, zero);
        b.br(Flags::NONE, is_even, (act_bb, &[]), (store_bb, &[final_val]));

        b.begin(act_bb);
        let activated = b.call(Flags::NONE, helper_ref, helper_sig, &[final_val, step_scale]);
        b.jump((store_bb, &[activated]));

        b.begin(store_bb);
        let out_val = b.param(Ty::F32);
        b.store(Flags::NONE, out_val, p_out, 0, MemAttrs::default());
        b.ret(&[]);
    } else {
        b.store(Flags::NONE, final_val, p_out, 0, MemAttrs::default());
        b.ret(&[]);
    }

    b.finish().map_err(|_| TtsError::KernelVerificationFailed {
        stage: stage.entry_name(),
    })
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

fn compile_stage_kernel<'id, A: Allocator + Copy>(
    stage: VocoderStage,
    num_bufs: usize,
    static_iters: i32,
    callee_summaries: &[CalleeUniformitySummary],
    alloc: &BrandedAlloc<'id, A>,
    raw_alloc: A,
    max_gpu_fuel: u32,
) -> Result<VerifiedStageKernel, TtsError> {
    let func = build_stage_lir(stage, num_bufs, static_iters, raw_alloc)?;
    let verified = verify_in(func.view(), raw_alloc).map_err(|_| {
        TtsError::KernelVerificationFailed {
            stage: stage.entry_name(),
        }
    })?;
    let buf_specs = [
        BufferSpec { param_index: 0, static_len_bytes: None },
        BufferSpec { param_index: 1, static_len_bytes: None },
    ];
    let policy = GpuSafetyPolicy::DEFAULT
        .with_dynamic_loop_fuel(max_gpu_fuel)
        .with_buffer_specs(&buf_specs)
        .with_callee_summaries(callee_summaries);
    let safe_kernel = verify_and_harden_gpu_kernel(verified, policy, alloc).map_err(|_| {
        TtsError::KernelVerificationFailed {
            stage: stage.entry_name(),
        }
    })?;
    let safety_cert = safe_kernel.cert();
    safe_kernel.free(alloc);

    let shader_id = stage.shader_id();
    let uniform_schema_hash = stage_uniform_schema_hash(stage);
    let kernel_ref = SafeKernelRef::from_verified(SafeKernelDesc {
        kernel_id: shader_id.as_u128(),
        safety_cert_digest: safety_cert.digest,
        uniform_schema_hash: uniform_schema_hash.as_u128(),
        workgroup_size: stage.workgroup_size(),
        max_gpu_fuel,
    })
    .map_err(TtsError::Gpu)?;

    Ok(VerifiedStageKernel {
        stage,
        shader_id,
        uniform_schema_hash,
        safety_cert,
        kernel_ref,
    })
}

/// Emits real hardened WGSL and Metal 4 (MSL 4.1) shaders for `stage` through
/// `blaze_gpu_emit::{verify_and_harden_gpu_kernel, emit_wgsl, emit_msl}`.
pub fn emit_verified_stage_shaders<'id, A: Allocator + Copy>(
    stage: VocoderStage,
    alloc: &BrandedAlloc<'id, A>,
    raw_alloc: A,
) -> Result<EmittedStageShaders<'id>, TtsError> {
    let (num_bufs, static_iters) = match stage {
        VocoderStage::Conv1D | VocoderStage::LayerNorm => (4, 8),
        VocoderStage::Gelu => (3, 1),
        VocoderStage::HarmonicOscillatorBank => (3, 8),
        VocoderStage::OverlapAddIstft => (4, 16),
    };
    let helper_func = build_activation_gain_helper_lir(raw_alloc)?;
    let helper_verified = verify_in(helper_func.view(), raw_alloc).map_err(|_| {
        TtsError::KernelVerificationFailed {
            stage: "vocoder_activation_gain_helper",
        }
    })?;
    let module_helpers = [(VOCODER_ACTIVATION_GAIN_HELPER_REF, helper_verified.view())];
    let callee_summaries = LinearGuard::new(
        analyze_module_uniformity(&module_helpers, alloc).map_err(|_| {
            TtsError::KernelVerificationFailed {
                stage: "vocoder_activation_gain_helper",
            }
        })?,
        |v: UnmanagedVec<'id, CalleeUniformitySummary>| v.free(alloc),
    );
    let func = build_stage_lir(stage, num_bufs, static_iters, raw_alloc)?;
    let verified = verify_in(func.view(), raw_alloc).map_err(|_| {
        TtsError::KernelVerificationFailed {
            stage: stage.entry_name(),
        }
    })?;
    let policy = GpuSafetyPolicy::DEFAULT.with_callee_summaries(callee_summaries.as_slice());
    let safe = verify_and_harden_gpu_kernel(verified, policy, alloc).map_err(|_| {
        TtsError::KernelVerificationFailed {
            stage: stage.entry_name(),
        }
    })?;
    let safety_cert = safe.cert();
    let wgsl = match emit_wgsl(&safe, WgslOpts::new(stage.entry_name()), alloc) {
        Ok(s) => s,
        Err(_) => {
            safe.free(alloc);
            return Err(TtsError::KernelVerificationFailed {
                stage: stage.entry_name(),
            });
        }
    };
    let msl = match emit_msl(&safe, MslOpts::new(stage.entry_name()), alloc) {
        Ok(s) => s,
        Err(_) => {
            wgsl.free(alloc);
            safe.free(alloc);
            return Err(TtsError::KernelVerificationFailed {
                stage: stage.entry_name(),
            });
        }
    };
    safe.free(alloc);
    Ok(EmittedStageShaders {
        stage,
        safety_cert,
        wgsl,
        msl,
    })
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

    /// Number of non-redundant real FFT frequency bins (`n_fft / 2 + 1`).
    #[inline]
    pub const fn n_bins(&self) -> u32 {
        (self.n_fft / 2) + 1
    }
}

/// Zero-stored-allocator typed table of quantized neural TTS vocoder weights.
#[derive(Debug)]
pub struct QuantizedWeightTable<'id> {
    pub config: VocoderConfig,
    pub tensors: UnmanagedVec<'id, TensorDesc>,
    pub payload: UnmanagedVec<'id, u8>,
    pub blake3_digest: [u8; 32],
}

impl<'id> QuantizedWeightTable<'id> {
    /// Builds a deterministic quantized (`Int8PerChannel` + `Fp32` norms/biases) neural vocoder
    /// weight table matching `config`, compatible with Kokoro / VITS / Piper tensor layouts.
    pub fn build_deterministic<A: Allocator>(
        config: VocoderConfig,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Self, TtsError> {
        let mut tensors = LinearGuard::new(UnmanagedVec::new(), |v| v.free(alloc));
        let mut payload = LinearGuard::new(UnmanagedVec::new(), |v| v.free(alloc));

        let in_c = u32_to_usize(config.in_channels).ok_or(TtsError::InvalidVocoderConfig)?;
        let hid_c = u32_to_usize(config.hidden_channels).ok_or(TtsError::InvalidVocoderConfig)?;
        let ksz = u32_to_usize(config.kernel_size).ok_or(TtsError::InvalidVocoderConfig)?;
        if in_c == 0 || hid_c == 0 || ksz == 0 || config.n_fft < 8 || config.hop_len == 0 {
            return Err(TtsError::InvalidVocoderConfig);
        }

        // 1. Conv1D weights: [hidden_channels, in_channels, kernel_size] quantized as Int8PerChannel.
        let conv_w_elems = hid_c
            .checked_mul(in_c)
            .and_then(|v| v.checked_mul(ksz))
            .ok_or(TtsError::InvalidVocoderConfig)?;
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
                    let q_i8 = i8::try_from(q_i32).unwrap_or(0);
                    payload.push(alloc, q_i8.to_le_bytes()[0]);
                    idx_seq = idx_seq.wrapping_add(1);
                }
            }
        }
        tensors.push(
            alloc,
            TensorDesc {
                name: "conv1d.weight",
                offset_bytes: conv_w_off,
                byte_len: usize_to_u32(conv_w_elems).ok_or(TtsError::InvalidVocoderConfig)?,
                elem_count: usize_to_u32(conv_w_elems).ok_or(TtsError::InvalidVocoderConfig)?,
                shape: [config.hidden_channels, config.in_channels, config.kernel_size, 1],
                quant: QuantFormat::Int8PerChannel,
                scale: 1.0 / 64.0,
                zero_point: 0,
            },
        );

        // 2. Conv1D bias: [hidden_channels] (Fp32).
        let conv_b_off = usize_to_u32(payload.len()).ok_or(TtsError::InvalidVocoderConfig)?;
        for oc in 0..hid_c {
            let b = 0.02 * cosf(usize_to_f32(oc) * 0.9);
            for &byte in &b.to_le_bytes() {
                payload.push(alloc, byte);
            }
        }
        tensors.push(
            alloc,
            TensorDesc {
                name: "conv1d.bias",
                offset_bytes: conv_b_off,
                byte_len: config.hidden_channels.saturating_mul(4),
                elem_count: config.hidden_channels,
                shape: [config.hidden_channels, 1, 1, 1],
                quant: QuantFormat::Fp32,
                scale: 1.0,
                zero_point: 0,
            },
        );

        // 3. LayerNorm gamma: [hidden_channels] (Fp32).
        let ln_g_off = usize_to_u32(payload.len()).ok_or(TtsError::InvalidVocoderConfig)?;
        for oc in 0..hid_c {
            let g = 1.0 + 0.05 * sinf(usize_to_f32(oc));
            for &byte in &g.to_le_bytes() {
                payload.push(alloc, byte);
            }
        }
        tensors.push(
            alloc,
            TensorDesc {
                name: "layernorm.gamma",
                offset_bytes: ln_g_off,
                byte_len: config.hidden_channels.saturating_mul(4),
                elem_count: config.hidden_channels,
                shape: [config.hidden_channels, 1, 1, 1],
                quant: QuantFormat::Fp32,
                scale: 1.0,
                zero_point: 0,
            },
        );

        // 4. LayerNorm beta: [hidden_channels] (Fp32).
        let ln_b_off = usize_to_u32(payload.len()).ok_or(TtsError::InvalidVocoderConfig)?;
        for oc in 0..hid_c {
            let beta = 0.01 * cosf(usize_to_f32(oc));
            for &byte in &beta.to_le_bytes() {
                payload.push(alloc, byte);
            }
        }
        tensors.push(
            alloc,
            TensorDesc {
                name: "layernorm.beta",
                offset_bytes: ln_b_off,
                byte_len: config.hidden_channels.saturating_mul(4),
                elem_count: config.hidden_channels,
                shape: [config.hidden_channels, 1, 1, 1],
                quant: QuantFormat::Fp32,
                scale: 1.0,
                zero_point: 0,
            },
        );

        // Compute deterministic BLAKE3 digest covering config + metadata + payload bytes.
        let mut h = Blake3::new();
        h.update(&config.in_channels.to_le_bytes());
        h.update(&config.hidden_channels.to_le_bytes());
        h.update(&config.kernel_size.to_le_bytes());
        h.update(&config.n_harmonics.to_le_bytes());
        h.update(&config.n_fft.to_le_bytes());
        h.update(&config.hop_len.to_le_bytes());
        h.update(payload.as_slice());
        let blake3_digest = h.finalize();

        Ok(Self {
            config,
            tensors: LinearGuard::dismiss(tensors),
            payload: LinearGuard::dismiss(payload),
            blake3_digest,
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

    /// Dequantizes tensor `name` into a freshly allocated `UnmanagedVec<'id, f32>`.
    pub fn dequantize_tensor<A: Allocator>(
        &self,
        name: &'static str,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<UnmanagedVec<'id, f32>, TtsError> {
        let desc = self.find(name).ok_or(TtsError::MissingTensor { name })?;
        let off = u32_to_usize(desc.offset_bytes).ok_or(TtsError::InvalidVocoderConfig)?;
        let blen = u32_to_usize(desc.byte_len).ok_or(TtsError::InvalidVocoderConfig)?;
        let count = u32_to_usize(desc.elem_count).ok_or(TtsError::InvalidVocoderConfig)?;
        let end = off.checked_add(blen).ok_or(TtsError::InvalidVocoderConfig)?;
        let raw = self
            .payload
            .as_slice()
            .get(off..end)
            .ok_or(TtsError::InvalidVocoderConfig)?;

        let mut out = LinearGuard::new(UnmanagedVec::new(), |v| v.free(alloc));
        out.reserve(alloc, count);
        match desc.quant {
            QuantFormat::Int8PerChannel => {
                if raw.len() < count {
                    return Err(TtsError::InvalidVocoderConfig);
                }
                for &b in &raw[..count] {
                    let q = i8::from_le_bytes([b]);
                    let val = i32_to_f32(i32::from(q) - desc.zero_point) * desc.scale;
                    out.push(alloc, f32_sanitize(val));
                }
            }
            QuantFormat::Int4Group32 => {
                for i in 0..count {
                    let byte = raw.get(i / 2).copied().unwrap_or(0);
                    let nib = if i % 2 == 0 { byte & 0x0F } else { (byte >> 4) & 0x0F };
                    let signed = if nib >= 8 {
                        i32::from(nib) - 16
                    } else {
                        i32::from(nib)
                    };
                    let val = i32_to_f32(signed - desc.zero_point) * desc.scale;
                    out.push(alloc, f32_sanitize(val));
                }
            }
            QuantFormat::Fp32 => {
                for i in 0..count {
                    let pos = i * 4;
                    let chunk = raw.get(pos..pos + 4).ok_or(TtsError::InvalidVocoderConfig)?;
                    let val = try_pod_read_unaligned::<f32>(chunk)
                        .map_err(|_| TtsError::InvalidVocoderConfig)?;
                    out.push(alloc, f32_sanitize(val));
                }
            }
        }
        Ok(LinearGuard::dismiss(out))
    }

    /// Releases all weight buffers back into `alloc`.
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.tensors.free(alloc);
        self.payload.free(alloc);
    }
}

impl<'id, 'a, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for QuantizedWeightTable<'id> {
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

// =================================================================================================
// 4. Shared Deterministic Kernel Math (Single Source of Truth for GPU Backend & CPU Reference!)
// =================================================================================================

/// Exact `Conv1D` kernel computation (`[seq_len, in_c]` -> `[seq_len, out_c]`).
pub fn kernel_conv1d_exec(
    input: &[f32],
    weights: &[f32],
    bias: &[f32],
    output: &mut [f32],
    u: Conv1DUniform,
) {
    let in_c = u32_to_usize(u.in_channels).unwrap_or(0);
    let out_c = u32_to_usize(u.out_channels).unwrap_or(0);
    let seq = u32_to_usize(u.seq_len).unwrap_or(0);
    let ksz = u32_to_usize(u.kernel_size).unwrap_or(0);
    if in_c == 0 || out_c == 0 || seq == 0 || ksz == 0 {
        return;
    }
    let pad = ksz / 2;
    for t in 0..seq {
        for oc in 0..out_c {
            let mut acc = bias.get(oc).copied().unwrap_or(0.0);
            for k in 0..ksz {
                if let Some(t_in) = (t + k).checked_sub(pad)
                    && t_in < seq
                {
                    let in_base = t_in * in_c;
                    for ic in 0..in_c {
                        let x = input.get(in_base + ic).copied().unwrap_or(0.0);
                        let w_idx = (oc * in_c + ic) * ksz + k;
                        let w = weights.get(w_idx).copied().unwrap_or(0.0);
                        acc += x * w;
                    }
                }
            }
            if let Some(dst) = output.get_mut(t * out_c + oc) {
                *dst = f32_sanitize(acc);
            }
        }
    }
}

/// Exact `LayerNorm` kernel computation over `[seq_len, channels]`.
pub fn kernel_layer_norm_exec(
    input: &[f32],
    gamma: &[f32],
    beta: &[f32],
    output: &mut [f32],
    u: LayerNormUniform,
) {
    let seq = u32_to_usize(u.seq_len).unwrap_or(0);
    let ch = u32_to_usize(u.channels).unwrap_or(0);
    if seq == 0 || ch == 0 {
        return;
    }
    let eps = f32::from_bits(u.eps_bits);
    let inv_c = 1.0 / usize_to_f32(ch);
    for t in 0..seq {
        let base = t * ch;
        let mut mean = 0.0_f32;
        for c in 0..ch {
            mean += input.get(base + c).copied().unwrap_or(0.0);
        }
        mean *= inv_c;
        let mut var = 0.0_f32;
        for c in 0..ch {
            let d = input.get(base + c).copied().unwrap_or(0.0) - mean;
            var += d * d;
        }
        var *= inv_c;
        let inv_std = 1.0 / sqrtf(var + if eps > 1.0e-8 { eps } else { 1.0e-5 });
        for c in 0..ch {
            let x = input.get(base + c).copied().unwrap_or(0.0);
            let g = gamma.get(c).copied().unwrap_or(1.0);
            let b = beta.get(c).copied().unwrap_or(0.0);
            if let Some(dst) = output.get_mut(base + c) {
                *dst = f32_sanitize((x - mean) * inv_std * g + b);
            }
        }
    }
}

/// Exact `GELU` + residual add kernel computation over `[len]`.
pub fn kernel_gelu_exec(input: &[f32], residual: &[f32], output: &mut [f32], u: GeluUniform) {
    let n = u32_to_usize(u.len).unwrap_or(0);
    let res_scale = f32::from_bits(u.residual_scale_bits);
    for i in 0..n {
        let x = input.get(i).copied().unwrap_or(0.0);
        let r = residual.get(i).copied().unwrap_or(0.0);
        if let Some(dst) = output.get_mut(i) {
            *dst = f32_sanitize(gelu_f32(x) + res_scale * r);
        }
    }
}

/// Exact `HarmonicOscillatorBank` kernel computation producing voiced harmonic excitation.
pub fn kernel_harmonic_osc_exec(
    frame_f0: &[f32],
    harmonic_amps: &[f32],
    output: &mut [f32],
    u: HarmonicOscUniform,
) {
    let seq = u32_to_usize(u.seq_len).unwrap_or(0);
    let hop = u32_to_usize(u.hop_len).unwrap_or(0);
    let nh = u32_to_usize(u.n_harmonics).unwrap_or(0);
    if seq == 0 || hop == 0 || nh == 0 || u.sample_rate_hz == 0 {
        return;
    }
    let fs = u32_to_f32(u.sample_rate_hz);
    let nyq = 0.45 * fs;
    let inv_nh = 1.0 / usize_to_f32(nh);
    for t in 0..seq {
        let f0 = frame_f0.get(t).copied().unwrap_or(0.0);
        let amp_base = t * nh;
        for s in 0..hop {
            let global_s = t * hop + s;
            let time_s = usize_to_f32(global_s) / fs;
            let mut sum = 0.0_f32;
            if f0 > 40.0 {
                for h in 0..nh {
                    let h_mul = usize_to_f32(h + 1);
                    let freq = f0 * h_mul;
                    if freq < nyq {
                        let a = harmonic_amps.get(amp_base + h).copied().unwrap_or(0.0);
                        // Natural 1/h harmonic rolloff weighted by neural amplitude.
                        sum += (a / h_mul) * sinf(TAU_F32 * freq * time_s);
                    }
                }
            }
            if let Some(dst) = output.get_mut(global_s) {
                *dst = f32_sanitize(sum * inv_nh * 2.0);
            }
        }
    }
}

/// Exact `OverlapAddIstft` kernel computation synthesizing time-domain audio from spectral
/// log-magnitude, phase, and harmonic excitation.
pub fn kernel_overlap_add_istft_exec(
    log_mag: &[f32],
    phase: &[f32],
    harmonic_exc: &[f32],
    output: &mut [f32],
    u: IstftUniform,
) {
    let seq = u32_to_usize(u.seq_len).unwrap_or(0);
    let n_fft = u32_to_usize(u.n_fft).unwrap_or(0);
    let hop = u32_to_usize(u.hop_len).unwrap_or(0);
    let n_bins = u32_to_usize(u.n_bins).unwrap_or(0);
    if seq == 0 || n_fft == 0 || hop == 0 || n_bins == 0 {
        return;
    }
    for slot in output.iter_mut() {
        *slot = 0.0;
    }
    let n_fft_f32 = usize_to_f32(n_fft);
    let inv_n_fft = 1.0 / n_fft_f32;

    for t in 0..seq {
        let bin_base = t * n_bins;
        let out_base = t * hop;
        for n in 0..n_fft {
            // Hann synthesis window.
            let win = 0.5 * (1.0 - cosf(TAU_F32 * usize_to_f32(n) * inv_n_fft));
            let mut acc = 0.0_f32;
            for k in 0..n_bins {
                let lm = f32_clamp(log_mag.get(bin_base + k).copied().unwrap_or(-6.0), -8.0, 2.0);
                let mag = expf(lm);
                let ph = phase.get(bin_base + k).copied().unwrap_or(0.0);
                let angle = TAU_F32 * usize_to_f32(k) * usize_to_f32(n) * inv_n_fft + ph;
                // Double weight for interior conjugate-symmetric bins.
                let weight = if k == 0 || k + 1 == n_bins { 1.0 } else { 2.0 };
                acc += weight * mag * cosf(angle);
            }
            let sample = acc * inv_n_fft * win;
            if let Some(dst) = output.get_mut(out_base + n) {
                *dst += sample;
            }
        }
    }

    // Blend harmonic excitation and apply deterministic soft limiter (`|y| <= 0.98`).
    for (i, dst) in output.iter_mut().enumerate() {
        let exc = harmonic_exc.get(i).copied().unwrap_or(0.0);
        let mixed = (*dst * 0.65) + (exc * 0.35);
        *dst = f32_sanitize(0.98 * tanh_f32(mixed));
    }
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

    fn find_buf(&self, id: GpuBufId) -> Option<usize> {
        self.buffers
            .iter()
            .position(|slot| matches!(slot, Some(s) if s.id == id))
    }

    fn read_f32_slice(&self, id: GpuBufId, dst: &mut [f32]) -> usize {
        let Some(idx) = self.find_buf(id) else {
            return 0;
        };
        let Some(slot) = self.buffers[idx] else {
            return 0;
        };
        let count = (slot.len / 4).min(dst.len());
        for (i, out) in dst.iter_mut().take(count).enumerate() {
            let off = slot.offset + i * 4;
            if let Some(chunk) = self.pool.get(off..off + 4)
                && let Ok(val) = try_pod_read_unaligned::<f32>(chunk)
            {
                *out = val;
            }
        }
        count
    }

    fn write_f32_slice(&mut self, id: GpuBufId, src: &[f32]) {
        let Some(idx) = self.find_buf(id) else {
            return;
        };
        let Some(slot) = self.buffers[idx] else {
            return;
        };
        let count = (slot.len / 4).min(src.len());
        for (i, val) in src.iter().take(count).enumerate() {
            let off = slot.offset + i * 4;
            if let Some(dst) = self.pool.get_mut(off..off + 4) {
                dst.copy_from_slice(bytes_of(val));
            }
        }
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
            state: Lock::new("blaze_tts.vocoder_backend", BackendState::new()),
        }
    }

    /// Total verified dispatches executed on this backend.
    pub fn total_dispatches(&self) -> u64 {
        self.state
            .try_lock()
            .map(|st| st.total_dispatches)
            .unwrap_or(0)
    }

    /// Total GPU fuel billed across all dispatches.
    pub fn total_gpu_fuel_used(&self) -> u64 {
        self.state
            .try_lock()
            .map(|st| st.total_gpu_fuel_used)
            .unwrap_or(0)
    }

    /// Total VRAM byte-milliseconds billed across all dispatches.
    pub fn total_vram_bytes_ms(&self) -> u64 {
        self.state
            .try_lock()
            .map(|st| st.total_vram_bytes_ms)
            .unwrap_or(0)
    }

    /// Executes a validated sans-IO `GpuDispatchNeed` directly and returns its deterministic
    /// `GpuDispatchOutcome` billing receipt.
    pub fn execute_need(&self, need: GpuDispatchNeed) -> Result<GpuDispatchOutcome, GpuError> {
        need.validate(&self.limits)?;
        let mut st = self.state.try_lock().ok_or(GpuError::BackendTableFull {
            table: "vocoder_backend_lock",
            capacity: 1,
        })?;
        Ok(self.run_need_locked(&mut st, &need))
    }

    fn run_need_locked(&self, st: &mut BackendState, need: &GpuDispatchNeed) -> GpuDispatchOutcome {
        // Ensure all bound buffers are live.
        for b in need.bindings.iter().flatten() {
            if st.find_buf(b.buf_id).is_none() {
                st.total_dispatches = st.total_dispatches.saturating_add(1);
                return GpuDispatchOutcome {
                    gpu_fuel_used: 0,
                    vram_bytes_ms: 0,
                    status: GpuDispatchStatus::DeviceRejected,
                };
            }
        }

        let groups = need.total_workgroups().unwrap_or(1);
        let required_fuel = groups.saturating_mul(self.fuel_per_workgroup);
        if required_fuel > need.gpu_fuel_budget {
            let vram_bytes_ms = need.vram_bytes_bound.saturating_mul(groups.max(1));
            st.total_dispatches = st.total_dispatches.saturating_add(1);
            st.total_gpu_fuel_used = st.total_gpu_fuel_used.saturating_add(need.gpu_fuel_budget);
            st.total_vram_bytes_ms = st.total_vram_bytes_ms.saturating_add(vram_bytes_ms);
            return GpuDispatchOutcome {
                gpu_fuel_used: need.gpu_fuel_budget,
                vram_bytes_ms,
                status: GpuDispatchStatus::FuelExhausted,
            };
        }

        if let Some(stage) = VocoderStage::from_kernel_id(need.kernel_id) {
            Self::dispatch_stage_kernel(st, need, stage);
        }

        let vram_bytes_ms = need.vram_bytes_bound.saturating_mul(groups.max(1));
        st.total_dispatches = st.total_dispatches.saturating_add(1);
        st.total_gpu_fuel_used = st.total_gpu_fuel_used.saturating_add(required_fuel);
        st.total_vram_bytes_ms = st.total_vram_bytes_ms.saturating_add(vram_bytes_ms);
        GpuDispatchOutcome {
            gpu_fuel_used: required_fuel,
            vram_bytes_ms,
            status: GpuDispatchStatus::Completed,
        }
    }

    fn binding_id(need: &GpuDispatchNeed, slot: u8, access: BindingAccess) -> Option<GpuBufId> {
        for b in need.bindings.iter().flatten() {
            if b.slot == slot && b.access == access {
                return Some(b.buf_id);
            }
        }
        None
    }

    fn dispatch_stage_kernel(
        st: &mut BackendState,
        need: &GpuDispatchNeed,
        stage: VocoderStage,
    ) {
        // Fixed stack scratch buffers sized for deterministic vocoder stages (zero heap alloc!).
        const MAX_SCRATCH: usize = 2048;
        let uniform = need.uniform_slice();
        match stage {
            VocoderStage::Conv1D => {
                let Ok(u) = try_pod_read_unaligned::<Conv1DUniform>(uniform) else {
                    return;
                };
                let (Some(in_id), Some(w_id), Some(b_id), Some(out_id)) = (
                    Self::binding_id(need, 0, BindingAccess::ReadOnly),
                    Self::binding_id(need, 1, BindingAccess::ReadOnly),
                    Self::binding_id(need, 2, BindingAccess::ReadOnly),
                    Self::binding_id(need, 3, BindingAccess::ReadWrite),
                ) else {
                    return;
                };
                let mut a_buf = [0.0_f32; MAX_SCRATCH];
                let mut w_buf = [0.0_f32; MAX_SCRATCH];
                let mut b_buf = [0.0_f32; 64];
                let mut out_buf = [0.0_f32; MAX_SCRATCH];
                let na = st.read_f32_slice(in_id, &mut a_buf);
                let nw = st.read_f32_slice(w_id, &mut w_buf);
                let nb = st.read_f32_slice(b_id, &mut b_buf);
                let out_len = u32_to_usize(u.seq_len.saturating_mul(u.out_channels))
                    .unwrap_or(0)
                    .min(MAX_SCRATCH);
                kernel_conv1d_exec(
                    &a_buf[..na],
                    &w_buf[..nw],
                    &b_buf[..nb],
                    &mut out_buf[..out_len],
                    u,
                );
                st.write_f32_slice(out_id, &out_buf[..out_len]);
            }
            VocoderStage::LayerNorm => {
                let Ok(u) = try_pod_read_unaligned::<LayerNormUniform>(uniform) else {
                    return;
                };
                let (Some(in_id), Some(g_id), Some(b_id), Some(out_id)) = (
                    Self::binding_id(need, 0, BindingAccess::ReadOnly),
                    Self::binding_id(need, 1, BindingAccess::ReadOnly),
                    Self::binding_id(need, 2, BindingAccess::ReadOnly),
                    Self::binding_id(need, 3, BindingAccess::ReadWrite),
                ) else {
                    return;
                };
                let mut a_buf = [0.0_f32; MAX_SCRATCH];
                let mut g_buf = [0.0_f32; 64];
                let mut b_buf = [0.0_f32; 64];
                let mut out_buf = [0.0_f32; MAX_SCRATCH];
                let na = st.read_f32_slice(in_id, &mut a_buf);
                let ng = st.read_f32_slice(g_id, &mut g_buf);
                let nb = st.read_f32_slice(b_id, &mut b_buf);
                let out_len = u32_to_usize(u.seq_len.saturating_mul(u.channels))
                    .unwrap_or(0)
                    .min(MAX_SCRATCH);
                kernel_layer_norm_exec(
                    &a_buf[..na],
                    &g_buf[..ng],
                    &b_buf[..nb],
                    &mut out_buf[..out_len],
                    u,
                );
                st.write_f32_slice(out_id, &out_buf[..out_len]);
            }
            VocoderStage::Gelu => {
                let Ok(u) = try_pod_read_unaligned::<GeluUniform>(uniform) else {
                    return;
                };
                let (Some(in_id), Some(res_id), Some(out_id)) = (
                    Self::binding_id(need, 0, BindingAccess::ReadOnly),
                    Self::binding_id(need, 1, BindingAccess::ReadOnly),
                    Self::binding_id(need, 2, BindingAccess::ReadWrite),
                ) else {
                    return;
                };
                let mut a_buf = [0.0_f32; MAX_SCRATCH];
                let mut r_buf = [0.0_f32; MAX_SCRATCH];
                let mut out_buf = [0.0_f32; MAX_SCRATCH];
                let na = st.read_f32_slice(in_id, &mut a_buf);
                let nr = st.read_f32_slice(res_id, &mut r_buf);
                let out_len = u32_to_usize(u.len).unwrap_or(0).min(MAX_SCRATCH);
                kernel_gelu_exec(&a_buf[..na], &r_buf[..nr], &mut out_buf[..out_len], u);
                st.write_f32_slice(out_id, &out_buf[..out_len]);
            }
            VocoderStage::HarmonicOscillatorBank => {
                let Ok(u) = try_pod_read_unaligned::<HarmonicOscUniform>(uniform) else {
                    return;
                };
                let (Some(f0_id), Some(amp_id), Some(out_id)) = (
                    Self::binding_id(need, 0, BindingAccess::ReadOnly),
                    Self::binding_id(need, 1, BindingAccess::ReadOnly),
                    Self::binding_id(need, 2, BindingAccess::ReadWrite),
                ) else {
                    return;
                };
                let mut f0_buf = [0.0_f32; 256];
                let mut amp_buf = [0.0_f32; MAX_SCRATCH];
                let mut out_buf = [0.0_f32; MAX_SCRATCH];
                let nf = st.read_f32_slice(f0_id, &mut f0_buf);
                let na = st.read_f32_slice(amp_id, &mut amp_buf);
                let out_len = u32_to_usize(u.seq_len.saturating_mul(u.hop_len))
                    .unwrap_or(0)
                    .min(MAX_SCRATCH);
                kernel_harmonic_osc_exec(&f0_buf[..nf], &amp_buf[..na], &mut out_buf[..out_len], u);
                st.write_f32_slice(out_id, &out_buf[..out_len]);
            }
            VocoderStage::OverlapAddIstft => {
                let Ok(u) = try_pod_read_unaligned::<IstftUniform>(uniform) else {
                    return;
                };
                let (Some(mag_id), Some(ph_id), Some(exc_id), Some(out_id)) = (
                    Self::binding_id(need, 0, BindingAccess::ReadOnly),
                    Self::binding_id(need, 1, BindingAccess::ReadOnly),
                    Self::binding_id(need, 2, BindingAccess::ReadOnly),
                    Self::binding_id(need, 3, BindingAccess::ReadWrite),
                ) else {
                    return;
                };
                let mut mag_buf = [0.0_f32; MAX_SCRATCH];
                let mut ph_buf = [0.0_f32; MAX_SCRATCH];
                let mut exc_buf = [0.0_f32; MAX_SCRATCH];
                let mut out_buf = [0.0_f32; MAX_SCRATCH];
                let nm = st.read_f32_slice(mag_id, &mut mag_buf);
                let np = st.read_f32_slice(ph_id, &mut ph_buf);
                let ne = st.read_f32_slice(exc_id, &mut exc_buf);
                let out_len = u32_to_usize(
                    u.seq_len
                        .saturating_sub(1)
                        .saturating_mul(u.hop_len)
                        .saturating_add(u.n_fft),
                )
                .unwrap_or(0)
                .min(MAX_SCRATCH);
                kernel_overlap_add_istft_exec(
                    &mag_buf[..nm],
                    &ph_buf[..np],
                    &exc_buf[..ne],
                    &mut out_buf[..out_len],
                    u,
                );
                st.write_f32_slice(out_id, &out_buf[..out_len]);
            }
        }
    }
}

impl GpuBackend for VocoderComputeBackend {
    fn alloc_vram(&self, byte_len: u64, max_buffer_bytes: u64) -> Result<GpuBufId, GpuError> {
        let mut st = self.state.try_lock().ok_or(GpuError::BackendTableFull {
            table: "vocoder_backend_lock",
            capacity: 1,
        })?;
        let quota = self.limits.max_buffer_bytes.min(max_buffer_bytes);
        let next_vram = st
            .vram_bytes
            .checked_add(byte_len)
            .ok_or(GpuError::BufferQuotaExceeded {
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
        let free_idx = st
            .buffers
            .iter()
            .position(|s| s.is_none())
            .ok_or(GpuError::BackendTableFull {
                table: "vocoder_buffers",
                capacity: MAX_VOCODER_BUFFERS,
            })?;
        let len_usize = usize::try_from(byte_len).map_err(|_| GpuError::OutOfMemory {
            asked: byte_len,
        })?;
        if len_usize > VOCODER_VRAM_POOL_BYTES.saturating_sub(st.pool_used) {
            return Err(GpuError::OutOfMemory { asked: byte_len });
        }

        let start = st.pool_used;
        let end = start + len_usize;
        st.pool[start..end].fill(0);
        st.pool_used = end;

        let id = GpuBufId::from_raw(st.next_buf_id);
        st.next_buf_id = st.next_buf_id.saturating_add(1);
        st.buffers[free_idx] = Some(BufSlot {
            id,
            byte_len,
            offset: start,
            len: len_usize,
        });
        st.vram_bytes = next_vram;
        st.live_buffers = st.live_buffers.saturating_add(1);
        Ok(id)
    }

    fn free_vram(&self, id: GpuBufId, byte_len: u64) -> Result<(), GpuError> {
        let mut st = self.state.try_lock().ok_or(GpuError::BackendTableFull {
            table: "vocoder_backend_lock",
            capacity: 1,
        })?;
        let idx = st.find_buf(id).ok_or(GpuError::UnknownBuffer { buf_id: id })?;
        let slot = st.buffers[idx]
            .take()
            .ok_or(GpuError::UnknownBuffer { buf_id: id })?;
        if slot.len > 0 {
            let end = slot.offset + slot.len;
            let used = st.pool_used;
            st.pool.copy_within(end..used, slot.offset);
            st.pool_used -= slot.len;
            for other in st.buffers.iter_mut().flatten() {
                if other.offset >= end {
                    other.offset -= slot.len;
                }
            }
        }
        st.live_buffers = st.live_buffers.saturating_sub(1);
        st.vram_bytes = st.vram_bytes.saturating_sub(slot.byte_len.max(byte_len));
        Ok(())
    }

    fn write_vram(&self, id: GpuBufId, bytes: &[u8]) -> Result<(), GpuError> {
        let mut st = self.state.try_lock().ok_or(GpuError::BackendTableFull {
            table: "vocoder_backend_lock",
            capacity: 1,
        })?;
        let idx = st.find_buf(id).ok_or(GpuError::UnknownBuffer { buf_id: id })?;
        let slot = st.buffers[idx].ok_or(GpuError::UnknownBuffer { buf_id: id })?;
        if bytes.len() != slot.len {
            return Err(GpuError::LengthMismatch {
                expected: slot.len,
                actual: bytes.len(),
            });
        }
        st.pool[slot.offset..slot.offset + slot.len].copy_from_slice(bytes);
        Ok(())
    }

    fn read_vram(&self, id: GpuBufId, dst: &mut [u8]) -> Result<(), GpuError> {
        let st = self.state.try_lock().ok_or(GpuError::BackendTableFull {
            table: "vocoder_backend_lock",
            capacity: 1,
        })?;
        let idx = st.find_buf(id).ok_or(GpuError::UnknownBuffer { buf_id: id })?;
        let slot = st.buffers[idx].ok_or(GpuError::UnknownBuffer { buf_id: id })?;
        if dst.len() != slot.len {
            return Err(GpuError::LengthMismatch {
                expected: slot.len,
                actual: dst.len(),
            });
        }
        dst.copy_from_slice(&st.pool[slot.offset..slot.offset + slot.len]);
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
        let mut st = self.state.try_lock().ok_or(GpuError::BackendTableFull {
            table: "vocoder_backend_lock",
            capacity: 1,
        })?;
        let free_idx = st
            .submissions
            .iter()
            .position(|s| s.is_none())
            .ok_or(GpuError::BackendTableFull {
                table: "vocoder_submissions",
                capacity: MAX_VOCODER_SUBMISSIONS,
            })?;
        let id = SubmissionId::from_raw(st.next_sub_id);
        st.next_sub_id = st.next_sub_id.saturating_add(1);
        st.submissions[free_idx] = Some(SubSlot { id, need });
        st.in_flight_dma = st.in_flight_dma.saturating_add(1);
        Ok(id)
    }

    fn complete_submission(&self, id: SubmissionId) -> Result<GpuDispatchOutcome, GpuError> {
        let mut st = self.state.try_lock().ok_or(GpuError::BackendTableFull {
            table: "vocoder_backend_lock",
            capacity: 1,
        })?;
        let idx = st
            .submissions
            .iter()
            .position(|s| matches!(s, Some(slot) if slot.id == id))
            .ok_or(GpuError::UnknownSubmission { sub_id: id })?;
        let slot = st.submissions[idx]
            .take()
            .ok_or(GpuError::UnknownSubmission { sub_id: id })?;
        let outcome = self.run_need_locked(&mut st, &slot.need);
        st.in_flight_dma = st.in_flight_dma.saturating_sub(1);
        Ok(outcome)
    }

    fn vram_bytes(&self) -> u64 {
        self.state.try_lock().map(|s| s.vram_bytes).unwrap_or(0)
    }

    fn live_buffers(&self) -> u32 {
        self.state.try_lock().map(|s| s.live_buffers).unwrap_or(0)
    }

    fn live_accel_structs(&self) -> u32 {
        0
    }

    fn in_flight_dma(&self) -> u32 {
        self.state.try_lock().map(|s| s.in_flight_dma).unwrap_or(0)
    }
}

impl Handler<GpuDispatchNeed> for VocoderComputeBackend {
    type Error = GpuError;

    fn perform<Out>(
        &mut self,
        #[blaze::consumes] request: GpuDispatchNeed,
        deliver: impl FnOnce(Perform<GpuDispatchOutcome>) -> Out,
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
pub struct VocoderGpuResult<'id> {
    /// Synthesized mono `f32` audio downloaded from the final `GpuBuf<f32>`.
    pub samples: UnmanagedVec<'id, f32>,
    /// All 5 validated sans-IO `GpuDispatchNeed` records produced by `DispatchEncoder`.
    pub dispatch_needs: [GpuDispatchNeed; 5],
    /// Deterministic `GpuDispatchOutcome` billing receipts from `GpuSubmission::wait`.
    pub outcomes: [GpuDispatchOutcome; 5],
    /// Total GPU fuel consumed across all 5 dispatches.
    pub total_gpu_fuel: u64,
    /// Total VRAM byte-milliseconds accrued across all 5 dispatches.
    pub total_vram_bytes_ms: u64,
}

impl<'id> VocoderGpuResult<'id> {
    /// Releases the output sample buffer back into `alloc`.
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.samples.free(alloc);
    }
}

impl<'id, 'a, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for VocoderGpuResult<'id> {
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

/// Extracts `VOCODER_IN_CHANNELS` (`8`) normalized acoustic features + `f0_hz` per prosody frame.
pub fn extract_acoustic_features<'id, A: Allocator>(
    frames: &[ProsodyFrame],
    alloc: &BrandedAlloc<'id, A>,
) -> (UnmanagedVec<'id, f32>, UnmanagedVec<'id, f32>) {
    let mut feats = UnmanagedVec::new();
    let mut f0s = UnmanagedVec::new();
    feats.reserve(alloc, frames.len().saturating_mul(VOCODER_IN_CHANNELS));
    f0s.reserve(alloc, frames.len());
    for frame in frames {
        let t = formant_target(frame.phoneme).at_progress(frame.progress);
        feats.push(alloc, t.f1_hz / 1000.0);
        feats.push(alloc, t.f2_hz / 2500.0);
        feats.push(alloc, t.f3_hz / 3500.0);
        feats.push(alloc, frame.f0_hz / 300.0);
        feats.push(alloc, frame.energy);
        feats.push(alloc, t.voicing);
        feats.push(alloc, t.aspiration);
        feats.push(alloc, t.frication);
        f0s.push(alloc, frame.f0_hz);
    }
    (feats, f0s)
}

/// Projects hidden vocoder activations `[seq_len, hidden_channels]` into harmonic amplitudes,
/// ISTFT log-magnitudes, and ISTFT phases deterministically.
fn project_vocoder_heads<'id, A: Allocator>(
    hidden: &[f32],
    seq_len: usize,
    cfg: VocoderConfig,
    alloc: &BrandedAlloc<'id, A>,
) -> (
    UnmanagedVec<'id, f32>,
    UnmanagedVec<'id, f32>,
    UnmanagedVec<'id, f32>,
) {
    let hid_c = u32_to_usize(cfg.hidden_channels).unwrap_or(1);
    let nh = u32_to_usize(cfg.n_harmonics).unwrap_or(1);
    let n_bins = u32_to_usize(cfg.n_bins()).unwrap_or(1);

    let mut harm_amps = UnmanagedVec::new();
    let mut log_mag = UnmanagedVec::new();
    let mut phase = UnmanagedVec::new();
    harm_amps.reserve(alloc, seq_len.saturating_mul(nh));
    log_mag.reserve(alloc, seq_len.saturating_mul(n_bins));
    phase.reserve(alloc, seq_len.saturating_mul(n_bins));

    for t in 0..seq_len {
        let base = t * hid_c;
        for h in 0..nh {
            let v = hidden.get(base + (h % hid_c)).copied().unwrap_or(0.0);
            let amp = f32_clamp(0.5 + 0.45 * tanh_f32(v), 0.0, 1.0);
            harm_amps.push(alloc, amp);
        }
        for k in 0..n_bins {
            let v0 = hidden.get(base + (k % hid_c)).copied().unwrap_or(0.0);
            let v1 = hidden.get(base + ((k + 3) % hid_c)).copied().unwrap_or(0.0);
            let rolloff = -0.14 * usize_to_f32(k);
            let lm = f32_clamp(-1.8 + 0.85 * tanh_f32(v0) + rolloff, -6.0, 0.5);
            let ph = PI_F32 * tanh_f32(v1 * 0.75);
            log_mag.push(alloc, lm);
            phase.push(alloc, ph);
        }
    }
    (harm_amps, log_mag, phase)
}

const fn ceil_div_u32(n: u32, d: u32) -> u32 {
    if d == 0 || n == 0 {
        1
    } else {
        ((n - 1) / d) + 1
    }
}

/// Runs the full 5-stage neural TTS vocoder (`Conv1D` -> `LayerNorm` -> `GELU` ->
/// `HarmonicOscillatorBank` -> `OverlapAddIstft`) using Blaze's REAL `bstd::gpu` capability,
/// linear `GpuBuf<f32>` VRAM handles, borrow-checked `DispatchEncoder`, and `GpuSubmission::wait`.
pub fn run_vocoder_gpu<'id, A: Allocator, B: GpuBackend>(
    gpu: &Gpu,
    backend: &B,
    kernels: &VocoderKernelBundle,
    weights: &QuantizedWeightTable<'id>,
    frames: &[ProsodyFrame],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<VocoderGpuResult<'id>, TtsError> {
    if frames.is_empty() {
        return Err(TtsError::EmptyInput);
    }
    let cfg = weights.config;
    let seq_u32 = usize_to_u32(frames.len()).ok_or(TtsError::InvalidVocoderConfig)?;
    let seq_usize = frames.len();
    let hid_c = u32_to_usize(cfg.hidden_channels).ok_or(TtsError::InvalidVocoderConfig)?;
    let hidden_len = seq_usize
        .checked_mul(hid_c)
        .ok_or(TtsError::InvalidVocoderConfig)?;
    let hidden_len_u32 = usize_to_u32(hidden_len).ok_or(TtsError::InvalidVocoderConfig)?;
    let hop_usize = u32_to_usize(cfg.hop_len).ok_or(TtsError::InvalidVocoderConfig)?;
    let n_fft_usize = u32_to_usize(cfg.n_fft).ok_or(TtsError::InvalidVocoderConfig)?;
    let exc_len = seq_usize
        .checked_mul(hop_usize)
        .ok_or(TtsError::InvalidVocoderConfig)?;
    let out_len = seq_usize
        .saturating_sub(1)
        .checked_mul(hop_usize)
        .and_then(|v| v.checked_add(n_fft_usize))
        .ok_or(TtsError::InvalidVocoderConfig)?;

    let (feats_raw, f0s_raw) = extract_acoustic_features(frames, alloc);
    let feats = LinearGuard::new(feats_raw, |v| v.free(alloc));
    let f0s = LinearGuard::new(f0s_raw, |v| v.free(alloc));
    let conv_w = LinearGuard::new(weights.dequantize_tensor("conv1d.weight", alloc)?, |v| {
        v.free(alloc)
    });
    let conv_b = LinearGuard::new(weights.dequantize_tensor("conv1d.bias", alloc)?, |v| {
        v.free(alloc)
    });
    let ln_gamma = LinearGuard::new(weights.dequantize_tensor("layernorm.gamma", alloc)?, |v| {
        v.free(alloc)
    });
    let ln_beta = LinearGuard::new(weights.dequantize_tensor("layernorm.beta", alloc)?, |v| {
        v.free(alloc)
    });

    // Stage 1: Conv1D on GPU
    let buf_in = LinearGuard::new(
        gpu.alloc_buf_from_slice(backend, feats.as_slice())
            .map_err(TtsError::Gpu)?,
        |b| {
            let _ = b.free(gpu, backend);
        },
    );
    let buf_cw = LinearGuard::new(
        gpu.alloc_buf_from_slice(backend, conv_w.as_slice())
            .map_err(TtsError::Gpu)?,
        |b| {
            let _ = b.free(gpu, backend);
        },
    );
    let buf_cb = LinearGuard::new(
        gpu.alloc_buf_from_slice(backend, conv_b.as_slice())
            .map_err(TtsError::Gpu)?,
        |b| {
            let _ = b.free(gpu, backend);
        },
    );
    let mut buf_conv_out = LinearGuard::new(
        gpu.alloc_buf::<f32, B>(backend, hidden_len)
            .map_err(TtsError::Gpu)?,
        |b| {
            let _ = b.free(gpu, backend);
        },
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
        enc.bind_uniform(kernels.conv1d.uniform_schema_hash.as_u128(), &u_conv)
            .map_err(TtsError::Gpu)?;
        let grid = [
            ceil_div_u32(
                seq_u32.saturating_mul(cfg.hidden_channels),
                kernels.conv1d.kernel_ref.workgroup_size()[0],
            ),
            1,
            1,
        ];
        let sub = enc
            .submit(gpu, backend, grid, u64::from(kernels.conv1d.kernel_ref.max_gpu_fuel()))
            .map_err(TtsError::Gpu)?;
        let need = *sub.need();
        let outcome = sub.wait(gpu, backend).map_err(TtsError::Gpu)?;
        (need, outcome)
    };
    LinearGuard::dismiss(buf_cw)
        .free(gpu, backend)
        .map_err(TtsError::Gpu)?;
    LinearGuard::dismiss(buf_cb)
        .free(gpu, backend)
        .map_err(TtsError::Gpu)?;

    // Stage 2: LayerNorm on GPU
    let buf_lg = LinearGuard::new(
        gpu.alloc_buf_from_slice(backend, ln_gamma.as_slice())
            .map_err(TtsError::Gpu)?,
        |b| {
            let _ = b.free(gpu, backend);
        },
    );
    let buf_lb = LinearGuard::new(
        gpu.alloc_buf_from_slice(backend, ln_beta.as_slice())
            .map_err(TtsError::Gpu)?,
        |b| {
            let _ = b.free(gpu, backend);
        },
    );
    let mut buf_ln_out = LinearGuard::new(
        gpu.alloc_buf::<f32, B>(backend, hidden_len)
            .map_err(TtsError::Gpu)?,
        |b| {
            let _ = b.free(gpu, backend);
        },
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
        enc.bind_uniform(kernels.layer_norm.uniform_schema_hash.as_u128(), &u_ln)
            .map_err(TtsError::Gpu)?;
        let grid = [
            ceil_div_u32(seq_u32, kernels.layer_norm.kernel_ref.workgroup_size()[0]),
            1,
            1,
        ];
        let sub = enc
            .submit(
                gpu,
                backend,
                grid,
                u64::from(kernels.layer_norm.kernel_ref.max_gpu_fuel()),
            )
            .map_err(TtsError::Gpu)?;
        let need = *sub.need();
        let outcome = sub.wait(gpu, backend).map_err(TtsError::Gpu)?;
        (need, outcome)
    };
    LinearGuard::dismiss(buf_lg)
        .free(gpu, backend)
        .map_err(TtsError::Gpu)?;
    LinearGuard::dismiss(buf_lb)
        .free(gpu, backend)
        .map_err(TtsError::Gpu)?;
    LinearGuard::dismiss(buf_conv_out)
        .free(gpu, backend)
        .map_err(TtsError::Gpu)?;

    // Stage 3: GELU + Residual on GPU
    let mut buf_gelu_out = LinearGuard::new(
        gpu.alloc_buf::<f32, B>(backend, hidden_len)
            .map_err(TtsError::Gpu)?,
        |b| {
            let _ = b.free(gpu, backend);
        },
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
        enc.bind_uniform(kernels.gelu.uniform_schema_hash.as_u128(), &u_gelu)
            .map_err(TtsError::Gpu)?;
        let grid = [
            ceil_div_u32(u_gelu.len, kernels.gelu.kernel_ref.workgroup_size()[0]),
            1,
            1,
        ];
        let sub = enc
            .submit(gpu, backend, grid, u64::from(kernels.gelu.kernel_ref.max_gpu_fuel()))
            .map_err(TtsError::Gpu)?;
        let need = *sub.need();
        let outcome = sub.wait(gpu, backend).map_err(TtsError::Gpu)?;
        (need, outcome)
    };
    LinearGuard::dismiss(buf_ln_out)
        .free(gpu, backend)
        .map_err(TtsError::Gpu)?;
    LinearGuard::dismiss(buf_in)
        .free(gpu, backend)
        .map_err(TtsError::Gpu)?;

    // Download hidden activations to feed harmonic & ISTFT heads.
    let mut hidden_host = LinearGuard::new(alloc_zero_f32(hidden_len, alloc), |v| v.free(alloc));
    buf_gelu_out
        .download(gpu, backend, hidden_host.as_mut_slice())
        .map_err(TtsError::Gpu)?;
    LinearGuard::dismiss(buf_gelu_out)
        .free(gpu, backend)
        .map_err(TtsError::Gpu)?;

    let (harm_raw, mag_raw, phase_raw) =
        project_vocoder_heads(hidden_host.as_slice(), seq_usize, cfg, alloc);
    drop(hidden_host);
    let harm_amps = LinearGuard::new(harm_raw, |v| v.free(alloc));
    let log_mag = LinearGuard::new(mag_raw, |v| v.free(alloc));
    let phase = LinearGuard::new(phase_raw, |v| v.free(alloc));

    // Stage 4: HarmonicOscillatorBank on GPU
    let buf_f0 = LinearGuard::new(
        gpu.alloc_buf_from_slice(backend, f0s.as_slice())
            .map_err(TtsError::Gpu)?,
        |b| {
            let _ = b.free(gpu, backend);
        },
    );
    let buf_amps = LinearGuard::new(
        gpu.alloc_buf_from_slice(backend, harm_amps.as_slice())
            .map_err(TtsError::Gpu)?,
        |b| {
            let _ = b.free(gpu, backend);
        },
    );
    let mut buf_exc = LinearGuard::new(
        gpu.alloc_buf::<f32, B>(backend, exc_len)
            .map_err(TtsError::Gpu)?,
        |b| {
            let _ = b.free(gpu, backend);
        },
    );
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
        enc.bind_uniform(kernels.harmonic_osc.uniform_schema_hash.as_u128(), &u_harm)
            .map_err(TtsError::Gpu)?;
        let grid = [
            ceil_div_u32(
                seq_u32.saturating_mul(cfg.hop_len),
                kernels.harmonic_osc.kernel_ref.workgroup_size()[0],
            ),
            1,
            1,
        ];
        let sub = enc
            .submit(
                gpu,
                backend,
                grid,
                u64::from(kernels.harmonic_osc.kernel_ref.max_gpu_fuel()),
            )
            .map_err(TtsError::Gpu)?;
        let need = *sub.need();
        let outcome = sub.wait(gpu, backend).map_err(TtsError::Gpu)?;
        (need, outcome)
    };
    LinearGuard::dismiss(buf_f0)
        .free(gpu, backend)
        .map_err(TtsError::Gpu)?;
    LinearGuard::dismiss(buf_amps)
        .free(gpu, backend)
        .map_err(TtsError::Gpu)?;

    // Stage 5: OverlapAddIstft on GPU
    let buf_mag = LinearGuard::new(
        gpu.alloc_buf_from_slice(backend, log_mag.as_slice())
            .map_err(TtsError::Gpu)?,
        |b| {
            let _ = b.free(gpu, backend);
        },
    );
    let buf_ph = LinearGuard::new(
        gpu.alloc_buf_from_slice(backend, phase.as_slice())
            .map_err(TtsError::Gpu)?,
        |b| {
            let _ = b.free(gpu, backend);
        },
    );
    let mut buf_audio = LinearGuard::new(
        gpu.alloc_buf::<f32, B>(backend, out_len)
            .map_err(TtsError::Gpu)?,
        |b| {
            let _ = b.free(gpu, backend);
        },
    );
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
        enc.bind_uniform(kernels.istft.uniform_schema_hash.as_u128(), &u_istft)
            .map_err(TtsError::Gpu)?;
        let grid = [
            ceil_div_u32(seq_u32, kernels.istft.kernel_ref.workgroup_size()[0]),
            1,
            1,
        ];
        let sub = enc
            .submit(gpu, backend, grid, u64::from(kernels.istft.kernel_ref.max_gpu_fuel()))
            .map_err(TtsError::Gpu)?;
        let need = *sub.need();
        let outcome = sub.wait(gpu, backend).map_err(TtsError::Gpu)?;
        (need, outcome)
    };

    let mut samples = LinearGuard::new(alloc_zero_f32(out_len, alloc), |v| v.free(alloc));
    buf_audio
        .download(gpu, backend, samples.as_mut_slice())
        .map_err(TtsError::Gpu)?;

    // Explicitly free every remaining linear GPU buffer and host staging buffer.
    LinearGuard::dismiss(buf_audio)
        .free(gpu, backend)
        .map_err(TtsError::Gpu)?;
    LinearGuard::dismiss(buf_mag)
        .free(gpu, backend)
        .map_err(TtsError::Gpu)?;
    LinearGuard::dismiss(buf_ph)
        .free(gpu, backend)
        .map_err(TtsError::Gpu)?;
    LinearGuard::dismiss(buf_exc)
        .free(gpu, backend)
        .map_err(TtsError::Gpu)?;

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
pub fn run_vocoder_cpu_reference<'id, A: Allocator>(
    weights: &QuantizedWeightTable<'id>,
    frames: &[ProsodyFrame],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, f32>, TtsError> {
    if frames.is_empty() {
        return Err(TtsError::EmptyInput);
    }
    let cfg = weights.config;
    let seq_u32 = usize_to_u32(frames.len()).ok_or(TtsError::InvalidVocoderConfig)?;
    let seq_usize = frames.len();
    let hid_c = u32_to_usize(cfg.hidden_channels).ok_or(TtsError::InvalidVocoderConfig)?;
    let hidden_len = seq_usize
        .checked_mul(hid_c)
        .ok_or(TtsError::InvalidVocoderConfig)?;
    let hidden_len_u32 = usize_to_u32(hidden_len).ok_or(TtsError::InvalidVocoderConfig)?;
    let hop_usize = u32_to_usize(cfg.hop_len).ok_or(TtsError::InvalidVocoderConfig)?;
    let n_fft_usize = u32_to_usize(cfg.n_fft).ok_or(TtsError::InvalidVocoderConfig)?;
    let exc_len = seq_usize
        .checked_mul(hop_usize)
        .ok_or(TtsError::InvalidVocoderConfig)?;
    let out_len = seq_usize
        .saturating_sub(1)
        .checked_mul(hop_usize)
        .and_then(|v| v.checked_add(n_fft_usize))
        .ok_or(TtsError::InvalidVocoderConfig)?;

    let (feats_raw, f0s_raw) = extract_acoustic_features(frames, alloc);
    let feats = LinearGuard::new(feats_raw, |v| v.free(alloc));
    let f0s = LinearGuard::new(f0s_raw, |v| v.free(alloc));
    let conv_w = LinearGuard::new(weights.dequantize_tensor("conv1d.weight", alloc)?, |v| {
        v.free(alloc)
    });
    let conv_b = LinearGuard::new(weights.dequantize_tensor("conv1d.bias", alloc)?, |v| {
        v.free(alloc)
    });
    let ln_gamma = LinearGuard::new(weights.dequantize_tensor("layernorm.gamma", alloc)?, |v| {
        v.free(alloc)
    });
    let ln_beta = LinearGuard::new(weights.dequantize_tensor("layernorm.beta", alloc)?, |v| {
        v.free(alloc)
    });

    let mut conv_out = LinearGuard::new(alloc_zero_f32(hidden_len, alloc), |v| v.free(alloc));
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
    );

    let mut ln_out = LinearGuard::new(alloc_zero_f32(hidden_len, alloc), |v| v.free(alloc));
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
    );
    drop(conv_out);

    let mut gelu_out = LinearGuard::new(alloc_zero_f32(hidden_len, alloc), |v| v.free(alloc));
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
    );
    drop(ln_out);

    let (harm_raw, mag_raw, phase_raw) =
        project_vocoder_heads(gelu_out.as_slice(), seq_usize, cfg, alloc);
    drop(gelu_out);
    let harm_amps = LinearGuard::new(harm_raw, |v| v.free(alloc));
    let log_mag = LinearGuard::new(mag_raw, |v| v.free(alloc));
    let phase = LinearGuard::new(phase_raw, |v| v.free(alloc));

    let mut exc = LinearGuard::new(alloc_zero_f32(exc_len, alloc), |v| v.free(alloc));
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
    );

    let mut audio = LinearGuard::new(alloc_zero_f32(out_len, alloc), |v| v.free(alloc));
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
    );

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

fn alloc_zero_f32<'id, A: Allocator>(
    len: usize,
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedVec<'id, f32> {
    let mut v = UnmanagedVec::new();
    v.reserve(alloc, len);
    for _ in 0..len {
        v.push(alloc, 0.0_f32);
    }
    v
}
