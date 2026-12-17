//! `blaze-tts` — Pure-Rust `#![no_std]` sans-IO Text-to-Speech engine dogfooding
//! `bstd::gpu` and `blaze-gpu-emit`.
//!
//! Architecture:
//! - [`frontend`]: deterministic text normalizer (numbers, decimals, tech/audio abbreviations,
//!   punctuation pauses), English G2P lexicon + rule engine, and `10 ms` prosody & `F0` intonation
//!   planner.
//! - [`synth`]: built-in zero-weight parallel Klatt formant + LF glottal-pulse + fricative +
//!   plosive synthesizer (`24,000 Hz` mono `f32`, 0 MB weights, 100% offline).
//! - [`gpu_vocoder`]: CPU implementation of a five-stage `bstd::gpu` dispatch graph
//!   (`Conv1D`, `LayerNorm`, `GELU`, `HarmonicOscillatorBank`, `OverlapAddIstft`) over a typed
//!   `QuantizedWeightTable`, with a separate CPU reference. The verified WGSL and MSL
//!   shaders probe bindings and bounded loops only. Hardware synthesis is unsupported.
//! - [`wav`]: pure `#![no_std]` deterministic `PCM16` and `IEEE Float32` RIFF/WAVE encoder and
//!   header verifier over `bstd::audio::Pcm`.
//!
//! Strictly `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, zero external deps,
//! explicit `Alloc` (zero stored allocators), 0 `core::fmt`, and 0 `as` casts.

#![no_std]
#![feature(register_tool, custom_inner_attributes, default_field_values)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]
#![deny(clippy::as_conversions)]

pub mod frontend;
pub mod gpu_vocoder;
pub mod num;
pub mod synth;
pub mod wav;

#[cfg(test)]
mod tests;

use blaze_own::{Alloc, DropWith, LinearGuard};
use bstd::{audio::Pcm, gpu::GpuError};

pub use frontend::{
    BoundaryTone, FRAME_HOP_MS, FRAME_HOP_SAMPLES, PauseKind, Phoneme, PlannedPhoneme,
    ProsodyFrame, ProsodyOpts, SAMPLE_RATE_HZ, Stress, UtterancePlan, normalize_text,
    plan_utterance, word_to_phonemes,
};
pub use gpu_vocoder::{
    Conv1DUniform, EmittedStageShaders, GeluUniform, HarmonicOscUniform, IstftUniform,
    LayerNormUniform, QuantFormat, QuantizedWeightTable, TensorDesc, VOCODER_IN_CHANNELS,
    VerifiedStageKernel, VocoderComputeBackend, VocoderConfig, VocoderGpuResult,
    VocoderKernelBundle, VocoderStage, emit_verified_stage_shaders, extract_acoustic_features,
    run_vocoder_cpu_reference, run_vocoder_gpu, stage_uniform_schema_hash,
};
pub use synth::{
    AudioTrack, FormantTarget, SynthOpts, formant_target, synthesize_frames, synthesize_klatt,
    synthesize_sustained_phoneme,
};
pub use wav::{WAV_HEADER_BYTES, WavBuffer, WavEncodeOpts, WavFormat, WavHeader, encode_wav};

/// Typed errors returned across `blaze-tts` (Rule 3 `no-fallback`, Rule 19 `errors-name-the-thing`,
/// zero `core::fmt`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TtsError {
    /// Input text or frame sequence was empty.
    EmptyInput,
    /// Input UTF-8 string exceeded the bounded frontend cap.
    InputTooLarge { len: usize, max: usize },
    /// An intermediate or output buffer exceeded its bounded capacity (Rule 18).
    OutputLimitExceeded { what: &'static str, limit: usize },
    /// An owning buffer could not be allocated.
    Allocation(blaze_own::AllocFailure),
    /// Invalid audio sample rate or channel count.
    InvalidAudioFormat { rate: u32, channels: u16 },
    /// Malformed RIFF/WAVE header or mismatched byte size.
    InvalidWavHeader { reason: &'static str },
    /// Invalid neural vocoder configuration or weight payload.
    InvalidVocoderConfig,
    /// Required tensor missing from `QuantizedWeightTable`.
    MissingTensor { name: &'static str },
    /// Safe GPU kernel LIR construction or `blaze-gpu-emit` verification failed.
    KernelVerificationFailed { stage: &'static str },
    /// GPU AIR verification rejected a stage.
    InvalidKernelAir { stage: &'static str, cause: blaze_gpu_emit::GpuAirVerifyError },
    /// Shader lowering rejected a verified stage.
    ShaderEmissionFailed { stage: &'static str, cause: blaze_gpu_emit::LowerGpuError },
    /// A submitted vocoder stage stopped before producing its output.
    VocoderDispatchFailed { stage: &'static str, status: bstd::gpu::GpuDispatchStatus },
    /// Underlying `bstd::gpu` error.
    Gpu(GpuError),
}

impl TtsError {
    /// Short machine-readable error classification (zero `core::fmt`).
    #[inline]
    pub const fn kind_str(self) -> &'static str {
        match self {
            Self::EmptyInput => "empty_input",
            Self::InputTooLarge { .. } => "input_too_large",
            Self::OutputLimitExceeded { .. } => "output_limit_exceeded",
            Self::Allocation(_) => "allocation",
            Self::InvalidAudioFormat { .. } => "invalid_audio_format",
            Self::InvalidWavHeader { .. } => "invalid_wav_header",
            Self::InvalidVocoderConfig => "invalid_vocoder_config",
            Self::MissingTensor { .. } => "missing_tensor",
            Self::KernelVerificationFailed { .. } => "kernel_verification_failed",
            Self::InvalidKernelAir { .. } => "invalid_kernel_air",
            Self::ShaderEmissionFailed { .. } => "shader_emission_failed",
            Self::VocoderDispatchFailed { .. } => "vocoder_dispatch_failed",
            Self::Gpu(_) => "gpu_error",
        }
    }
}

/// End-to-end offline synthesis helper: normalizes `text`, plans prosody, synthesizes `24,000 Hz`
/// mono audio with the zero-weight Klatt formant engine, and encodes a deterministic RIFF/WAVE
/// buffer using explicit `alloc`.
pub fn synthesize_text_to_wav(
    text: &str,
    prosody: ProsodyOpts,
    synth: SynthOpts,
    format: WavFormat,
) -> Result<WavBuffer, TtsError> using alloc: Alloc<'_> {
    let plan = LinearGuard::new(plan_utterance(text, prosody)?, |v| v.drop_with(alloc));
    let track = LinearGuard::new(synthesize_klatt(&plan, synth)?, |v| v.drop_with(alloc));
    drop(plan);
    encode_wav(
        track.samples(),
        WavEncodeOpts {
            pcm: Pcm {
                rate: track.sample_rate_hz,
                channels: 1,
            },
            format,
        },
    )
}
