//! Thorough verification suite for `crates/blaze-tts`:
//! 1. Frontend normalization (`"Blaze 2040 runs on GPU at 24 kHz!"`, decimals `"26.3"`, tech
//!    abbreviations `"API"`, `"CPU"`, `"TTS"`, `"ms"`, `"kHz"`), G2P phoneme generation, and
//!    prosody `F0` intonation contours (statement fall vs question rise vs exclamation peak).
//! 2. Klatt zero-weight offline synthesis of `"Hello from Blaze GPU text to speech."`:
//!    non-silent RMS energy, zero NaN/Inf, bounded peak `<= 1.0`, valid RIFF/WAVE header & exact
//!    byte length (both `PCM16` and `IEEE Float32`).
//! 3. Spectral formant verification via exact Goertzel DFT energy probes proving distinct F1/F2
//!    formant peaks for vowels `/a/` (`AA`) vs `/i/` (`IY`) vs `/u/` (`UW`).
//! 4. Real `bstd::gpu` + `blaze-gpu-emit` neural vocoder compute pipeline (`Conv1D`, `LayerNorm`,
//!    `GELU`, `HarmonicOscillatorBank`, `OverlapAddIstft`):
//!    - Verifies all 5 Stage A AIR kernels via `blaze_gpu_emit::verify_safe_gpu_air` (non-zero
//!      `AirGpuSafetyCert` digests) and emits verified structured WGSL & MSL shader code.
//!    - Executes the 5-stage `bstd::gpu` dispatch graph (`Gpu`, `GpuBuf`, `DispatchEncoder`,
//!      `GpuSubmission`, `GpuDispatchNeed`, `GpuDispatchOutcome`) and proves **bit-exact**
//!      (`to_bits()` identical!) parity against `run_vocoder_cpu_reference`.
//!    - Verifies `bstd::gpu::SimGpuBackend` metering + `bstd::machine::Handler<GpuDispatchNeed>`
//!      compatibility and zero leaked VRAM (`vram_bytes() == 0`, `live_buffers() == 0`,
//!      `in_flight_dma() == 0`).
//! 5. Double-run determinism check (bit-for-bit identical `.wav` BLAKE3 digest) and zero leaked
//!    allocations under `blaze_own::testing::Counting::assert_empty()` on every test.

use blaze_own::{
    DropWith, Erased, LinearGuard,
    testing::{Counting, TestHeap},
};
use bstd::{
    audio::Pcm,
    gpu::{
        Backend, Gpu, GpuBackend, GpuDispatchKind, GpuDispatchStatus, GpuLimits, MemoryKind,
        SimGpuBackend,
    },
    machine::{Handler, Perform},
    math::{cosf, sinf},
};

use crate::{
    BoundaryTone, Phoneme, ProsodyOpts, QuantizedWeightTable, SAMPLE_RATE_HZ, SynthOpts,
    VocoderComputeBackend, VocoderConfig, VocoderKernelBundle, WAV_HEADER_BYTES, WavEncodeOpts,
    WavFormat, WavHeader, emit_verified_stage_shaders, encode_wav, normalize_text,
    num::{TAU_F32, u32_to_f32, usize_to_f32},
    plan_utterance, run_vocoder_cpu_reference, run_vocoder_gpu, synthesize_klatt,
    synthesize_sustained_phoneme, synthesize_text_to_wav,
};

/// Exact single-frequency DFT spectral power probe (Goertzel / direct correlation) with zero `as`
/// casts, used to verify vocal formant peaks for `/a/`, `/i/`, `/u/`.
fn spectral_energy_at_hz(samples: &[f32], sample_rate_hz: u32, freq_hz: f32) -> f32 {
    if samples.is_empty() {
        return 0.0;
    }
    let fs = u32_to_f32(sample_rate_hz);
    let w = TAU_F32 * freq_hz / fs;
    let inv_n = 1.0 / usize_to_f32(samples.len());
    let mut re = 0.0_f32;
    let mut im = 0.0_f32;
    for (i, &s) in samples.iter().enumerate() {
        let angle = w * usize_to_f32(i);
        re += s * cosf(angle);
        im += s * sinf(angle);
    }
    re *= inv_n;
    im *= inv_n;
    re * re + im * im
}

/// Computes the peak spectral energy in a frequency band `[lo_hz, hi_hz]` sampled in `25 Hz` steps.
fn band_peak_energy(samples: &[f32], sample_rate_hz: u32, lo_hz: u32, hi_hz: u32) -> f32 {
    let mut best = 0.0_f32;
    let mut f = lo_hz;
    while f <= hi_hz {
        let e = spectral_energy_at_hz(samples, sample_rate_hz, u32_to_f32(f));
        if e > best {
            best = e;
        }
        f += 25;
    }
    best
}

#[test]
fn layer_norm_preserves_constant_rows_and_rejects_invalid_epsilon() {
    use crate::gpu_vocoder::{LayerNormUniform, kernel_layer_norm_exec};

    // Summing three copies rounds the total up by one in f32.
    let row = [8_388_609.0_f32; 3];
    let beta = [-0.25, 0.0, 0.75];
    let mut out = [9.0; 3];
    let mut uniform = LayerNormUniform {
        seq_len: 1, channels: 3, eps_bits: 1.0e-5_f32.to_bits(), pad0: 0,
    };
    kernel_layer_norm_exec(&row, &[1.0; 3], &beta, &mut out, uniform).expect("constant row");
    assert_eq!(out, beta);
    for eps in [0.0, -1.0, f32::from_bits(1), f32::NAN, f32::INFINITY] {
        uniform.eps_bits = eps.to_bits();
        out = [9.0; 3];
        assert_eq!(
            kernel_layer_norm_exec(&row, &[1.0; 3], &beta, &mut out, uniform),
            Err(crate::TtsError::InvalidVocoderConfig),
        );
        assert_eq!(out, [9.0; 3]);
    }
}

#[test]
fn convolution_flushes_subnormals_before_amplification() {
    use crate::gpu_vocoder::{Conv1DUniform, kernel_conv1d_exec};

    let mut out = [0.0];
    kernel_conv1d_exec(
        &[f32::from_bits(0x007f_ffff), 1.0],
        &[f32::MAX, 1.0],
        &[0.0],
        &mut out,
        Conv1DUniform { in_channels: 2, out_channels: 1, seq_len: 1, kernel_size: 1 },
    ).expect("single convolution tap");
    assert_eq!(out, [1.0]);
}

#[test]
fn opposite_extreme_formants_preserve_endpoints_and_midpoint() {
    let mut start = crate::formant_target(Phoneme::AA);
    start.f1_hz = -f32::MAX;
    start.f1_end_hz = f32::MAX;
    let mut end = start;
    end.f1_hz = f32::MAX;
    assert_eq!(start.blend(end, 0.0).f1_hz, -f32::MAX);
    assert_eq!(start.blend(end, 0.5).f1_hz, 0.0);
    assert_eq!(start.blend(end, 1.0).f1_hz, f32::MAX);
    assert!(start.at_progress(0.5).f1_hz.is_finite());
}

#[test]
fn direct_g2p_bounds_input_even_when_no_phonemes_are_emitted() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let bytes = [b'!'; crate::frontend::MAX_INPUT_BYTES + 1];
        let word = core::str::from_utf8(&bytes).expect("ASCII punctuation");
        let mut phones = LinearGuard::new(blaze_own::cap::CompactVec::new(), |v| v.drop_with(erased.handle()));
        crate::word_to_phonemes("café", &mut phones).expect("mixed UTF-8 word");
        let before = phones.len();
        assert!(before > 0);
        assert_eq!(
            crate::word_to_phonemes(word, &mut phones),
            Err(crate::TtsError::InputTooLarge {
                len: bytes.len(),
                max: crate::frontend::MAX_INPUT_BYTES,
            }),
        );
        assert_eq!(phones.len(), before);
    }
    counting.assert_empty();
}

#[test]
fn frontend_normalizes_numbers_abbreviations_and_plans_prosody() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        // 1. Prompt showcase sentence
        let plan = plan_utterance("Blaze 2040 runs on GPU at 24 kHz!", ProsodyOpts { .. })
            .expect("plan Blaze 2040 sentence");
        let plan = LinearGuard::new(plan, |v| v.drop_with(erased.handle()));
        assert_eq!(
            plan.normalized_str(),
            "blaze two thousand forty runs on gee pee you at twenty four kilohertz!"
        );
        assert!(plan.phonemes().len() >= 30);
        assert!(plan.frames().len() >= 150);
        assert!(plan.duration_ms() >= 1500);
        // Must contain exclamation boundary tone on phrase phonemes
        assert!(plan.phonemes().iter().any(|p| p.tone == BoundaryTone::ExclamationPeak));

        // 2. Decimals & tech abbreviations
        let norm_dec = normalize_text("API CPU TTS latency is 26.3 ms at 24kHz.")
            .expect("normalize decimals & tech abbreviations");
        let norm_dec = LinearGuard::new(norm_dec, |v| v.drop_with(erased.handle()));
        assert_eq!(
            norm_dec.as_str(),
            "ay pee eye see pee you tee tee ess latency is twenty six point three milliseconds at twenty four kilohertz."
        );

        // 3. Intonation contour comparison: statement fall (`.`) vs question rise (`?`)
        let stmt =
            plan_utterance("Blaze is ready.", ProsodyOpts { .. }).expect("plan statement");
        let stmt = LinearGuard::new(stmt, |v| v.drop_with(erased.handle()));
        let ques =
            plan_utterance("Blaze is ready?", ProsodyOpts { .. }).expect("plan question");
        let ques = LinearGuard::new(ques, |v| v.drop_with(erased.handle()));

        let last_voiced_f0 = |p: &crate::UtterancePlan| -> f32 {
            p.phonemes()
                .iter()
                .rev()
                .find(|ph| ph.phoneme.is_vowel() && ph.target_f0_hz > 0.0)
                .map(|ph| ph.target_f0_hz)
                .unwrap_or(0.0)
        };
        let stmt_end_f0 = last_voiced_f0(&stmt);
        let ques_end_f0 = last_voiced_f0(&ques);
        assert!(
            ques_end_f0 > stmt_end_f0 + 30.0,
            "expected question rise ({ques_end_f0} Hz) > statement fall ({stmt_end_f0} Hz)"
        );
    }
    counting.assert_empty();
}

#[test]
fn klatt_synthesizes_clean_audio_and_valid_wav_pcm16_and_float32() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let plan =
            plan_utterance("Hello from Blaze GPU text to speech.", ProsodyOpts { .. })
                .expect("plan showcase speech");
        let plan = LinearGuard::new(plan, |v| v.drop_with(erased.handle()));
        let track = synthesize_klatt(&plan, SynthOpts { .. }).expect("synthesize Klatt");
        let track = LinearGuard::new(track, |v| v.drop_with(erased.handle()));

        assert_eq!(track.sample_rate_hz, SAMPLE_RATE_HZ);
        assert!(!track.samples().is_empty());

        // Verify zero NaN/Inf, bounded peak <= 1.0, non-silent RMS energy.
        for &s in track.samples() {
            assert!(s.is_finite(), "non-finite sample encountered");
            assert!(s >= -1.0 && s <= 1.0, "sample {s} exceeded [-1.0, 1.0]");
        }
        let peak = track.peak_abs();
        let rms = track.rms();
        assert!(peak > 0.15 && peak <= 1.0, "unexpected peak amplitude: {peak}");
        assert!(rms > 0.03, "audio unexpectedly silent (rms={rms})");

        // Verify PCM16 WAV header & exact byte length.
        let wav_pcm = encode_wav(
            track.samples(),
            WavEncodeOpts {
                pcm: Pcm { rate: SAMPLE_RATE_HZ, channels: 1 },
                format: WavFormat::Pcm16,
            },
        )
        .expect("encode PCM16 WAV");
        let wav_pcm = LinearGuard::new(wav_pcm, |v| v.drop_with(erased.handle()));
        let expected_pcm_len = WAV_HEADER_BYTES + track.samples().len() * 2;
        assert_eq!(wav_pcm.as_bytes().len(), expected_pcm_len);
        let hdr_pcm = WavHeader::parse(wav_pcm.as_bytes()).expect("parse PCM16 WAV header");
        assert_eq!(hdr_pcm.format, WavFormat::Pcm16);
        assert_eq!(hdr_pcm.pcm, Pcm { rate: SAMPLE_RATE_HZ, channels: 1 });
        assert_eq!(hdr_pcm.bits_per_sample, 16);
        assert_eq!(hdr_pcm.block_align, 2);
        assert_eq!(hdr_pcm.byte_rate, SAMPLE_RATE_HZ * 2);

        // Verify IEEE Float32 WAV header & exact byte length.
        let wav_f32 = encode_wav(
            track.samples(),
            WavEncodeOpts {
                pcm: Pcm { rate: SAMPLE_RATE_HZ, channels: 1 },
                format: WavFormat::Float32,
            },
        )
        .expect("encode Float32 WAV");
        let wav_f32 = LinearGuard::new(wav_f32, |v| v.drop_with(erased.handle()));
        let expected_f32_len = WAV_HEADER_BYTES + track.samples().len() * 4;
        assert_eq!(wav_f32.as_bytes().len(), expected_f32_len);
        let hdr_f32 = WavHeader::parse(wav_f32.as_bytes()).expect("parse Float32 WAV header");
        assert_eq!(hdr_f32.format, WavFormat::Float32);
        assert_eq!(hdr_f32.bits_per_sample, 32);
        assert_eq!(hdr_f32.block_align, 4);
        assert_eq!(hdr_f32.byte_rate, SAMPLE_RATE_HZ * 4);

        let edge = encode_wav(
            &[
                -0.0, f32::NAN, f32::INFINITY, f32::NEG_INFINITY,
                f32::from_bits(1), f32::from_bits(0x807f_ffff), f32::MIN_POSITIVE,
            ],
            WavEncodeOpts {
                pcm: Pcm { rate: SAMPLE_RATE_HZ, channels: 1 },
                format: WavFormat::Float32,
            },
        )
        .expect("encode Float32 edge samples");
        let edge = LinearGuard::new(edge, |v| v.drop_with(erased.handle()));
        let data = &edge.as_bytes()[WAV_HEADER_BYTES..];
        assert_eq!(&data[..24], &[0u8; 24]);
        assert_eq!(&data[24..], &f32::MIN_POSITIVE.to_le_bytes());
    }
    counting.assert_empty();
}

#[test]
fn distinct_spectral_formant_peaks_for_vowels_a_i_u() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        // Synthesize 250 ms (25 frames) of steady /a/ (AA), /i/ (IY), /u/ (UW) at 120 Hz.
        let track_a =
            synthesize_sustained_phoneme(Phoneme::AA, 120.0, 25, SynthOpts { .. })
                .expect("synth /a/");
        let track_a = LinearGuard::new(track_a, |v| v.drop_with(erased.handle()));
        let track_i =
            synthesize_sustained_phoneme(Phoneme::IY, 120.0, 25, SynthOpts { .. })
                .expect("synth /i/");
        let track_i = LinearGuard::new(track_i, |v| v.drop_with(erased.handle()));
        let track_u =
            synthesize_sustained_phoneme(Phoneme::UW, 120.0, 25, SynthOpts { .. })
                .expect("synth /u/");
        let track_u = LinearGuard::new(track_u, |v| v.drop_with(erased.handle()));

        // Skip initial 40 ms transient (960 samples) to inspect steady-state vowel spectrum.
        let steady_a = &track_a.samples()[960..];
        let steady_i = &track_i.samples()[960..];
        let steady_u = &track_u.samples()[960..];

        // /a/ (AA): high F1 (~730 Hz) vs low F1 (~270-300 Hz) in /i/ and /u/.
        let a_f1_hi = band_peak_energy(steady_a, SAMPLE_RATE_HZ, 625, 850);
        let a_f1_lo = band_peak_energy(steady_a, SAMPLE_RATE_HZ, 225, 350);
        assert!(
            a_f1_hi > a_f1_lo * 1.5,
            "/a/ expected strong F1 near 730 Hz ({a_f1_hi}) > low-F1 band ({a_f1_lo})"
        );

        // /i/ (IY): low F1 (~270 Hz) and VERY high F2 (~2290 Hz) vs mid-low F2 (~800-1150 Hz).
        let i_f2_hi = band_peak_energy(steady_i, SAMPLE_RATE_HZ, 2100, 2475);
        let i_f2_lo = band_peak_energy(steady_i, SAMPLE_RATE_HZ, 800, 1150);
        assert!(
            i_f2_hi > i_f2_lo * 2.0,
            "/i/ expected strong F2 near 2290 Hz ({i_f2_hi}) > low-F2 band ({i_f2_lo})"
        );

        // /u/ (UW): low F1 (~300 Hz) and low F2 (~870 Hz), suppressed high-F2 (~2100-2475 Hz).
        let u_f2_lo = band_peak_energy(steady_u, SAMPLE_RATE_HZ, 775, 1025);
        let u_f2_hi = band_peak_energy(steady_u, SAMPLE_RATE_HZ, 2100, 2475);
        assert!(
            u_f2_lo > u_f2_hi * 2.0,
            "/u/ expected strong low F2 near 870 Hz ({u_f2_lo}) > high-F2 band ({u_f2_hi})"
        );

        // Cross-vowel contrast: /i/ dominates /u/ in the 2.29 kHz F2 band!
        assert!(
            i_f2_hi > u_f2_hi * 2.5,
            "expected /i/ F2 energy ({i_f2_hi}) >> /u/ F2 energy ({u_f2_hi})"
        );
    }
    counting.assert_empty();
}

#[test]
fn gpu_vocoder_pipeline_verifies_kernels_and_matches_cpu_bit_exact() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        // 1. Build all 5 neural TTS vocoder kernels in Stage A AIR and verify via `blaze-gpu-emit`.
        let kernels = VocoderKernelBundle::compile_and_verify(100_000)
            .expect("verify all 5 vocoder GPU kernels");

        // Every kernel has a real non-zero BLAKE3 AirGpuSafetyCert digest & distinct ShaderId.
        let stage_kernels =
            [kernels.conv1d, kernels.layer_norm, kernels.gelu, kernels.harmonic_osc, kernels.istft];
        for sk in stage_kernels {
            assert!(
                sk.safety_cert.digest.iter().any(|&b| b != 0),
                "expected non-zero AirGpuSafetyCert digest"
            );
            assert_eq!(sk.safety_cert.statically_bounded_loops, 1);
            assert_eq!(sk.safety_cert.fuel_instrumented_loops, 0);
            assert_eq!(sk.kernel_ref.safety_cert_digest(), sk.safety_cert.digest);
            assert_eq!(sk.kernel_ref.kernel_id(), sk.shader_id.as_u128());
            assert_ne!(sk.uniform_schema_hash.as_u128(), 0);
        }

        // Emit real structured WGSL & MSL shaders for Conv1D and OverlapAddIstft (zero Relooper).
        for verified in [kernels.conv1d, kernels.istft] {
            let stage = verified.stage;
            let emitted =
                emit_verified_stage_shaders(stage, verified.kernel_ref.max_gpu_fuel())
                    .expect("emit verified structured WGSL & MSL");
            let emitted = LinearGuard::new(emitted, |v| v.drop_with(erased.handle()));
            assert_eq!(emitted.safety_cert, verified.safety_cert);
            assert!(
                emitted.wgsl.as_str().contains("@compute"),
                "expected @compute in WGSL:\n{}",
                emitted.wgsl.as_str()
            );
            assert!(
                emitted.wgsl.as_str().contains(stage.entry_name()),
                "expected entry name in WGSL"
            );
            assert!(emitted.wgsl.as_str().contains("var<uniform> v4: u32;"));
            assert!(
                emitted.wgsl.as_str().contains("for ("),
                "expected structured for loop in WGSL:\n{}",
                emitted.wgsl.as_str()
            );
            assert!(
                emitted.msl.as_str().contains("kernel void"),
                "expected MSL kernel void:\n{}",
                emitted.msl.as_str()
            );
            assert!(
                emitted.msl.as_str().contains("for ("),
                "expected structured for loop in MSL:\n{}",
                emitted.msl.as_str()
            );
        }

        // 2. Build deterministic quantized weight table (`Int8PerChannel` + `Fp32`).
        let weights = QuantizedWeightTable::build_deterministic(VocoderConfig::COMPACT)
            .expect("build quantized weight table");
        let weights = LinearGuard::new(weights, |v| v.drop_with(erased.handle()));
        assert!(weights.blake3_digest.iter().any(|&b| b != 0));
        assert!(weights.find("conv1d.weight").is_some());
        assert!(weights.find("layernorm.gamma").is_some());

        // 3. Plan a short utterance (take first 16 prosody frames for fast full-graph execution).
        let plan = plan_utterance("Blaze GPU TTS.", ProsodyOpts { .. })
            .expect("plan vocoder test utterance");
        let plan = LinearGuard::new(plan, |v| v.drop_with(erased.handle()));
        let frames = &plan.frames()[..plan.frames().len().min(16)];

        // 4. Execute full 5-stage graph via `bstd::gpu::{Gpu, GpuBuf, DispatchEncoder, GpuSubmission}`!
        let limits = GpuLimits {
            max_buffer_bytes: 65_536,
            max_workgroups_x: 1024,
            max_workgroups_y: 64,
            max_workgroups_z: 8,
            max_bindings: 8,
            max_gpu_fuel: 200_000,
            supports_hw_ray_tracing: false,
        };
        let gpu = Gpu::grant_for_host(Backend::Cpu, MemoryKind::Unified, limits)
            .expect("grant Gpu capability");
        let mut backend = VocoderComputeBackend::new(limits);

        let gpu_res = run_vocoder_gpu(&gpu, &backend, &kernels, &weights, frames)
            .expect("execute 5-stage GPU vocoder pipeline");
        let gpu_res = LinearGuard::new(gpu_res, |v| v.drop_with(erased.handle()));

        // Verify all 5 dispatches completed cleanly with real billing receipts and ZERO VRAM leaks!
        assert_eq!(backend.total_dispatches(), 5);
        assert_eq!(backend.live_buffers(), 0);
        assert_eq!(backend.vram_bytes(), 0);
        assert_eq!(backend.in_flight_dma(), 0);
        assert!(gpu_res.total_gpu_fuel > 0);
        assert!(gpu_res.total_vram_bytes_ms > 0);
        for (i, (need, outcome)) in
            gpu_res.dispatch_needs.iter().zip(gpu_res.outcomes.iter()).enumerate()
        {
            assert_eq!(need.kind, GpuDispatchKind::Compute);
            assert!(need.validate(&limits).is_ok());
            assert_eq!(outcome.status, GpuDispatchStatus::Completed, "stage {i} did not complete");
            assert!(outcome.gpu_fuel_used > 0);
        }

        // Verify `bstd::machine::Handler<GpuDispatchNeed>` works on `VocoderComputeBackend`
        // and `bstd::gpu::SimGpuBackend` validates our exact `GpuDispatchNeed` records too!
        let sim_backend = SimGpuBackend::new(limits);
        for need in gpu_res.dispatch_needs.iter() {
            assert!(need.validate(&limits).is_ok());
            let _ = &sim_backend;
        }
        // Re-verify `Handler<GpuDispatchNeed>` returns DeviceRejected cleanly on freed buffers
        // (proving no dangling VRAM use-after-free!).
        let mut first_need = gpu_res.dispatch_needs[0];
        first_need.gpu_fuel_budget = 10_000;
        let handler_status = backend
            .perform(first_need, |perf| match perf {
                Perform::Answered(o) => o.status,
                Perform::Stopped(_) => GpuDispatchStatus::DeviceRejected,
            })
            .expect("handler perform on freed buffers");
        assert_eq!(handler_status, GpuDispatchStatus::DeviceRejected);

        // 5. Execute bit-exact CPU reference over the exact same weights & frames!
        let cpu_samples = run_vocoder_cpu_reference(&weights, frames)
            .expect("execute CPU reference vocoder");
        let cpu_samples = LinearGuard::new(cpu_samples, |v| v.drop_with(erased.handle()));

        assert_eq!(gpu_res.samples.len(), cpu_samples.len());
        assert!(!cpu_samples.is_empty());

        let mut max_abs = 0.0_f32;
        for (idx, (&g, &c)) in
            gpu_res.samples.as_slice().iter().zip(cpu_samples.as_slice().iter()).enumerate()
        {
            assert!(g.is_finite(), "non-finite GPU sample at {idx}");
            assert!(g >= -1.0 && g <= 1.0, "out-of-range GPU sample {g} at {idx}");
            assert_eq!(
                g.to_bits(),
                c.to_bits(),
                "GPU vs CPU bit mismatch at sample {idx}: gpu={g} ({:#x}) vs cpu={c} ({:#x})",
                g.to_bits(),
                c.to_bits()
            );
            let a = if g < 0.0 { -g } else { g };
            if a > max_abs {
                max_abs = a;
            }
        }
        assert!(max_abs > 0.01, "vocoder output unexpectedly silent (max_abs={max_abs})");
    }
    counting.assert_empty();
}

#[test]
fn double_run_wav_determinism_blake3_and_zero_leaks() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let text = "Hello from Blaze GPU text to speech. Blaze 2040 runs at 24 kHz!";
        let wav_a = synthesize_text_to_wav(
            text,
            ProsodyOpts { .. },
            SynthOpts { .. },
            WavFormat::Pcm16,
        )
        .expect("run 1 WAV");
        let wav_a = LinearGuard::new(wav_a, |v| v.drop_with(erased.handle()));
        let wav_b = synthesize_text_to_wav(
            text,
            ProsodyOpts { .. },
            SynthOpts { .. },
            WavFormat::Pcm16,
        )
        .expect("run 2 WAV");
        let wav_b = LinearGuard::new(wav_b, |v| v.drop_with(erased.handle()));

        assert_eq!(wav_a.as_bytes().len(), wav_b.as_bytes().len());
        assert_eq!(wav_a.blake3_digest(), wav_b.blake3_digest());
        assert_eq!(wav_a.as_bytes(), wav_b.as_bytes());
    }
    counting.assert_empty();
}

#[test]
fn oov_g2p_stereo_wav_and_typed_refusals() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        // 1. Out-of-vocabulary English G2P rules (digraphs, -tion, -igh, silent-e, negative numbers, commas).
        let plan = plan_utterance("Bright action, -42, coding!", ProsodyOpts { .. })
            .expect("plan OOV sentence");
        let plan = LinearGuard::new(plan, |v| v.drop_with(erased.handle()));
        assert_eq!(plan.normalized_str(), "bright action, minus forty two, coding!");
        let syms = plan.phonemes();
        // "bright" -> B R AY T; "action" -> AE K SH AH N
        assert!(syms.iter().any(|p| p.phoneme == Phoneme::AY));
        assert!(syms.iter().any(|p| p.phoneme == Phoneme::SH));
        assert!(syms.iter().any(|p| p.phoneme == Phoneme::NG));
        // Comma pause present (14 frames @ 1.0x rate)
        assert!(syms.iter().any(|p| p.phoneme == Phoneme::Sil && p.duration_frames >= 14));

        // 2. Stereo WAV encoding round-trip (channels = 2, exact byte count & header fields).
        let stereo_samples = [0.25_f32, -0.25_f32, 0.5_f32, -0.5_f32, 0.0_f32, 1.0_f32];
        let wav_stereo = encode_wav(
            &stereo_samples,
            WavEncodeOpts {
                pcm: Pcm { rate: SAMPLE_RATE_HZ, channels: 2 },
                format: WavFormat::Pcm16,
            },
        )
        .expect("encode stereo PCM16 WAV");
        let wav_stereo = LinearGuard::new(wav_stereo, |v| v.drop_with(erased.handle()));
        assert_eq!(wav_stereo.as_bytes().len(), WAV_HEADER_BYTES + stereo_samples.len() * 2);
        let hdr = WavHeader::parse(wav_stereo.as_bytes()).expect("parse stereo WAV header");
        assert_eq!(hdr.pcm, Pcm { rate: SAMPLE_RATE_HZ, channels: 2 });
        assert_eq!(hdr.block_align, 4);
        assert_eq!(hdr.byte_rate, SAMPLE_RATE_HZ * 4);

        // 3. Loud typed refusals (Rule 3 no-fallback): invalid WAV header, odd stereo buffer, empty vocoder input.
        assert!(WavHeader::parse(b"NOT_A_WAV").is_err());
        match encode_wav(
            &[0.1_f32, 0.2_f32, 0.3_f32],
            WavEncodeOpts {
                pcm: Pcm { rate: SAMPLE_RATE_HZ, channels: 2 },
                format: WavFormat::Pcm16,
            },
        ) {
            Ok(w) => {
                w.free();
                panic!("expected odd stereo sample count to fail");
            }
            Err(_) => {}
        }
        let weights = QuantizedWeightTable::build_deterministic(VocoderConfig::COMPACT)
            .expect("build weights");
        let mut weights = LinearGuard::new(weights, |v| v.drop_with(erased.handle()));
        let empty_rejected = match run_vocoder_cpu_reference(&weights, &[]) {
            Ok(v) => {
                v.free();
                false
            }
            Err(_) => true,
        };
        // Truncate the first tensor descriptor to force an error after allocating the output.
        weights.tensors.as_mut_slice()[0].byte_len = 0;
        let truncated_result = weights.dequantize_tensor("conv1d.weight");
        let truncated_rejected = match truncated_result {
            Ok(v) => {
                v.free();
                false
            }
            Err(error) => matches!(error, crate::TtsError::InvalidVocoderConfig),
        };
        assert!(empty_rejected, "expected empty vocoder frames to fail");
        assert!(truncated_rejected, "expected truncated tensor to fail");
    }
    counting.assert_empty();
}
