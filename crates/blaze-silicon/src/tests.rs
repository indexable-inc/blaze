//! Sandbox-safe `#![no_std]` unit tests for IEEE-754 FP16 conversion, fixed-capacity
//! UTF-8 diagnostic messages, and `SiliconError` formatting.
//!
//! Live Metal GPU and Apple Neural Engine execution lives in host-level binaries
//! (`silicon_bench`, `poc_2040_renderer --metal`), keeping unit tests hermetic under macOS
//! test sandboxing.

use core::fmt::Write as _;

use blaze_hw_probe::{
    DeviceMeta, MatrixUnit, NeuralAccelerator, ProbeError, ProbeKind, ProbeMeasurement,
    calibrate_profile,
};

use crate::abi::{
    BarrierCmd, BlendState, CmdError, DepthStencilState, DynamicDrawState, GpuAddr, GpuFrameAlloc,
    HazardFlags, PipelineKey, Pod, StageFlags, StageReadKind, StageWriteKind, TimelineSignal,
    UnifiedCmd, UnifiedCmdBuf,
};
use crate::abi_driver::{
    MTL_BARRIER_SCOPE_BUFFERS_AND_TEXTURES, UnifiedExecConfig, UnifiedPipelineMeta,
    UnifiedPlanSummary, barrier_metal_scope, resolve_root_offset, validate_unified_plan,
};
#[cfg(target_os = "macos")]
use crate::abi_driver::{MetalFrameBuffer, MetalUnifiedRunner, UnifiedPipeline};
use crate::error::{ERROR_MSG_CAP, ErrorMsg, SiliconError};
use crate::fp16::{f16_slice_to_f32, f16_to_f32, f32_slice_to_f16, f32_to_f16};
use crate::graph::{
    PassGraph, R32F, ReadbackRing, Rg16F, Rgba8Unorm, Rgba16F, Rgba32F, TexFormatMarker,
};
#[cfg(target_os = "macos")]
use crate::graph::PingPongTex2d;
use crate::metal::{
    MetalDeviceInfo, MetalLanguageVersion, MetalPipelineCache, MetalPipelineCacheStats,
    MetalTexFormat, PIPELINE_CACHE_DIR_CAP,
};
#[cfg(target_os = "macos")]
use crate::metal::MetalDevice;
use crate::probe_live::LiveMetalProbeReport;
#[cfg(target_os = "macos")]
use crate::window::RtComputePass;

#[test]
fn fp16_exact_normals_and_zeros() {
    let cases: &[(f32, u16)] = &[
        (0.0, 0x0000),
        (-0.0, 0x8000),
        (1.0, 0x3C00),
        (-1.0, 0xBC00),
        (1.5, 0x3E00),
        (2.5, 0x4100),
        (4.0, 0x4400),
        (-3.25, 0xC280),
        (65_504.0, 0x7BFF),
        (-65_504.0, 0xFBFF),
    ];
    for &(val, expected_bits) in cases {
        let bits = f32_to_f16(val);
        assert_eq!(bits, expected_bits, "f32_to_f16({val})");
        let back = f16_to_f32(bits);
        assert_eq!(back.to_bits(), val.to_bits(), "round-trip({val})");
    }
}

#[test]
fn fp16_subnormals_and_round_to_nearest_even() {
    // Smallest positive subnormal: 2^-24.
    let min_sub = f32::from_bits((127 - 24) << 23);
    assert_eq!(f32_to_f16(min_sub), 0x0001);
    assert_eq!(f16_to_f32(0x0001).to_bits(), min_sub.to_bits());
    assert_eq!(f32_to_f16(-min_sub), 0x8001);
    assert_eq!(f16_to_f32(0x8001).to_bits(), (-min_sub).to_bits());

    // Largest subnormal: 1023 * 2^-24 (0x03FF), and smallest normal: 2^-14 (0x0400).
    let max_sub = 1023.0 * min_sub;
    assert_eq!(f32_to_f16(max_sub), 0x03FF);
    assert_eq!(f16_to_f32(0x03FF).to_bits(), max_sub.to_bits());

    let min_norm = f32::from_bits((127 - 14) << 23);
    assert_eq!(f32_to_f16(min_norm), 0x0400);
    assert_eq!(f16_to_f32(0x0400).to_bits(), min_norm.to_bits());

    // Halfway between 0 and 2^-24 is 2^-25 -> ties to even (0x0000).
    let half_min_sub = f32::from_bits((127 - 25) << 23);
    assert_eq!(f32_to_f16(half_min_sub), 0x0000);
    // Strictly greater than 2^-25 -> rounds up to 0x0001.
    let above_half_min_sub = f32::from_bits(((127 - 25) << 23) | 1);
    assert_eq!(f32_to_f16(above_half_min_sub), 0x0001);

    // Normal ties-to-even around 1.0 (1 ULP in f16 at 1.0 is 2^-10, half ULP is 2^-11).
    let half_ulp = f32::from_bits((127 - 11) << 23);
    // 1.0 + 0.5 ULP -> even LSB (0x3C00) wins.
    assert_eq!(f32_to_f16(1.0 + half_ulp), 0x3C00);
    // 1.0 + 1.5 ULP -> odd LSB (0x3C01) rounds up to even (0x3C02).
    assert_eq!(f32_to_f16(1.0 + 3.0 * half_ulp), 0x3C02);
}

#[test]
fn fp16_overflow_inf_and_nan() {
    assert_eq!(f32_to_f16(65_519.0), 0x7BFF);
    assert_eq!(f32_to_f16(65_520.0), 0x7C00);
    assert_eq!(f32_to_f16(-65_520.0), 0xFC00);
    assert_eq!(f32_to_f16(1.0e20), 0x7C00);
    assert_eq!(f32_to_f16(-1.0e20), 0xFC00);

    assert_eq!(f32_to_f16(f32::INFINITY), 0x7C00);
    assert_eq!(f32_to_f16(f32::NEG_INFINITY), 0xFC00);
    assert_eq!(f16_to_f32(0x7C00), f32::INFINITY);
    assert_eq!(f16_to_f32(0xFC00), f32::NEG_INFINITY);

    let nan_bits = f32_to_f16(f32::NAN);
    assert_eq!(nan_bits & 0x7C00, 0x7C00);
    assert_ne!(nan_bits & 0x03FF, 0);
    assert!(f16_to_f32(nan_bits).is_nan());
}

#[test]
fn fp16_exhaustive_all_65536_bit_patterns() {
    for bits in 0..=u16::MAX {
        let exp = (bits >> 10) & 0x1F;
        let mant = bits & 0x03FF;
        let as_f32 = f16_to_f32(bits);
        if exp == 31 && mant != 0 {
            assert!(as_f32.is_nan(), "expected NaN for f16 bits 0x{bits:04X}");
            let back = f32_to_f16(as_f32);
            assert_eq!(back & 0x7C00, 0x7C00);
            assert_ne!(back & 0x03FF, 0);
        } else {
            let back = f32_to_f16(as_f32);
            assert_eq!(back, bits, "non-invertible f16 bits 0x{bits:04X} via {as_f32}");
        }
    }
}

#[test]
fn fp16_slice_round_trip() {
    let src = [0.0f32, -0.0, 1.0, 1.5, -3.25, 4.0, 65_504.0, f32::INFINITY];
    let mut encoded = [0u16; 8];
    let mut decoded = [0.0f32; 8];
    f32_slice_to_f16(&src, &mut encoded);
    f16_slice_to_f32(&encoded, &mut decoded);
    for (orig, back) in src.iter().zip(decoded.iter()) {
        assert_eq!(orig.to_bits(), back.to_bits());
    }
}

#[test]
fn error_msg_truncation_and_utf8_boundaries() {
    let mut msg = ErrorMsg::new();
    assert!(msg.is_empty());
    assert_eq!(msg.len(), 0);

    // Prefix 2 ASCII bytes, then push 200 4-byte UTF-8 emojis (800 bytes > 512).
    // Capacity 512 -> 2 + 127 * 4 = 510 bytes (never splits the 128th emoji!).
    msg.push_str("ok");
    for _ in 0..200 {
        msg.push_str("\u{1F525}");
    }
    assert_eq!(msg.len(), 510);
    assert!(msg.len() <= ERROR_MSG_CAP);
    assert!(msg.as_str().starts_with("ok\u{1F525}"));

    // Formatting via `core::fmt::Write` and `ErrorMsg::from_fmt`.
    let formatted = ErrorMsg::from_fmt(format_args!("code={} detail={}", 42, "msl fail"));
    assert_eq!(formatted.as_str(), "code=42 detail=msl fail");

    // Invalid UTF-8 bytes are replaced lossily without panicking.
    let mut lossy = ErrorMsg::new();
    lossy.push_bytes_lossy(&[b'A', 0xFF, b'B']);
    assert_eq!(lossy.as_str(), "A?B");

    lossy.clear();
    assert!(lossy.is_empty());
}

#[test]
fn silicon_error_display_covers_all_variants() {
    let sample = ErrorMsg::from_str_trunc("detail-123");
    let cases: &[(SiliconError, &str)] = &[
        (SiliconError::UnsupportedPlatform(sample), "unsupported platform: detail-123"),
        (SiliconError::MetalUnavailable(sample), "Metal unavailable: detail-123"),
        (SiliconError::MetalBufferFailed(sample), "Metal buffer error: detail-123"),
        (SiliconError::MetalCompileFailed(sample), "Metal compile error: detail-123"),
        (SiliconError::MetalExecutionFailed(sample), "Metal execution failed: detail-123"),
        (SiliconError::AneUnavailable(sample), "ANE unavailable: detail-123"),
        (SiliconError::IoSurfaceFailed(sample), "IOSurface error: detail-123"),
        (SiliconError::AneIoFailed(sample), "ANE staging I/O failed: detail-123"),
        (SiliconError::AneCompileFailed(sample), "ANE compile failed: detail-123"),
        (SiliconError::AneLoadFailed(sample), "ANE load failed: detail-123"),
        (SiliconError::AneEvalFailed(sample), "ANE eval failed: detail-123"),
        (
            SiliconError::ProbeCalibrationFailed(sample),
            "hardware probe calibration failed: detail-123",
        ),
        (SiliconError::InvalidArgument(sample), "invalid argument: detail-123"),
    ];

    for &(err, expected) in cases {
        assert_eq!(err.message(), "detail-123");
        let mut rendered = ErrorMsg::new();
        write!(rendered, "{err}").expect("ErrorMsg write is infallible");
        assert_eq!(rendered.as_str(), expected);
    }

    let from_probe: SiliconError = ProbeError::EmptyMeasurements.into();
    assert!(matches!(from_probe, SiliconError::ProbeCalibrationFailed(_)));
    assert!(from_probe.message().contains("no measurements"));
}

#[test]
fn pipeline_cache_stats_fields_and_equality() {
    let cold = MetalPipelineCacheStats {
        cache_hit: false,
        compile_elapsed_ns: 12_500_000,
        archive_bytes: 16_384,
    };
    let warm = MetalPipelineCacheStats {
        cache_hit: true,
        compile_elapsed_ns: 450_000,
        archive_bytes: 16_384,
    };
    assert!(!cold.cache_hit);
    assert!(warm.cache_hit);
    assert_eq!(cold.archive_bytes, warm.archive_bytes);
    assert!(warm.compile_elapsed_ns < cold.compile_elapsed_ns);
    assert!(cold != warm);
    let copied = warm;
    assert!(copied == warm);
}

#[test]
fn metal_language_version_raw_values() {
    assert_eq!(MetalLanguageVersion::Default.raw_value(), None);
    assert_eq!(MetalLanguageVersion::V2_4.raw_value(), Some((2 << 16) + 4));
    assert_eq!(MetalLanguageVersion::V3_2.raw_value(), Some((3 << 16) + 2));
    assert_eq!(MetalLanguageVersion::V4_0.raw_value(), Some(4 << 16));
    assert_eq!(MetalLanguageVersion::V4_1.raw_value(), Some((4 << 16) + 1));
}

#[test]
fn live_metal_probe_report_includes_matrix_unit_and_peak_matrix_tflops() {
    let device = MetalDeviceInfo {
        name: ErrorMsg::from_str_trunc("Apple M5 Max"),
        has_unified_memory: true,
        recommended_max_working_set_bytes: 96 * 1024 * 1024 * 1024,
        max_threadgroup_memory_bytes: 32_768,
        max_threads_per_threadgroup: 1_024,
    };
    let matrix_unit = MatrixUnit { tile_m: 8, tile_n: 8, tile_k: 8, peak_tflops: 36 };
    let measurements = [
        ProbeMeasurement {
            kind: ProbeKind::LaunchOverhead,
            elapsed_ns: 18_000,
            bytes_moved: 0,
            flops_done: 0,
        },
        ProbeMeasurement {
            kind: ProbeKind::LatencyLadder { working_set_bytes: 16 * 1024 * 1024 },
            elapsed_ns: 110_000,
            bytes_moved: 8_000,
            flops_done: 0,
        },
        ProbeMeasurement {
            kind: ProbeKind::BandwidthSweep {
                working_set_bytes: 16 * 1024 * 1024,
                stride_bytes: 16,
            },
            elapsed_ns: 100_000,
            bytes_moved: 54_000_000,
            flops_done: 0,
        },
        ProbeMeasurement {
            kind: ProbeKind::ComputeRoofline { flops_per_elem: 32_768 },
            elapsed_ns: 1_000_000,
            bytes_moved: 0,
            flops_done: 18_000_000_000,
        },
    ];
    let meta = DeviceMeta {
        warp_lanes: 32,
        max_threads_per_group: 1_024,
        max_regs_per_thread: 128,
        has_async_dma: false,
        has_warp_spec: false,
        unified_memory: true,
        has_explicit_sram: true,
        sram_word_bytes: 4,
        coalescing_bytes: 128,
        main_mem_bytes: Some(96 * 1024 * 1024 * 1024),
        matrix_unit: Some(matrix_unit),
    };
    let mut profile =
        calibrate_profile(&measurements, meta).expect("synthetic M5 Max probe should calibrate");
    assert_eq!(profile.peak_compute_gflops(), 36_000);
    profile.set_neural_accelerator(NeuralAccelerator {
        peak_fp16_tflops: 64,
        peak_int8_tops: 107,
        preferred_tile_m: 128,
        preferred_tile_n: 64,
    });
    let report = LiveMetalProbeReport {
        device,
        profile,
        peak_bandwidth_gbps: 540.0,
        peak_fp32_tflops: 18.2,
        peak_matrix_tflops: 36.4,
        peak_na_fp16_tflops: 64.2,
        peak_na_int8_tops: 107.4,
        peak_na_fp32_relaxed_tflops: 35.0,
        peak_sfu_gexp2_per_sec: 4_400.0,
        dispatch_overhead_ns: 18_000,
        dram_latency_ns: 110.0,
        sram_latency_ns: 2.5,
    };

    assert_eq!(report.device.name.as_str(), "Apple M5 Max");
    assert_eq!(report.profile.matrix_unit, Some(matrix_unit));
    assert!(report.profile.peak_compute_gflops() >= 36_000);
    assert_eq!(report.peak_matrix_tflops.to_bits(), 36.4f64.to_bits());
    assert_eq!(report.peak_na_fp16_tflops.to_bits(), 64.2f64.to_bits());
    assert_eq!(report.peak_na_int8_tops.to_bits(), 107.4f64.to_bits());
    assert_eq!(report.peak_na_fp32_relaxed_tflops.to_bits(), 35.0f64.to_bits());
    assert_eq!(report.peak_sfu_gexp2_per_sec.to_bits(), 4_400.0f64.to_bits());
    assert_eq!(report.peak_fp32_tflops.to_bits(), 18.2f64.to_bits());
    assert_eq!(report.peak_bandwidth_gbps.to_bits(), 540.0f64.to_bits());
    assert_eq!(report.dispatch_overhead_ns, 18_000);
    assert_eq!(report.dram_latency_ns.to_bits(), 110.0f64.to_bits());
    assert_eq!(report.sram_latency_ns.to_bits(), 2.5f64.to_bits());
}

#[test]
fn ane_weight_blob_header_layout() {
    let hdr = crate::build_fp16_weight_blob_header(8_388_608)
        .expect("valid even FP16 payload size must build header");
    assert_eq!(hdr.len(), crate::ANE_WEIGHT_BLOB_HEADER_BYTES);
    assert_eq!(hdr[0], 1);
    assert_eq!(hdr[4], 2);
    assert_eq!(u32::from_le_bytes([hdr[64], hdr[65], hdr[66], hdr[67]]), 0xDEAD_BEEF);
    assert_eq!(u32::from_le_bytes([hdr[68], hdr[69], hdr[70], hdr[71]]), 2);
    assert_eq!(u32::from_le_bytes([hdr[72], hdr[73], hdr[74], hdr[75]]), 8_388_608);
    assert_eq!(u32::from_le_bytes([hdr[80], hdr[81], hdr[82], hdr[83]]), 128);
    assert!(matches!(
        crate::build_fp16_weight_blob_header(0),
        Err(SiliconError::InvalidArgument(_))
    ));
    assert!(matches!(
        crate::build_fp16_weight_blob_header(3),
        Err(SiliconError::InvalidArgument(_))
    ));
}

#[test]
fn mtl_instance_descriptor_layout_and_identity() {
    assert_eq!(core::mem::size_of::<crate::MtlInstanceDescriptor>(), 64);
    assert_eq!(core::mem::align_of::<crate::MtlInstanceDescriptor>(), 4);
    let inst = crate::MtlInstanceDescriptor::identity(3);
    assert_eq!(
        inst.transformation_matrix,
        [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0], [0.0, 0.0, 0.0]]
    );
    assert_eq!(inst.options, crate::MTL_INSTANCE_OPTION_OPAQUE);
    assert_eq!(inst.mask, 0xFF);
    assert_eq!(inst.intersection_function_table_offset, 0);
    assert_eq!(inst.acceleration_structure_index, 3);
}

#[test]
fn window_input_state_defaults() {
    let input = crate::WindowInputState::default();
    assert!(!input.should_close);
    assert_eq!(input.drag_dx, 0.0);
    assert_eq!(input.drag_dy, 0.0);
    assert_eq!(input.look_dx, 0.0);
    assert_eq!(input.look_dy, 0.0);
    assert!(!input.cursor_locked);
    assert_eq!(input.scroll_dy, 0.0);
    assert!(!input.toggle_pause);
    assert!(!input.reset_camera);
    assert!(!input.toggle_diff_mode);
    assert!(!input.toggle_denoise);
    assert!(!input.toggle_hdr_boost);
    assert!(!input.toggle_optimize);
    assert_eq!(input.requested_spp, 0);
    assert_eq!(input.drawable_width, 0);
    assert_eq!(input.drawable_height, 0);
    assert!(!input.move_fwd);
    assert!(!input.move_back);
    assert!(!input.move_left);
    assert!(!input.move_right);
    assert!(!input.move_up);
    assert!(!input.move_down);
    assert!(!input.boost_held);
    assert!(!input.jump_pressed);
    assert!(!input.toggle_ground_mode);
    assert!(!input.toggle_lens);
    assert!(!input.cycle_time_of_day);
    assert!(!input.toggle_xray);
    assert!(!input.left_click_pressed);
    assert!(!input.interact_pressed);
}

#[test]
fn metal_tex_format_raw_pixel_format_values() {
    assert_eq!(crate::MetalTexFormat::Rgba16Float.raw_pixel_format(), 115);
    assert_eq!(crate::MetalTexFormat::Rgba32Float.raw_pixel_format(), 125);
    assert_eq!(crate::MetalTexFormat::R32Float.raw_pixel_format(), 55);
    assert_eq!(crate::MetalTexFormat::Rg16Float.raw_pixel_format(), 65);
    assert_eq!(crate::MetalTexFormat::Rgba8Unorm.raw_pixel_format(), 70);
}

#[test]
fn window_color_mode_and_frame_ring_len() {
    assert_eq!(crate::FRAME_RING_LEN, 3);
    assert_eq!(crate::WindowColorMode::SdrBgra8.raw_pixel_format(), 80);
    assert_eq!(crate::WindowColorMode::HdrRgba16FloatEdr.raw_pixel_format(), 115);
    assert!(crate::WindowColorMode::SdrBgra8 != crate::WindowColorMode::HdrRgba16FloatEdr);
    let copied = crate::WindowColorMode::HdrRgba16FloatEdr;
    assert!(copied == crate::WindowColorMode::HdrRgba16FloatEdr);
}

#[derive(Clone, Copy, Debug, Default, PartialEq)]
#[repr(C)]
struct Vec4Pod {
    xyzw: [f32; 4],
}

#[test]
fn pipeline_cache_content_hash_determinism_and_input_sensitivity() {
    let base_src = "kernel void k(device float* a [[buffer(0)]]) { a[0] = 1.0f; }";
    let base_entry = "k";
    let base_ver = MetalLanguageVersion::V3_2;
    let base_dev = "Apple M4 Max";

    let h1 = MetalPipelineCache::content_hash_hex(base_src, base_entry, base_ver, base_dev);
    let h2 = MetalPipelineCache::content_hash_hex(base_src, base_entry, base_ver, base_dev);
    assert_eq!(h1, h2, "content_hash_hex must be deterministic");
    for &b in &h1 {
        assert!(
            b.is_ascii_digit() || (b'a'..=b'f').contains(&b),
            "hash byte 0x{b:02X} must be lowercase ASCII hex"
        );
    }

    // Sensitivity to MSL source text.
    let diff_src = MetalPipelineCache::content_hash_hex(
        "kernel void k(device float* a [[buffer(0)]]) { a[0] = 2.0f; }",
        base_entry,
        base_ver,
        base_dev,
    );
    assert_ne!(h1, diff_src, "source change must change content hash");

    // Sensitivity to entry function name.
    let diff_entry =
        MetalPipelineCache::content_hash_hex(base_src, "k_alt", base_ver, base_dev);
    assert_ne!(h1, diff_entry, "entry_name change must change content hash");

    // Sensitivity to every MetalLanguageVersion variant.
    let versions = [
        MetalLanguageVersion::Default,
        MetalLanguageVersion::V2_4,
        MetalLanguageVersion::V3_2,
        MetalLanguageVersion::V4_0,
        MetalLanguageVersion::V4_1,
    ];
    let mut ver_hashes = [[0u8; 32]; 5];
    for (idx, &ver) in versions.iter().enumerate() {
        ver_hashes[idx] = MetalPipelineCache::content_hash_hex(base_src, base_entry, ver, base_dev);
    }
    for i in 0..ver_hashes.len() {
        for j in (i + 1)..ver_hashes.len() {
            assert_ne!(
                ver_hashes[i], ver_hashes[j],
                "language versions {:?} and {:?} must hash distinctly",
                versions[i].raw_value(),
                versions[j].raw_value()
            );
        }
    }

    // Sensitivity to GPU device name.
    let diff_dev =
        MetalPipelineCache::content_hash_hex(base_src, base_entry, base_ver, "Apple M5 Max");
    assert_ne!(h1, diff_dev, "device_name change must change content hash");

    // Field-boundary separation: ("ab", "c") != ("a", "bc").
    let shift_a = MetalPipelineCache::content_hash_hex("ab", "c", base_ver, base_dev);
    let shift_b = MetalPipelineCache::content_hash_hex("a", "bc", base_ver, base_dev);
    assert_ne!(shift_a, shift_b, "length-prefixed fields must not collide across boundaries");

    // Cache directory validation and archive path formatting.
    assert!(matches!(
        MetalPipelineCache::new("", base_ver),
        Err(SiliconError::InvalidArgument(_))
    ));
    assert!(matches!(
        MetalPipelineCache::new("/tmp/bad\0dir", base_ver),
        Err(SiliconError::InvalidArgument(_))
    ));
    let long_bytes = [b'a'; PIPELINE_CACHE_DIR_CAP + 1];
    let long_dir = core::str::from_utf8(&long_bytes).expect("ASCII bytes are valid UTF-8");
    assert!(matches!(
        MetalPipelineCache::new(long_dir, base_ver),
        Err(SiliconError::InvalidArgument(_))
    ));

    let cache = MetalPipelineCache::new("/tmp/blaze_agx_cache///", base_ver)
        .expect("valid cache directory");
    assert_eq!(cache.cache_dir(), "/tmp/blaze_agx_cache");
    assert!(cache.language_version() == base_ver);

    let archive = cache
        .archive_path(base_src, "trace/primary", base_dev)
        .expect("archive_path must format into stack buffer");
    let expected_hex = MetalPipelineCache::content_hash_hex(
        base_src,
        "trace/primary",
        base_ver,
        base_dev,
    );
    let expected_hex_str = core::str::from_utf8(&expected_hex).expect("ASCII hex");
    assert!(archive.as_str().starts_with("/tmp/blaze_agx_cache/agx_trace_primary_"));
    assert!(archive.as_str().contains(expected_hex_str));
    assert!(archive.as_str().ends_with(".metallib"));
}

#[test]
fn graph_format_markers_and_readback_ring_slot_math() {
    assert!(Rgba32F::FORMAT == MetalTexFormat::Rgba32Float);
    assert!(Rgba16F::FORMAT == MetalTexFormat::Rgba16Float);
    assert!(Rgba8Unorm::FORMAT == MetalTexFormat::Rgba8Unorm);
    assert!(R32F::FORMAT == MetalTexFormat::R32Float);
    assert!(Rg16F::FORMAT == MetalTexFormat::Rg16Float);

    let empty_graph: PassGraph<'_, 4> = PassGraph::new();
    assert_eq!(empty_graph.len(), 0);
    assert!(empty_graph.is_empty());
    assert_eq!(empty_graph.capacity(), 4);
    assert!(empty_graph.as_slice().is_empty());

    // Live triple-buffered slot progression with N = 4 and in_flight_depth = 3.
    for frame_idx in 0u64..32 {
        let w = ReadbackRing::<Vec4Pod, 4>::write_slot_index(frame_idx);
        assert_eq!(w, (frame_idx % 4) as usize);
        let r = ReadbackRing::<Vec4Pod, 4>::read_slot_index(frame_idx, 3);
        if frame_idx < 3 {
            assert_eq!(r, None, "warmup frame {frame_idx} must not expose unread slot");
        } else {
            let r_slot = r.expect("frame >= in_flight_depth must yield completed slot");
            assert_eq!(r_slot, ((frame_idx - 3) % 4) as usize);
            assert_ne!(r_slot, w, "read slot must never alias in-flight write slot");
        }
    }
    // Refuses in_flight_depth >= N which would alias the active write slot.
    assert_eq!(ReadbackRing::<Vec4Pod, 4>::read_slot_index(10, 4), None);
    assert_eq!(ReadbackRing::<Vec4Pod, 4>::read_slot_index(10, 5), None);
}

#[cfg(target_os = "macos")]
#[test]
fn live_ping_pong_and_readback_ring_progression() {
    let Ok(metal) = MetalDevice::system_default() else {
        // Under blaze's default macOS test sandbox, Metal device discovery is blocked; live GPU
        // execution is exercised with `--no-sandbox` and in live binaries.
        return;
    };

    // Compile-time format-typed texture handle.
    let typed_rgba32 = metal
        .new_typed_texture_2d::<Rgba32F>(16, 8)
        .expect("Rgba32F TypedTex2d allocation");
    assert_eq!(typed_rgba32.width(), 16);
    assert_eq!(typed_rgba32.height(), 8);
    assert_eq!(typed_rgba32.format(), MetalTexFormat::Rgba32Float);
    assert_eq!(typed_rgba32.raw().format(), MetalTexFormat::Rgba32Float);

    // Ping-pong parity & initialization transitions + mismatch rejection.
    let mut pp = PingPongTex2d::<Rgba16F>::new(&metal, 16, 16)
        .expect("PingPongTex2d<Rgba16F> allocation");
    assert!(!pp.is_initialized());
    assert_eq!(pp.parity(), 0);
    assert_eq!(pp.width(), 16);
    assert_eq!(pp.height(), 16);
    assert_eq!(pp.format(), MetalTexFormat::Rgba16Float);

    let r0 = core::ptr::from_ref(pp.read());
    let w0 = core::ptr::from_ref(pp.write());
    assert_ne!(r0, w0, "ping-pong read and write textures must never alias");

    pp.swap();
    assert!(pp.is_initialized());
    assert_eq!(pp.parity(), 1);
    assert_eq!(core::ptr::from_ref(pp.read()), w0);
    assert_eq!(core::ptr::from_ref(pp.write()), r0);

    pp.swap();
    assert!(pp.is_initialized());
    assert_eq!(pp.parity(), 0);
    assert_eq!(core::ptr::from_ref(pp.read()), r0);
    assert_eq!(core::ptr::from_ref(pp.write()), w0);

    pp.reset();
    assert!(!pp.is_initialized());
    assert_eq!(pp.parity(), 0);

    let mismatched_a = metal.new_typed_texture_2d::<Rgba16F>(8, 8).expect("8x8 tex");
    let mismatched_b = metal.new_typed_texture_2d::<Rgba16F>(16, 8).expect("16x8 tex");
    assert!(matches!(
        PingPongTex2d::from_pair(mismatched_a, mismatched_b),
        Err(SiliconError::InvalidArgument(_))
    ));

    // ReadbackRing<Vec4Pod, 4> slot bounds + live in_flight_depth = 3 + headless sync progression.
    assert!(matches!(
        ReadbackRing::<Vec4Pod, 3>::new(&metal, 4),
        Err(SiliconError::InvalidArgument(_))
    ));
    assert!(matches!(
        ReadbackRing::<Vec4Pod, 4>::new(&metal, 0),
        Err(SiliconError::InvalidArgument(_))
    ));

    let mut ring =
        ReadbackRing::<Vec4Pod, 4>::new(&metal, 2).expect("ReadbackRing<Vec4Pod, 4> allocation");
    assert_eq!(ring.slot_count(), 4);
    assert_eq!(ring.elems_per_slot(), 2);
    for slot_idx in 0u64..4 {
        assert_eq!(ring.read_latest_sync(slot_idx), &[Vec4Pod::default(), Vec4Pod::default()]);
    }

    for frame_idx in 0u64..8 {
        let marker = Vec4Pod {
            xyzw: [(frame_idx + 1) as f32, (frame_idx * 2) as f32, 3.0, 4.0],
        };
        ring.write_buf_typed_mut(frame_idx).as_mut_slice()[0] = marker;

        // Headless synchronous readback sees the current frame's slot immediately.
        assert_eq!(ring.read_latest_sync(frame_idx)[0], marker);

        // Live triple-buffered readback (in_flight_depth = 3) returns None during warmup,
        // then yields frame_idx - 3 without aliasing frame_idx's active write slot.
        match ring.read_completed(frame_idx, 3) {
            None => assert!(frame_idx < 3, "frame {frame_idx} should have completed readback"),
            Some(completed) => {
                assert!(frame_idx >= 3);
                let expected = Vec4Pod {
                    xyzw: [((frame_idx - 3) + 1) as f32, ((frame_idx - 3) * 2) as f32, 3.0, 4.0],
                };
                assert_eq!(completed[0], expected);
            }
        }
    }
}

#[cfg(target_os = "macos")]
#[test]
fn live_pass_graph_capacity_and_headless_execution() {
    let Ok(metal) = MetalDevice::system_default() else {
        // Under blaze's default macOS test sandbox, Metal device discovery is blocked; live GPU
        // execution is exercised with `--no-sandbox` and in live binaries.
        return;
    };

    const MSL_SRC: &str = r#"
#include <metal_stdlib>
using namespace metal;

kernel void write_tex_pair(
    texture2d<float, access::write> out_rgba32 [[texture(0)]],
    texture2d<float, access::write> out_rgba16 [[texture(1)]],
    uint2 gid [[thread_position_in_grid]])
{
    if (gid.x >= out_rgba32.get_width() || gid.y >= out_rgba32.get_height()) {
        return;
    }
    float x = float(gid.x);
    float y = float(gid.y);
    out_rgba32.write(float4(x + 1.0f, y + 2.0f, 10.0f, 1.0f), gid);
    out_rgba16.write(float4(x + 3.0f, y + 4.0f, 20.0f, 1.0f), gid);
}

kernel void sum_tex_pair_to_u32(
    texture2d<float, access::read> in_rgba32 [[texture(0)]],
    texture2d<float, access::read> in_rgba16 [[texture(1)]],
    device uint* out_sums [[buffer(0)]],
    uint2 gid [[thread_position_in_grid]])
{
    uint w = in_rgba32.get_width();
    uint h = in_rgba32.get_height();
    if (gid.x >= w || gid.y >= h) {
        return;
    }
    float4 a = in_rgba32.read(gid);
    float4 b = in_rgba16.read(gid);
    uint sum = uint(a.x + a.y + a.z + b.x + b.y + b.z);
    out_sums[gid.y * w + gid.x] = sum;
}
"#;

    let write_kernel = metal
        .compile_msl(MSL_SRC, "write_tex_pair")
        .expect("compile write_tex_pair MSL kernel");
    let sum_kernel = metal
        .compile_msl(MSL_SRC, "sum_tex_pair_to_u32")
        .expect("compile sum_tex_pair_to_u32 MSL kernel");

    let tex_rgba32 = metal
        .new_typed_texture_2d::<Rgba32F>(4, 4)
        .expect("allocate 4x4 Rgba32F texture");
    let mut pp_rgba16 =
        PingPongTex2d::<Rgba16F>::new(&metal, 4, 4).expect("allocate 4x4 PingPongTex2d<Rgba16F>");
    let readback =
        ReadbackRing::<u32, 4>::new(&metal, 16).expect("allocate ReadbackRing<u32, 4>");

    // Empty graph is rejected cleanly.
    let empty: PassGraph<'_, 2> = PassGraph::new();
    assert!(matches!(
        empty.execute_headless(&metal, &[], None),
        Err(SiliconError::InvalidArgument(_))
    ));

    // Headless execution rejects drawable-bound passes cleanly (Rule 3: no silent skip).
    let mut bad_graph: PassGraph<'_, 2> = PassGraph::new();
    bad_graph
        .push(RtComputePass {
            kernel: &write_kernel,
            buffers: &[],
            read_textures: &[],
            write_textures: &[],
            bind_drawable_slot: Some(0),
            tlas: None,
            threadgroups: [1, 1, 1],
            threads_per_tg: [4, 4, 1],
        })
        .expect("push into capacity-2 graph");
    assert!(matches!(
        bad_graph.execute_headless(&metal, &[], None),
        Err(SiliconError::InvalidArgument(_))
    ));

    // Build 2-pass graph exercising TypedTex2d<Rgba32F> + PingPongTex2d<Rgba16F> + ReadbackRing<u32, 4>.
    {
        let write_bindings = [(0usize, tex_rgba32.raw()), (1usize, pp_rgba16.write())];
        let read_bindings = [(0usize, tex_rgba32.raw()), (1usize, pp_rgba16.write())];
        let out_buf_bindings = [(0usize, readback.write_buf(0))];

        let mut graph: PassGraph<'_, 2> = PassGraph::new();
        graph
            .push(RtComputePass {
                kernel: &write_kernel,
                buffers: &[],
                read_textures: &[],
                write_textures: &write_bindings,
                bind_drawable_slot: None,
                tlas: None,
                threadgroups: [1, 1, 1],
                threads_per_tg: [4, 4, 1],
            })
            .expect("push pass 0");
        graph
            .push(RtComputePass {
                kernel: &sum_kernel,
                buffers: &out_buf_bindings,
                read_textures: &read_bindings,
                write_textures: &[],
                bind_drawable_slot: None,
                tlas: None,
                threadgroups: [1, 1, 1],
                threads_per_tg: [4, 4, 1],
            })
            .expect("push pass 1");

        assert_eq!(graph.len(), 2);
        assert!(!graph.is_empty());
        assert_eq!(graph.as_slice().len(), 2);

        // 3rd push must overflow capacity with SiliconError::InvalidArgument.
        let overflow = graph.push(RtComputePass {
            kernel: &sum_kernel,
            buffers: &out_buf_bindings,
            read_textures: &read_bindings,
            write_textures: &[],
            bind_drawable_slot: None,
            tlas: None,
            threadgroups: [1, 1, 1],
            threads_per_tg: [4, 4, 1],
        });
        assert!(matches!(overflow, Err(SiliconError::InvalidArgument(_))));
        assert_eq!(graph.len(), 2);

        // Execute both passes in one Metal command buffer headless and verify exact GPU readback.
        let gpu_ns = graph
            .execute_headless(&metal, &[], None)
            .expect("headless 2-pass Metal compute graph must succeed");
        assert!(gpu_ns < 60_000_000_000, "unexpected GPU timestamp delta: {gpu_ns} ns");
    }

    pp_rgba16.swap();
    assert!(pp_rgba16.is_initialized());

    let out = readback.read_latest_sync(0);
    assert_eq!(out.len(), 16);
    for y in 0u32..4 {
        for x in 0u32..4 {
            let expected = 2 * x + 2 * y + 40;
            assert_eq!(
                out[(y * 4 + x) as usize],
                expected,
                "GPU sum mismatch at pixel ({x}, {y})"
            );
        }
    }
}

/// 32-byte zero-padding single-root-pointer struct matching MSL 3.2 `struct TwoPassRoot`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq)]
struct TwoPassRoot {
    in_ptr: u64,
    mid_ptr: u64,
    out_ptr: u64,
    scale: f32,
    len: u32,
}

const _: () = assert!(
    core::mem::size_of::<TwoPassRoot>() == 32 && core::mem::align_of::<TwoPassRoot>() == 8
);

// SAFETY: `#[repr(C)]` with 3×u64 + f32 + u32 = 32 bytes, zero padding, all bit patterns valid.
unsafe impl Pod for TwoPassRoot {}

#[test]
fn abi_driver_resolve_root_offset_and_barrier_scope() {
    let base = GpuAddr::new(0x0001_0000_0000);
    assert_eq!(resolve_root_offset(base, base, 256), Ok(0));
    assert_eq!(resolve_root_offset(GpuAddr::new(base.raw() + 16), base, 256), Ok(16));
    assert_eq!(resolve_root_offset(GpuAddr::new(base.raw() + 252), base, 256), Ok(252));

    // Refuses null base/root, zero length, out-of-bounds, and misaligned offsets.
    assert!(matches!(
        resolve_root_offset(GpuAddr::NULL, base, 256),
        Err(SiliconError::InvalidArgument(_))
    ));
    assert!(matches!(
        resolve_root_offset(base, GpuAddr::NULL, 256),
        Err(SiliconError::InvalidArgument(_))
    ));
    assert!(matches!(
        resolve_root_offset(base, base, 0),
        Err(SiliconError::InvalidArgument(_))
    ));
    assert!(matches!(
        resolve_root_offset(GpuAddr::new(base.raw() - 16), base, 256),
        Err(SiliconError::InvalidArgument(_))
    ));
    assert!(matches!(
        resolve_root_offset(GpuAddr::new(base.raw() + 256), base, 256),
        Err(SiliconError::InvalidArgument(_))
    ));
    assert!(matches!(
        resolve_root_offset(GpuAddr::new(base.raw() + 2), base, 256),
        Err(SiliconError::InvalidArgument(_))
    ));

    // Barrier scope mapping: noop -> 0, active barrier -> Buffers | Textures.
    assert_eq!(barrier_metal_scope(BarrierCmd::NOOP), 0);
    let compute_barrier =
        BarrierCmd::new(StageFlags::COMPUTE, StageFlags::COMPUTE, HazardFlags::NONE);
    assert_eq!(barrier_metal_scope(compute_barrier), MTL_BARRIER_SCOPE_BUFFERS_AND_TEXTURES);
    let desc_barrier =
        BarrierCmd::new(StageFlags::COMPUTE, StageFlags::COMPUTE, HazardFlags::DESCRIPTOR);
    assert_eq!(barrier_metal_scope(desc_barrier), MTL_BARRIER_SCOPE_BUFFERS_AND_TEXTURES);
}

#[test]
fn abi_driver_validate_plan_multi_pass_barriers_timeline_and_waves() {
    let base = GpuAddr::new(0x0002_0000_0000);
    let counter_addr = GpuAddr::new(0x0003_0000_0000);
    let mut frame_bytes = [0u8; 256];
    let mut alloc = GpuFrameAlloc::new(&mut frame_bytes, base);

    let pass1_key = PipelineKey::for_compute(0x1001);
    let pass2_key = PipelineKey::for_compute(0x1002);
    let wave_key = PipelineKey::for_compute(0x1003);

    let root1 = alloc
        .alloc(&TwoPassRoot { in_ptr: 0xA000, mid_ptr: 0xB000, out_ptr: 0xC000, scale: 2.0, len: 256 })
        .expect("alloc root1");
    let root2 = alloc
        .alloc(&TwoPassRoot { in_ptr: 0xA000, mid_ptr: 0xB000, out_ptr: 0xC000, scale: 2.0, len: 256 })
        .expect("alloc root2");
    let root3 = alloc
        .alloc(&TwoPassRoot { in_ptr: 0xA000, mid_ptr: 0xB000, out_ptr: 0xC000, scale: 2.0, len: 256 })
        .expect("alloc root3");
    assert_eq!(root1.raw() - base.raw(), 0);
    assert_eq!(root2.raw() - base.raw(), 32);
    assert_eq!(root3.raw() - base.raw(), 64);

    let mut cmd: UnifiedCmdBuf<'_, 16> = UnifiedCmdBuf::for_frame(&alloc);
    cmd.dispatch(pass1_key, root1, [4, 1, 1]).expect("record pass1");
    cmd.hazards_mut().record_write(StageFlags::COMPUTE, StageWriteKind::ComputeBuffer);
    let inferred = cmd
        .auto_barrier(StageFlags::COMPUTE, StageReadKind::ComputeBuffer)
        .expect("record auto barrier");
    assert_eq!(
        inferred,
        Some(BarrierCmd::new(StageFlags::COMPUTE, StageFlags::COMPUTE, HazardFlags::NONE))
    );
    cmd.dispatch(pass2_key, root2, [4, 1, 1]).expect("record pass2");
    cmd.signal_after(StageFlags::COMPUTE, counter_addr, 7).expect("record signal");
    cmd.wait_before(StageFlags::COMPUTE, counter_addr, 7).expect("record wait");
    let rem = cmd.spawn_wave(wave_key, root3, 2).expect("record bounded wave");
    assert_eq!(rem, 1);

    let pipelines = [
        UnifiedPipelineMeta::compute(pass1_key, [64, 1, 1], 1024),
        UnifiedPipelineMeta::compute(pass2_key, [64, 1, 1], 1024),
        UnifiedPipelineMeta::compute(wave_key, [64, 1, 1], 1024).with_wave_groups([4, 1, 1]),
    ];

    let summary = validate_unified_plan(
        cmd.commands(),
        base,
        alloc.capacity(),
        &pipelines,
        UnifiedExecConfig::DEFAULT,
    )
    .expect("valid multi-pass unified plan must pass sans-IO validation");
    assert!(
        summary
            == UnifiedPlanSummary {
                dispatches: 2,
                waves: 1,
                barriers: 1,
                timeline_signals: 1,
                timeline_waits: 1,
                max_timeline_token: 7,
                unique_timeline_counters: 1,
                encoders_needed: 2,
            }
    );
}

#[test]
fn abi_driver_refuses_invalid_and_unsupported_commands() {
    let base = GpuAddr::new(0x0004_0000_0000);
    let counter_addr = GpuAddr::new(0x0005_0000_0000);
    let mut frame_bytes = [0u8; 128];
    let mut alloc = GpuFrameAlloc::new(&mut frame_bytes, base);
    let root = alloc.alloc(&42u32).expect("alloc root");
    let k1 = PipelineKey::for_compute(0xAA01);
    let k_unknown = PipelineKey::for_compute(0xDEAD);
    let pipes = [UnifiedPipelineMeta::compute(k1, [64, 1, 1], 256)];

    // 1. Empty command stream refused.
    assert!(matches!(
        validate_unified_plan(&[], base, 128, &pipes, UnifiedExecConfig::DEFAULT),
        Err(SiliconError::InvalidArgument(_))
    ));

    // 2. Duplicate PipelineKey refused.
    let dup_pipes = [pipes[0], pipes[0]];
    let mut cmd_ok: UnifiedCmdBuf<'_, 4> = UnifiedCmdBuf::for_frame(&alloc);
    cmd_ok.dispatch(k1, root, [1, 1, 1]).expect("record");
    assert!(matches!(
        validate_unified_plan(cmd_ok.commands(), base, 128, &dup_pipes, UnifiedExecConfig::DEFAULT),
        Err(SiliconError::InvalidArgument(_))
    ));

    // 3. Unknown PipelineKey refused.
    let mut cmd_unk: UnifiedCmdBuf<'_, 4> = UnifiedCmdBuf::for_frame(&alloc);
    cmd_unk.dispatch(k_unknown, root, [1, 1, 1]).expect("record");
    assert!(matches!(
        validate_unified_plan(cmd_unk.commands(), base, 128, &pipes, UnifiedExecConfig::DEFAULT),
        Err(SiliconError::InvalidArgument(_))
    ));

    // 4. threads_per_tg > max_threads_per_tg refused.
    let bad_tg_pipes = [UnifiedPipelineMeta::compute(k1, [512, 1, 1], 256)];
    assert!(matches!(
        validate_unified_plan(
            cmd_ok.commands(),
            base,
            128,
            &bad_tg_pipes,
            UnifiedExecConfig::DEFAULT,
        ),
        Err(SiliconError::InvalidArgument(_))
    ));

    // 5. Wave budget enforcement: record-time budget 0 AND runner-time max_spawn_waves = 0 / exceeded.
    let mut cmd_wave: UnifiedCmdBuf<'_, 4> = UnifiedCmdBuf::for_frame(&alloc);
    assert_eq!(cmd_wave.spawn_wave(k1, root, 0), Err(CmdError::WaveBudgetExhausted));
    cmd_wave.spawn_wave(k1, root, 2).expect("wave 1");
    cmd_wave.spawn_wave(k1, root, 1).expect("wave 2");
    assert!(matches!(
        validate_unified_plan(
            cmd_wave.commands(),
            base,
            128,
            &pipes,
            UnifiedExecConfig { max_spawn_waves: 0 },
        ),
        Err(SiliconError::InvalidArgument(_))
    ));
    assert!(matches!(
        validate_unified_plan(
            cmd_wave.commands(),
            base,
            128,
            &pipes,
            UnifiedExecConfig { max_spawn_waves: 1 },
        ),
        Err(SiliconError::InvalidArgument(_))
    ));
    assert!(
        validate_unified_plan(
            cmd_wave.commands(),
            base,
            128,
            &pipes,
            UnifiedExecConfig { max_spawn_waves: 2 },
        )
        .is_ok()
    );

    // 6. Un-signaled WaitBefore refused (prevents GPU deadlock) and non-monotonic SignalAfter refused.
    let wait_only = [UnifiedCmd::WaitBefore(TimelineSignal::wait_before(
        StageFlags::COMPUTE,
        counter_addr,
        5,
    ))];
    assert!(matches!(
        validate_unified_plan(&wait_only, base, 128, &pipes, UnifiedExecConfig::DEFAULT),
        Err(SiliconError::InvalidArgument(_))
    ));
    let regressed_signal = [
        UnifiedCmd::SignalAfter(TimelineSignal::signal_after(StageFlags::COMPUTE, counter_addr, 5)),
        UnifiedCmd::SignalAfter(TimelineSignal::signal_after(StageFlags::COMPUTE, counter_addr, 4)),
    ];
    assert!(matches!(
        validate_unified_plan(&regressed_signal, base, 128, &pipes, UnifiedExecConfig::DEFAULT),
        Err(SiliconError::InvalidArgument(_))
    ));

    // 7. Raster-only commands refused loudly (Rule 3: zero silent fallbacks).
    let unsupported: [UnifiedCmd; 5] = [
        UnifiedCmd::DrawIndirect {
            pipeline_id: k1,
            root: root.addr(),
            indirect_addr: GpuAddr::new(0x0006_0000_0000),
        },
        UnifiedCmd::KickMeshlets {
            pipeline_id: k1,
            root: root.addr(),
            meshlet_count: 8,
            max_prims: 126,
        },
        UnifiedCmd::SetDynamicState(DynamicDrawState::default()),
        UnifiedCmd::SetDepthStencil(DepthStencilState::REVERSE_Z),
        UnifiedCmd::SetBlendState(BlendState::OPAQUE),
    ];
    for cmd in unsupported {
        assert!(
            matches!(
                validate_unified_plan(&[cmd], base, 128, &pipes, UnifiedExecConfig::DEFAULT),
                Err(SiliconError::InvalidArgument(_))
            ),
            "raster command {cmd:?} must be refused loudly"
        );
    }
}

#[cfg(target_os = "macos")]
#[test]
fn live_unified_cmd_buf_two_pass_and_spawn_wave_on_metal() {
    let Ok(metal) = MetalDevice::system_default() else {
        // Under macOS Seatbelt sandboxing, Metal device discovery is blocked; sans-IO coverage
        // above runs unconditionally and live execution runs on Apple Silicon hardware.
        return;
    };

    const MSL_SRC: &str = r#"
#include <metal_stdlib>
using namespace metal;

struct TwoPassRoot {
    const device float* in_ptr;
    device float* mid_ptr;
    device float* out_ptr;
    float scale;
    uint len;
};

kernel void pass1_scale(
    constant TwoPassRoot& root [[buffer(0)]],
    uint gid [[thread_position_in_grid]])
{
    if (gid >= root.len) {
        return;
    }
    root.mid_ptr[gid] = root.in_ptr[gid] * root.scale + 1.5f;
}

kernel void pass2_square_add(
    constant TwoPassRoot& root [[buffer(0)]],
    uint gid [[thread_position_in_grid]])
{
    if (gid >= root.len) {
        return;
    }
    float v = root.mid_ptr[gid];
    root.out_ptr[gid] = v * v + 0.25f;
}

kernel void pass3_wave_bias(
    constant TwoPassRoot& root [[buffer(0)]],
    uint gid [[thread_position_in_grid]])
{
    if (gid >= root.len) {
        return;
    }
    root.out_ptr[gid] = root.out_ptr[gid] + 10.0f;
}
"#;

    let pass1_kernel = metal
        .compile_msl_with_version(MSL_SRC, "pass1_scale", MetalLanguageVersion::V3_2)
        .expect("compile Metal 3.2 pass1_scale");
    let pass2_kernel = metal
        .compile_msl_with_version(MSL_SRC, "pass2_square_add", MetalLanguageVersion::V3_2)
        .expect("compile Metal 3.2 pass2_square_add");
    let pass3_kernel = metal
        .compile_msl_with_version(MSL_SRC, "pass3_wave_bias", MetalLanguageVersion::V3_2)
        .expect("compile Metal 3.2 pass3_wave_bias");

    const LEN: usize = 256;
    let mut init_in = [0.0f32; LEN];
    for (i, slot) in init_in.iter_mut().enumerate() {
        // Exact binary IEEE-754 quarter-steps so all intermediate results are exact (bit-exact across FMA).
        *slot = (i as f32) * 0.25;
    }

    let in_buf = metal.new_typed_buffer_from_slice(&init_in).expect("allocate in_buf");
    let mid_buf = metal.new_typed_buffer::<f32>(LEN).expect("allocate mid_buf");
    let out_buf = metal.new_typed_buffer::<f32>(LEN).expect("allocate out_buf");
    let timeline_buf = metal.new_typed_buffer::<u64>(1).expect("allocate timeline_buf");

    // Verify real 64-bit Apple Silicon GPU virtual addresses from `-[MTLBuffer gpuAddress]`.
    assert_ne!(in_buf.gpu_address(), 0, "in_buf must have live 64-bit GPU VA");
    assert_ne!(mid_buf.gpu_address(), 0, "mid_buf must have live 64-bit GPU VA");
    assert_ne!(out_buf.gpu_address(), 0, "out_buf must have live 64-bit GPU VA");
    assert_ne!(timeline_buf.gpu_address(), 0, "timeline_buf must have live 64-bit GPU VA");

    let mut frame_buf = MetalFrameBuffer::new(&metal, 4096).expect("allocate MetalFrameBuffer");
    assert_ne!(frame_buf.gpu_address(), 0, "MetalFrameBuffer must have live 64-bit GPU VA");
    assert_eq!(frame_buf.capacity(), 4096);

    let pass1_key = PipelineKey::for_compute(0xA110_0001);
    let pass2_key = PipelineKey::for_compute(0xA110_0002);
    let pass3_key = PipelineKey::for_compute(0xA110_0003);

    let root_payload = TwoPassRoot {
        in_ptr: in_buf.gpu_address(),
        mid_ptr: mid_buf.gpu_address(),
        out_ptr: out_buf.gpu_address(),
        scale: 2.0,
        len: LEN as u32,
    };

    let pipelines = [
        UnifiedPipeline::compute(pass1_key, &pass1_kernel, [64, 1, 1]),
        UnifiedPipeline::compute(pass2_key, &pass2_kernel, [64, 1, 1]),
        UnifiedPipeline::compute(pass3_key, &pass3_kernel, [64, 1, 1]).with_wave_groups([4, 1, 1]),
    ];
    let resident = [in_buf.raw_buffer_ref(), mid_buf.raw_buffer_ref(), out_buf.raw_buffer_ref()];

    let mut scope = frame_buf.begin_frame();
    let (off1, root1) = scope.alloc_with_offset(&root_payload).expect("alloc root1");
    let (off2, root2) = scope.alloc_with_offset(&root_payload).expect("alloc root2");
    let (off3, root3) = scope.alloc_with_offset(&root_payload).expect("alloc root3");
    assert_eq!(off1, 0);
    assert_eq!(off2, 32);
    assert_eq!(off3, 64);
    assert!(root1.addr().is_aligned(16));
    assert!(root2.addr().is_aligned(16));
    assert!(root3.addr().is_aligned(16));
    assert_eq!(scope.used(), 96);

    let mut cmd: UnifiedCmdBuf<'_, 16> = scope.cmd_buf();
    // Pass 1: reads in_ptr, writes mid_ptr via single 64-bit RootPtr at [[buffer(0)]].
    cmd.dispatch(pass1_key, root1, [4, 1, 1]).expect("dispatch pass1");
    cmd.hazards_mut().record_write(StageFlags::COMPUTE, StageWriteKind::ComputeBuffer);

    // HazardTracker infers minimal BarrierCmd -> live `memoryBarrierWithScope:` inside the same encoder.
    let barrier = cmd
        .auto_barrier(StageFlags::COMPUTE, StageReadKind::ComputeBuffer)
        .expect("auto_barrier between pass1 and pass2");
    assert_eq!(
        barrier,
        Some(BarrierCmd::new(StageFlags::COMPUTE, StageFlags::COMPUTE, HazardFlags::NONE))
    );

    // Pass 2: reads mid_ptr, writes out_ptr (using non-zero frame buffer offset 32).
    cmd.dispatch(pass2_key, root2, [4, 1, 1]).expect("dispatch pass2");

    // Hardware MTLSharedEvent timeline split-barrier inside the SAME MTLCommandBuffer.
    cmd.signal_after(StageFlags::COMPUTE, timeline_buf.gpu_addr(), 42).expect("signal_after");
    cmd.wait_before(StageFlags::COMPUTE, timeline_buf.gpu_addr(), 42).expect("wait_before");

    // Pass 3: bounded SpawnWave post-pass adding +10.0 to out_ptr (using frame buffer offset 64).
    let remaining_budget = cmd.spawn_wave(pass3_key, root3, 2).expect("spawn_wave pass3");
    assert_eq!(remaining_budget, 1);

    // Zero wave budget must refuse loudly even against live Metal pipelines.
    let zero_wave_runner =
        MetalUnifiedRunner::with_config(&metal, UnifiedExecConfig { max_spawn_waves: 0 });
    assert!(matches!(
        zero_wave_runner.execute(&cmd, &scope, &pipelines, &resident),
        Err(SiliconError::InvalidArgument(_))
    ));

    // Execute the full UnifiedCmdBuf in ONE Apple Silicon Metal command buffer!
    let stats = metal
        .execute_unified_cmds(&cmd, &scope, &pipelines, &resident)
        .expect("live UnifiedCmdBuf execution on Apple Silicon Metal must succeed");

    assert_eq!(stats.dispatches_encoded, 2);
    assert_eq!(stats.waves_spawned, 1);
    assert_eq!(stats.barriers_encoded, 1);
    assert_eq!(stats.timeline_signals, 1);
    assert_eq!(stats.timeline_waits, 1);
    assert_eq!(
        stats.last_signaled_token, 42,
        "live MTLSharedEvent::signaledValue must confirm hardware timeline token 42"
    );
    assert_eq!(stats.encoders_opened, 2);

    // Bit-exact verification across all 256 elements for both intermediate and final GPU outputs.
    let mid_out = mid_buf.as_slice();
    let final_out = out_buf.as_slice();
    for i in 0..LEN {
        let x = init_in[i];
        let expected_mid = x * 2.0 + 1.5;
        let expected_out = expected_mid * expected_mid + 0.25 + 10.0;
        assert_eq!(
            mid_out[i].to_bits(),
            expected_mid.to_bits(),
            "Pass 1 mid_buf[{i}] mismatch: got {}, expected {expected_mid}",
            mid_out[i]
        );
        assert_eq!(
            final_out[i].to_bits(),
            expected_out.to_bits(),
            "Pass 2+3 out_buf[{i}] mismatch: got {}, expected {expected_out}",
            final_out[i]
        );
    }
}
