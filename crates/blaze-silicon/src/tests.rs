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

use crate::error::{ERROR_MSG_CAP, ErrorMsg, SiliconError};
use crate::fp16::{f16_slice_to_f32, f16_to_f32, f32_slice_to_f16, f32_to_f16};
use crate::metal::{MetalDeviceInfo, MetalLanguageVersion, MetalPipelineCacheStats};
use crate::probe_live::LiveMetalProbeReport;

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
    assert_ne!(cold, warm);
    let copied = warm;
    assert_eq!(copied, warm);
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
    assert_ne!(crate::WindowColorMode::SdrBgra8, crate::WindowColorMode::HdrRgba16FloatEdr);
    let copied = crate::WindowColorMode::HdrRgba16FloatEdr;
    assert_eq!(copied, crate::WindowColorMode::HdrRgba16FloatEdr);
}
