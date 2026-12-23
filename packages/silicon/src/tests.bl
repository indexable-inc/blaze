//! Unit tests for Silicon data formats and live tests for Metal and Apple Neural Engine.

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

use crate::metal::{AsyncLeases, MetalBuffer, SyncLeases};

fn exercise_buffer_exclusion(mut buffer: MetalBuffer, other: MetalBuffer) {
    let read = buffer.as_slice::<u32>();
    assert!(buffer.has_active_host_borrow());
    assert!(SyncLeases::new().bind(&buffer).is_err());
    assert!(AsyncLeases::new().bind(&buffer).is_err());
    assert!(buffer.try_borrow_mut_slice::<u32>().is_err());
    assert_eq!(read, &[0, 0]);
    buffer.reclaim_for_gpu();
    buffer.check_gpu_bind().expect("GPU may bind a reclaimed mapping");
    let _ = buffer.as_slice::<u32>();
    buffer.as_mut_slice::<u32>()[0] = 7;
    buffer.check_gpu_bind().expect("exclusive write cleared prior read");

    let first = buffer.borrow_slice::<u32>();
    let second = buffer.borrow_slice::<u32>();
    assert_eq!(first, &[7, 0]);
    assert_eq!(first, [7, 0]);
    let expected: &[u32] = &[7, 0];
    assert_eq!(second, expected);
    drop(first);
    // An empty guard owns no reservation and must leave the live reader intact.
    assert!(buffer.borrow_mut_slice::<u32>().as_ref().is_empty());
    assert!(buffer.check_gpu_bind().is_err());
    assert!(buffer.try_borrow_mut_slice::<u32>().is_err());
    drop(second);
    let mut writer = buffer.borrow_mut_slice::<u32>();
    writer.as_mut()[1..].copy_from_slice(&[9]);
    assert_eq!(writer, [7, 9]);
    assert_eq!(&writer.as_ref()[..1], &[7]);
    assert!(buffer.borrow_slice::<u32>().is_empty());
    assert!(buffer.borrow_mut_slice::<u32>().as_ref().is_empty());
    assert!(buffer.try_borrow_slice::<u32>().is_err());
    assert!(buffer.try_borrow_mut_slice::<u32>().is_err());
    assert!(buffer.check_gpu_bind().is_err());
    drop(writer);

    let mut sync = SyncLeases::new();
    sync.bind(&buffer).expect("bind for synchronous command");
    sync.bind(&buffer).expect("rebind same synchronous resource");
    assert!(buffer.try_borrow_slice::<u32>().is_err());
    drop(sync);
    assert!(!buffer.is_gpu_in_flight());

    fn encode(a: &MetalBuffer, b: &MetalBuffer) -> Result<AsyncLeases, SiliconError> {
        let mut pending = AsyncLeases::new();
        pending.bind(a)?;
        pending.bind(a)?;
        pending.bind(b)?;
        Ok(pending)
    }
    let blocked = other.borrow_slice::<u32>();
    assert!(encode(&buffer, &other).is_err());
    assert!(!buffer.is_gpu_in_flight());
    drop(blocked);
    let command = encode(&buffer, &other).expect("encode both buffers");
    let mut overlapping = AsyncLeases::new();
    overlapping.bind(&buffer).expect("overlapping GPU lease");
    assert!(buffer.is_gpu_in_flight());
    assert!(buffer.try_borrow_slice::<u32>().is_err());
    assert!(buffer.try_borrow_mut_slice::<u32>().is_err());
    drop(command);
    assert!(!other.is_gpu_in_flight());
    assert!(buffer.is_gpu_in_flight());
    drop(overlapping);
    assert_eq!(buffer.borrow_slice::<u32>(), &[7, 9]);
    let pending = encode(&buffer, &other).expect("submit before dropping buffer");
    drop(buffer);
    assert!(other.is_gpu_in_flight());
    drop(pending);
    assert!(!other.is_gpu_in_flight());
}

#[cfg(not(target_os = "macos"))]
#[test]
fn portable_shared_mapping_exclusion() -> Result<(), SiliconError> {
    exercise_buffer_exclusion(MetalBuffer::test_buffer()?, MetalBuffer::test_buffer()?);
    Ok(())
}

#[cfg(not(target_os = "macos"))]
#[test]
fn async_command_refuses_unscoped_read() -> Result<(), SiliconError> {
    let buffer = MetalBuffer::test_buffer()?;
    let mut command = AsyncLeases::new();
    command.bind(&buffer)?;
    assert!(buffer.try_as_slice::<u32>().is_err());
    assert!(buffer.as_slice::<u32>().is_empty());
    assert!(buffer.borrow_slice::<u32>().is_empty());
    Ok(())
}

#[cfg(not(target_os = "macos"))]
#[test]
fn async_command_refuses_unscoped_write() -> Result<(), SiliconError> {
    let mut buffer = MetalBuffer::test_buffer()?;
    let mut command = AsyncLeases::new();
    command.bind(&buffer)?;
    assert!(buffer.try_as_mut_slice::<u32>().is_err());
    assert!(buffer.as_mut_slice::<u32>().is_empty());
    assert!(buffer.borrow_mut_slice::<u32>().as_ref().is_empty());
    Ok(())
}

#[cfg(not(target_os = "macos"))]
#[test]
fn command_capacity_fails_without_partial_registration() -> Result<(), SiliconError> {
    let mut buffers = bstd::vec::FixedVec::<MetalBuffer, { crate::metal::COMMAND_BUFFERS }>::new();
    for _slot in 0..crate::metal::COMMAND_BUFFERS {
        buffers.push(MetalBuffer::test_buffer()?).map_err(|full| {
            SiliconError::MetalBufferFailed(ErrorMsg::from_fmt(format_args!("{full}")))
        })?;
    }
    let buffers = buffers.as_slice();
    let mut pending = AsyncLeases::new();
    for buffer in buffers {
        pending.bind(buffer)?;
    }
    let first = buffers.first().ok_or_else(|| {
        SiliconError::MetalBufferFailed(ErrorMsg::from_str_trunc("empty lease table"))
    })?;
    pending.bind(first)?;
    let extra = MetalBuffer::test_buffer()?;
    assert!(matches!(pending.bind(&extra), Err(SiliconError::MetalBufferFailed(_))));
    assert!(!extra.is_gpu_in_flight());
    drop(pending);
    assert!(buffers.iter().all(|buffer| !buffer.is_gpu_in_flight()));
    Ok(())
}

#[cfg(target_os = "macos")]
#[test]
fn live_shared_mapping_exclusion() {
    let Ok(metal) = MetalDevice::system_default() else { return };
    exercise_buffer_exclusion(
        metal.new_buffer_shared(8).expect("first shared buffer"),
        metal.new_buffer_shared(8).expect("second shared buffer"),
    );
    let ring = ReadbackRing::<u32, 4>::new(&metal, 2).expect("shared readback ring");
    let kernel = metal.compile_msl(
        "#include <metal_stdlib>\nusing namespace metal;\n\
         kernel void store_value(device uint *out [[buffer(0)]]) { out[0] = 42u; }",
        "store_value",
    ).expect("compile store_value");
    let bindings = [crate::MetalSlotBinding { slot: 0, buffer: ring.write_buf(0) }];
    let submit = || metal.submit_indexed(&kernel, &bindings, None, [1; 3], [1; 3]);
    let command = submit().expect("submit store_value");
    assert!(ring.read_completed(3, 3).is_none());
    command.wait_until_completed();
    assert_eq!(ring.read_completed(3, 3).expect("completed slot").first(), Some(&42));
    let next = submit().expect("resubmit store_value");
    command.wait_and_finish_optional_timing().expect("finish prior command");
    assert!(ring.read_completed(3, 3).is_none());
    drop(next);
    assert!(!ring.write_buf(0).is_gpu_in_flight());
    let writer = ring.write_buf_typed(0).borrow_mut_slice();
    assert!(ring.read_completed(3, 3).is_none());
    drop(writer);
    let read = ring.read_completed(3, 3).expect("read released slot");
    assert!(matches!(submit(), Err(SiliconError::MetalBufferFailed(_))));
    assert!(matches!(
        metal.dispatch_buffers(&kernel, &[ring.write_buf(4)], [1; 3], [1; 3]),
        Err(SiliconError::MetalBufferFailed(_))
    ));
    drop(read);
    ring.write_buf(4).check_gpu_bind().expect("slot reusable after host read");
}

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
    assert!(f32_slice_to_f16(&src, &mut encoded[..7]).is_err());
    assert!(f16_slice_to_f32(&encoded, &mut decoded[..7]).is_err());
    f32_slice_to_f16(&src, &mut encoded).expect("encode eight lanes");
    f16_slice_to_f32(&encoded, &mut decoded).expect("decode eight lanes");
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

const _: () = {
    assert!(core::mem::size_of::<Vec4Pod>() == 16);
    assert!(core::mem::offset_of!(Vec4Pod, xyzw) == 0);
};

// SAFETY: The four f32 lanes cover all 16 bytes and accept all bit patterns.
unsafe impl Pod for Vec4Pod {}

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
        assert_eq!(u64::try_from(w), Ok(frame_idx % 4));
        let r = ReadbackRing::<Vec4Pod, 4>::read_slot_index(frame_idx, 3);
        if frame_idx < 3 {
            assert_eq!(r, None, "warmup frame {frame_idx} must not expose unread slot");
        } else {
            let r_slot = r.expect("frame >= in_flight_depth must yield completed slot");
            assert_eq!(u64::try_from(r_slot), Ok((frame_idx - 3) % 4));
            assert_ne!(r_slot, w, "read slot must never alias in-flight write slot");
        }
    }
    // Zero and a full revolution both select the active write slot.
    assert_eq!(ReadbackRing::<Vec4Pod, 4>::read_slot_index(10, 0), None);
    assert_eq!(ReadbackRing::<Vec4Pod, 0>::read_slot_index(10, 0), None);
    assert_eq!(ReadbackRing::<Vec4Pod, 0>::write_slot_index(10), 0);
    assert_eq!(ReadbackRing::<Vec4Pod, 4>::read_slot_index(10, 4), None);
    assert_eq!(ReadbackRing::<Vec4Pod, 4>::read_slot_index(10, 5), None);
}

#[cfg(target_os = "macos")]
#[test]
fn typed_initialization_preserves_nonzero_pod_defaults() {
    #[repr(transparent)]
    #[derive(Clone, Copy)]
    struct Marker(u32);
    // SAFETY: Marker is transparent over u32 and imposes no validity constraints.
    unsafe impl Pod for Marker {}
    impl Default for Marker {
        fn default() -> Self {
            Self(1)
        }
    }

    let Ok(metal) = MetalDevice::system_default() else {
        // The sandbox can block device discovery.
        return;
    };
    let values = [1, u32::MAX];
    let buffer = metal.new_typed_buffer_from_slice(&values).expect("typed copy");
    assert_eq!(buffer.as_slice(), &values);
    let ring = ReadbackRing::<Marker, 4>::new(&metal, 2).expect("typed defaults");
    assert_eq!(ring.read_latest_sync(0)[1].0, 1);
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

    for frame in 0u8..8 {
        let frame_idx = u64::from(frame);
        let marker = Vec4Pod {
            xyzw: [f32::from(frame + 1), f32::from(frame * 2), 3.0, 4.0],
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
                    xyzw: [f32::from(frame - 2), f32::from((frame - 3) * 2), 3.0, 4.0],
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

        let reader = readback.read_latest_sync(0);
        assert!(matches!(
            graph.execute_headless(&metal, &[], None),
            Err(SiliconError::MetalBufferFailed(_))
        ));
        drop(reader);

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
    for y in 0u8..4 {
        for x in 0u8..4 {
            let expected = u32::from(2 * x + 2 * y + 40);
            assert_eq!(
                out[usize::from(y * 4 + x)],
                expected,
                "GPU sum mismatch at pixel ({x}, {y})"
            );
        }
    }
}

/// 32-byte zero-padding single-root-pointer struct matching MSL 3.2 `struct TwoPassRoot`.
#[repr(C, align(8))]
#[derive(Clone, Copy, Debug, Default, PartialEq)]
struct TwoPassRoot {
    in_ptr: u64,
    mid_ptr: u64,
    out_ptr: u64,
    scale: f32,
    len: u32,
}

const _: () = {
    use core::mem::offset_of;
    assert!(core::mem::size_of::<TwoPassRoot>() == 32);
    assert!(core::mem::align_of::<TwoPassRoot>() == 8);
    assert!(offset_of!(TwoPassRoot, in_ptr) == 0);
    assert!(offset_of!(TwoPassRoot, mid_ptr) == 8);
    assert!(offset_of!(TwoPassRoot, out_ptr) == 16);
    assert!(offset_of!(TwoPassRoot, scale) == 24);
    assert!(offset_of!(TwoPassRoot, len) == 28);
};

// SAFETY: 3×u64 + f32 + u32 fill all 32 bytes at alignment 8, and all bit patterns are valid.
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
    for (i, slot) in (0u16..).zip(&mut init_in) {
        // Exact binary IEEE-754 quarter-steps so all intermediate results are exact (bit-exact across FMA).
        *slot = f32::from(i) * 0.25;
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
        len: u32::try_from(LEN).expect("root element count fits u32"),
    };

    let pipelines = [
        UnifiedPipeline::compute(pass1_key, &pass1_kernel, [64, 1, 1]),
        UnifiedPipeline::compute(pass2_key, &pass2_kernel, [64, 1, 1]),
        UnifiedPipeline::compute(pass3_key, &pass3_kernel, [64, 1, 1]).with_wave_groups([4, 1, 1]),
    ];
    let resident = [in_buf.raw_buffer_ref(), mid_buf.raw_buffer_ref(), out_buf.raw_buffer_ref()];

    let mut scope = frame_buf.begin_frame().expect("idle frame");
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

    let bytes = scope.written_bytes();
    assert!(matches!(
        metal.execute_unified_cmds(&cmd, &scope, &pipelines, &resident),
        Err(SiliconError::MetalBufferFailed(_))
    ));
    assert_eq!(bytes.len(), 96);
    scope.reclaim_for_gpu();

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

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
mod hardware {
    use bstd::gpu::{
        AccelStruct, Backend, DispatchEncoder, Gpu, GpuBackend, GpuBuf, GpuDispatchNeed,
        GpuDispatchStatus, GpuError, GpuLimits, MemoryKind, SafeKernelDesc, SafeKernelRef,
    };
    use bstd::int::{Cast, idx};
    use bstd::machine::{Handler, Perform};
    use core::mem::size_of;

    use super::{ErrorMsg, MetalLanguageVersion, MetalPipelineCache};
    use crate::{MetalBackendConfig, MetalGpuBackend, MetalKernelSpec, SiliconHost, objc};

    const ELEMENTS: u32 = 4096;
    const LEN: usize = idx(ELEMENTS);
    const THREADS: u32 = 64;
    const GROUPS: u32 = ELEMENTS / THREADS;
    const GRID: [u32; 3] = [GROUPS, 1, 1];
    const FUEL_PER_GROUP: u64 = 10;
    const FUEL: u64 = Cast::<u32, u64>::widen(GROUPS) * FUEL_PER_GROUP;
    const HOST_BYTES: usize = LEN * size_of::<f32>();
    const BUFFER_BYTES: u64 = Cast::<usize, u64>::widen(HOST_BYTES);
    const KERNEL_ID: u128 = 0x0053_4158_5059;
    const CERT: [u8; 32] = [0xA5; 32];
    const SCHEMA: u128 = 0xA11C_E001;
    const X_SLOT: u8 = 7;
    const Y_SLOT: u8 = 11;
    const OUT_SLOT: u8 = 2;
    const SCALE_SLOT: u8 = 13;
    const SCALE: f32 = 2.5;
    const SAXPY: &str = r"
#include <metal_stdlib>
using namespace metal;
kernel void silicon_saxpy(
    const device float* x [[buffer(7)]],
    const device float* y [[buffer(11)]],
    device float* out [[buffer(2)]],
    constant float& scale [[buffer(13)]],
    uint i [[thread_position_in_grid]]
) {
    if (i < 4096) {
        out[i] = scale * x[i] + y[i];
    }
}
";

    fn config(quota: u64, pipeline_cache: Option<MetalPipelineCache>) -> MetalBackendConfig {
        MetalBackendConfig {
            limits: GpuLimits {
                supports_hw_ray_tracing: true,
                ..GpuLimits::DEFAULT
            },
            vram_quota_bytes: quota,
            fuel_per_workgroup: FUEL_PER_GROUP,
            pipeline_cache,
        }
    }

    fn gpu(backend: &MetalGpuBackend) -> Gpu {
        Gpu::grant_for_host(Backend::Metal, MemoryKind::Unified, backend.limits())
            .expect("grant Metal GPU capability")
    }

    fn saxpy_spec() -> MetalKernelSpec<'static> {
        MetalKernelSpec {
            kernel_ref: SafeKernelRef::from_verified(SafeKernelDesc {
                kernel_id: KERNEL_ID,
                safety_cert_digest: CERT,
                uniform_schema_hash: SCHEMA,
                workgroup_size: [THREADS, 1, 1],
                max_gpu_fuel: u32::try_from(FUEL).expect("kernel fuel fits u32"),
            })
            .expect("seal test kernel"),
            msl_source: SAXPY,
            entry_name: "silicon_saxpy",
            language_version: MetalLanguageVersion::V2_4,
            uniform_slot: Some(SCALE_SLOT),
        }
    }

    fn samples() -> ([f32; LEN], [f32; LEN]) {
        let x = core::array::from_fn(|i| {
            (f32::from(u16::try_from(i).expect("SAXPY index fits u16")) - 2000.0) * 0.125
        });
        let y = core::array::from_fn(|i| {
            f32::from(u8::try_from(i % 31).expect("remainder fits u8")) - 15.0
        });
        (x, y)
    }

    fn encode<'a>(
        kernel: &SafeKernelRef,
        x: &'a GpuBuf<f32>,
        y: &'a GpuBuf<f32>,
        out: &'a mut GpuBuf<f32>,
    ) -> DispatchEncoder<'a> {
        let mut encoder = DispatchEncoder::new(kernel);
        encoder.bind_ro(X_SLOT, x).expect("bind x");
        encoder.bind_ro(Y_SLOT, y).expect("bind y");
        encoder.bind_rw(OUT_SLOT, out).expect("bind output");
        encoder.bind_uniform(SCHEMA, &SCALE).expect("bind scale");
        encoder
    }

    fn assert_saxpy(x: &[f32; LEN], y: &[f32; LEN], actual: &[f32; LEN]) {
        for i in 0..LEN {
            let expected = SCALE * x[i] + y[i];
            assert_eq!(actual[i].to_bits(), expected.to_bits(), "SAXPY element {i}");
        }
    }

    fn assert_idle(backend: &MetalGpuBackend) {
        assert_eq!(backend.vram_bytes(), 0);
        assert_eq!(backend.live_buffers(), 0);
        assert_eq!(backend.live_accel_structs(), 0);
        assert_eq!(backend.in_flight_dma(), 0);
    }

    fn run_saxpy(backend: &MetalGpuBackend, kernel: &SafeKernelRef) {
        let gpu = gpu(backend);
        let (x, y) = samples();
        let x_buf = gpu.alloc_buf_from_slice(backend, &x).expect("upload x");
        let y_buf = gpu.alloc_buf_from_slice(backend, &y).expect("upload y");
        let mut out_buf = gpu.alloc_buf(backend, LEN).expect("allocate output");
        let mut actual = [f32::NAN; LEN];
        out_buf.download(&gpu, backend, &mut actual).expect("read zeroed output");
        assert_eq!(actual, [0.0; LEN]);
        assert_eq!(backend.vram_bytes(), 3 * BUFFER_BYTES);

        let out_id = out_buf.id();
        let sub = encode(kernel, &x_buf, &y_buf, &mut out_buf)
            .submit(&gpu, backend, GRID, FUEL)
            .expect("submit Metal SAXPY");
        assert_eq!(backend.in_flight_dma(), 1);
        assert!(backend.free_vram(out_id, BUFFER_BYTES).is_err());
        assert!(backend.read_vram(out_id, &mut [0; HOST_BYTES]).is_err());
        assert!(backend.write_vram(x_buf.id(), &[0; HOST_BYTES]).is_err());
        let outcome = sub.wait(&gpu, backend).expect("wait for Metal SAXPY");
        assert_eq!(outcome.status, GpuDispatchStatus::Completed, "{:?}", backend.last_error());
        assert_eq!(outcome.gpu_fuel_used, FUEL);
        assert_eq!(backend.total_gpu_fuel_used(), FUEL);
        assert_eq!(backend.total_dispatches(), 1);
        let timing = backend.last_timing().expect("completed Metal timing");
        assert!(timing.host_elapsed_ns > 0);
        assert!(timing.gpu_elapsed_ns > 0);
        assert_eq!(backend.total_vram_bytes_ms(), outcome.vram_bytes_ms);
        assert_eq!(backend.in_flight_dma(), 0);

        out_buf.download(&gpu, backend, &mut actual).expect("download SAXPY output");
        assert_saxpy(&x, &y, &actual);
        out_buf.free(&gpu, backend).expect("free output");
        y_buf.free(&gpu, backend).expect("free y");
        x_buf.free(&gpu, backend).expect("free x");
        assert_eq!(gpu.used_bytes(), 0);
        assert_idle(backend);
    }

    #[test]
    fn bstd_gpu_metal_saxpy_e2e_live() {
        let backend = SiliconHost::open_metal(config(3 * BUFFER_BYTES, None))
            .expect("open Metal GPU");
        let spec = saxpy_spec();
        let kernel = spec.kernel_ref;
        assert!(backend.register_msl_kernel(&spec).expect("register SAXPY").is_none());
        run_saxpy(&backend, &kernel);
    }

    struct ArchiveDir {
        path: Option<ErrorMsg>,
        archive: Option<ErrorMsg>,
    }

    impl ArchiveDir {
        fn create() -> Self {
            let path = objc::test_archive_dir()
                .unwrap_or_else(|err| panic!("create private binary archive directory: {}", err.as_str()));
            Self {
                path: Some(path),
                archive: None,
            }
        }

        fn remove(&mut self) -> Result<(), ErrorMsg> {
            if let Some(path) = &self.path {
                objc::remove_test_archive(path.as_str(), self.archive.as_ref().map(ErrorMsg::as_str))?;
                self.path = None;
            }
            Ok(())
        }
    }

    impl Drop for ArchiveDir {
        fn drop(&mut self) {
            if let Err(err) = self.remove() {
                // The success path checks remove explicitly. During unwinding,
                // report cleanup failures without triggering a second panic.
                let msg = ErrorMsg::from_fmt(format_args!("archive cleanup failed: {}\n", err.as_str()));
                let mut bytes = msg.as_str().as_bytes();
                while !bytes.is_empty() {
                    // SAFETY: write borrows this live slice only for the call.
                    let n = unsafe { objc::write(2, bytes.as_ptr().cast(), bytes.len()) };
                    if n <= 0 {
                        break;
                    }
                    let Ok(count) = usize::try_from(n) else { break };
                    let Some(rest) = bytes.get(count..) else { break };
                    bytes = rest;
                }
            }
        }
    }

    #[test]
    fn bstd_gpu_metal_binary_archive_cold_warm_e2e_live() {
        let mut dir = ArchiveDir::create();
        let path = dir.path.as_ref().expect("created archive directory").as_str();
        let cache = MetalPipelineCache::new(path, MetalLanguageVersion::V2_4)
            .expect("configure binary archive cache");
        let open = || MetalGpuBackend::open(config(3 * BUFFER_BYTES, Some(cache)))
            .expect("open Metal GPU");
        let spec = saxpy_spec();
        let kernel = spec.kernel_ref;
        let archive_bytes = {
            let backend = open();
            let device = backend.device().info();
            let path = cache.archive_path(spec.msl_source, spec.entry_name, device.name.as_str())
                .expect("derive binary archive path");
            assert!(path.as_str().ends_with(".metallib"));
            dir.archive = Some(path);
            let stats = backend.register_msl_kernel(&spec).expect("cold pipeline").expect("cache stats");
            assert!(!stats.cache_hit);
            assert!(stats.archive_bytes > 0);
            assert_eq!(backend.archive_misses(), 1);
            assert_eq!(backend.archive_hits(), 0);
            run_saxpy(&backend, &kernel);
            stats.archive_bytes
        };
        let archive = dir.archive.as_ref().expect("recorded archive path").as_str();
        let file_size = objc::posix_file_size(archive)
            .unwrap_or_else(|err| panic!("read archive size: {}", err.as_str()));
        assert_eq!(file_size, archive_bytes);

        let backend = open();
        let stats = backend.register_msl_kernel(&spec).expect("strict warm pipeline").expect("cache stats");
        assert!(stats.cache_hit);
        assert_eq!(stats.archive_bytes, archive_bytes);
        assert_eq!(backend.archive_hits(), 1);
        assert_eq!(backend.archive_misses(), 0);
        run_saxpy(&backend, &kernel);
        dir.remove()
            .unwrap_or_else(|err| panic!("remove the archive and its now-empty directory: {}", err.as_str()));
    }

    #[test]
    fn bstd_gpu_metal_validation_and_fuel_refusals_live() {
        let quota = 3 * BUFFER_BYTES;
        let mut backend = MetalGpuBackend::open(config(quota, None)).expect("open Metal GPU");
        let gpu = gpu(&backend);
        let (x, y) = samples();
        let x_buf = gpu.alloc_buf_from_slice(&backend, &x).expect("upload x");
        let y_buf = gpu.alloc_buf_from_slice(&backend, &y).expect("upload y");
        let mut out_buf = gpu.alloc_buf(&backend, LEN).expect("allocate output");
        let spec = saxpy_spec();
        let need = encode(&spec.kernel_ref, &x_buf, &y_buf, &mut out_buf)
            .into_need(&gpu, GRID, FUEL)
            .expect("encode validated dispatch");

        assert_eq!(
            backend.submit_need(need),
            Err(GpuError::UnverifiedKernel { kernel_id: KERNEL_ID })
        );
        assert!(backend.register_msl_kernel(&spec).expect("register SAXPY").is_none());
        assert_eq!(
            backend.submit_need(GpuDispatchNeed { safety_cert_digest: [0xFF; 32], ..need }),
            Err(GpuError::UnverifiedKernel { kernel_id: KERNEL_ID })
        );
        assert_eq!(
            backend.submit_need(GpuDispatchNeed { uniform_schema_hash: SCHEMA + 1, ..need }),
            Err(GpuError::UniformSchemaMismatch { expected: SCHEMA, actual: SCHEMA + 1 })
        );
        assert_eq!(
            backend.submit_need(GpuDispatchNeed { workgroup_size: [32, 1, 1], ..need }),
            Err(GpuError::InvalidWorkgroupSize {
                kernel_id: KERNEL_ID,
                workgroup_size: [32, 1, 1],
            })
        );
        assert_eq!(
            backend.submit_need(GpuDispatchNeed { gpu_fuel_budget: FUEL + 1, ..need }),
            Err(GpuError::InvalidFuelBudget { requested: FUEL + 1, max: FUEL })
        );
        assert_eq!(
            backend.alloc_vram(4, BUFFER_BYTES),
            Err(GpuError::BufferQuotaExceeded { limit: quota, used: quota, asked: 4 })
        );
        assert_eq!(backend.in_flight_dma(), 0);

        let sub = backend
            .submit_need(GpuDispatchNeed { gpu_fuel_budget: FUEL - 1, ..need })
            .expect("enqueue fuel refusal");
        let outcome = backend.complete_submission(sub).expect("complete fuel refusal");
        assert_eq!(outcome.status, GpuDispatchStatus::FuelExhausted);
        assert!(backend.last_timing().is_none());
        let mut actual = [f32::NAN; LEN];
        out_buf.download(&gpu, &backend, &mut actual).expect("read untouched output");
        assert_eq!(actual, [0.0; LEN]);

        let answer = backend.perform(need, |answer| answer).expect("handle SAXPY need");
        let Perform::Answered(outcome) = answer else {
            panic!("Metal handler stopped unexpectedly");
        };
        assert_eq!(outcome.status, GpuDispatchStatus::Completed, "{:?}", backend.last_error());
        out_buf.download(&gpu, &backend, &mut actual).expect("download SAXPY");
        assert_saxpy(&x, &y, &actual);

        let stale = x_buf.id();
        x_buf.free(&gpu, &backend).expect("free x");
        assert_eq!(backend.read_vram(stale, &mut [0; 4]), Err(GpuError::UnknownBuffer { buf_id: stale }));
        assert_eq!(backend.submit_need(need), Err(GpuError::UnknownBuffer { buf_id: stale }));
        out_buf.free(&gpu, &backend).expect("free output");
        y_buf.free(&gpu, &backend).expect("free y");
        assert_idle(&backend);
    }

    #[test]
    fn bstd_gpu_metal_rt_accel_struct_live() {
        let backend = MetalGpuBackend::open(config(16 << 20, None)).expect("open Metal GPU");
        let gpu = gpu(&backend);
        let geometry = gpu
            .alloc_buf_from_slice(&backend, &[0.0f32, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 1.0, 0.0])
            .expect("upload triangle geometry");
        if backend.device().supports_raytracing() {
            let rt = gpu.ray_tracing().expect("grant hardware ray tracing");
            let accel = AccelStruct::build(rt, &gpu, &backend, &geometry, 1).expect("build Metal BLAS");
            assert_eq!(accel.primitive_count(), 1);
            assert!(accel.byte_len() > 0);
            assert_eq!(backend.live_accel_structs(), 1);
            assert_eq!(backend.vram_bytes(), geometry.byte_len() + accel.byte_len());
            accel.free(rt, &backend).expect("free Metal BLAS");
        } else {
            assert_eq!(backend.build_accel_struct(geometry.id(), 1, 16 << 20), Err(GpuError::RayTracingUnsupported));
        }
        geometry.free(&gpu, &backend).expect("free geometry");
        assert_idle(&backend);
    }

    #[test]
    fn bstd_gpu_metal_unified_zero_copy_slice_borrow_live() {
        let backend = SiliconHost::open_metal(config(3 * BUFFER_BYTES, None))
            .expect("open Metal GPU");
        let spec = saxpy_spec();
        let kernel = spec.kernel_ref;
        assert!(backend.register_msl_kernel(&spec).expect("register SAXPY").is_none());

        let gpu = gpu(&backend);
        let discrete_gpu = Gpu::grant_for_host(Backend::Metal, MemoryKind::Discrete, backend.limits())
            .expect("grant discrete Metal capability");
        let (x, y) = samples();

        let mut x_buf: GpuBuf<f32> = gpu.alloc_buf(&backend, LEN).expect("allocate x");
        let mut y_buf: GpuBuf<f32> = gpu.alloc_buf(&backend, LEN).expect("allocate y");
        let mut out_buf: GpuBuf<f32> = gpu.alloc_buf(&backend, LEN).expect("allocate out");

        let id = x_buf.id();
        let busy = GpuError::BufferHostBorrowed { buf_id: id };
        assert!(backend.has_unified_memory());
        assert_eq!(
            x_buf.with_unified_slice(&discrete_gpu, &backend, |_| ()),
            Err(GpuError::NotUnifiedMemory)
        );
        assert_eq!(
            x_buf.with_unified_slice_mut(&discrete_gpu, &backend, |_| ()),
            Err(GpuError::NotUnifiedMemory)
        );

        let mismatch = GpuError::LengthMismatch { expected: HOST_BYTES, actual: HOST_BYTES - 1 };
        assert_eq!(
            backend.with_unified_bytes(id, BUFFER_BYTES - 1, |_| ()),
            Err(mismatch)
        );
        assert_eq!(
            backend.with_unified_bytes_mut(id, BUFFER_BYTES - 1, |_| ()),
            Err(mismatch)
        );

        let x_ptr = x_buf.with_unified_slice_mut(&gpu, &backend, |view| {
            assert_eq!(backend.with_unified_bytes(id, BUFFER_BYTES, |_| ()), Err(busy));
            assert_eq!(backend.with_unified_bytes_mut(id, BUFFER_BYTES, |_| ()), Err(busy));
            assert_eq!(backend.free_vram(id, BUFFER_BYTES), Err(busy));
            view.copy_from_slice(&x);
            view.as_ptr()
        }).expect("write x in shared memory");
        y_buf.with_unified_slice_mut(&gpu, &backend, |view| view.copy_from_slice(&y))
            .expect("write y in shared memory");

        x_buf.with_unified_slice(&gpu, &backend, |view| {
            assert_eq!(view.as_ptr(), x_ptr, "read and write must share the same mapping");
            assert_eq!(
                backend.with_unified_bytes(id, BUFFER_BYTES, |bytes| bytes.as_ptr()),
                Ok(view.as_ptr().cast::<u8>())
            );
            assert_eq!(backend.with_unified_bytes_mut(id, BUFFER_BYTES, |_| ()), Err(busy));
            assert_eq!(backend.free_vram(id, BUFFER_BYTES), Err(busy));
            let need = encode(&kernel, &x_buf, &y_buf, &mut out_buf)
                .into_need(&gpu, GRID, FUEL)
                .expect("encode dispatch while host reads x");
            assert_eq!(backend.submit_need(need), Err(busy));
            assert_eq!(view, &x[..]);
        }).expect("read x in shared memory");

        backend.with_unified_bytes_mut(id, BUFFER_BYTES, |bytes| {
            assert_eq!(bytes.as_ptr(), x_ptr.cast::<u8>());
            assert_eq!(bytes.len(), HOST_BYTES);
        }).expect("reacquire exclusive access after shared reads");

        let sub = encode(&kernel, &x_buf, &y_buf, &mut out_buf)
            .submit(&gpu, &backend, GRID, FUEL)
            .expect("submit SAXPY after scoped host access");
        let outcome = sub.wait(&gpu, &backend).expect("wait for SAXPY");
        assert_eq!(outcome.status, GpuDispatchStatus::Completed, "{:?}", backend.last_error());

        out_buf.with_unified_slice(&gpu, &backend, |view| {
            let actual: &[f32; LEN] = view.try_into().expect("exact SAXPY output length");
            assert_saxpy(&x, &y, actual);
        }).expect("read SAXPY output in shared memory");

        out_buf.free(&gpu, &backend).expect("free output");
        y_buf.free(&gpu, &backend).expect("free y");
        x_buf.free(&gpu, &backend).expect("free x");
        assert_idle(&backend);
    }
}

mod accelerator {
    use super::SiliconError;
    use crate::{
        AcceleratorStatus, AcceleratorTarget, AneGraphBackend, AneGraphSpec, AneTensorDesc,
        SiliconHost,
    };

    // Same MIL 1.3 build metadata and matmul form as silicon_bench's ANE benchmark.
    const ANE_MATMUL: &str = r#"
program(1.3)
[buildInfo = dict<string, string>({{"coremlc-component-MIL", "3510.10.1"}, {"coremlc-version", "3505.4.1"}, {"coremltools-component-milinternal", ""}, {"coremltools-version", "9.0"}})]
{
    func main<ios18>(tensor<fp16, [1, 1, 32, 32]> in0, tensor<fp16, [1, 1, 32, 32]> in1) {
        bool v0_tx = const()[name=string("v0_tx"), val=bool(false)];
        bool v0_ty = const()[name=string("v0_ty"), val=bool(false)];
        tensor<fp16, [1, 1, 32, 32]> v0 = matmul(transpose_x=v0_tx, transpose_y=v0_ty, x=in0, y=in1)[name=string("v0")];
    } -> (v0);
}
"#;

    #[test]
    fn unified_accelerator_discovery_and_ane_live() {
        use AcceleratorStatus::{Available, CpuInline, DriverNotPresent, Unavailable};
        use AcceleratorTarget::{AppleAne, CpuSme2, Cuda, ExternalNpu, MetalGpu, Vulkan};

        let host = SiliconHost::discover();
        bstd::test::assert_eq!(host.status_for(MetalGpu), if host.metal.is_some() { Available } else { Unavailable });
        for (target, status) in [
            (CpuSme2, CpuInline), (Cuda, DriverNotPresent), (Vulkan, DriverNotPresent),
            (ExternalNpu, DriverNotPresent),
        ] {
            bstd::test::assert_eq!(host.status_for(target), status);
            let err = SiliconHost::refuse_unsupported_target(target);
            assert!(matches!(err, SiliconError::UnsupportedPlatform(_)));
            assert!(err.message().contains(target.as_str()));
        }

        if host.ane.is_none() {
            bstd::test::assert_eq!(host.status_for(AppleAne), Unavailable);
            assert!(matches!(
                SiliconHost::open_ane(),
                Err(SiliconError::AneUnavailable(_) | SiliconError::UnsupportedPlatform(_))
            ));
            return;
        }
        bstd::test::assert_eq!(host.status_for(AppleAne), Available);
        let backend = AneGraphBackend::open().expect("open the discovered ANE");
        let desc = AneTensorDesc::new_nchw(1, 1, 32, 32);
        let graph = backend.compile_graph(&AneGraphSpec {
            mil_source: ANE_MATMUL.trim_start(),
            weights_blob: None,
            inputs: &[desc, desc],
            outputs: &[desc],
        }).expect("compile and load the FP16 ANE graph");
        const WIDTH: usize = 32;
        const ELEMS: usize = WIDTH * WIDTH;
        let lhs: [f32; ELEMS] = core::array::from_fn(|i| {
            f32::from(u8::try_from(i % 13).expect("remainder fits u8")) - 6.0
        });
        let rhs: [f32; ELEMS] = core::array::from_fn(|i| {
            f32::from(u8::try_from(i % 7).expect("remainder fits u8")) - 3.0
        });
        let mut a = backend.alloc_tensor_f16(desc).expect("allocate ANE lhs");
        let mut b = backend.alloc_tensor_f16(desc).expect("allocate ANE rhs");
        let mut out = backend.alloc_tensor_f16(desc).expect("allocate ANE output");
        let mut wrong = backend.alloc_tensor_f16(AneTensorDesc::new_nchw(1, 1, 16, 64))
            .expect("allocate mismatched shape with the same element count");
        assert!(matches!(a.write_f32(&[0.0; ELEMS + 1]), Err(SiliconError::InvalidArgument(_))));
        assert!(matches!(out.read_f32(&mut [0.0; ELEMS - 1]), Err(SiliconError::InvalidArgument(_))));
        a.write_f32(&lhs).expect("upload ANE lhs");
        b.write_f32(&rhs).expect("upload ANE rhs");
        assert!(matches!(
            backend.evaluate(&graph, &[&a, &b], &[&mut wrong]),
            Err(SiliconError::InvalidArgument(_))
        ));
        assert!(matches!(
            backend.evaluate(&graph, &[&wrong, &b], &[&mut out]),
            Err(SiliconError::InvalidArgument(_))
        ));
        assert!(matches!(
            backend.evaluate(&graph, &[&a], &[&mut out]),
            Err(SiliconError::InvalidArgument(_))
        ));
        backend.evaluate(&graph, &[&a, &b], &[&mut out]).expect("evaluate ANE matmul");
        let mut actual = [f32::NAN; ELEMS];
        out.read_f32(&mut actual).expect("download ANE output");
        for row in 0..WIDTH {
            for col in 0..WIDTH {
                let expected: f32 = (0..WIDTH)
                    .map(|k| lhs[row * WIDTH + k] * rhs[k * WIDTH + col])
                    .sum();
                assert_eq!(actual[row * WIDTH + col], expected, "ANE matmul at ({row}, {col})");
            }
        }
    }
}
