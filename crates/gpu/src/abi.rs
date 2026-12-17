//! Clean-slate "No Graphics API" hardware ABI — re-exported from its canonical single home
//! [`blaze_silicon::abi`] (Rule 30: one-concept-one-home) so `gpu::abi::UnifiedCmdBuf` executes
//! directly on live Apple Silicon Metal hardware via [`blaze_silicon::abi_driver`].

#![forbid(unsafe_code)]

pub use blaze_silicon::abi::{
    BarrierCmd, BlendFactor, BlendOp, BlendState, CmdError, CompareOp, CullMode, DepthFormat,
    DepthStencilState, DescriptorHeap, DynamicDrawState, FrameAllocError, GpuAddr, GpuFrameAlloc,
    HazardFlags, HazardTracker, HeapOutOfBounds, MAX_COLOR_ATTACHMENTS, PipelineKey, PixelFormat,
    RasterState, RootPtr, ScissorRect, StageFlags, StageReadKind, StageWriteKind, TexDesc256,
    TexId, ThinRasterDesc, TimelineSignal, UnifiedCmd, UnifiedCmdBuf, Viewport,
};

#[cfg(test)]
mod tests {
    use super::{
        BarrierCmd, BlendState, CmdError, CompareOp, CullMode, DepthFormat, DepthStencilState,
        DescriptorHeap, DynamicDrawState, FrameAllocError, GpuAddr, GpuFrameAlloc, HazardFlags,
        HazardTracker, HeapOutOfBounds, PipelineKey, PixelFormat, RasterState, RootPtr,
        ScissorRect, StageFlags, StageReadKind, StageWriteKind, TexDesc256, TexId, ThinRasterDesc,
        TimelineSignal, UnifiedCmd, UnifiedCmdBuf, Viewport,
    };
    use crate::entry::Pod;
    use crate::vec::{Vec4, vec4};
    use core::mem::{align_of, size_of};

    #[test]
    fn frame_alloc_alignment_gpu_addr_and_oom() {
        assert_eq!(size_of::<GpuAddr>(), 8);
        assert_eq!(size_of::<RootPtr<'_, Vec4>>(), 8);

        let base = GpuAddr::new(0x0001_0000_0000);
        let mut backing = [0xAAu8; 48];
        let mut alloc = GpuFrameAlloc::new(&mut backing, base);

        let scalar: u32 = 0x1122_3344;
        let p0 = alloc.alloc(&scalar).expect("first 4-byte allocation succeeds");
        assert_eq!(p0.addr(), GpuAddr(0x0001_0000_0000));
        assert!(p0.addr().is_aligned(16));
        assert_eq!(alloc.used(), 4);

        let v = vec4(1.0, 2.0, 3.0, 4.0);
        let p1 = alloc.alloc(&v).expect("second 16-byte aligned allocation succeeds");
        assert_eq!(p1.addr(), GpuAddr(0x0001_0000_0010));
        assert!(p1.addr().is_aligned(16));
        assert_eq!(alloc.used(), 32);

        assert_eq!(&alloc.written_bytes()[0..4], scalar.as_bytes());
        assert_eq!(&alloc.written_bytes()[4..16], &[0u8; 12]);
        assert_eq!(&alloc.written_bytes()[16..32], v.as_bytes());

        let arr: [u32; 4] = [1, 2, 3, 4];
        let p2 = alloc
            .alloc_aligned::<[u32; 4]>(16, arr.as_bytes())
            .expect("exact-fit 16-byte allocation succeeds");
        assert_eq!(p2.addr(), GpuAddr(0x0001_0000_0020));
        assert_eq!(alloc.remaining(), 0);

        let oom = alloc.alloc(&scalar);
        assert_eq!(oom, Err(FrameAllocError::OutOfMemory { requested: 4, available: 0 }));
        assert_eq!(alloc.used(), 48);

        let mut small = [0u8; 64];
        let mut alloc2 = GpuFrameAlloc::new(&mut small, GpuAddr::new(0x1000_0004));
        assert_eq!(
            alloc2.alloc_aligned::<u32>(0, scalar.as_bytes()),
            Err(FrameAllocError::InvalidAlignment { align: 0 })
        );
        assert_eq!(
            alloc2.alloc_aligned::<u32>(6, scalar.as_bytes()),
            Err(FrameAllocError::InvalidAlignment { align: 6 })
        );
        assert_eq!(
            alloc2.alloc_aligned::<Vec4>(16, scalar.as_bytes()),
            Err(FrameAllocError::SizeMismatch { expected: 16, actual: 4 })
        );

        let p_aligned = alloc2.alloc(&v).expect("aligns against base_gpu_addr");
        assert_eq!(p_aligned.addr(), GpuAddr(0x1000_0010));
        assert!(p_aligned.addr().is_aligned(16));
        assert_eq!(alloc2.used(), 12 + 16);

        let mut overflow_buf = [0u8; 32];
        let mut alloc3 = GpuFrameAlloc::new(&mut overflow_buf, GpuAddr::new(u64::MAX - 4));
        assert_eq!(alloc3.alloc(&v), Err(FrameAllocError::AddressOverflow));
    }

    #[test]
    fn descriptor_heap_uniform_256bit_stride_and_material_indexing() {
        assert_eq!(size_of::<TexId>(), 4);
        assert_eq!(size_of::<TexDesc256>(), 32);
        assert_eq!(align_of::<TexDesc256>(), 32);

        let gpu_base = GpuAddr::new(0x0002_0000_0000);
        let mut storage = [TexDesc256::ZERO; 16];
        let mut heap = DescriptorHeap::new(&mut storage, gpu_base);

        let tex_base = TexId::new(4);
        let albedo_id = tex_base.offset(0);
        let normal_id = tex_base.offset(1);
        let rough_metal_id = tex_base.offset(2);
        assert_eq!(albedo_id, TexId(4));
        assert_eq!(normal_id, TexId(5));
        assert_eq!(rough_metal_id, TexId(6));
        assert_eq!(TexId::INVALID.checked_offset(1), None);

        let albedo_desc = TexDesc256::new([0x11u8; 32]);
        let normal_desc = TexDesc256::new([0x22u8; 32]);
        let rough_desc = TexDesc256::new([0x33u8; 32]);

        heap.write(albedo_id, albedo_desc).expect("albedo write succeeds");
        heap.write(normal_id, normal_desc).expect("normal write succeeds");
        heap.write(rough_metal_id, rough_desc).expect("roughness write succeeds");

        assert_eq!(heap.read(albedo_id), Some(&albedo_desc));
        assert_eq!(heap.read(normal_id), Some(&normal_desc));
        assert_eq!(heap.read(rough_metal_id), Some(&rough_desc));

        assert_eq!(heap.gpu_addr_of(TexId(0)), Some(gpu_base));
        assert_eq!(heap.gpu_addr_of(albedo_id), Some(GpuAddr(0x0002_0000_0000 + 4 * 32)));
        assert_eq!(heap.gpu_addr_of(normal_id), Some(GpuAddr(0x0002_0000_0000 + 5 * 32)));
        assert_eq!(heap.gpu_addr_of(rough_metal_id), Some(GpuAddr(0x0002_0000_0000 + 6 * 32)));

        let oob = TexId::new(16);
        assert_eq!(heap.write(oob, albedo_desc), Err(HeapOutOfBounds { id: oob, capacity: 16 }));
        assert_eq!(heap.read(oob), None);
        assert_eq!(heap.gpu_addr_of(oob), None);
    }

    #[test]
    fn hazard_tracker_synthesizes_minimal_barriers() {
        let mut tracker = HazardTracker::new();
        assert!(!tracker.has_pending());

        tracker.record_write(StageFlags::COMPUTE, StageWriteKind::ComputeBuffer);
        let b_compute = tracker.synthesize_barrier(StageFlags::COMPUTE, StageReadKind::ComputeBuffer);
        assert_eq!(
            b_compute,
            Some(BarrierCmd {
                before: StageFlags::COMPUTE,
                after: StageFlags::COMPUTE,
                hazards: HazardFlags::NONE,
            })
        );
        assert_eq!(tracker.synthesize_barrier(StageFlags::COMPUTE, StageReadKind::ComputeBuffer), None);

        tracker.record_write(StageFlags::COMPUTE, StageWriteKind::IndirectArgs);
        let b_indirect = tracker.synthesize_barrier(StageFlags::VERTEX, StageReadKind::IndirectArgs);
        assert_eq!(
            b_indirect,
            Some(BarrierCmd {
                before: StageFlags::COMPUTE,
                after: StageFlags::VERTEX,
                hazards: HazardFlags::INDIRECT_ARG,
            })
        );

        tracker.record_write(StageFlags::COMPUTE, StageWriteKind::DescriptorHeap);
        let b_desc = tracker.synthesize_barrier(StageFlags::FRAGMENT, StageReadKind::DescriptorHeap);
        assert_eq!(
            b_desc,
            Some(BarrierCmd {
                before: StageFlags::COMPUTE,
                after: StageFlags::FRAGMENT,
                hazards: HazardFlags::DESCRIPTOR,
            })
        );

        tracker.record_write(StageFlags::COLOR_OUT, StageWriteKind::ColorTarget);
        let b_color = tracker.synthesize_barrier(StageFlags::FRAGMENT, StageReadKind::ColorTarget);
        assert_eq!(
            b_color,
            Some(BarrierCmd {
                before: StageFlags::COLOR_OUT,
                after: StageFlags::FRAGMENT,
                hazards: HazardFlags::COLOR_CACHE,
            })
        );
        assert!(!b_color.expect("color barrier present").after.contains(StageFlags::VERTEX));

        tracker.record_write(StageFlags::DEPTH_OUT, StageWriteKind::DepthTarget);
        let b_depth = tracker.synthesize_barrier(StageFlags::FRAGMENT, StageReadKind::DepthTarget);
        assert_eq!(
            b_depth,
            Some(BarrierCmd {
                before: StageFlags::DEPTH_OUT,
                after: StageFlags::FRAGMENT,
                hazards: HazardFlags::DEPTH_CACHE,
            })
        );

        tracker.record_write(StageFlags::COMPUTE, StageWriteKind::ComputeBuffer);
        tracker.record_write(StageFlags::COPY, StageWriteKind::DescriptorHeap);
        let b_fused = tracker.synthesize_barrier_for_reads(
            StageFlags::FRAGMENT,
            &[StageReadKind::ComputeBuffer, StageReadKind::DescriptorHeap],
        );
        assert_eq!(
            b_fused,
            Some(BarrierCmd {
                before: StageFlags::COMPUTE | StageFlags::COPY,
                after: StageFlags::FRAGMENT,
                hazards: HazardFlags::DESCRIPTOR,
            })
        );
        assert!(!tracker.has_pending());

        tracker.record_write(StageFlags::COLOR_OUT, StageWriteKind::ColorTarget);
        tracker.record_write(StageFlags::COMPUTE, StageWriteKind::ComputeBuffer);
        let b_host = tracker.synthesize_barrier(StageFlags::COPY, StageReadKind::HostRead);
        assert_eq!(
            b_host,
            Some(BarrierCmd {
                before: StageFlags::COMPUTE | StageFlags::COLOR_OUT,
                after: StageFlags::COPY,
                hazards: HazardFlags::COLOR_CACHE | HazardFlags::HOST_READ,
            })
        );
        assert!(!tracker.has_pending());
    }

    #[test]
    fn thin_pso_pipeline_key_ignores_dynamic_state_and_tracks_targets() {
        const SHADER_A: u64 = 0xDEAD_BEEF_CAFE_BABE;
        const SHADER_B: u64 = 0x0123_4567_89AB_CDEF;
        const RASTER_CONST: ThinRasterDesc =
            ThinRasterDesc::single_color(PixelFormat::Rgba16Float, Some(DepthFormat::Depth32Float));
        const CONST_RASTER_KEY: PipelineKey = PipelineKey::for_raster(SHADER_A, &RASTER_CONST);
        const CONST_COMPUTE_KEY: PipelineKey = PipelineKey::for_compute(SHADER_A);
        assert_ne!(CONST_RASTER_KEY, CONST_COMPUTE_KEY);

        let base_state = RasterState {
            shader_hash: SHADER_A,
            raster: RASTER_CONST,
            depth_stencil: DepthStencilState::REVERSE_Z,
            blend: BlendState::OPAQUE,
            dynamic: DynamicDrawState {
                cull_mode: CullMode::Back,
                front_face_ccw: true,
                viewport: Viewport::new(1920.0, 1080.0),
                scissor: ScissorRect::new(1920, 1080),
                stencil_ref: 0,
            },
        };
        let base_key = base_state.pipeline_key();
        assert_eq!(base_key, CONST_RASTER_KEY);

        let mut mutated = base_state;
        mutated.dynamic.front_face_ccw = false;
        mutated.dynamic.cull_mode = CullMode::Front;
        mutated.dynamic.viewport = Viewport::new(3840.0, 2160.0);
        mutated.dynamic.scissor = ScissorRect { x: 10, y: 20, width: 640, height: 480 };
        mutated.dynamic.stencil_ref = 0xFF;
        mutated.depth_stencil = DepthStencilState {
            depth_test: true,
            depth_write: false,
            compare: CompareOp::Less,
            stencil_enable: true,
        };
        mutated.blend = BlendState::ALPHA_OVER;
        assert_eq!(mutated.pipeline_key(), base_key);

        mutated.dynamic.cull_mode = CullMode::None;
        mutated.depth_stencil = DepthStencilState::DISABLED;
        mutated.blend = BlendState::ADDITIVE;
        assert_eq!(mutated.pipeline_key(), base_key);

        let mut diff_color = base_state;
        diff_color.raster.color_formats[0] = Some(PixelFormat::Bgra8Srgb);
        assert_ne!(diff_color.pipeline_key(), base_key);

        let mut diff_mrt = base_state;
        diff_mrt.raster.color_formats[1] = Some(PixelFormat::Rgba8Unorm);
        diff_mrt.raster.color_count = 2;
        assert_ne!(diff_mrt.pipeline_key(), base_key);

        let mut diff_depth = base_state;
        diff_depth.raster.depth_format = Some(DepthFormat::Depth24PlusStencil8);
        assert_ne!(diff_depth.pipeline_key(), base_key);

        let mut no_depth = base_state;
        no_depth.raster.depth_format = None;
        assert_ne!(no_depth.pipeline_key(), base_key);

        let mut diff_msaa = base_state;
        diff_msaa.raster = diff_msaa.raster.with_msaa(4);
        assert_ne!(diff_msaa.pipeline_key(), base_key);

        let mut diff_a2c = base_state;
        diff_a2c.raster = diff_a2c.raster.with_alpha_to_coverage(true);
        assert_ne!(diff_a2c.pipeline_key(), base_key);

        let mut diff_shader = base_state;
        diff_shader.shader_hash = SHADER_B;
        assert_ne!(diff_shader.pipeline_key(), base_key);
    }

    #[test]
    fn unified_cmd_buf_bounded_spawn_wave_and_validation() {
        let mut frame_mem = [0u8; 128];
        let mut alloc = GpuFrameAlloc::new(&mut frame_mem, GpuAddr::new(0x0004_0000_0000));
        let mut cmd: UnifiedCmdBuf<'_, 8> = UnifiedCmdBuf::for_frame(&alloc);

        let kernel = PipelineKey::for_compute(0xABCD_1234);
        let root = alloc.alloc(&vec4(1.0, 0.0, 0.0, 1.0)).expect("root alloc succeeds");

        let b2 = cmd.spawn_wave(kernel, root, 3).expect("spawn at budget 3 succeeds");
        assert_eq!(b2, 2);
        let b1 = cmd.spawn_wave(kernel, root, b2).expect("spawn at budget 2 succeeds");
        assert_eq!(b1, 1);
        let b0 = cmd.spawn_wave(kernel, root, b1).expect("spawn at budget 1 succeeds");
        assert_eq!(b0, 0);

        assert_eq!(cmd.spawn_wave(kernel, root, b0), Err(CmdError::WaveBudgetExhausted));
        assert_eq!(cmd.len(), 3);
        assert_eq!(
            cmd.commands(),
            &[
                UnifiedCmd::SpawnWave { kernel_id: kernel, root: root.addr(), budget_remaining: 2 },
                UnifiedCmd::SpawnWave { kernel_id: kernel, root: root.addr(), budget_remaining: 1 },
                UnifiedCmd::SpawnWave { kernel_id: kernel, root: root.addr(), budget_remaining: 0 },
            ]
        );

        assert_eq!(
            cmd.dispatch(kernel, root, [0, 1, 1]),
            Err(CmdError::ZeroDispatchGrid { groups: [0, 1, 1] })
        );
        assert_eq!(
            cmd.kick_meshlets(kernel, root, 0, 128),
            Err(CmdError::InvalidMeshletKick { meshlet_count: 0, max_prims: 128 })
        );
        assert_eq!(cmd.draw_indirect(kernel, root, GpuAddr::NULL), Err(CmdError::NullGpuAddr));
        assert_eq!(
            cmd.signal_after(StageFlags::COMPUTE, GpuAddr::NULL, 1),
            Err(CmdError::NullGpuAddr)
        );

        let mut tiny: UnifiedCmdBuf<'_, 1> = UnifiedCmdBuf::for_frame(&alloc);
        tiny.dispatch(kernel, root, [4, 1, 1]).expect("first cmd fits");
        assert_eq!(
            tiny.dispatch(kernel, root, [4, 1, 1]),
            Err(CmdError::BufferFull { capacity: 1 })
        );
    }

    #[test]
    fn unified_cmd_buf_end_to_end_gpu_driven_frame() {
        let mut frame_mem = [0u8; 256];
        let mut alloc = GpuFrameAlloc::new(&mut frame_mem, GpuAddr::new(0x0008_0000_0000));
        let mut cmd: UnifiedCmdBuf<'_, 16> = UnifiedCmdBuf::for_frame(&alloc);

        let cull_pso = PipelineKey::for_compute(0x1111_2222);
        let mesh_pso = PipelineKey::for_raster(
            0x3333_4444,
            &ThinRasterDesc::single_color(PixelFormat::Rgba16Float, Some(DepthFormat::Depth32Float)),
        );
        let counter_addr = GpuAddr::new(0x0009_0000_0000);
        let indirect_addr = GpuAddr::new(0x0009_0000_0100);

        let cull_root = alloc.alloc(&vec4(1024.0, 0.0, 0.0, 0.0)).expect("cull root alloc");
        let draw_root = alloc.alloc(&vec4(0.0, 1.0, 0.0, 1.0)).expect("draw root alloc");

        cmd.dispatch(cull_pso, cull_root, [16, 1, 1]).expect("dispatch cull");
        cmd.hazards_mut().record_write(StageFlags::COMPUTE, StageWriteKind::IndirectArgs);
        cmd.hazards_mut().record_write(StageFlags::COMPUTE, StageWriteKind::DescriptorHeap);
        cmd.signal_after(StageFlags::COMPUTE, counter_addr, 42).expect("signal timeline");

        let b_ind = cmd
            .auto_barrier(StageFlags::VERTEX, StageReadKind::IndirectArgs)
            .expect("auto indirect barrier");
        assert_eq!(
            b_ind,
            Some(BarrierCmd::new(
                StageFlags::COMPUTE,
                StageFlags::VERTEX,
                HazardFlags::INDIRECT_ARG
            ))
        );
        let b_desc = cmd
            .auto_barrier(StageFlags::FRAGMENT, StageReadKind::DescriptorHeap)
            .expect("auto descriptor barrier");
        assert_eq!(
            b_desc,
            Some(BarrierCmd::new(
                StageFlags::COMPUTE,
                StageFlags::FRAGMENT,
                HazardFlags::DESCRIPTOR
            ))
        );

        cmd.wait_before(StageFlags::VERTEX, counter_addr, 42).expect("wait timeline");
        let mirrored_state = DynamicDrawState {
            cull_mode: CullMode::Back,
            front_face_ccw: false,
            viewport: Viewport::new(1280.0, 720.0),
            scissor: ScissorRect::new(1280, 720),
            stencil_ref: 1,
        };
        cmd.set_dynamic_state(mirrored_state).expect("set dynamic state");
        cmd.set_depth_stencil(DepthStencilState::REVERSE_Z).expect("set depth stencil");
        cmd.set_blend_state(BlendState::OPAQUE).expect("set blend state");
        cmd.draw_indirect(mesh_pso, draw_root, indirect_addr).expect("draw indirect");
        cmd.kick_meshlets(mesh_pso, draw_root, 256, 126).expect("kick meshlets");

        assert_eq!(cmd.len(), 10);
        assert_eq!(
            cmd.commands()[1],
            UnifiedCmd::SignalAfter(TimelineSignal::signal_after(
                StageFlags::COMPUTE,
                counter_addr,
                42
            ))
        );
        assert_eq!(
            cmd.commands()[4],
            UnifiedCmd::WaitBefore(TimelineSignal::wait_before(
                StageFlags::VERTEX,
                counter_addr,
                42
            ))
        );
        assert_eq!(
            cmd.commands()[9],
            UnifiedCmd::KickMeshlets {
                pipeline_id: mesh_pso,
                root: draw_root.addr(),
                meshlet_count: 256,
                max_prims: 126,
            }
        );
    }
}
