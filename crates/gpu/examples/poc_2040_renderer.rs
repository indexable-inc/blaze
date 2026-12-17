//! Graphical Proof-of-Concept Renderer exercising the full 2040 `gpu` stack:
//! - Aaltonen clean-slate `gpu::abi` (`GpuFrameAlloc`, `RootPtr`, 32-bit bindless `TexId`
//!   `DescriptorHeap`, `HazardTracker` auto-synthesized `BarrierCmd`s, `TimelineSignal` split
//!   barriers, thin PSO `PipelineKey` stability across mirrored `DynamicDrawState`, and
//!   TDR-bounded `UnifiedCmdBuf::spawn_wave`).
//! - CuTe-style XOR-swizzled `gpu::layout` (`CuteLayout::check_bank_conflicts` →
//!   `ConflictFreeProof` on `BankConfig::APPLE_32` and `BankConfig::NVIDIA_32`) and multi-vendor
//!   `gpu::schedule` (`verify_schedule` on `TargetModel::APPLE_M4`).
//! - Hardware-style `gpu::ray` (`HostTlas`, `Tlas::trace`, `RayQuery` over triangle mesh +
//!   procedural sphere AABBs) executed wave-by-wave through persistent `gpu::worklist::run_worklist`.
//! - Zero-dependency pure-Rust RGB24 PNG encoder outputting a 640×360 ACES-tonemapped render.
//! - Clean-slate MSL 2.4 & WGSL shader emission via `gpu::emit_abi`.

#[path = "support/numeric.rs"]
pub mod numeric;

use numeric::{f32_from_usize, f64_from_u64, f64_from_usize, u32_from_usize};
use blaze_gpu_emit::AirGpuSafetyCert;
use blaze_own::{Erased, Inline};
use blaze_silicon::metal::MetalDevice;
use core::f32::consts::PI;
use gpu::abi::{
    BarrierCmd, BlendState, CmdError, CullMode, DepthFormat, DepthStencilState, DescriptorHeap,
    DynamicDrawState, GpuAddr, GpuFrameAlloc, HazardFlags, PipelineKey, PixelFormat, RasterState,
    RootPtr, ScissorRect, StageFlags, StageReadKind, StageWriteKind, TexDesc256, TexId,
    ThinRasterDesc, UnifiedCmdBuf, Viewport,
};
use gpu::compute::{DpsOut, IndexSet, ProdIx, RangeIx};
use gpu::emit::StackWriter;
use gpu::emit_abi::{
    RootField, RootFieldTy, UnifiedKernelDesc, UnifiedKernelKind, emit_unified_msl,
    emit_unified_wgsl,
};
use gpu::emit_lir::{GpuBackendTarget, compile_bound_kernel_verified};
use gpu::layout::{
    BankConfig, ConflictFreeProof, CuteLayout, LayoutConstraintKind, LayoutEdgeKind, LayoutGraph,
    LayoutNode, Mode, SpaceKind, Swizzle, TvLayout, infer_tile_layouts,
};
use gpu::math::{
    abs, cos, cross, dot, exp, floor, fract, lerp, normalize, pow, reflect, saturate, sin,
    smoothstep, sqrt, to_u32, to_usize,
};
use gpu::ray::{Candidate, Hit, ProceduralAabb, Ray, RayFlags, RayQuery, Tlas, Triangle};
use gpu::schedule::{
    AxisBinding, FlattenVersion, FlattenedKernelSet, LateConfig, LoopNest, OptGoal, Schedule,
    TargetModel, VerifiedSchedule, bind_config, verify_schedule,
};
use gpu::spmd::{Uniform, Varying as SpmdVarying};
use gpu::vec::{Vec3, Vec4, vec3};
use gpu::worklist::{AddU32, WorklistStats, run_worklist};
use std::env;
use std::fs;
use std::io::Write as _;
use std::process::ExitCode;

#[track_caller]
fn must_ok<T, E: core::fmt::Debug>(r: Result<T, E>, msg: &str) -> T {
    match r {
        Ok(value) => value,
        Err(error) => panic!("{msg}: {error:?}"),
    }
}

#[track_caller]
fn must_some<T>(o: Option<T>, msg: &str) -> T {
    match o {
        Some(value) => value,
        None => panic!("{msg}"),
    }
}

const WIDTH: usize = 640;
const HEIGHT: usize = 360;
const TILE_DIM: usize = 16;
const MAX_BOUNCE_WAVES: u32 = 4;

// SceneRoot packs both dimensions into one word, and dispatch uses nonzero tiles.
const _: () = {
    assert!(WIDTH > 0 && WIDTH <= 0xffff);
    assert!(HEIGHT > 0 && HEIGHT <= 0xffff);
    assert!(TILE_DIM > 0 && TILE_DIM <= 0xffff);
};

// Coarse enclosing AABB strictly containing the icosahedron, pedestal, and all 4 spheres.
const SCENE_AABB_MIN: Vec3 = vec3(-3.2, -0.1, -2.3);
const SCENE_AABB_MAX: Vec3 = vec3(3.0, 2.5, 1.6);

const GEOM_CRYSTAL: u32 = 0;
const GEOM_PEDESTAL: u32 = 1;
const GEOM_SPHERE: u32 = 2;

/// Single-root-pointer scene payload allocated per frame via `GpuFrameAlloc` (80 bytes, zero
/// padding, 16-byte GPU virtual address alignment).
#[repr(C)]
#[derive(Copy, Clone, gpu::Pod)]
struct SceneRoot {
    camera_pos: Vec4,
    camera_fwd: Vec4,
    sun_dir: Vec4,
    desc_heap_addr: [u32; 2],
    tlas_addr: [u32; 2],
    tex_base_floor: u32,
    tex_base_gold: u32,
    tex_base_sky: u32,
    frame_dims_packed: u32,
}

#[inline]
const fn split_gpu_addr(addr: GpuAddr) -> [u32; 2] {
    let [a, b, c, d, e, f, g, h] = addr.raw().to_le_bytes();
    [u32::from_le_bytes([a, b, c, d]), u32::from_le_bytes([e, f, g, h])]
}

/// Encodes 8 `f32` procedural material parameters into a 256-bit (32-byte) `TexDesc256`.
fn encode_tex_desc(params: [f32; 8]) -> TexDesc256 {
    let mut bytes = [0u8; 32];
    for (i, val) in params.iter().enumerate() {
        bytes[i * 4..i * 4 + 4].copy_from_slice(&val.to_le_bytes());
    }
    TexDesc256::new(bytes)
}

/// Decodes 8 `f32` procedural material parameters from a 256-bit `TexDesc256`.
fn decode_tex_desc(desc: &TexDesc256) -> [f32; 8] {
    let raw = desc.as_bytes();
    let mut out = [0.0f32; 8];
    for (i, slot) in out.iter_mut().enumerate() {
        let chunk = [raw[i * 4], raw[i * 4 + 1], raw[i * 4 + 2], raw[i * 4 + 3]];
        *slot = f32::from_le_bytes(chunk);
    }
    out
}

#[derive(Copy, Clone)]
enum SphereMaterial {
    MirrorChrome,
    BrushedGold(TexId),
    IridescentCyan,
    EmissiveOrb,
}

#[derive(Copy, Clone)]
struct Sphere {
    center: Vec3,
    radius: f32,
    material: SphereMaterial,
}

#[derive(Copy, Clone)]
struct RayTask {
    pixel_idx: usize,
    origin: Vec3,
    dir: Vec3,
    throughput: Vec3,
    depth: u32,
}

impl Default for RayTask {
    fn default() -> Self {
        Self {
            pixel_idx: 0,
            origin: Vec3::splat(0.0),
            dir: vec3(0.0, 0.0, -1.0),
            throughput: Vec3::splat(1.0),
            depth: 0,
        }
    }
}

/// Summary of the Aaltonen clean-slate `gpu::abi` frame setup.
struct AbiFrameReport {
    root_addr: GpuAddr,
    root_size: usize,
    tex_floor_addr: GpuAddr,
    tex_gold_addr: GpuAddr,
    tex_sky_addr: GpuAddr,
    compute_barrier: BarrierCmd,
    color_barrier: BarrierCmd,
    pso_key_before: PipelineKey,
    pso_key_after: PipelineKey,
    cmd_count: usize,
    spawn_budget_after: u32,
    zero_budget_refused: bool,
}

/// Summary of static layout, unified CPU+GPU PL stack & multi-vendor schedule proofs.
struct VerificationReport {
    apple_proof: ConflictFreeProof,
    nvidia_proof: ConflictFreeProof,
    m4_schedule: VerifiedSchedule,
    tv_threads: u32,
    tv_vals_per_thread: u32,
    cpu_aosoa_rank: u8,
    cpu_sme_za_rank: u8,
    spmd_subgroup_sum: u32,
    exo_loops_after_split: u8,
    flatten_version: FlattenVersion,
    dps_checksum: u32,
    lir_msl_bytes: usize,
    lir_safety_cert: AirGpuSafetyCert,
}

/// Summary of emitted clean-slate MSL 2.4 & WGSL shaders.
struct ShaderEmitReport {
    compute_key: PipelineKey,
    compute_msl_bytes: usize,
    compute_wgsl_bytes: usize,
    fragment_key: PipelineKey,
    fragment_msl_bytes: usize,
    fragment_wgsl_bytes: usize,
}

// ---------------------------------------------------------------------------
// Step 1: Aaltonen Clean-Slate `gpu::abi` Frame Setup
// ---------------------------------------------------------------------------

fn setup_abi_frame(
    frame_mem: &mut [u8; 256],
    desc_heap: &mut DescriptorHeap<'_>,
    cam_pos: Vec3,
    cam_fwd: Vec3,
    sun_dir: Vec3,
) -> (AbiFrameReport, SceneRoot) {
    // Populate 32-bit bindless `TexId` entries in the pure-memory `DescriptorHeap`.
    let tex_base = TexId::new(0);
    let tex_floor = tex_base.offset(0);
    let tex_gold = tex_base.offset(1);
    let tex_sky = tex_base.offset(2);

    // TexId(0): Neon-cyber grid floor [base_rgb, line_rgb, roughness, grid_scale]
    must_ok(
        desc_heap.write(tex_floor, encode_tex_desc([0.025, 0.032, 0.058, 0.08, 0.88, 1.00, 0.14, 1.0])),
        "TexId(0) fits descriptor heap",
    );
    // TexId(1): Brushed metallic gold/amber [albedo_rgb, metallic, roughness, brush_freq, clearcoat, ior]
    must_ok(
        desc_heap.write(tex_gold, encode_tex_desc([1.00, 0.75, 0.30, 0.94, 0.16, 48.0, 0.35, 1.5])),
        "TexId(1) fits descriptor heap",
    );
    // TexId(2): Twilight gradient sky [zenith_rgb, horizon_rgb, sun_intensity, glow_power]
    must_ok(
        desc_heap.write(tex_sky, encode_tex_desc([0.025, 0.042, 0.165, 0.96, 0.35, 0.22, 1.85, 14.0])),
        "TexId(2) fits descriptor heap",
    );

    let tex_floor_addr = must_some(desc_heap.gpu_addr_of(tex_floor), "floor descriptor addr");
    let tex_gold_addr = must_some(desc_heap.gpu_addr_of(tex_gold), "gold descriptor addr");
    let tex_sky_addr = must_some(desc_heap.gpu_addr_of(tex_sky), "sky descriptor addr");

    let tlas_gpu_addr = GpuAddr::new(0x0002_0000_0000);
    let timeline_addr = GpuAddr::new(0x0003_0000_0000);

    let scene_root = SceneRoot {
        camera_pos: cam_pos.extend(42.0 * PI / 180.0),
        camera_fwd: cam_fwd.extend(f32_from_usize(WIDTH) / f32_from_usize(HEIGHT)),
        sun_dir: sun_dir.extend(1.18),
        desc_heap_addr: split_gpu_addr(desc_heap.gpu_base()),
        tlas_addr: split_gpu_addr(tlas_gpu_addr),
        tex_base_floor: tex_floor.index(),
        tex_base_gold: tex_gold.index(),
        tex_base_sky: tex_sky.index(),
        frame_dims_packed: (u32_from_usize(WIDTH) << 16) | u32_from_usize(HEIGHT),
    };

    // Bump-allocate `SceneRoot` at 16-byte GPU alignment -> single 64-bit `RootPtr`.
    let mut alloc = GpuFrameAlloc::new(frame_mem, GpuAddr::new(0x0001_0000_0000));
    let root_ptr: RootPtr<'_, SceneRoot> =
        must_ok(alloc.alloc(&scene_root), "SceneRoot fits GpuFrameAlloc");
    assert!(root_ptr.addr().is_aligned(16), "RootPtr must be 16-byte aligned");

    // Thin PSO state: verify mirroring `DynamicDrawState` keeps `PipelineKey` bit-identical.
    let raster_desc =
        ThinRasterDesc::single_color(PixelFormat::Rgba16Float, Some(DepthFormat::Depth32Float));
    let normal_raster = RasterState {
        shader_hash: 0x2040_BEEF_CAFE_0001,
        raster: raster_desc,
        depth_stencil: DepthStencilState::REVERSE_Z,
        blend: BlendState::OPAQUE,
        dynamic: DynamicDrawState {
            cull_mode: CullMode::Back,
            front_face_ccw: true,
            viewport: Viewport::new(f32_from_usize(WIDTH), f32_from_usize(HEIGHT)),
            scissor: ScissorRect::new(u32_from_usize(WIDTH), u32_from_usize(HEIGHT)),
            stencil_ref: 0,
        },
    };
    let mut mirrored_raster = normal_raster;
    mirrored_raster.dynamic.front_face_ccw = false;
    mirrored_raster.dynamic.cull_mode = CullMode::Front;
    mirrored_raster.blend = BlendState::ALPHA_OVER;
    mirrored_raster.depth_stencil = DepthStencilState::LESS_EQUAL;

    let pso_key_before = normal_raster.pipeline_key();
    let pso_key_after = mirrored_raster.pipeline_key();
    assert_eq!(
        pso_key_before, pso_key_after,
        "mirroring dynamic state must never change PipelineKey"
    );

    // Record GPU-driven frame in `UnifiedCmdBuf<16>` with auto-synthesized minimal barriers.
    let ray_pso = PipelineKey::for_compute(0x2040_C0DE_0001_51AD);
    let mut cmd: UnifiedCmdBuf<'_, 16> = UnifiedCmdBuf::for_frame(&alloc);

    // Wave 0 compute dispatch -> coherent compute->compute barrier (`HazardFlags::NONE`).
    must_ok(
        cmd.dispatch(
            ray_pso,
            root_ptr,
            [u32_from_usize(WIDTH.div_ceil(TILE_DIM)), u32_from_usize(HEIGHT.div_ceil(TILE_DIM)), 1],
        ),
        "primary ray dispatch",
    );
    cmd.hazards_mut().record_write(StageFlags::COMPUTE, StageWriteKind::ComputeBuffer);

    let compute_barrier = must_some(
        must_ok(
            cmd.auto_barrier(StageFlags::COMPUTE, StageReadKind::ComputeBuffer),
            "compute auto_barrier",
        ),
        "compute->compute barrier synthesized",
    );
    assert_eq!(
        compute_barrier.hazards,
        HazardFlags::NONE,
        "coherent LLC requires zero cache flush"
    );

    // Bounded dynamic wave spawn + anti-TDR zero-budget check.
    let spawn_budget_after =
        must_ok(cmd.spawn_wave(ray_pso, root_ptr, 3), "bounded spawn_wave succeeds");
    let zero_budget_refused =
        cmd.spawn_wave(ray_pso, root_ptr, 0) == Err(CmdError::WaveBudgetExhausted);
    assert!(zero_budget_refused, "spawn_wave(budget=0) must be refused to prevent GPU TDR");

    // Pointer-based `TimelineSignal` split barrier overlapping compute and raster work.
    must_ok(cmd.signal_after(StageFlags::COMPUTE, timeline_addr, 1), "timeline signal");
    must_ok(cmd.wait_before(StageFlags::FRAGMENT, timeline_addr, 1), "timeline wait");

    // Dynamic draw states + meshlet kick (normal + mirrored draw sharing exact same PSO key).
    must_ok(cmd.set_dynamic_state(normal_raster.dynamic), "set normal dynamic state");
    must_ok(cmd.set_depth_stencil(normal_raster.depth_stencil), "set depth stencil");
    must_ok(cmd.set_blend_state(normal_raster.blend), "set blend state");
    must_ok(cmd.kick_meshlets(pso_key_before, root_ptr, 16, 126), "kick meshlets");
    must_ok(cmd.set_dynamic_state(mirrored_raster.dynamic), "set mirrored dynamic state");

    // Render pass color write -> fragment read (`COLOR_OUT -> FRAGMENT`, `HazardFlags::COLOR_CACHE`).
    cmd.hazards_mut().record_write(StageFlags::COLOR_OUT, StageWriteKind::ColorTarget);
    let color_barrier = must_some(
        must_ok(
            cmd.auto_barrier(StageFlags::FRAGMENT, StageReadKind::ColorTarget),
            "color auto_barrier",
        ),
        "color->fragment barrier synthesized",
    );
    assert_eq!(color_barrier.hazards, HazardFlags::COLOR_CACHE);

    let report = AbiFrameReport {
        root_addr: root_ptr.addr(),
        root_size: core::mem::size_of::<SceneRoot>(),
        tex_floor_addr,
        tex_gold_addr,
        tex_sky_addr,
        compute_barrier,
        color_barrier,
        pso_key_before,
        pso_key_after,
        cmd_count: cmd.len(),
        spawn_budget_after,
        zero_budget_refused,
    };

    (report, scene_root)
}

// ---------------------------------------------------------------------------
// Step 2: Static Layout & Multi-Vendor Schedule Verification
// ---------------------------------------------------------------------------

fn verify_layouts_and_schedule() -> VerificationReport {
    let swizzle = Swizzle::xor(5, 0, 5);
    let tile_layout = CuteLayout::row_major(32, 32).with_swizzle(swizzle);

    let apple_proof =
        must_ok(tile_layout.check_bank_conflicts(4, BankConfig::APPLE_32), "Apple M4 conflict-free");
    let nvidia_proof =
        must_ok(tile_layout.check_bank_conflicts(4, BankConfig::NVIDIA_32), "NVIDIA conflict-free");

    let tile_schedule = Schedule {
        tile_m: 32,
        tile_n: 32,
        tile_k: 32,
        elem_bytes: 4,
        pipeline_stages: 2,
        async_copy: false,
        producer_warpgroups: 0,
        consumer_warpgroups: 2,
        vector_width: 4,
        swizzle,
        goal: OptGoal::MaxThroughput,
    };
    let m4_schedule = must_ok(
        verify_schedule(tile_schedule, &TargetModel::APPLE_M4),
        "schedule valid for Apple M4",
    );

    // CuTe hierarchical logical_divide + Thread-Value partition.
    let tile_a_cute = m4_schedule.tile_a_layout();
    let tiler = must_ok(CuteLayout::new(&[Mode::new(8, 1), Mode::new(8, 32)]), "8x8 CuTe tiler");
    let (cute_tile, cute_rest) =
        must_ok(CuteLayout::row_major(32, 32).logical_divide(&tiler), "CuTe logical_divide");
    assert_eq!(cute_tile.size() * cute_rest.size(), 32 * 32);
    let tv_layout: TvLayout = must_ok(m4_schedule.tv_layout(), "TV layout");
    assert_eq!(tv_layout.num_threads() * tv_layout.vals_per_thread(), 32 * 32);

    // TileLang 3-stage layout inference for BOTH Apple GPU and CPU NEON/SME targets.
    let m4_inferred = must_ok(
        m4_schedule.infer_tile_graph(&TargetModel::APPLE_M4),
        "Apple M4 TileLang layout inference",
    );
    assert!(m4_inferred.layout(0).is_some());
    let mut cpu_graph = LayoutGraph::new();
    let cpu_a = must_ok(
        cpu_graph.add_node(LayoutNode {
            rows: 32,
            cols: 32,
            elem_bytes: 4,
            space: SpaceKind::Shared,
            constraint: LayoutConstraintKind::Free,
        }),
        "cpu_a node",
    );
    let cpu_za = must_ok(
        cpu_graph.add_node(LayoutNode {
            rows: 32,
            cols: 32,
            elem_bytes: 4,
            space: SpaceKind::TensorMem,
            constraint: LayoutConstraintKind::Free,
        }),
        "cpu_za node",
    );
    must_ok(cpu_graph.add_edge(cpu_a, cpu_za, LayoutEdgeKind::MatMulA), "cpu edge");
    let cpu_inferred = must_ok(
        infer_tile_layouts(&cpu_graph, &TargetModel::CPU_NEON_SME),
        "CPU NEON/SME layout inference",
    );
    let cpu_aosoa_rank = must_some(cpu_inferred.layout(cpu_a), "CPU AoSoA layout").rank;
    let cpu_sme_za_rank = must_some(cpu_inferred.layout(cpu_za), "CPU SME2 ZA layout").rank;

    // SPMD Uniform / Varying collective re-uniformization.
    let u_tile = Uniform::new(u32_from_usize(TILE_DIM));
    let varying_lanes = [
        SpmdVarying::new(AddU32(u_tile.into_inner())),
        SpmdVarying::new(AddU32(u_tile.into_inner())),
    ];
    let spmd_subgroup_sum = SpmdVarying::subgroup_reduce_lanes(&varying_lanes).into_inner().0;
    assert_eq!(spmd_subgroup_sum, u32_from_usize(TILE_DIM) * 2);

    // Exo 2 LoopNest rewrites (`split`, `stage_mem`, `bind`) + Helion `bind_config`.
    let mut nest = must_ok(LoopNest::matmul_canonical(64, 64, 32), "canonical GEMM LoopNest");
    let m_cur = must_some(nest.cursor_by_name("m"), "m loop");
    let (m_out, m_in) = must_ok(nest.split(m_cur, 32, "m_blk", "m_thr"), "Exo split m");
    must_ok(nest.bind(m_out, AxisBinding::GridX), "bind GridX");
    must_ok(nest.bind(m_in, AxisBinding::BlockX), "bind BlockX");
    must_ok(
        nest.stage_mem("tile_a", SpaceKind::Shared, tile_a_cute, 4, 2, &TargetModel::APPLE_M4),
        "Exo stage_mem tile_a",
    );
    let bound = must_ok(
        bind_config(&nest, LateConfig::from_schedule(tile_schedule), &TargetModel::APPLE_M4),
        "Helion bind_config",
    );

    // Futhark incremental flattening selection.
    let flat_set = must_ok(
        FlattenedKernelSet::build(2048, 4096, 4, &TargetModel::APPLE_M4),
        "Futhark FlattenedKernelSet",
    );
    let flatten_version =
        must_ok(flat_set.select_version(16, 256, &TargetModel::APPLE_M4), "Futhark select_version");
    assert_eq!(flatten_version, FlattenVersion::IntraGroupShared);

    // Dex typed IndexSet + write-once Destination-Passing Style (`DpsOut`).
    type TileIx = ProdIx<RangeIx<4>, RangeIx<4>>;
    let mut tile_weights = [0u32; TileIx::LEN];
    let dps = must_some(DpsOut::<TileIx, u32>::new(&mut tile_weights), "DpsOut");
    let sealed = gpu::cpu::dispatch_indexed(dps, |ix| {
        u32_from_usize(ix.first().get() * 4 + ix.second().get())
    });
    let dps_checksum: u32 = sealed.iter().copied().sum();
    assert_eq!(dps_checksum, 120);

    // Real `BoundKernel -> AirGpuModule -> blaze_gpu_emit -> MSL 4.1 + AirGpuSafetyCert`.
    let inline = Inline::<262_144>::new();
    let erased = Erased::new(&inline);
    let (lir_msl_bytes, lir_safety_cert) = with alloc = erased.handle() {
        let compiled = must_ok(
            compile_bound_kernel_verified(
                &bound,
                "poc_2040_tiled_gemm",
                GpuBackendTarget::Msl41,
            ),
            "compile_bound_kernel_verified MSL 4.1",
        );
        let msl_src = must_some(compiled.msl_str(), "MSL 4.1 emitted");
        assert!(msl_src.contains("poc_2040_tiled_gemm"));
        assert!(msl_src.contains("threadgroup_barrier("));
        let bytes = msl_src.len();
        let cert = compiled.safety_cert;
        compiled.free();
        (bytes, cert)
    };
    assert!(lir_safety_cert.uniform_barriers >= 1);

    VerificationReport {
        apple_proof,
        nvidia_proof,
        m4_schedule,
        tv_threads: tv_layout.num_threads(),
        tv_vals_per_thread: tv_layout.vals_per_thread(),
        cpu_aosoa_rank,
        cpu_sme_za_rank,
        spmd_subgroup_sum,
        exo_loops_after_split: nest.num_loops,
        flatten_version,
        dps_checksum,
        lir_msl_bytes,
        lir_safety_cert,
    }
}

// ---------------------------------------------------------------------------
// Step 3: Scene Geometry (Crystal Icosahedron + Pedestal + 4 PBR Spheres)
// ---------------------------------------------------------------------------

fn rotate_yx(v: Vec3, yaw: f32, pitch: f32) -> Vec3 {
    let (sy, cy) = (sin(yaw), cos(yaw));
    let x1 = v.x * cy + v.z * sy;
    let z1 = -v.x * sy + v.z * cy;
    let (sp, cp) = (sin(pitch), cos(pitch));
    let y2 = v.y * cp - z1 * sp;
    let z2 = v.y * sp + z1 * cp;
    vec3(x1, y2, z2)
}

fn make_outward_triangle(
    v0: Vec3,
    mut v1: Vec3,
    mut v2: Vec3,
    interior_ref: Vec3,
    geom_idx: u32,
    prim_idx: u32,
) -> Triangle {
    let centroid = (v0 + v1 + v2) * (1.0 / 3.0);
    let n = cross(v1 - v0, v2 - v0);
    if dot(n, centroid - interior_ref) < 0.0 {
        core::mem::swap(&mut v1, &mut v2);
    }
    Triangle::new(v0, v1, v2).with_geometry(geom_idx, prim_idx)
}

/// Builds the 20-triangle floating faceted crystal icosahedron + 18-triangle beveled hexagonal
/// pedestal (38 triangles total) for `HostTlas`.
fn build_scene_mesh() -> ([Triangle; 38], [Vec3; 38]) {
    let phi = 0.5 * (1.0 + sqrt(5.0));
    let raw_verts: [Vec3; 12] = [
        vec3(-1.0, phi, 0.0),
        vec3(1.0, phi, 0.0),
        vec3(-1.0, -phi, 0.0),
        vec3(1.0, -phi, 0.0),
        vec3(0.0, -1.0, phi),
        vec3(0.0, 1.0, phi),
        vec3(0.0, -1.0, -phi),
        vec3(0.0, 1.0, -phi),
        vec3(phi, 0.0, -1.0),
        vec3(phi, 0.0, 1.0),
        vec3(-phi, 0.0, -1.0),
        vec3(-phi, 0.0, 1.0),
    ];

    let ico_center = vec3(0.0, 1.38, 0.0);
    let ico_radius = 0.78;
    let mut ico_verts = [Vec3::splat(0.0); 12];
    for (dst, &v) in ico_verts.iter_mut().zip(raw_verts.iter()) {
        let unit = normalize(v);
        *dst = ico_center + rotate_yx(unit, 0.46, 0.28) * ico_radius;
    }

    const ICO_FACES: [[usize; 3]; 20] = [
        [0, 11, 5],
        [0, 5, 1],
        [0, 1, 7],
        [0, 7, 10],
        [0, 10, 11],
        [1, 5, 9],
        [5, 11, 4],
        [11, 10, 2],
        [10, 7, 6],
        [7, 1, 8],
        [3, 9, 4],
        [3, 4, 2],
        [3, 2, 6],
        [3, 6, 8],
        [3, 8, 9],
        [4, 9, 5],
        [2, 4, 11],
        [6, 2, 10],
        [8, 6, 7],
        [9, 8, 1],
    ];

    let mut tris = [Triangle::new(Vec3::splat(0.0), Vec3::splat(0.0), Vec3::splat(0.0)); 38];
    let mut normals = [vec3(0.0, 1.0, 0.0); 38];

    let mut idx = 0usize;
    for (f_idx, &[a, b, c]) in ICO_FACES.iter().enumerate() {
        let tri = make_outward_triangle(
            ico_verts[a],
            ico_verts[b],
            ico_verts[c],
            ico_center,
            GEOM_CRYSTAL,
            u32_from_usize(f_idx),
        );
        normals[idx] = normalize(cross(tri.v1 - tri.v0, tri.v2 - tri.v0));
        tris[idx] = tri;
        idx += 1;
    }

    // Tapered hexagonal obsidian/titanium pedestal resting on y = 0.0..0.42.
    let ped_ref = vec3(0.0, 0.21, 0.0);
    let top_center = vec3(0.0, 0.42, 0.0);
    let mut bot_ring = [Vec3::splat(0.0); 6];
    let mut top_ring = [Vec3::splat(0.0); 6];
    for (i, (bot, top)) in bot_ring.iter_mut().zip(top_ring.iter_mut()).enumerate() {
        let angle = f32_from_usize(i) * (PI / 3.0) + (PI / 6.0);
        let (ca, sa) = (cos(angle), sin(angle));
        *bot = vec3(ca * 1.08, 0.0, sa * 1.08);
        *top = vec3(ca * 0.86, 0.42, sa * 0.86);
    }

    for i in 0..6 {
        let next = (i + 1) % 6;
        // Top cap triangle
        let t_top = make_outward_triangle(
            top_center,
            top_ring[next],
            top_ring[i],
            ped_ref,
            GEOM_PEDESTAL,
            u32_from_usize(idx),
        );
        normals[idx] = normalize(cross(t_top.v1 - t_top.v0, t_top.v2 - t_top.v0));
        tris[idx] = t_top;
        idx += 1;

        // Side beveled quad -> 2 triangles
        let t_s0 = make_outward_triangle(
            bot_ring[i],
            top_ring[i],
            top_ring[next],
            ped_ref,
            GEOM_PEDESTAL,
            u32_from_usize(idx),
        );
        normals[idx] = normalize(cross(t_s0.v1 - t_s0.v0, t_s0.v2 - t_s0.v0));
        tris[idx] = t_s0;
        idx += 1;

        let t_s1 = make_outward_triangle(
            bot_ring[i],
            top_ring[next],
            bot_ring[next],
            ped_ref,
            GEOM_PEDESTAL,
            u32_from_usize(idx),
        );
        normals[idx] = normalize(cross(t_s1.v1 - t_s1.v0, t_s1.v2 - t_s1.v0));
        tris[idx] = t_s1;
        idx += 1;
    }

    (tris, normals)
}

fn build_spheres(tex_gold: TexId) -> ([Sphere; 4], [ProceduralAabb; 4]) {
    let spheres = [
        // 0: Mirror chrome sphere (left foreground)
        Sphere {
            center: vec3(-2.20, 0.86, 0.55),
            radius: 0.86,
            material: SphereMaterial::MirrorChrome,
        },
        // 1: Brushed metallic gold/amber sphere (right foreground, bindless TexId(1))
        Sphere {
            center: vec3(2.05, 0.80, 0.45),
            radius: 0.80,
            material: SphereMaterial::BrushedGold(tex_gold),
        },
        // 2: Iridescent cyan glass/coated-metal sphere (midground back-left)
        Sphere {
            center: vec3(-1.22, 0.62, -1.55),
            radius: 0.62,
            material: SphereMaterial::IridescentCyan,
        },
        // 3: Glowing rim accent orb (floating back-right)
        Sphere {
            center: vec3(1.25, 1.95, -1.25),
            radius: 0.34,
            material: SphereMaterial::EmissiveOrb,
        },
    ];

    let mut aabbs = [ProceduralAabb::new(Vec3::splat(0.0), Vec3::splat(0.0)); 4];
    for (i, (slot, s)) in aabbs.iter_mut().zip(spheres.iter()).enumerate() {
        let r = Vec3::splat(s.radius);
        *slot =
            ProceduralAabb::new(s.center - r, s.center + r).with_geometry(GEOM_SPHERE, u32_from_usize(i));
    }
    (spheres, aabbs)
}

#[inline]
fn ray_hits_aabb(origin: Vec3, dir: Vec3, tmin: f32, tmax: f32, bmin: Vec3, bmax: Vec3) -> bool {
    let mut lo = tmin;
    let mut hi = tmax;
    let axes = [
        (origin.x, dir.x, bmin.x, bmax.x),
        (origin.y, dir.y, bmin.y, bmax.y),
        (origin.z, dir.z, bmin.z, bmax.z),
    ];
    for (o, d, mn, mx) in axes {
        if abs(d) < 1e-12 {
            if !(mn..=mx).contains(&o) {
                return false;
            }
        } else {
            let inv = 1.0 / d;
            let mut t0 = (mn - o) * inv;
            let mut t1 = (mx - o) * inv;
            if t0 > t1 {
                core::mem::swap(&mut t0, &mut t1);
            }
            if t0 > lo {
                lo = t0;
            }
            if t1 < hi {
                hi = t1;
            }
            if lo > hi {
                return false;
            }
        }
    }
    true
}

#[inline]
fn intersect_sphere(origin: Vec3, dir: Vec3, tmin: f32, tmax: f32, sphere: &Sphere) -> Option<f32> {
    let oc = origin - sphere.center;
    let b = dot(oc, dir);
    let c = dot(oc, oc) - sphere.radius * sphere.radius;
    let disc = b * b - c;
    if disc < 0.0 {
        return None;
    }
    let s = sqrt(disc);
    let t0 = -b - s;
    if (tmin..=tmax).contains(&t0) {
        return Some(t0);
    }
    let t1 = -b + s;
    if (tmin..=tmax).contains(&t1) {
        return Some(t1);
    }
    None
}

/// Traces a ray against the unified `HostTlas` (icosahedron + pedestal triangles and procedural
/// sphere AABBs) via `gpu::ray::RayQuery`.
fn trace_tlas_unified(tlas: &Tlas, spheres: &[Sphere; 4], ray: Ray) -> Option<Hit> {
    if !ray_hits_aabb(ray.origin, ray.dir, ray.tmin, ray.tmax, SCENE_AABB_MIN, SCENE_AABB_MAX) {
        return None;
    }
    let mut q = RayQuery::with_mask(tlas, ray, RayFlags::FORCE_OPAQUE, 0xFF);
    while let Some(cand) = q.proceed() {
        if let Candidate::Procedural { primitive_index, tmin, tmax, .. } = cand {
            if let Some(t) = spheres
                .get(to_usize(primitive_index))
                .and_then(|sphere| intersect_sphere(ray.origin, ray.dir, tmin, tmax, sphere))
            {
                q.commit_at(t);
            }
        }
    }
    q.committed()
}

/// Shadow visibility query through `gpu::ray::RayQuery` (`TERMINATE_ON_FIRST_HIT`), optionally
/// skipping the emissive accent orb (`ignore_sphere_idx`).
fn scene_occluded(
    tlas: &Tlas,
    spheres: &[Sphere; 4],
    ray: Ray,
    ignore_sphere_idx: Option<u32>,
) -> bool {
    if !ray_hits_aabb(ray.origin, ray.dir, ray.tmin, ray.tmax, SCENE_AABB_MIN, SCENE_AABB_MAX) {
        return false;
    }
    let flags = RayFlags::FORCE_OPAQUE | RayFlags::TERMINATE_ON_FIRST_HIT;
    let mut q = RayQuery::with_mask(tlas, ray, flags, 0xFF);
    while let Some(cand) = q.proceed() {
        if let Candidate::Procedural { primitive_index, tmin, tmax, .. } = cand {
            if let Some(t) = spheres
                .get(to_usize(primitive_index))
                .filter(|_| ignore_sphere_idx != Some(primitive_index))
                .and_then(|sphere| intersect_sphere(ray.origin, ray.dir, tmin, tmax, sphere))
            {
                q.commit_at(t);
            }
        }
    }
    q.committed().is_some()
}

// ---------------------------------------------------------------------------
// Step 3 (cont.): Procedural Materials, PBR Shading & ACES Filmic Tonemapping
// ---------------------------------------------------------------------------

#[inline]
fn schlick_fresnel(cos_theta: f32, f0: Vec3) -> Vec3 {
    let one_minus = saturate(1.0 - cos_theta);
    let p5 = one_minus * one_minus * one_minus * one_minus * one_minus;
    f0 + (Vec3::splat(1.0) - f0) * p5
}

/// Procedural twilight sunset-to-indigo sky dome driven by bindless `TexId(2)` parameters.
fn eval_sky(dir: Vec3, sky_params: &[f32; 8], sun_dir: Vec3) -> Vec3 {
    let zenith = vec3(sky_params[0], sky_params[1], sky_params[2]);
    let horizon = vec3(sky_params[3], sky_params[4], sky_params[5]);
    let sun_intensity = sky_params[6];
    let glow_power = sky_params[7];

    let elev = saturate(dir.y);
    let mid_sky = vec3(0.16, 0.11, 0.36);

    // Three-stop twilight atmospheric gradient: warm amber horizon -> violet dusk -> indigo zenith.
    let horizon_band = smoothstep(0.0, 0.24, elev);
    let upper_band = smoothstep(0.18, 0.85, elev);
    let mut col = lerp(horizon, mid_sky, horizon_band);
    col = lerp(col, zenith, upper_band);

    // Subtle sunset horizon band glow biased toward the sun azimuth.
    let sun_dot = saturate(dot(dir, sun_dir));
    let warm_glow = pow(sun_dot, glow_power);
    let tight_corona = pow(sun_dot, 196.0);
    let sun_disc = smoothstep(0.9982, 0.9993, sun_dot);

    col += vec3(0.95, 0.34, 0.18) * (warm_glow * 0.72 * sun_intensity);
    col += vec3(1.00, 0.68, 0.34) * (tight_corona * 1.45 * sun_intensity);
    col += vec3(4.2, 3.1, 1.9) * sun_disc;

    // Subtle procedural zenith twilight stars (purely deterministic hash).
    if elev > 0.28 {
        let sx = floor(dir.x * 110.0);
        let sy = floor(dir.y * 110.0);
        let sz = floor(dir.z * 110.0);
        let h = fract(sin(sx * 12.9898 + sy * 78.233 + sz * 37.719) * 43_758.547);
        if h > 0.9965 {
            let twinkle = smoothstep(0.28, 0.75, elev) * ((h - 0.9965) / 0.0035);
            col += vec3(0.65, 0.80, 1.0) * (twinkle * 0.95);
        }
    }

    col
}

/// Analytic soft contact ambient occlusion from all scene spheres and the central pedestal.
fn eval_contact_ao(p: Vec3, n: Vec3, spheres: &[Sphere; 4], skip_sphere: Option<usize>) -> f32 {
    let mut ao = 1.0f32;
    for (i, s) in spheres.iter().enumerate() {
        if skip_sphere == Some(i) || matches!(s.material, SphereMaterial::EmissiveOrb) {
            continue;
        }
        let d_vec = s.center - p;
        let d2 = dot(d_vec, d_vec);
        let r2 = s.radius * s.radius;
        if d2 > r2 * 1.0005 {
            let d = sqrt(d2);
            let cos_t = saturate(dot(n, d_vec * (1.0 / d)));
            let solid = saturate((r2 / d2) * cos_t * 0.92);
            ao *= 1.0 - solid;
        }
    }
    // Soft ambient shadow beneath the floating crystal + hexagonal pedestal base.
    let ped_d = vec3(0.0, 0.52, 0.0) - p;
    let ped_d2 = dot(ped_d, ped_d);
    if p.y < 0.05 && ped_d2 > 0.64 {
        let d = sqrt(ped_d2);
        let cos_t = saturate(dot(n, ped_d * (1.0 / d)));
        ao *= 1.0 - saturate((0.72 / ped_d2) * cos_t * 0.82);
    }
    ao.clamp(0.16, 1.0)
}

/// Evaluates physically based direct lighting (sun key + glowing orb point light + cyan rim fill +
/// hemisphere twilight ambient with soft contact AO).
fn eval_direct_pbr(
    hit_pos: Vec3,
    n: Vec3,
    view_dir: Vec3,
    albedo: Vec3,
    metallic: f32,
    roughness: f32,
    sun_dir: Vec3,
    tlas: &Tlas,
    spheres: &[Sphere; 4],
    skip_ao_sphere: Option<usize>,
) -> Vec3 {
    let f0 = lerp(vec3(0.04, 0.04, 0.04), albedo, metallic);
    let shininess = lerp(220.0, 14.0, roughness * roughness);
    let spec_norm = (shininess + 8.0) / (8.0 * PI);
    let shadow_origin = hit_pos + n * 2.0e-3;

    let mut radiance = Vec3::splat(0.0);

    // 1. Golden sunset directional sun key with hardware-style `RayQuery` shadow ray.
    let ndotl_sun = dot(n, sun_dir);
    if ndotl_sun > 0.0 {
        let shadow_ray = Ray { origin: shadow_origin, dir: sun_dir, tmin: 1e-3, tmax: 45.0 };
        let vis = if scene_occluded(tlas, spheres, shadow_ray, None) { 0.0 } else { 1.0 };
        if vis > 0.0 {
            let h = normalize(sun_dir + view_dir);
            let ndoth = saturate(dot(n, h));
            let hdotv = saturate(dot(h, view_dir));
            let fresnel = schlick_fresnel(hdotv, f0);
            let kd = (Vec3::splat(1.0) - fresnel) * (1.0 - metallic);
            let diff = albedo * kd * (1.0 / PI);
            let spec = fresnel * (pow(ndoth, shininess) * spec_norm);
            let sun_col = vec3(3.6, 1.95, 1.10);
            radiance += (diff + spec) * sun_col * (ndotl_sun * vis);
        }
    }

    // 2. Glowing coral-amber accent orb point light (sphere 3).
    let orb_vec = spheres[3].center - hit_pos;
    let orb_dist2 = dot(orb_vec, orb_vec);
    let orb_dist = sqrt(orb_dist2);
    if orb_dist > spheres[3].radius + 1e-3 {
        let orb_dir = orb_vec * (1.0 / orb_dist);
        let ndotl_orb = dot(n, orb_dir);
        if ndotl_orb > 0.0 {
            let shadow_ray = Ray {
                origin: shadow_origin,
                dir: orb_dir,
                tmin: 1e-3,
                tmax: (orb_dist - spheres[3].radius - 2e-3).max(1e-3),
            };
            let vis = if scene_occluded(tlas, spheres, shadow_ray, Some(3)) { 0.0 } else { 1.0 };
            if vis > 0.0 {
                let atten = 1.0 / (1.0 + 0.18 * orb_dist2);
                let h = normalize(orb_dir + view_dir);
                let ndoth = saturate(dot(n, h));
                let hdotv = saturate(dot(h, view_dir));
                let fresnel = schlick_fresnel(hdotv, f0);
                let kd = (Vec3::splat(1.0) - fresnel) * (1.0 - metallic);
                let diff = albedo * kd * (1.0 / PI);
                let spec = fresnel * (pow(ndoth, shininess * 0.85) * spec_norm);
                let orb_col = vec3(5.2, 1.75, 0.72);
                radiance += (diff + spec) * orb_col * (ndotl_orb * atten * vis);
            }
        }
    }

    // 3. Soft front-right twilight sky fill + cool cyan rim accent for crisp 3D form separation.
    let fill_dir = normalize(vec3(0.68, 0.52, 0.52));
    let ndotl_fill = saturate(dot(n, fill_dir));
    if ndotl_fill > 0.0 {
        let h = normalize(fill_dir + view_dir);
        let ndoth = saturate(dot(n, h));
        let fresnel = schlick_fresnel(saturate(dot(h, view_dir)), f0);
        let kd = (Vec3::splat(1.0) - fresnel) * (1.0 - metallic);
        let diff = albedo * kd * (1.0 / PI);
        let spec = fresnel * (pow(ndoth, shininess * 0.6) * spec_norm * 0.45);
        radiance += (diff + spec) * vec3(0.45, 0.78, 1.25) * ndotl_fill;
    }

    // 4. Hemisphere twilight ambient modulated by analytic soft contact AO.
    let ao = eval_contact_ao(hit_pos, n, spheres, skip_ao_sphere);
    let hemi_t = saturate(n.y * 0.5 + 0.5);
    let ambient_col = lerp(vec3(0.05, 0.08, 0.14), vec3(0.18, 0.15, 0.34), hemi_t);
    radiance += albedo * ambient_col * ((1.0 - metallic * 0.85) * ao);

    radiance
}

/// Procedural bindless-indexed (`TexId(0)`) anti-aliased perspective cyber-grid floor.
fn eval_floor_material(p: Vec3, t: f32, floor_params: &[f32; 8]) -> (Vec3, Vec3, f32, f32) {
    let base_col = vec3(floor_params[0], floor_params[1], floor_params[2]);
    let grid_col = vec3(floor_params[3], floor_params[4], floor_params[5]);
    let roughness = floor_params[6];
    let scale = floor_params[7];

    // Distance-adaptive filter width prevents horizon moire aliasing.
    let fw = saturate(t * 0.0042) + 0.011;
    let gx = abs(fract(p.x * scale + 0.5) - 0.5);
    let gz = abs(fract(p.z * scale + 0.5) - 0.5);
    let major =
        (1.0 - smoothstep(0.013, 0.013 + fw, gx)).max(1.0 - smoothstep(0.013, 0.013 + fw, gz));

    let mx = abs(fract(p.x * scale * 4.0 + 0.5) - 0.5);
    let mz = abs(fract(p.z * scale * 4.0 + 0.5) - 0.5);
    let minor_raw = (1.0 - smoothstep(0.022, 0.022 + fw * 3.5, mx))
        .max(1.0 - smoothstep(0.022, 0.022 + fw * 3.5, mz));
    let minor = minor_raw * exp(-t * 0.14);

    // Subtle warm-magenta accent along major axes + cyan halo ring around the central pedestal.
    let r = sqrt(p.x * p.x + p.z * p.z);
    let ring_d = r - 1.38;
    let pedestal_ring = exp(-(ring_d * ring_d) * 75.0);
    let fade = exp(-t * 0.052);

    // Subtle checker micro-contrast in dark obsidian floor tiles.
    // Saturate the magnitude at the signed endpoint. Two's complement
    // negation leaves the parity bit unchanged.
    let parity = |x: f32| {
        let cell = floor(x * scale);
        let limit = if cell.is_sign_negative() { i32::MIN } else { i32::MAX };
        to_u32(abs(cell)).min(limit.unsigned_abs()) & 1
    };
    let checker = if parity(p.x) == parity(p.z) { 1.0 } else { 0.72 };
    let albedo = base_col * checker;

    let accent_mix = saturate(abs(p.z) * 0.06);
    let line_tint = lerp(grid_col, vec3(0.88, 0.24, 0.78), accent_mix);
    let mut emissive = line_tint * ((major * 0.85 + minor * 0.20) * fade);
    emissive += vec3(0.18, 0.92, 1.00) * (pedestal_ring * 1.15);

    (albedo, emissive, roughness, fade)
}

#[inline]
fn aces_tonemap_channel(x: f32) -> f32 {
    saturate((x * (2.51 * x + 0.03)) / (x * (2.43 * x + 0.59) + 0.14))
}

#[inline]
fn linear_to_srgb_u8(c: f32) -> u8 {
    let clamped = saturate(c);
    let gamma = pow(clamped, 1.0 / 2.2);
    let channel = to_u32((gamma * 255.0 + 0.5).clamp(0.0, 255.0));
    must_ok(u8::try_from(channel), "clamped sRGB channel fits one byte")
}

/// Renders the 640×360 scene wave-by-wave using persistent `gpu::worklist::run_worklist` over
/// 16×16 screen tiles, returning the RGB24 framebuffer and aggregated `WorklistStats`.
fn render_scene(
    scene_root: &SceneRoot,
    desc_heap: &DescriptorHeap<'_>,
    tlas: &Tlas,
    tri_normals: &[Vec3; 38],
    spheres: &[Sphere; 4],
) -> (Vec<u8>, WorklistStats) {
    assert_eq!(scene_root.desc_heap_addr, split_gpu_addr(desc_heap.gpu_base()));
    assert_ne!(scene_root.tlas_addr, [0, 0]);
    let frame_w = to_usize(scene_root.frame_dims_packed >> 16);
    let frame_h = to_usize(scene_root.frame_dims_packed & 0xFFFF);
    assert_eq!((frame_w, frame_h), (WIDTH, HEIGHT));

    let floor_params = decode_tex_desc(
        must_some(desc_heap.read(TexId::new(scene_root.tex_base_floor)), "TexId(0) present"),
    );
    let sky_params = decode_tex_desc(
        must_some(desc_heap.read(TexId::new(scene_root.tex_base_sky)), "TexId(2) present"),
    );

    let cam_pos = scene_root.camera_pos.xyz();
    let cam_fwd = normalize(scene_root.camera_fwd.xyz());
    let cam_right = normalize(cross(cam_fwd, vec3(0.0, 1.0, 0.0)));
    let cam_up = cross(cam_right, cam_fwd);
    let tan_half_fov = sin(scene_root.camera_pos.w * 0.5) / cos(scene_root.camera_pos.w * 0.5);
    let aspect = scene_root.camera_fwd.w;
    let sun_dir = normalize(scene_root.sun_dir.xyz());
    let exposure = scene_root.sun_dir.w;

    // Exercise `Tlas::trace` directly on a center crystal probe ray (in addition to unified `RayQuery`).
    let center_probe =
        tlas.trace(Ray { origin: cam_pos, dir: cam_fwd, tmin: 1e-3, tmax: 100.0 }, 0xFF);
    assert!(center_probe.is_some(), "center camera ray hits the crystal/pedestal HostTlas mesh");

    let mut hdr_fb = vec![Vec3::splat(0.0); WIDTH * HEIGHT];
    let mut total_stats = WorklistStats::default();

    let tiles_x = WIDTH.div_ceil(TILE_DIM);
    let tiles_y = HEIGHT.div_ceil(TILE_DIM);

    for ty in 0..tiles_y {
        let y0 = ty * TILE_DIM;
        let y1 = (y0 + TILE_DIM).min(HEIGHT);
        for tx in 0..tiles_x {
            let x0 = tx * TILE_DIM;
            let x1 = (x0 + TILE_DIM).min(WIDTH);

            let mut initial = [RayTask::default(); TILE_DIM * TILE_DIM];
            let mut count = 0usize;
            for py in y0..y1 {
                let ndc_y = 1.0 - 2.0 * ((f32_from_usize(py) + 0.5) / f32_from_usize(HEIGHT));
                for px in x0..x1 {
                    let ndc_x = 2.0 * ((f32_from_usize(px) + 0.5) / f32_from_usize(WIDTH)) - 1.0;
                    let dir = normalize(
                        cam_fwd
                            + cam_right * (ndc_x * aspect * tan_half_fov)
                            + cam_up * (ndc_y * tan_half_fov),
                    );
                    initial[count] = RayTask {
                        pixel_idx: py * WIDTH + px,
                        origin: cam_pos,
                        dir,
                        throughput: Vec3::splat(1.0),
                        depth: 0,
                    };
                    count += 1;
                }
            }

            let tile_stats = run_worklist::<RayTask, 512, _>(
                &initial[..count],
                MAX_BOUNCE_WAVES,
                |task, spawn| {
                    let ray = Ray { origin: task.origin, dir: task.dir, tmin: 1e-3, tmax: 90.0 };
                    let tlas_hit = trace_tlas_unified(tlas, spheres, ray);
                    let mut closest_t = tlas_hit.map_or(90.0f32, |h| h.t);

                    // Infinite floor plane y = 0.0
                    let mut hit_floor = false;
                    if abs(task.dir.y) > 1e-6 {
                        let t_fl = -task.origin.y / task.dir.y;
                        if t_fl > 1e-3 && t_fl < closest_t {
                            closest_t = t_fl;
                            hit_floor = true;
                        }
                    }

                    let px_slot = &mut hdr_fb[task.pixel_idx];

                    if hit_floor {
                        let p = task.origin + task.dir * closest_t;
                        let n = vec3(0.0, 1.0, 0.0);
                        let view_dir = -task.dir;
                        let (albedo, emissive, roughness, grid_fade) =
                            eval_floor_material(p, closest_t, &floor_params);
                        let direct = eval_direct_pbr(
                            p, n, view_dir, albedo, 0.15, roughness, sun_dir, tlas, spheres, None,
                        );
                        let fog = exp(-closest_t * 0.026);
                        let horizon_sky = eval_sky(
                            normalize(vec3(task.dir.x, 0.015, task.dir.z)),
                            &sky_params,
                            sun_dir,
                        );
                        let shaded = lerp(horizon_sky, direct + emissive, fog);
                        *px_slot += task.throughput * shaded;

                        // Spawn specular reflection ray off glossy cyber floor within foreground range.
                        if task.depth + 1 < MAX_BOUNCE_WAVES && closest_t < 18.0 {
                            let ndotv = saturate(dot(n, view_dir));
                            let fres = schlick_fresnel(ndotv, vec3(0.08, 0.09, 0.12))
                                * (0.62 * grid_fade * fog);
                            let refl_tp = task.throughput * fres;
                            if refl_tp.x.max(refl_tp.y).max(refl_tp.z) > 0.03 {
                                let _ = spawn(RayTask {
                                    pixel_idx: task.pixel_idx,
                                    origin: p + n * 2e-3,
                                    dir: normalize(reflect(task.dir, n)),
                                    throughput: refl_tp,
                                    depth: task.depth + 1,
                                });
                            }
                        }
                        return;
                    }

                    let Some(hit) = tlas_hit else {
                        *px_slot += task.throughput * eval_sky(task.dir, &sky_params, sun_dir);
                        return;
                    };

                    let p = task.origin + task.dir * hit.t;
                    let view_dir = -task.dir;

                    match hit.geometry_index {
                        GEOM_CRYSTAL => {
                            let mut n = tri_normals[to_usize(hit.primitive_index)];
                            if dot(n, task.dir) > 0.0 {
                                n = -n;
                            }
                            // Use Möller–Trumbore barycentrics for a crisp faceted holographic bevel glow.
                            let u = hit.barycentrics.x;
                            let v = hit.barycentrics.y;
                            let edge = u.min(v).min(1.0 - u - v);
                            let edge_glow = 1.0 - smoothstep(0.0, 0.045, edge);

                            let ndotv = saturate(dot(n, view_dir));
                            let irid = lerp(
                                vec3(0.24, 0.72, 1.00),
                                vec3(0.84, 0.34, 1.00),
                                pow(1.0 - ndotv, 2.2),
                            );
                            let albedo = irid * 0.75;
                            let direct = eval_direct_pbr(
                                p, n, view_dir, albedo, 0.65, 0.08, sun_dir, tlas, spheres, None,
                            );
                            let emissive =
                                vec3(0.35, 0.92, 1.15) * (edge_glow * 0.75) + irid * 0.14;
                            *px_slot += task.throughput * (direct + emissive);

                            if task.depth + 1 < MAX_BOUNCE_WAVES {
                                let fres = schlick_fresnel(
                                    ndotv,
                                    lerp(vec3(0.18, 0.24, 0.35), irid, 0.55),
                                );
                                let refl_tp = task.throughput * fres * 0.85;
                                if refl_tp.x.max(refl_tp.y).max(refl_tp.z) > 0.03 {
                                    let _ = spawn(RayTask {
                                        pixel_idx: task.pixel_idx,
                                        origin: p + n * 2e-3,
                                        dir: normalize(reflect(task.dir, n)),
                                        throughput: refl_tp,
                                        depth: task.depth + 1,
                                    });
                                }
                            }
                        }
                        GEOM_PEDESTAL => {
                            let mut n = tri_normals[to_usize(hit.primitive_index)];
                            if dot(n, task.dir) > 0.0 {
                                n = -n;
                            }
                            let ndotv = saturate(dot(n, view_dir));
                            let albedo = vec3(0.11, 0.13, 0.18);
                            let direct = eval_direct_pbr(
                                p, n, view_dir, albedo, 0.72, 0.24, sun_dir, tlas, spheres, None,
                            );
                            // Subtle glowing trim line along top bezel of the pedestal.
                            let trim = smoothstep(0.39, 0.42, p.y)
                                * smoothstep(0.76, 0.86, sqrt(p.x * p.x + p.z * p.z));
                            let emissive = vec3(0.18, 0.85, 1.00) * (trim * 0.85);
                            *px_slot += task.throughput * (direct + emissive);

                            if task.depth + 1 < MAX_BOUNCE_WAVES {
                                let fres = schlick_fresnel(ndotv, vec3(0.12, 0.14, 0.18));
                                let refl_tp = task.throughput * fres * 0.45;
                                if refl_tp.x.max(refl_tp.y).max(refl_tp.z) > 0.04 {
                                    let _ = spawn(RayTask {
                                        pixel_idx: task.pixel_idx,
                                        origin: p + n * 2e-3,
                                        dir: normalize(reflect(task.dir, n)),
                                        throughput: refl_tp,
                                        depth: task.depth + 1,
                                    });
                                }
                            }
                        }
                        GEOM_SPHERE => {
                            let s_idx = to_usize(hit.primitive_index);
                            let sphere = &spheres[s_idx];
                            let mut n = normalize(p - sphere.center);
                            if dot(n, task.dir) > 0.0 {
                                n = -n;
                            }
                            let ndotv = saturate(dot(n, view_dir));

                            match sphere.material {
                                SphereMaterial::MirrorChrome => {
                                    let albedo = vec3(0.92, 0.95, 0.99);
                                    let direct = eval_direct_pbr(
                                        p,
                                        n,
                                        view_dir,
                                        albedo,
                                        0.98,
                                        0.04,
                                        sun_dir,
                                        tlas,
                                        spheres,
                                        Some(s_idx),
                                    );
                                    *px_slot += task.throughput * (direct * 0.35);

                                    if task.depth + 1 < MAX_BOUNCE_WAVES {
                                        let fres = schlick_fresnel(ndotv, albedo);
                                        let refl_tp = task.throughput * fres * 0.94;
                                        if refl_tp.x.max(refl_tp.y).max(refl_tp.z) > 0.03 {
                                            let _ = spawn(RayTask {
                                                pixel_idx: task.pixel_idx,
                                                origin: p + n * 2e-3,
                                                dir: normalize(reflect(task.dir, n)),
                                                throughput: refl_tp,
                                                depth: task.depth + 1,
                                            });
                                        }
                                    }
                                }
                                SphereMaterial::BrushedGold(tex_id) => {
                                    // Bindless 32-bit `TexId(1)` material lookup from `DescriptorHeap`.
                                    let gold_params = decode_tex_desc(
                                        must_some(desc_heap.read(tex_id), "TexId(1) present"),
                                    );
                                    let brush = 0.92 + 0.08 * sin(n.y * gold_params[5] + n.x * 6.0);
                                    let albedo =
                                        vec3(gold_params[0], gold_params[1], gold_params[2])
                                            * brush;
                                    let metallic = gold_params[3];
                                    let roughness = gold_params[4];
                                    let direct = eval_direct_pbr(
                                        p,
                                        n,
                                        view_dir,
                                        albedo,
                                        metallic,
                                        roughness,
                                        sun_dir,
                                        tlas,
                                        spheres,
                                        Some(s_idx),
                                    );
                                    *px_slot += task.throughput * direct;

                                    if task.depth + 1 < MAX_BOUNCE_WAVES {
                                        let fres = schlick_fresnel(ndotv, albedo);
                                        let refl_tp = task.throughput * fres * 0.78;
                                        if refl_tp.x.max(refl_tp.y).max(refl_tp.z) > 0.03 {
                                            let _ = spawn(RayTask {
                                                pixel_idx: task.pixel_idx,
                                                origin: p + n * 2e-3,
                                                dir: normalize(reflect(task.dir, n)),
                                                throughput: refl_tp,
                                                depth: task.depth + 1,
                                            });
                                        }
                                    }
                                }
                                SphereMaterial::IridescentCyan => {
                                    let shift = pow(1.0 - ndotv, 1.8);
                                    let albedo =
                                        lerp(vec3(0.06, 0.78, 0.88), vec3(0.68, 0.25, 0.96), shift);
                                    let direct = eval_direct_pbr(
                                        p,
                                        n,
                                        view_dir,
                                        albedo,
                                        0.72,
                                        0.07,
                                        sun_dir,
                                        tlas,
                                        spheres,
                                        Some(s_idx),
                                    );
                                    *px_slot += task.throughput * direct;

                                    if task.depth + 1 < MAX_BOUNCE_WAVES {
                                        let fres = schlick_fresnel(
                                            ndotv,
                                            lerp(vec3(0.14, 0.35, 0.42), albedo, 0.65),
                                        );
                                        let refl_tp = task.throughput * fres * 0.84;
                                        if refl_tp.x.max(refl_tp.y).max(refl_tp.z) > 0.03 {
                                            let _ = spawn(RayTask {
                                                pixel_idx: task.pixel_idx,
                                                origin: p + n * 2e-3,
                                                dir: normalize(reflect(task.dir, n)),
                                                throughput: refl_tp,
                                                depth: task.depth + 1,
                                            });
                                        }
                                    }
                                }
                                SphereMaterial::EmissiveOrb => {
                                    // Glowing plasma core with hot golden center and coral rim.
                                    let core = pow(ndotv, 1.4);
                                    let glow =
                                        lerp(vec3(2.8, 0.65, 0.32), vec3(5.8, 2.8, 1.2), core);
                                    *px_slot += task.throughput * glow;
                                }
                            }
                        }
                        _ => {}
                    }
                },
            );

            total_stats.processed = total_stats.processed.saturating_add(tile_stats.processed);
            total_stats.spawned = total_stats.spawned.saturating_add(tile_stats.spawned);
            total_stats.waves = total_stats.waves.saturating_add(tile_stats.waves);
            total_stats.dropped_on_cap =
                total_stats.dropped_on_cap.saturating_add(tile_stats.dropped_on_cap);
        }
    }

    // ACES filmic tonemapping + subtle photographic vignette + sRGB gamma -> RGB24.
    let mut rgb = vec![0u8; WIDTH * HEIGHT * 3];
    for py in 0..HEIGHT {
        let vy = (f32_from_usize(py) + 0.5) / f32_from_usize(HEIGHT) - 0.5;
        for px in 0..WIDTH {
            let vx = (f32_from_usize(px) + 0.5) / f32_from_usize(WIDTH) - 0.5;
            let vig = 1.0 - 0.22 * (vx * vx + vy * vy);
            let idx = py * WIDTH + px;
            let c = hdr_fb[idx] * (exposure * vig);
            rgb[idx * 3] = linear_to_srgb_u8(aces_tonemap_channel(c.x));
            rgb[idx * 3 + 1] = linear_to_srgb_u8(aces_tonemap_channel(c.y));
            rgb[idx * 3 + 2] = linear_to_srgb_u8(aces_tonemap_channel(c.z));
        }
    }

    (rgb, total_stats)
}

// ---------------------------------------------------------------------------
// Step 4: Zero-Dependency Pure-Rust Uncompressed-Deflate PNG Encoder
// ---------------------------------------------------------------------------

fn crc32_ieee(chunk_type: &[u8; 4], data: &[u8]) -> u32 {
    let mut crc = 0xFFFF_FFFFu32;
    for &b in chunk_type.iter().chain(data.iter()) {
        crc ^= u32::from(b);
        for _ in 0..8 {
            crc = if (crc & 1) != 0 { (crc >> 1) ^ 0xEDB8_8320 } else { crc >> 1 };
        }
    }
    !crc
}

fn adler32(data: &[u8]) -> u32 {
    const MOD_ADLER: u32 = 65_521;
    let mut s1 = 1u32;
    let mut s2 = 0u32;
    for &b in data {
        s1 = (s1 + u32::from(b)) % MOD_ADLER;
        s2 = (s2 + s1) % MOD_ADLER;
    }
    (s2 << 16) | s1
}

fn push_png_chunk(out: &mut Vec<u8>, chunk_type: &[u8; 4], data: &[u8]) -> Result<(), &'static str> {
    let len = i32::try_from(data.len()).map_err(|_| "PNG chunk exceeds 31-bit length")?;
    out.extend_from_slice(&len.to_be_bytes());
    out.extend_from_slice(chunk_type);
    out.extend_from_slice(data);
    out.extend_from_slice(&crc32_ieee(chunk_type, data).to_be_bytes());
    Ok(())
}

fn encode_png_rgb24(w: usize, h: usize, rgb: &[u8]) -> Result<Vec<u8>, &'static str> {
    let width = i32::try_from(w).map_err(|_| "PNG width exceeds 31 bits")?;
    let height = i32::try_from(h).map_err(|_| "PNG height exceeds 31 bits")?;
    let stride = w.checked_mul(3).ok_or("RGB24 stride overflow")?;
    if w == 0 || h == 0 || stride.checked_mul(h) != Some(rgb.len()) {
        return Err("invalid RGB24 dimensions or buffer size");
    }

    // Raw PNG scanlines: filter byte `0` (None) followed by `width * 3` RGB bytes per row.
    let raw_len = rgb.len().checked_add(h).ok_or("PNG scanline size overflow")?;
    let block_count = raw_len.div_ceil(65_535);
    let zlib_len = raw_len.checked_add(block_count * 5 + 6).ok_or("zlib size overflow")?;
    // One IDAT chunk, plus 57 bytes for the signature, headers, CRCs and IHDR data.
    if i32::try_from(zlib_len).is_err() || zlib_len > isize::MAX.unsigned_abs() - 57 {
        return Err("image too large for single-chunk PNG encoder");
    }
    let mut raw = Vec::with_capacity(raw_len);
    for row in rgb.chunks_exact(stride) {
        raw.push(0u8);
        raw.extend_from_slice(row);
    }

    // Zlib stream (RFC 1950) wrapping uncompressed DEFLATE stored blocks (RFC 1951).
    let mut zlib = Vec::with_capacity(zlib_len);
    zlib.push(0x78); // CMF: DEFLATE, 32 KiB window
    zlib.push(0x01); // FLG: no preset dict, FCHECK satisfies (0x7801 % 31 == 0)

    for (i, block) in raw.chunks(65_535).enumerate() {
        let len = u16::try_from(block.len()).map_err(|_| "DEFLATE block too large")?;
        zlib.push(u8::from(i + 1 == block_count));
        zlib.extend_from_slice(&len.to_le_bytes());
        zlib.extend_from_slice(&(!len).to_le_bytes());
        zlib.extend_from_slice(block);
    }
    zlib.extend_from_slice(&adler32(&raw).to_be_bytes());

    let mut png = Vec::with_capacity(8 + 25 + 12 + zlib.len() + 12);
    png.extend_from_slice(&[137, 80, 78, 71, 13, 10, 26, 10]);

    let mut ihdr = [0u8; 13];
    ihdr[0..4].copy_from_slice(&width.to_be_bytes());
    ihdr[4..8].copy_from_slice(&height.to_be_bytes());
    ihdr[8] = 8; // 8-bit depth
    ihdr[9] = 2; // Truecolor RGB
    ihdr[10] = 0; // DEFLATE compression
    ihdr[11] = 0; // Adaptive filtering
    ihdr[12] = 0; // No interlace
    push_png_chunk(&mut png, b"IHDR", &ihdr)?;
    push_png_chunk(&mut png, b"IDAT", &zlib)?;
    push_png_chunk(&mut png, b"IEND", &[])?;
    Ok(png)
}

// ---------------------------------------------------------------------------
// Step 5: Real Clean-Slate Shader Emission (`gpu::emit_abi`)
// ---------------------------------------------------------------------------

fn emit_scene_shaders() -> ShaderEmitReport {
    const ROOT_FIELDS: [RootField; 9] = [
        RootField { name: "camera_pos", ty: RootFieldTy::Vec4 },
        RootField { name: "camera_fwd", ty: RootFieldTy::Vec4 },
        RootField { name: "sun_dir", ty: RootFieldTy::Vec4 },
        RootField { name: "desc_heap", ty: RootFieldTy::GpuPtrU32Const },
        RootField { name: "tlas_mesh", ty: RootFieldTy::GpuPtrF32Const },
        RootField { name: "hdr_out", ty: RootFieldTy::GpuPtrF32Mut },
        RootField { name: "tex_base_floor", ty: RootFieldTy::TexId },
        RootField { name: "tex_base_gold", ty: RootFieldTy::TexId },
        RootField { name: "tex_base_sky", ty: RootFieldTy::TexId },
    ];

    let compute_desc = UnifiedKernelDesc {
        name: "poc_2040_trace_wave",
        kind: UnifiedKernelKind::Compute {
            workgroup: [u32_from_usize(TILE_DIM), u32_from_usize(TILE_DIM), 1],
        },
        root_struct_name: "SceneRoot",
        root_fields: &ROOT_FIELDS,
        raster: None,
        body: "const uint idx = tid.y * 640u + tid.x;\nif (tid.x < 640u && tid.y < 360u) {\n    root->hdr_out[idx] = root->sun_dir.w;\n}",
    };

    let fragment_desc = UnifiedKernelDesc {
        name: "poc_2040_tonemap_fs",
        kind: UnifiedKernelKind::BindlessFragment { tex_base_field: "tex_base_floor" },
        root_struct_name: "SceneRoot",
        root_fields: &ROOT_FIELDS,
        raster: Some(ThinRasterDesc::single_color(
            PixelFormat::Rgba16Float,
            Some(DepthFormat::Depth32Float),
        )),
        body: "return texel * root->sun_dir.w;",
    };

    let mut compute_msl = StackWriter::<4096>::new();
    let mut compute_wgsl = StackWriter::<4096>::new();
    must_ok(emit_unified_msl(&compute_desc, &mut compute_msl), "compute MSL fits StackWriter<4096>");
    must_ok(
        emit_unified_wgsl(&compute_desc, &mut compute_wgsl),
        "compute WGSL fits StackWriter<4096>",
    );

    let mut fragment_msl = StackWriter::<4096>::new();
    let mut fragment_wgsl = StackWriter::<4096>::new();
    must_ok(
        emit_unified_msl(&fragment_desc, &mut fragment_msl),
        "fragment MSL fits StackWriter<4096>",
    );
    must_ok(
        emit_unified_wgsl(&fragment_desc, &mut fragment_wgsl),
        "fragment WGSL fits StackWriter<4096>",
    );

    assert!(compute_msl.as_str().contains("const device SceneRoot* root [[buffer(0)]]"));
    assert!(!compute_msl.as_str().contains("[[buffer(1)]]"));
    assert!(
        compute_wgsl.as_str().contains("@group(0) @binding(0) var<storage, read> root: SceneRoot;")
    );
    assert!(fragment_msl.as_str().contains("tex_heap[root->tex_base_floor + offset]"));

    ShaderEmitReport {
        compute_key: compute_desc.pipeline_key(),
        compute_msl_bytes: compute_msl.len(),
        compute_wgsl_bytes: compute_wgsl.len(),
        fragment_key: fragment_desc.pipeline_key(),
        fragment_msl_bytes: fragment_msl.len(),
        fragment_wgsl_bytes: fragment_wgsl.len(),
    }
}

fn write_report(
    out_path: &str,
    png_len: usize,
    abi_report: &AbiFrameReport,
    verify_report: &VerificationReport,
    wl_stats: &WorklistStats,
    shader_report: &ShaderEmitReport,
) -> std::io::Result<()> {
    let mut out = std::io::stdout().lock();
    writeln!(out, "=== Blaze 2040 GPU Stack Graphical POC ===")?;
    writeln!(out, "Output PNG       : {out_path} ({WIDTH}x{HEIGHT} RGB24, {png_len} bytes)")?;
    writeln!(
        out,
        "RootPtr          : 0x{:016x} ({} B, 16-byte aligned, zero binding tables)",
        abi_report.root_addr.raw(),
        abi_report.root_size
    )?;
    writeln!(
        out,
        "DescriptorHeap   : TexId(0)=0x{:x} TexId(1)=0x{:x} TexId(2)=0x{:x}",
        abi_report.tex_floor_addr.raw(),
        abi_report.tex_gold_addr.raw(),
        abi_report.tex_sky_addr.raw()
    )?;
    writeln!(
        out,
        "Thin PSO Key     : before=0x{:016x} after_mirror=0x{:016x} (identical={})",
        abi_report.pso_key_before.raw(),
        abi_report.pso_key_after.raw(),
        abi_report.pso_key_before == abi_report.pso_key_after
    )?;
    writeln!(
        out,
        "Hazard Barriers  : compute->compute hazards={:?} | color->frag hazards={:?} | cmds={} | spawn_rem={} (zero_refused={})",
        abi_report.compute_barrier.hazards,
        abi_report.color_barrier.hazards,
        abi_report.cmd_count,
        abi_report.spawn_budget_after,
        abi_report.zero_budget_refused
    )?;
    writeln!(
        out,
        "Bank Conflicts   : 32x32 Swizzle::xor(5,0,5) APPLE_32={:?} NVIDIA_32={:?}",
        verify_report.apple_proof, verify_report.nvidia_proof
    )?;
    writeln!(
        out,
        "Schedule Proof   : target={} shared_bytes={} total_threads={}",
        verify_report.m4_schedule.target(),
        verify_report.m4_schedule.shared_bytes_used(),
        verify_report.m4_schedule.total_threads()
    )?;
    writeln!(
        out,
        "Unified PL Stack : TV={}x{} | CPU_ranks=(AoSoA={}, SME2_ZA={}) | SPMD_sum={} | Exo_loops={} | Futhark={:?} | DPS_sum={} | LIR_MSL41={} B (barriers={}, static_loops={})",
        verify_report.tv_threads,
        verify_report.tv_vals_per_thread,
        verify_report.cpu_aosoa_rank,
        verify_report.cpu_sme_za_rank,
        verify_report.spmd_subgroup_sum,
        verify_report.exo_loops_after_split,
        verify_report.flatten_version,
        verify_report.dps_checksum,
        verify_report.lir_msl_bytes,
        verify_report.lir_safety_cert.uniform_barriers,
        verify_report.lir_safety_cert.statically_bounded_loops,
    )?;
    writeln!(
        out,
        "Worklist Stats   : processed={} spawned={} waves={} dropped_on_cap={}",
        wl_stats.processed, wl_stats.spawned, wl_stats.waves, wl_stats.dropped_on_cap
    )?;
    writeln!(
        out,
        "Emitted Shaders  : compute(key=0x{:016x}) MSL={} B / WGSL={} B | fragment(key=0x{:016x}) MSL={} B / WGSL={} B",
        shader_report.compute_key.raw(),
        shader_report.compute_msl_bytes,
        shader_report.compute_wgsl_bytes,
        shader_report.fragment_key.raw(),
        shader_report.fragment_msl_bytes,
        shader_report.fragment_wgsl_bytes
    )
}

// ---------------------------------------------------------------------------
// Step 6: Live Apple Metal GPU Path (Aaltonen Single-Root-Pointer [[buffer(0)]])
// ---------------------------------------------------------------------------

const SPHERE_MAT_MIRROR_CHROME: u32 = 0;
const SPHERE_MAT_BRUSHED_GOLD: u32 = 1;
const SPHERE_MAT_IRIDESCENT_CYAN: u32 = 2;
const SPHERE_MAT_EMISSIVE_ORB: u32 = 3;

/// Packed 16-byte-aligned triangle record stored in `MetalBuffer` #1 (80 bytes).
#[repr(C)]
#[derive(Copy, Clone, gpu::Pod)]
struct MetalTriangle {
    v0: [f32; 4],
    v1: [f32; 4],
    v2: [f32; 4],
    normal: [f32; 4],
    /// `[geom_id, prim_idx, 0, 0]`
    meta: [u32; 4],
}

/// Packed 16-byte-aligned procedural sphere record stored in `MetalBuffer` #2 (32 bytes).
#[repr(C)]
#[derive(Copy, Clone, gpu::Pod)]
struct MetalSphere {
    /// `[center.x, center.y, center.z, radius]`
    center_radius: [f32; 4],
    /// `[material_kind, tex_id, 0, 0]`
    mat_meta: [u32; 4],
}

/// Aaltonen single-root-pointer GPU argument struct bound ONLY at `[[buffer(0)]]` (176 bytes).
/// Contains real 64-bit Metal `gpuAddress` pointers to all scene buffers, zero binding tables.
#[repr(C)]
#[derive(Copy, Clone, gpu::Pod)]
struct MetalSceneRoot {
    triangles: u64,
    spheres: u64,
    desc_heap: u64,
    framebuffer: u64,
    /// `[cam_pos.xyz, tan_half_fov]`
    camera_pos: [f32; 4],
    /// `[cam_fwd.xyz, aspect]`
    camera_fwd: [f32; 4],
    /// `[cam_right.xyz, exposure]`
    camera_right: [f32; 4],
    /// `[cam_up.xyz, 0.0]`
    camera_up: [f32; 4],
    /// `[sun_dir.xyz, 0.0]`
    sun_dir: [f32; 4],
    scene_aabb_min: [f32; 4],
    scene_aabb_max: [f32; 4],
    width: u32,
    height: u32,
    tri_count: u32,
    sphere_count: u32,
    tex_base_floor: u32,
    tex_base_gold: u32,
    tex_base_sky: u32,
    samples_per_pixel: u32,
}

const _: () = {
    assert!(core::mem::size_of::<MetalTriangle>() == 80);
    assert!(core::mem::offset_of!(MetalTriangle, meta) == 64);
    assert!(core::mem::size_of::<MetalSphere>() == 32);
    assert!(core::mem::offset_of!(MetalSphere, mat_meta) == 16);
    assert!(core::mem::size_of::<MetalSceneRoot>() == 176);
    assert!(core::mem::offset_of!(MetalSceneRoot, camera_pos) == 32);
    assert!(core::mem::offset_of!(MetalSceneRoot, width) == 144);
    assert!(core::mem::offset_of!(MetalSceneRoot, samples_per_pixel) == 172);
};

const METAL_RENDER_2040_MSL: &str = r#"#include <metal_stdlib>
using namespace metal;

constant float PI_F = 3.14159265358979323846f;
constant uint GEOM_CRYSTAL = 0u;
constant uint GEOM_PEDESTAL = 1u;
constant uint GEOM_SPHERE = 2u;

constant uint SPHERE_MAT_MIRROR_CHROME = 0u;
constant uint SPHERE_MAT_BRUSHED_GOLD = 1u;
constant uint SPHERE_MAT_IRIDESCENT_CYAN = 2u;
constant uint SPHERE_MAT_EMISSIVE_ORB = 3u;

constant float2 RGSS4_OFFSETS[4] = {
    float2(-0.375f, -0.125f),
    float2( 0.125f, -0.375f),
    float2(-0.125f,  0.375f),
    float2( 0.375f,  0.125f),
};

struct MetalTriangle {
    float4 v0;
    float4 v1;
    float4 v2;
    float4 normal;
    uint4 meta;
};

struct MetalSphere {
    float4 center_radius;
    uint4 mat_meta;
};

struct MetalSceneRoot {
    const device MetalTriangle* triangles;
    const device MetalSphere* spheres;
    const device float* desc_heap;
    device uchar* framebuffer;
    float4 camera_pos;
    float4 camera_fwd;
    float4 camera_right;
    float4 camera_up;
    float4 sun_dir;
    float4 scene_aabb_min;
    float4 scene_aabb_max;
    uint width;
    uint height;
    uint tri_count;
    uint sphere_count;
    uint tex_base_floor;
    uint tex_base_gold;
    uint tex_base_sky;
    uint samples_per_pixel;
};

struct SceneHit {
    bool valid;
    float t;
    uint geom_id;
    uint prim_idx;
    float2 bary;
};

inline float safe_pow(float x, float y) {
    return (x > 0.0f) ? pow(x, y) : 0.0f;
}

inline bool ray_hits_aabb(
    float3 orig,
    float3 dir,
    float tmin,
    float tmax,
    float3 bmin,
    float3 bmax
) {
    float lo = tmin;
    float hi = tmax;
    for (uint axis = 0u; axis < 3u; ++axis) {
        float o = orig[axis];
        float d = dir[axis];
        float mn = bmin[axis];
        float mx = bmax[axis];
        if (fabs(d) < 1e-12f) {
            if (o < mn || o > mx) {
                return false;
            }
        } else {
            float inv = 1.0f / d;
            float t0 = (mn - o) * inv;
            float t1 = (mx - o) * inv;
            if (t0 > t1) {
                float tmp = t0;
                t0 = t1;
                t1 = tmp;
            }
            if (t0 > lo) {
                lo = t0;
            }
            if (t1 < hi) {
                hi = t1;
            }
            if (lo > hi) {
                return false;
            }
        }
    }
    return true;
}

inline bool intersect_triangle(
    float3 orig,
    float3 dir,
    float tmin,
    float tmax,
    float3 v0,
    float3 v1,
    float3 v2,
    thread float& out_t,
    thread float2& out_bary
) {
    float3 e1 = v1 - v0;
    float3 e2 = v2 - v0;
    float3 pvec = cross(dir, e2);
    float det = dot(e1, pvec);
    if (fabs(det) < 1e-8f) {
        return false;
    }
    float inv_det = 1.0f / det;
    float3 tvec = orig - v0;
    float u = dot(tvec, pvec) * inv_det;
    if (u < 0.0f || u > 1.0f) {
        return false;
    }
    float3 qvec = cross(tvec, e1);
    float v = dot(dir, qvec) * inv_det;
    if (v < 0.0f || (u + v) > 1.0f) {
        return false;
    }
    float t = dot(e2, qvec) * inv_det;
    if (t < tmin || t > tmax) {
        return false;
    }
    out_t = t;
    out_bary = float2(u, v);
    return true;
}

inline bool intersect_sphere(
    float3 orig,
    float3 dir,
    float tmin,
    float tmax,
    float3 center,
    float radius,
    thread float& out_t
) {
    float3 oc = orig - center;
    float b = dot(oc, dir);
    float c = dot(oc, oc) - radius * radius;
    float disc = b * b - c;
    if (disc < 0.0f) {
        return false;
    }
    float s = sqrt(disc);
    float t0 = -b - s;
    if (t0 >= tmin && t0 <= tmax) {
        out_t = t0;
        return true;
    }
    float t1 = -b + s;
    if (t1 >= tmin && t1 <= tmax) {
        out_t = t1;
        return true;
    }
    return false;
}

inline SceneHit trace_tlas(
    const device MetalSceneRoot* root,
    float3 orig,
    float3 dir,
    float tmin,
    float tmax
) {
    SceneHit best;
    best.valid = false;
    best.t = tmax;
    best.geom_id = 0u;
    best.prim_idx = 0u;
    best.bary = float2(0.0f);

    if (!ray_hits_aabb(orig, dir, tmin, tmax, root->scene_aabb_min.xyz, root->scene_aabb_max.xyz)) {
        return best;
    }

    for (uint i = 0u; i < root->tri_count; ++i) {
        MetalTriangle tri = root->triangles[i];
        float t;
        float2 bary;
        if (intersect_triangle(orig, dir, tmin, best.t, tri.v0.xyz, tri.v1.xyz, tri.v2.xyz, t, bary)) {
            best.valid = true;
            best.t = t;
            best.geom_id = tri.meta.x;
            best.prim_idx = tri.meta.y;
            best.bary = bary;
        }
    }

    for (uint i = 0u; i < root->sphere_count; ++i) {
        MetalSphere sph = root->spheres[i];
        float t;
        if (intersect_sphere(orig, dir, tmin, best.t, sph.center_radius.xyz, sph.center_radius.w, t)) {
            best.valid = true;
            best.t = t;
            best.geom_id = GEOM_SPHERE;
            best.prim_idx = i;
            best.bary = float2(0.0f);
        }
    }

    return best;
}

inline bool scene_occluded(
    const device MetalSceneRoot* root,
    float3 orig,
    float3 dir,
    float tmin,
    float tmax,
    int ignore_sphere_idx
) {
    if (!ray_hits_aabb(orig, dir, tmin, tmax, root->scene_aabb_min.xyz, root->scene_aabb_max.xyz)) {
        return false;
    }

    for (uint i = 0u; i < root->tri_count; ++i) {
        MetalTriangle tri = root->triangles[i];
        float t;
        float2 bary;
        if (intersect_triangle(orig, dir, tmin, tmax, tri.v0.xyz, tri.v1.xyz, tri.v2.xyz, t, bary)) {
            return true;
        }
    }

    for (uint i = 0u; i < root->sphere_count; ++i) {
        if (int(i) == ignore_sphere_idx) {
            continue;
        }
        MetalSphere sph = root->spheres[i];
        float t;
        if (intersect_sphere(orig, dir, tmin, tmax, sph.center_radius.xyz, sph.center_radius.w, t)) {
            return true;
        }
    }

    return false;
}

inline float3 schlick_fresnel(float cos_theta, float3 f0) {
    float one_minus = saturate(1.0f - cos_theta);
    float p5 = one_minus * one_minus * one_minus * one_minus * one_minus;
    return f0 + (float3(1.0f) - f0) * p5;
}

inline float3 eval_sky(const device MetalSceneRoot* root, float3 dir, float3 sun_dir) {
    uint base = root->tex_base_sky * 8u;
    float3 zenith = float3(root->desc_heap[base + 0u], root->desc_heap[base + 1u], root->desc_heap[base + 2u]);
    float3 horizon = float3(root->desc_heap[base + 3u], root->desc_heap[base + 4u], root->desc_heap[base + 5u]);
    float sun_intensity = root->desc_heap[base + 6u];
    float glow_power = root->desc_heap[base + 7u];

    float elev = saturate(dir.y);
    float3 mid_sky = float3(0.16f, 0.11f, 0.36f);

    float horizon_band = smoothstep(0.0f, 0.24f, elev);
    float upper_band = smoothstep(0.18f, 0.85f, elev);
    float3 col = mix(horizon, mid_sky, horizon_band);
    col = mix(col, zenith, upper_band);

    float sun_dot = saturate(dot(dir, sun_dir));
    float warm_glow = safe_pow(sun_dot, glow_power);
    float tight_corona = safe_pow(sun_dot, 196.0f);
    float sun_disc = smoothstep(0.9982f, 0.9993f, sun_dot);

    col += float3(0.95f, 0.34f, 0.18f) * (warm_glow * 0.72f * sun_intensity);
    col += float3(1.00f, 0.68f, 0.34f) * (tight_corona * 1.45f * sun_intensity);
    col += float3(4.2f, 3.1f, 1.9f) * sun_disc;

    if (elev > 0.28f) {
        float sx = floor(dir.x * 110.0f);
        float sy = floor(dir.y * 110.0f);
        float sz = floor(dir.z * 110.0f);
        float h = fract(sin(sx * 12.9898f + sy * 78.233f + sz * 37.719f) * 43758.547f);
        if (h > 0.9965f) {
            float twinkle = smoothstep(0.28f, 0.75f, elev) * ((h - 0.9965f) / 0.0035f);
            col += float3(0.65f, 0.80f, 1.0f) * (twinkle * 0.95f);
        }
    }

    return col;
}

inline float eval_contact_ao(
    const device MetalSceneRoot* root,
    float3 p,
    float3 n,
    int skip_sphere
) {
    float ao = 1.0f;
    for (uint i = 0u; i < root->sphere_count; ++i) {
        MetalSphere sph = root->spheres[i];
        if (int(i) == skip_sphere || sph.mat_meta.x == SPHERE_MAT_EMISSIVE_ORB) {
            continue;
        }
        float3 d_vec = sph.center_radius.xyz - p;
        float d2 = dot(d_vec, d_vec);
        float r2 = sph.center_radius.w * sph.center_radius.w;
        if (d2 > r2 * 1.0005f) {
            float d = sqrt(d2);
            float cos_t = saturate(dot(n, d_vec * (1.0f / d)));
            float solid = saturate((r2 / d2) * cos_t * 0.92f);
            ao *= 1.0f - solid;
        }
    }
    float3 ped_d = float3(0.0f, 0.52f, 0.0f) - p;
    float ped_d2 = dot(ped_d, ped_d);
    if (p.y < 0.05f && ped_d2 > 0.64f) {
        float d = sqrt(ped_d2);
        float cos_t = saturate(dot(n, ped_d * (1.0f / d)));
        ao *= 1.0f - saturate((0.72f / ped_d2) * cos_t * 0.82f);
    }
    return clamp(ao, 0.16f, 1.0f);
}

inline float3 eval_direct_pbr(
    const device MetalSceneRoot* root,
    float3 hit_pos,
    float3 n,
    float3 view_dir,
    float3 albedo,
    float metallic,
    float roughness,
    float3 sun_dir,
    int skip_ao_sphere
) {
    float3 f0 = mix(float3(0.04f, 0.04f, 0.04f), albedo, metallic);
    float shininess = mix(220.0f, 14.0f, roughness * roughness);
    float spec_norm = (shininess + 8.0f) / (8.0f * PI_F);
    float3 shadow_origin = hit_pos + n * 2.0e-3f;

    float3 radiance = float3(0.0f);

    // 1. Directional sunset sun key with shadow ray.
    float ndotl_sun = dot(n, sun_dir);
    if (ndotl_sun > 0.0f) {
        if (!scene_occluded(root, shadow_origin, sun_dir, 1e-3f, 45.0f, -1)) {
            float3 h = normalize(sun_dir + view_dir);
            float ndoth = saturate(dot(n, h));
            float hdotv = saturate(dot(h, view_dir));
            float3 fresnel = schlick_fresnel(hdotv, f0);
            float3 kd = (float3(1.0f) - fresnel) * (1.0f - metallic);
            float3 diff = albedo * kd * (1.0f / PI_F);
            float3 spec = fresnel * (safe_pow(ndoth, shininess) * spec_norm);
            float3 sun_col = float3(3.6f, 1.95f, 1.10f);
            radiance += (diff + spec) * sun_col * ndotl_sun;
        }
    }

    // 2. Glowing coral-amber accent orb point light (sphere 3).
    MetalSphere orb = root->spheres[3];
    float3 orb_vec = orb.center_radius.xyz - hit_pos;
    float orb_dist2 = dot(orb_vec, orb_vec);
    float orb_dist = sqrt(orb_dist2);
    if (orb_dist > orb.center_radius.w + 1e-3f) {
        float3 orb_dir = orb_vec * (1.0f / orb_dist);
        float ndotl_orb = dot(n, orb_dir);
        if (ndotl_orb > 0.0f) {
            float tmax = fmax(orb_dist - orb.center_radius.w - 2e-3f, 1e-3f);
            if (!scene_occluded(root, shadow_origin, orb_dir, 1e-3f, tmax, 3)) {
                float atten = 1.0f / (1.0f + 0.18f * orb_dist2);
                float3 h = normalize(orb_dir + view_dir);
                float ndoth = saturate(dot(n, h));
                float hdotv = saturate(dot(h, view_dir));
                float3 fresnel = schlick_fresnel(hdotv, f0);
                float3 kd = (float3(1.0f) - fresnel) * (1.0f - metallic);
                float3 diff = albedo * kd * (1.0f / PI_F);
                float3 spec = fresnel * (safe_pow(ndoth, shininess * 0.85f) * spec_norm);
                float3 orb_col = float3(5.2f, 1.75f, 0.72f);
                radiance += (diff + spec) * orb_col * (ndotl_orb * atten);
            }
        }
    }

    // 3. Soft front-right twilight sky fill + cyan rim accent.
    float3 fill_dir = normalize(float3(0.68f, 0.52f, 0.52f));
    float ndotl_fill = saturate(dot(n, fill_dir));
    if (ndotl_fill > 0.0f) {
        float3 h = normalize(fill_dir + view_dir);
        float ndoth = saturate(dot(n, h));
        float3 fresnel = schlick_fresnel(saturate(dot(h, view_dir)), f0);
        float3 kd = (float3(1.0f) - fresnel) * (1.0f - metallic);
        float3 diff = albedo * kd * (1.0f / PI_F);
        float3 spec = fresnel * (safe_pow(ndoth, shininess * 0.6f) * spec_norm * 0.45f);
        radiance += (diff + spec) * float3(0.45f, 0.78f, 1.25f) * ndotl_fill;
    }

    // 4. Hemisphere twilight ambient modulated by analytic soft contact AO.
    float ao = eval_contact_ao(root, hit_pos, n, skip_ao_sphere);
    float hemi_t = saturate(n.y * 0.5f + 0.5f);
    float3 ambient_col = mix(float3(0.05f, 0.08f, 0.14f), float3(0.18f, 0.15f, 0.34f), hemi_t);
    radiance += albedo * ambient_col * ((1.0f - metallic * 0.85f) * ao);

    return radiance;
}

inline void eval_floor_material(
    const device MetalSceneRoot* root,
    float3 p,
    float t,
    thread float3& out_albedo,
    thread float3& out_emissive,
    thread float& out_roughness,
    thread float& out_fade
) {
    uint base = root->tex_base_floor * 8u;
    float3 base_col = float3(root->desc_heap[base + 0u], root->desc_heap[base + 1u], root->desc_heap[base + 2u]);
    float3 grid_col = float3(root->desc_heap[base + 3u], root->desc_heap[base + 4u], root->desc_heap[base + 5u]);
    float roughness = root->desc_heap[base + 6u];
    float scale = root->desc_heap[base + 7u];

    float fw = saturate(t * 0.0042f) + 0.011f;
    float gx = fabs(fract(p.x * scale + 0.5f) - 0.5f);
    float gz = fabs(fract(p.z * scale + 0.5f) - 0.5f);
    float major = fmax(1.0f - smoothstep(0.013f, 0.013f + fw, gx), 1.0f - smoothstep(0.013f, 0.013f + fw, gz));

    float mx = fabs(fract(p.x * scale * 4.0f + 0.5f) - 0.5f);
    float mz = fabs(fract(p.z * scale * 4.0f + 0.5f) - 0.5f);
    float minor_raw = fmax(
        1.0f - smoothstep(0.022f, 0.022f + fw * 3.5f, mx),
        1.0f - smoothstep(0.022f, 0.022f + fw * 3.5f, mz)
    );
    float minor = minor_raw * exp(-t * 0.14f);

    float r = sqrt(p.x * p.x + p.z * p.z);
    float ring_d = r - 1.38f;
    float pedestal_ring = exp(-(ring_d * ring_d) * 75.0f);
    float fade = exp(-t * 0.052f);

    int cx = int(floor(p.x * scale));
    int cz = int(floor(p.z * scale));
    float checker = (((cx ^ cz) & 1) == 0) ? 1.0f : 0.72f;
    out_albedo = base_col * checker;

    float accent_mix = saturate(fabs(p.z) * 0.06f);
    float3 line_tint = mix(grid_col, float3(0.88f, 0.24f, 0.78f), accent_mix);
    float3 emissive = line_tint * ((major * 0.85f + minor * 0.20f) * fade);
    emissive += float3(0.18f, 0.92f, 1.00f) * (pedestal_ring * 1.15f);

    out_emissive = emissive;
    out_roughness = roughness;
    out_fade = fade;
}

inline float aces_tonemap_channel(float x) {
    return saturate((x * (2.51f * x + 0.03f)) / (x * (2.43f * x + 0.59f) + 0.14f));
}

inline uchar linear_to_srgb_u8(float c) {
    float clamped = saturate(c);
    float gamma = safe_pow(clamped, 1.0f / 2.2f);
    return uchar(clamp(gamma * 255.0f + 0.5f, 0.0f, 255.0f));
}

inline float3 trace_primary_ray(
    const device MetalSceneRoot* root,
    float3 ray_orig,
    float3 ray_dir,
    float3 sun_dir
) {
    float3 throughput = float3(1.0f);
    float3 hdr = float3(0.0f);

    for (uint depth = 0u; depth < 4u; ++depth) {
        SceneHit hit = trace_tlas(root, ray_orig, ray_dir, 1e-3f, 90.0f);
        float closest_t = hit.valid ? hit.t : 90.0f;

        bool hit_floor = false;
        if (fabs(ray_dir.y) > 1e-6f) {
            float t_fl = -ray_orig.y / ray_dir.y;
            if (t_fl > 1e-3f && t_fl < closest_t) {
                closest_t = t_fl;
                hit_floor = true;
            }
        }

        if (hit_floor) {
            float3 p = ray_orig + ray_dir * closest_t;
            float3 n = float3(0.0f, 1.0f, 0.0f);
            float3 view_dir = -ray_dir;
            float3 albedo;
            float3 emissive;
            float roughness;
            float grid_fade;
            eval_floor_material(root, p, closest_t, albedo, emissive, roughness, grid_fade);
            float3 direct = eval_direct_pbr(root, p, n, view_dir, albedo, 0.15f, roughness, sun_dir, -1);
            float fog = exp(-closest_t * 0.026f);
            float3 horizon_sky = eval_sky(root, normalize(float3(ray_dir.x, 0.015f, ray_dir.z)), sun_dir);
            float3 shaded = mix(horizon_sky, direct + emissive, fog);
            hdr += throughput * shaded;

            if (depth + 1u < 4u && closest_t < 18.0f) {
                float ndotv = saturate(dot(n, view_dir));
                float3 fres = schlick_fresnel(ndotv, float3(0.08f, 0.09f, 0.12f)) * (0.62f * grid_fade * fog);
                float3 refl_tp = throughput * fres;
                if (fmax(fmax(refl_tp.x, refl_tp.y), refl_tp.z) > 0.03f) {
                    ray_orig = p + n * 2e-3f;
                    ray_dir = normalize(reflect(ray_dir, n));
                    throughput = refl_tp;
                    continue;
                }
            }
            break;
        }

        if (!hit.valid) {
            hdr += throughput * eval_sky(root, ray_dir, sun_dir);
            break;
        }

        float3 p = ray_orig + ray_dir * hit.t;
        float3 view_dir = -ray_dir;

        if (hit.geom_id == GEOM_CRYSTAL) {
            float3 n = root->triangles[hit.prim_idx].normal.xyz;
            if (dot(n, ray_dir) > 0.0f) {
                n = -n;
            }
            float u = hit.bary.x;
            float v = hit.bary.y;
            float edge = fmin(fmin(u, v), 1.0f - u - v);
            float edge_glow = 1.0f - smoothstep(0.0f, 0.045f, edge);

            float ndotv = saturate(dot(n, view_dir));
            float3 irid = mix(float3(0.24f, 0.72f, 1.00f), float3(0.84f, 0.34f, 1.00f), safe_pow(1.0f - ndotv, 2.2f));
            float3 albedo = irid * 0.75f;
            float3 direct = eval_direct_pbr(root, p, n, view_dir, albedo, 0.65f, 0.08f, sun_dir, -1);
            float3 emissive = float3(0.35f, 0.92f, 1.15f) * (edge_glow * 0.75f) + irid * 0.14f;
            hdr += throughput * (direct + emissive);

            if (depth + 1u < 4u) {
                float3 fres = schlick_fresnel(ndotv, mix(float3(0.18f, 0.24f, 0.35f), irid, 0.55f));
                float3 refl_tp = throughput * fres * 0.85f;
                if (fmax(fmax(refl_tp.x, refl_tp.y), refl_tp.z) > 0.03f) {
                    ray_orig = p + n * 2e-3f;
                    ray_dir = normalize(reflect(ray_dir, n));
                    throughput = refl_tp;
                    continue;
                }
            }
            break;
        } else if (hit.geom_id == GEOM_PEDESTAL) {
            float3 n = root->triangles[hit.prim_idx].normal.xyz;
            if (dot(n, ray_dir) > 0.0f) {
                n = -n;
            }
            float ndotv = saturate(dot(n, view_dir));
            float3 albedo = float3(0.11f, 0.13f, 0.18f);
            float3 direct = eval_direct_pbr(root, p, n, view_dir, albedo, 0.72f, 0.24f, sun_dir, -1);
            float trim = smoothstep(0.39f, 0.42f, p.y) * smoothstep(0.76f, 0.86f, sqrt(p.x * p.x + p.z * p.z));
            float3 emissive = float3(0.18f, 0.85f, 1.00f) * (trim * 0.85f);
            hdr += throughput * (direct + emissive);

            if (depth + 1u < 4u) {
                float3 fres = schlick_fresnel(ndotv, float3(0.12f, 0.14f, 0.18f));
                float3 refl_tp = throughput * fres * 0.45f;
                if (fmax(fmax(refl_tp.x, refl_tp.y), refl_tp.z) > 0.04f) {
                    ray_orig = p + n * 2e-3f;
                    ray_dir = normalize(reflect(ray_dir, n));
                    throughput = refl_tp;
                    continue;
                }
            }
            break;
        } else if (hit.geom_id == GEOM_SPHERE) {
            uint s_idx = hit.prim_idx;
            MetalSphere sph = root->spheres[s_idx];
            float3 n = normalize(p - sph.center_radius.xyz);
            if (dot(n, ray_dir) > 0.0f) {
                n = -n;
            }
            float ndotv = saturate(dot(n, view_dir));
            uint mat_kind = sph.mat_meta.x;

            if (mat_kind == SPHERE_MAT_MIRROR_CHROME) {
                float3 albedo = float3(0.92f, 0.95f, 0.99f);
                float3 direct = eval_direct_pbr(root, p, n, view_dir, albedo, 0.98f, 0.04f, sun_dir, int(s_idx));
                hdr += throughput * (direct * 0.35f);

                if (depth + 1u < 4u) {
                    float3 fres = schlick_fresnel(ndotv, albedo);
                    float3 refl_tp = throughput * fres * 0.94f;
                    if (fmax(fmax(refl_tp.x, refl_tp.y), refl_tp.z) > 0.03f) {
                        ray_orig = p + n * 2e-3f;
                        ray_dir = normalize(reflect(ray_dir, n));
                        throughput = refl_tp;
                        continue;
                    }
                }
                break;
            } else if (mat_kind == SPHERE_MAT_BRUSHED_GOLD) {
                uint base = sph.mat_meta.y * 8u;
                float brush = 0.92f + 0.08f * sin(n.y * root->desc_heap[base + 5u] + n.x * 6.0f);
                float3 albedo = float3(root->desc_heap[base + 0u], root->desc_heap[base + 1u], root->desc_heap[base + 2u]) * brush;
                float metallic = root->desc_heap[base + 3u];
                float roughness = root->desc_heap[base + 4u];
                float3 direct = eval_direct_pbr(root, p, n, view_dir, albedo, metallic, roughness, sun_dir, int(s_idx));
                hdr += throughput * direct;

                if (depth + 1u < 4u) {
                    float3 fres = schlick_fresnel(ndotv, albedo);
                    float3 refl_tp = throughput * fres * 0.78f;
                    if (fmax(fmax(refl_tp.x, refl_tp.y), refl_tp.z) > 0.03f) {
                        ray_orig = p + n * 2e-3f;
                        ray_dir = normalize(reflect(ray_dir, n));
                        throughput = refl_tp;
                        continue;
                    }
                }
                break;
            } else if (mat_kind == SPHERE_MAT_IRIDESCENT_CYAN) {
                float shift = safe_pow(1.0f - ndotv, 1.8f);
                float3 albedo = mix(float3(0.06f, 0.78f, 0.88f), float3(0.68f, 0.25f, 0.96f), shift);
                float3 direct = eval_direct_pbr(root, p, n, view_dir, albedo, 0.72f, 0.07f, sun_dir, int(s_idx));
                hdr += throughput * direct;

                if (depth + 1u < 4u) {
                    float3 fres = schlick_fresnel(ndotv, mix(float3(0.14f, 0.35f, 0.42f), albedo, 0.65f));
                    float3 refl_tp = throughput * fres * 0.84f;
                    if (fmax(fmax(refl_tp.x, refl_tp.y), refl_tp.z) > 0.03f) {
                        ray_orig = p + n * 2e-3f;
                        ray_dir = normalize(reflect(ray_dir, n));
                        throughput = refl_tp;
                        continue;
                    }
                }
                break;
            } else {
                float core = safe_pow(ndotv, 1.4f);
                float3 glow = mix(float3(2.8f, 0.65f, 0.32f), float3(5.8f, 2.8f, 1.2f), core);
                hdr += throughput * glow;
                break;
            }
        } else {
            break;
        }
    }

    return hdr;
}

kernel void render_2040_scene(
    const device MetalSceneRoot* root [[buffer(0)]],
    uint2 gid [[thread_position_in_grid]]
) {
    if (gid.x >= root->width || gid.y >= root->height) {
        return;
    }

    float w_f = float(root->width);
    float h_f = float(root->height);
    float3 cam_pos = root->camera_pos.xyz;
    float tan_half_fov = root->camera_pos.w;
    float3 cam_fwd = root->camera_fwd.xyz;
    float aspect = root->camera_fwd.w;
    float3 cam_right = root->camera_right.xyz;
    float exposure = root->camera_right.w;
    float3 cam_up = root->camera_up.xyz;
    float3 sun_dir = root->sun_dir.xyz;

    float3 hdr = float3(0.0f);
    if (root->samples_per_pixel == 4u) {
        for (uint s = 0u; s < 4u; ++s) {
            float2 off = RGSS4_OFFSETS[s];
            float ndc_x = 2.0f * ((float(gid.x) + 0.5f + off.x) / w_f) - 1.0f;
            float ndc_y = 1.0f - 2.0f * ((float(gid.y) + 0.5f + off.y) / h_f);
            float3 ray_dir = normalize(
                cam_fwd + cam_right * (ndc_x * aspect * tan_half_fov) + cam_up * (ndc_y * tan_half_fov)
            );
            hdr += trace_primary_ray(root, cam_pos, ray_dir, sun_dir);
        }
        hdr *= 0.25f;
    } else {
        float ndc_x = 2.0f * ((float(gid.x) + 0.5f) / w_f) - 1.0f;
        float ndc_y = 1.0f - 2.0f * ((float(gid.y) + 0.5f) / h_f);
        float3 ray_dir = normalize(
            cam_fwd + cam_right * (ndc_x * aspect * tan_half_fov) + cam_up * (ndc_y * tan_half_fov)
        );
        hdr = trace_primary_ray(root, cam_pos, ray_dir, sun_dir);
    }

    float vx = (float(gid.x) + 0.5f) / w_f - 0.5f;
    float vy = (float(gid.y) + 0.5f) / h_f - 0.5f;
    float vig = 1.0f - 0.22f * (vx * vx + vy * vy);
    float3 c = hdr * (exposure * vig);

    uint out_idx = (gid.y * root->width + gid.x) * 4u;
    root->framebuffer[out_idx + 0u] = linear_to_srgb_u8(aces_tonemap_channel(c.x));
    root->framebuffer[out_idx + 1u] = linear_to_srgb_u8(aces_tonemap_channel(c.y));
    root->framebuffer[out_idx + 2u] = linear_to_srgb_u8(aces_tonemap_channel(c.z));
    root->framebuffer[out_idx + 3u] = 255u;
}
"#;

struct MetalRenderReport {
    device_name: String,
    has_unified_memory: bool,
    working_set_bytes: u64,
    width: usize,
    height: usize,
    samples_per_pixel: u32,
    root_gpu_addr: u64,
    tri_gpu_addr: u64,
    sph_gpu_addr: u64,
    desc_gpu_addr: u64,
    fb_gpu_addr: u64,
    min_gpu_ns: u64,
    median_gpu_ns: u64,
    median_host_ns: u64,
}

struct OracleDiffReport {
    compared_pixels: usize,
    mean_abs_channel_diff: f64,
    psnr_db: f64,
    est_total_rays: f64,
}

fn render_scene_metal(
    width: usize,
    height: usize,
    samples_per_pixel: u32,
    scene_root: &SceneRoot,
    desc_heap: &DescriptorHeap<'_>,
    tris: &[Triangle; 38],
    tri_normals: &[Vec3; 38],
    spheres: &[Sphere; 4],
) -> Result<(Vec<u8>, MetalRenderReport), String> {
    let device = MetalDevice::system_default()
        .map_err(|e| format!("MetalDevice::system_default failed: {e}"))?;
    let info = device.info();
    let device_name = info.name.as_str().to_owned();
    let has_unified_memory = info.has_unified_memory;
    let working_set_bytes = info.recommended_max_working_set_bytes;

    // Buffer #1: packed triangle geometry (20 crystal + 18 pedestal = 38 triangles).
    let mut tri_buf = device
        .new_buffer_shared(tris.len() * core::mem::size_of::<MetalTriangle>())
        .map_err(|e| format!("failed to allocate Metal triangles buffer: {e}"))?;
    {
        let dst = tri_buf
            .try_as_mut_slice::<MetalTriangle>()
            .map_err(|e| format!("failed to map MetalTriangle buffer: {e}"))?;
        for (i, (tri, norm)) in tris.iter().zip(tri_normals.iter()).enumerate() {
            dst[i] = MetalTriangle {
                v0: [tri.v0.x, tri.v0.y, tri.v0.z, 0.0],
                v1: [tri.v1.x, tri.v1.y, tri.v1.z, 0.0],
                v2: [tri.v2.x, tri.v2.y, tri.v2.z, 0.0],
                normal: [norm.x, norm.y, norm.z, 0.0],
                meta: [tri.geometry_index, tri.primitive_index, 0, 0],
            };
        }
    }

    // Buffer #2: packed procedural spheres (4 spheres).
    let mut sph_buf = device
        .new_buffer_shared(spheres.len() * core::mem::size_of::<MetalSphere>())
        .map_err(|e| format!("failed to allocate Metal spheres buffer: {e}"))?;
    {
        let dst = sph_buf
            .try_as_mut_slice::<MetalSphere>()
            .map_err(|e| format!("failed to map MetalSphere buffer: {e}"))?;
        for (i, sph) in spheres.iter().enumerate() {
            let (mat_kind, tex_id) = match sph.material {
                SphereMaterial::MirrorChrome => (SPHERE_MAT_MIRROR_CHROME, 0),
                SphereMaterial::BrushedGold(id) => (SPHERE_MAT_BRUSHED_GOLD, id.index()),
                SphereMaterial::IridescentCyan => (SPHERE_MAT_IRIDESCENT_CYAN, 0),
                SphereMaterial::EmissiveOrb => (SPHERE_MAT_EMISSIVE_ORB, 0),
            };
            dst[i] = MetalSphere {
                center_radius: [sph.center.x, sph.center.y, sph.center.z, sph.radius],
                mat_meta: [mat_kind, tex_id, 0, 0],
            };
        }
    }

    // Buffer #3: bindless 256-bit `TexDesc256` descriptor heap (8 * 32 = 256 bytes).
    let mut desc_bytes = [0u8; 8 * 32];
    for slot in 0..8u32 {
        if let Some(desc) = desc_heap.read(TexId::new(slot)) {
            let base = to_usize(slot) * 32;
            desc_bytes[base..base + 32].copy_from_slice(desc.as_bytes());
        }
    }
    let desc_buf = device
        .new_buffer_from_bytes(&desc_bytes)
        .map_err(|e| format!("failed to upload Metal desc_heap buffer: {e}"))?;

    // Buffer #4: RGBA8 framebuffer in unified memory (`StorageModeShared`, zero-copy readback).
    let fb_len = width
        .checked_mul(height)
        .and_then(|pixels| pixels.checked_mul(4))
        // The shader indexes RGBA bytes with a 32-bit uint.
        .filter(|&bytes| bytes > 0 && u32::try_from(bytes).is_ok() && bytes <= isize::MAX.unsigned_abs())
        .ok_or_else(|| format!("invalid Metal framebuffer size {width}x{height}"))?;
    let fb_buf = device
        .new_buffer_shared(fb_len)
        .map_err(|e| format!("failed to allocate Metal framebuffer: {e}"))?;

    // Buffer #5 (`[[buffer(0)]]` ONLY): Aaltonen single-root-pointer struct with real 64-bit GPU addresses.
    let cam_pos = scene_root.camera_pos.xyz();
    let cam_fwd = normalize(scene_root.camera_fwd.xyz());
    let cam_right = normalize(cross(cam_fwd, vec3(0.0, 1.0, 0.0)));
    let cam_up = cross(cam_right, cam_fwd);
    let tan_half_fov = sin(scene_root.camera_pos.w * 0.5) / cos(scene_root.camera_pos.w * 0.5);
    let aspect = f32_from_usize(width) / f32_from_usize(height);
    let sun_dir = normalize(scene_root.sun_dir.xyz());
    let exposure = scene_root.sun_dir.w;

    let mut root_buf = device
        .new_buffer_shared(core::mem::size_of::<MetalSceneRoot>())
        .map_err(|e| format!("failed to allocate MetalSceneRoot buffer: {e}"))?;
    let root_payload = MetalSceneRoot {
        triangles: tri_buf.gpu_address(),
        spheres: sph_buf.gpu_address(),
        desc_heap: desc_buf.gpu_address(),
        framebuffer: fb_buf.gpu_address(),
        camera_pos: [cam_pos.x, cam_pos.y, cam_pos.z, tan_half_fov],
        camera_fwd: [cam_fwd.x, cam_fwd.y, cam_fwd.z, aspect],
        camera_right: [cam_right.x, cam_right.y, cam_right.z, exposure],
        camera_up: [cam_up.x, cam_up.y, cam_up.z, 0.0],
        sun_dir: [sun_dir.x, sun_dir.y, sun_dir.z, 0.0],
        scene_aabb_min: [SCENE_AABB_MIN.x, SCENE_AABB_MIN.y, SCENE_AABB_MIN.z, 0.0],
        scene_aabb_max: [SCENE_AABB_MAX.x, SCENE_AABB_MAX.y, SCENE_AABB_MAX.z, 0.0],
        width: u32::try_from(width).map_err(|e| format!("invalid Metal width: {e}"))?,
        height: u32::try_from(height).map_err(|e| format!("invalid Metal height: {e}"))?,
        tri_count: u32::try_from(tris.len()).map_err(|e| format!("too many triangles: {e}"))?,
        sphere_count: u32::try_from(spheres.len()).map_err(|e| format!("too many spheres: {e}"))?,
        tex_base_floor: scene_root.tex_base_floor,
        tex_base_gold: scene_root.tex_base_gold,
        tex_base_sky: scene_root.tex_base_sky,
        samples_per_pixel,
    };
    root_buf
        .try_as_mut_slice::<MetalSceneRoot>()
        .map_err(|e| format!("failed to map MetalSceneRoot buffer: {e}"))?
        .copy_from_slice(&[root_payload]);

    let kernel = device
        .compile_msl(METAL_RENDER_2040_MSL, "render_2040_scene")
        .map_err(|e| format!("MSL compile failed for render_2040_scene: {e}"))?;

    let resident = [&tri_buf, &sph_buf, &desc_buf, &fb_buf];
    let threadgroups = [width.div_ceil(TILE_DIM), height.div_ceil(TILE_DIM), 1];
    let threads_per_tg = [TILE_DIM, TILE_DIM, 1];

    // 1 warmup dispatch + 5 timed dispatches.
    device
        .dispatch_root(&kernel, &root_buf, &resident, threadgroups, threads_per_tg)
        .map_err(|e| format!("Metal warmup dispatch failed: {e}"))?;

    let mut gpu_ns_samples = [0u64; 5];
    let mut host_ns_samples = [0u64; 5];
    for i in 0..5 {
        let timing = device
            .dispatch_root(&kernel, &root_buf, &resident, threadgroups, threads_per_tg)
            .map_err(|e| format!("Metal timed dispatch {i} failed: {e}"))?;
        gpu_ns_samples[i] = timing.gpu_elapsed_ns;
        host_ns_samples[i] = timing.host_elapsed_ns;
    }
    gpu_ns_samples.sort_unstable();
    host_ns_samples.sort_unstable();

    // Zero-copy readback from unified memory RGBA8 -> RGB24 for PNG encoding.
    let rgba = fb_buf
        .try_as_slice::<u8>()
        .map_err(|e| format!("failed to map Metal framebuffer: {e}"))?;
    let mut rgb = Vec::with_capacity(fb_len / 4 * 3);
    for px in rgba.chunks_exact(4) {
        rgb.push(px[0]);
        rgb.push(px[1]);
        rgb.push(px[2]);
    }

    let report = MetalRenderReport {
        device_name,
        has_unified_memory,
        working_set_bytes,
        width,
        height,
        samples_per_pixel,
        root_gpu_addr: root_buf.gpu_address(),
        tri_gpu_addr: tri_buf.gpu_address(),
        sph_gpu_addr: sph_buf.gpu_address(),
        desc_gpu_addr: desc_buf.gpu_address(),
        fb_gpu_addr: fb_buf.gpu_address(),
        min_gpu_ns: gpu_ns_samples[0],
        median_gpu_ns: gpu_ns_samples[2],
        median_host_ns: host_ns_samples[2],
    };

    Ok((rgb, report))
}

/// Evaluates one pixel on CPU with the exact same shading and bounce rules as `render_scene`,
/// returning RGB8 and the number of primary+bounce rays traced for that pixel.
fn render_cpu_pixel(
    px: usize,
    py: usize,
    width: usize,
    height: usize,
    scene_root: &SceneRoot,
    desc_heap: &DescriptorHeap<'_>,
    floor_params: &[f32; 8],
    sky_params: &[f32; 8],
    tlas: &Tlas,
    tri_normals: &[Vec3; 38],
    spheres: &[Sphere; 4],
) -> ([u8; 3], u64) {
    let cam_pos = scene_root.camera_pos.xyz();
    let cam_fwd = normalize(scene_root.camera_fwd.xyz());
    let cam_right = normalize(cross(cam_fwd, vec3(0.0, 1.0, 0.0)));
    let cam_up = cross(cam_right, cam_fwd);
    let tan_half_fov = sin(scene_root.camera_pos.w * 0.5) / cos(scene_root.camera_pos.w * 0.5);
    let aspect = f32_from_usize(width) / f32_from_usize(height);
    let sun_dir = normalize(scene_root.sun_dir.xyz());
    let exposure = scene_root.sun_dir.w;

    let ndc_x = 2.0 * ((f32_from_usize(px) + 0.5) / f32_from_usize(width)) - 1.0;
    let ndc_y = 1.0 - 2.0 * ((f32_from_usize(py) + 0.5) / f32_from_usize(height));
    let mut origin = cam_pos;
    let mut dir = normalize(
        cam_fwd + cam_right * (ndc_x * aspect * tan_half_fov) + cam_up * (ndc_y * tan_half_fov),
    );
    let mut throughput = Vec3::splat(1.0);
    let mut hdr = Vec3::splat(0.0);
    let mut rays_traced = 0u64;

    for depth in 0..MAX_BOUNCE_WAVES {
        rays_traced += 1;
        let ray = Ray { origin, dir, tmin: 1e-3, tmax: 90.0 };
        let tlas_hit = trace_tlas_unified(tlas, spheres, ray);
        let mut closest_t = tlas_hit.map_or(90.0f32, |h| h.t);

        let mut hit_floor = false;
        if abs(dir.y) > 1e-6 {
            let t_fl = -origin.y / dir.y;
            if t_fl > 1e-3 && t_fl < closest_t {
                closest_t = t_fl;
                hit_floor = true;
            }
        }

        if hit_floor {
            let p = origin + dir * closest_t;
            let n = vec3(0.0, 1.0, 0.0);
            let view_dir = -dir;
            let (albedo, emissive, roughness, grid_fade) =
                eval_floor_material(p, closest_t, floor_params);
            let direct = eval_direct_pbr(
                p, n, view_dir, albedo, 0.15, roughness, sun_dir, tlas, spheres, None,
            );
            let fog = exp(-closest_t * 0.026);
            let horizon_sky = eval_sky(normalize(vec3(dir.x, 0.015, dir.z)), sky_params, sun_dir);
            let shaded = lerp(horizon_sky, direct + emissive, fog);
            hdr += throughput * shaded;

            if depth + 1 < MAX_BOUNCE_WAVES && closest_t < 18.0 {
                let ndotv = saturate(dot(n, view_dir));
                let fres =
                    schlick_fresnel(ndotv, vec3(0.08, 0.09, 0.12)) * (0.62 * grid_fade * fog);
                let refl_tp = throughput * fres;
                if refl_tp.x.max(refl_tp.y).max(refl_tp.z) > 0.03 {
                    origin = p + n * 2e-3;
                    dir = normalize(reflect(dir, n));
                    throughput = refl_tp;
                    continue;
                }
            }
            break;
        }

        let Some(hit) = tlas_hit else {
            hdr += throughput * eval_sky(dir, sky_params, sun_dir);
            break;
        };

        let p = origin + dir * hit.t;
        let view_dir = -dir;

        match hit.geometry_index {
            GEOM_CRYSTAL => {
                let mut n = tri_normals[to_usize(hit.primitive_index)];
                if dot(n, dir) > 0.0 {
                    n = -n;
                }
                let u = hit.barycentrics.x;
                let v = hit.barycentrics.y;
                let edge = u.min(v).min(1.0 - u - v);
                let edge_glow = 1.0 - smoothstep(0.0, 0.045, edge);

                let ndotv = saturate(dot(n, view_dir));
                let irid =
                    lerp(vec3(0.24, 0.72, 1.00), vec3(0.84, 0.34, 1.00), pow(1.0 - ndotv, 2.2));
                let albedo = irid * 0.75;
                let direct = eval_direct_pbr(
                    p, n, view_dir, albedo, 0.65, 0.08, sun_dir, tlas, spheres, None,
                );
                let emissive = vec3(0.35, 0.92, 1.15) * (edge_glow * 0.75) + irid * 0.14;
                hdr += throughput * (direct + emissive);

                if depth + 1 < MAX_BOUNCE_WAVES {
                    let fres = schlick_fresnel(ndotv, lerp(vec3(0.18, 0.24, 0.35), irid, 0.55));
                    let refl_tp = throughput * fres * 0.85;
                    if refl_tp.x.max(refl_tp.y).max(refl_tp.z) > 0.03 {
                        origin = p + n * 2e-3;
                        dir = normalize(reflect(dir, n));
                        throughput = refl_tp;
                        continue;
                    }
                }
                break;
            }
            GEOM_PEDESTAL => {
                let mut n = tri_normals[to_usize(hit.primitive_index)];
                if dot(n, dir) > 0.0 {
                    n = -n;
                }
                let ndotv = saturate(dot(n, view_dir));
                let albedo = vec3(0.11, 0.13, 0.18);
                let direct = eval_direct_pbr(
                    p, n, view_dir, albedo, 0.72, 0.24, sun_dir, tlas, spheres, None,
                );
                let trim = smoothstep(0.39, 0.42, p.y)
                    * smoothstep(0.76, 0.86, sqrt(p.x * p.x + p.z * p.z));
                let emissive = vec3(0.18, 0.85, 1.00) * (trim * 0.85);
                hdr += throughput * (direct + emissive);

                if depth + 1 < MAX_BOUNCE_WAVES {
                    let fres = schlick_fresnel(ndotv, vec3(0.12, 0.14, 0.18));
                    let refl_tp = throughput * fres * 0.45;
                    if refl_tp.x.max(refl_tp.y).max(refl_tp.z) > 0.04 {
                        origin = p + n * 2e-3;
                        dir = normalize(reflect(dir, n));
                        throughput = refl_tp;
                        continue;
                    }
                }
                break;
            }
            GEOM_SPHERE => {
                let s_idx = to_usize(hit.primitive_index);
                let sphere = &spheres[s_idx];
                let mut n = normalize(p - sphere.center);
                if dot(n, dir) > 0.0 {
                    n = -n;
                }
                let ndotv = saturate(dot(n, view_dir));

                match sphere.material {
                    SphereMaterial::MirrorChrome => {
                        let albedo = vec3(0.92, 0.95, 0.99);
                        let direct = eval_direct_pbr(
                            p,
                            n,
                            view_dir,
                            albedo,
                            0.98,
                            0.04,
                            sun_dir,
                            tlas,
                            spheres,
                            Some(s_idx),
                        );
                        hdr += throughput * (direct * 0.35);

                        if depth + 1 < MAX_BOUNCE_WAVES {
                            let fres = schlick_fresnel(ndotv, albedo);
                            let refl_tp = throughput * fres * 0.94;
                            if refl_tp.x.max(refl_tp.y).max(refl_tp.z) > 0.03 {
                                origin = p + n * 2e-3;
                                dir = normalize(reflect(dir, n));
                                throughput = refl_tp;
                                continue;
                            }
                        }
                        break;
                    }
                    SphereMaterial::BrushedGold(tex_id) => {
                        let gold_params =
                            decode_tex_desc(must_some(desc_heap.read(tex_id), "TexId(1) present"));
                        let brush = 0.92 + 0.08 * sin(n.y * gold_params[5] + n.x * 6.0);
                        let albedo = vec3(gold_params[0], gold_params[1], gold_params[2]) * brush;
                        let direct = eval_direct_pbr(
                            p,
                            n,
                            view_dir,
                            albedo,
                            gold_params[3],
                            gold_params[4],
                            sun_dir,
                            tlas,
                            spheres,
                            Some(s_idx),
                        );
                        hdr += throughput * direct;

                        if depth + 1 < MAX_BOUNCE_WAVES {
                            let fres = schlick_fresnel(ndotv, albedo);
                            let refl_tp = throughput * fres * 0.78;
                            if refl_tp.x.max(refl_tp.y).max(refl_tp.z) > 0.03 {
                                origin = p + n * 2e-3;
                                dir = normalize(reflect(dir, n));
                                throughput = refl_tp;
                                continue;
                            }
                        }
                        break;
                    }
                    SphereMaterial::IridescentCyan => {
                        let shift = pow(1.0 - ndotv, 1.8);
                        let albedo = lerp(vec3(0.06, 0.78, 0.88), vec3(0.68, 0.25, 0.96), shift);
                        let direct = eval_direct_pbr(
                            p,
                            n,
                            view_dir,
                            albedo,
                            0.72,
                            0.07,
                            sun_dir,
                            tlas,
                            spheres,
                            Some(s_idx),
                        );
                        hdr += throughput * direct;

                        if depth + 1 < MAX_BOUNCE_WAVES {
                            let fres =
                                schlick_fresnel(ndotv, lerp(vec3(0.14, 0.35, 0.42), albedo, 0.65));
                            let refl_tp = throughput * fres * 0.84;
                            if refl_tp.x.max(refl_tp.y).max(refl_tp.z) > 0.03 {
                                origin = p + n * 2e-3;
                                dir = normalize(reflect(dir, n));
                                throughput = refl_tp;
                                continue;
                            }
                        }
                        break;
                    }
                    SphereMaterial::EmissiveOrb => {
                        let core = pow(ndotv, 1.4);
                        let glow = lerp(vec3(2.8, 0.65, 0.32), vec3(5.8, 2.8, 1.2), core);
                        hdr += throughput * glow;
                        break;
                    }
                }
            }
            _ => break,
        }
    }

    let vx = (f32_from_usize(px) + 0.5) / f32_from_usize(width) - 0.5;
    let vy = (f32_from_usize(py) + 0.5) / f32_from_usize(height) - 0.5;
    let vig = 1.0 - 0.22 * (vx * vx + vy * vy);
    let c = hdr * (exposure * vig);
    let rgb = [
        linear_to_srgb_u8(aces_tonemap_channel(c.x)),
        linear_to_srgb_u8(aces_tonemap_channel(c.y)),
        linear_to_srgb_u8(aces_tonemap_channel(c.z)),
    ];
    (rgb, rays_traced)
}

fn verify_metal_against_cpu_oracle(
    width: usize,
    height: usize,
    samples_per_pixel: u32,
    gpu_rgb: &[u8],
    scene_root: &SceneRoot,
    desc_heap: &DescriptorHeap<'_>,
    tlas: &Tlas,
    tri_normals: &[Vec3; 38],
    spheres: &[Sphere; 4],
) -> OracleDiffReport {
    let mut sum_abs = 0.0_f64;
    let mut sum_sq = 0.0_f64;
    let compared_pixels: usize;
    let est_total_rays: f64;

    if samples_per_pixel > 1 {
        let floor_params = decode_tex_desc(
            must_some(desc_heap.read(TexId::new(scene_root.tex_base_floor)), "TexId(0) present"),
        );
        let sky_params = decode_tex_desc(
            must_some(desc_heap.read(TexId::new(scene_root.tex_base_sky)), "TexId(2) present"),
        );
        let stride = 16usize;
        let mut count = 0usize;
        let mut sampled_rays = 0u64;
        for py in (0..height).step_by(stride) {
            for px in (0..width).step_by(stride) {
                let (_cpu_px, rays) = render_cpu_pixel(
                    px,
                    py,
                    width,
                    height,
                    scene_root,
                    desc_heap,
                    &floor_params,
                    &sky_params,
                    tlas,
                    tri_normals,
                    spheres,
                );
                count += 1;
                sampled_rays += rays;
            }
        }
        compared_pixels = 0;
        let avg_rays_per_px = f64_from_u64(sampled_rays) / f64_from_usize(count.max(1));
        est_total_rays = avg_rays_per_px * f64_from_usize(width * height);
        return OracleDiffReport {
            compared_pixels,
            mean_abs_channel_diff: 0.0,
            psnr_db: f64::NAN,
            est_total_rays,
        };
    } else if width == WIDTH && height == HEIGHT {
        let (cpu_rgb, wl_stats) = render_scene(scene_root, desc_heap, tlas, tri_normals, spheres);
        compared_pixels = width * height;
        for (&g, &c) in gpu_rgb.iter().zip(cpu_rgb.iter()) {
            let d = (f64::from(g) - f64::from(c)).abs();
            sum_abs += d;
            sum_sq += d * d;
        }
        est_total_rays = f64::from(wl_stats.processed);
    } else {
        let floor_params = decode_tex_desc(
            must_some(desc_heap.read(TexId::new(scene_root.tex_base_floor)), "TexId(0) present"),
        );
        let sky_params = decode_tex_desc(
            must_some(desc_heap.read(TexId::new(scene_root.tex_base_sky)), "TexId(2) present"),
        );
        let stride = 8usize;
        let mut count = 0usize;
        let mut sampled_rays = 0u64;
        for py in (0..height).step_by(stride) {
            for px in (0..width).step_by(stride) {
                let (cpu_px, rays) = render_cpu_pixel(
                    px,
                    py,
                    width,
                    height,
                    scene_root,
                    desc_heap,
                    &floor_params,
                    &sky_params,
                    tlas,
                    tri_normals,
                    spheres,
                );
                let idx = (py * width + px) * 3;
                for ch in 0..3 {
                    let d = (f64::from(gpu_rgb[idx + ch]) - f64::from(cpu_px[ch])).abs();
                    sum_abs += d;
                    sum_sq += d * d;
                }
                count += 1;
                sampled_rays += rays;
            }
        }
        compared_pixels = count;
        let avg_rays_per_px = f64_from_u64(sampled_rays) / f64_from_usize(count.max(1));
        est_total_rays = avg_rays_per_px * f64_from_usize(width * height);
    }

    let channels = f64_from_usize((compared_pixels * 3).max(1));
    let mean_abs_channel_diff = sum_abs / channels;
    let mse = sum_sq / channels;
    let psnr_db = if mse <= 0.0 { f64::INFINITY } else { 10.0 * ((255.0 * 255.0) / mse).log10() };

    OracleDiffReport { compared_pixels, mean_abs_channel_diff, psnr_db, est_total_rays }
}

fn write_metal_report(
    out_path: &str,
    png_len: usize,
    metal_report: &MetalRenderReport,
    oracle_diff: &OracleDiffReport,
    abi_report: &AbiFrameReport,
    verify_report: &VerificationReport,
    shader_report: &ShaderEmitReport,
) -> std::io::Result<()> {
    let min_ms = f64_from_u64(metal_report.min_gpu_ns) / 1e6;
    let median_ns = f64_from_u64(metal_report.median_gpu_ns);
    let med_ms = median_ns / 1e6;
    let host_ms = f64_from_u64(metal_report.median_host_ns) / 1e6;
    let fps = if metal_report.median_gpu_ns > 0 {
        1e9 / median_ns
    } else {
        0.0
    };
    let spp = metal_report.samples_per_pixel.max(1);
    let total_rays = oracle_diff.est_total_rays * f64::from(spp);
    let mrays_per_sec = if metal_report.median_gpu_ns > 0 {
        (total_rays / (median_ns / 1e9)) / 1e6
    } else {
        0.0
    };
    let ram_gib = f64_from_u64(metal_report.working_set_bytes) / (1024.0 * 1024.0 * 1024.0);

    let mut out = std::io::stdout().lock();
    writeln!(out, "=== Blaze 2040 GPU Stack — LIVE Apple Metal GPU Render ===")?;
    writeln!(
        out,
        "Metal GPU        : {} (unified_mem={}, max_working_set={:.1} GiB)",
        metal_report.device_name, metal_report.has_unified_memory, ram_gib
    )?;
    if spp > 1 {
        writeln!(
            out,
            "Output PNG       : {out_path} ({}x{} RGB24, SSAA: {spp}x, {png_len} bytes)",
            metal_report.width, metal_report.height
        )?;
    } else {
        writeln!(
            out,
            "Output PNG       : {out_path} ({}x{} RGB24, {png_len} bytes)",
            metal_report.width, metal_report.height
        )?;
    }
    writeln!(
        out,
        "Single-Root ABI  : [[buffer(0)]]=0x{:016x} -> tris=0x{:016x} sphs=0x{:016x} desc=0x{:016x} fb=0x{:016x}",
        metal_report.root_gpu_addr,
        metal_report.tri_gpu_addr,
        metal_report.sph_gpu_addr,
        metal_report.desc_gpu_addr,
        metal_report.fb_gpu_addr
    )?;
    writeln!(
        out,
        "Metal GPU Timing : min={min_ms:.3} ms | median={med_ms:.3} ms (host={host_ms:.3} ms) | {fps:.1} FPS | {mrays_per_sec:.1} Mrays/s"
    )?;
    if spp > 1 {
        writeln!(
            out,
            "CPU Oracle Diff  : skipped (SSAA: {spp}x rotated-grid supersampling active)"
        )?;
    } else {
        writeln!(
            out,
            "CPU Oracle Diff  : pixels={} | mean_abs_channel_diff={:.4} / 255 | PSNR={:.2} dB",
            oracle_diff.compared_pixels, oracle_diff.mean_abs_channel_diff, oracle_diff.psnr_db
        )?;
    }
    writeln!(
        out,
        "Thin PSO Key     : before=0x{:016x} after_mirror=0x{:016x} (identical={})",
        abi_report.pso_key_before.raw(),
        abi_report.pso_key_after.raw(),
        abi_report.pso_key_before == abi_report.pso_key_after
    )?;
    writeln!(
        out,
        "Schedule Proof   : target={} shared_bytes={} total_threads={}",
        verify_report.m4_schedule.target(),
        verify_report.m4_schedule.shared_bytes_used(),
        verify_report.m4_schedule.total_threads()
    )?;
    writeln!(
        out,
        "Unified PL Stack : TV={}x{} | CPU_ranks=(AoSoA={}, SME2_ZA={}) | SPMD_sum={} | Exo_loops={} | Futhark={:?} | DPS_sum={} | LIR_MSL41={} B (barriers={}, static_loops={})",
        verify_report.tv_threads,
        verify_report.tv_vals_per_thread,
        verify_report.cpu_aosoa_rank,
        verify_report.cpu_sme_za_rank,
        verify_report.spmd_subgroup_sum,
        verify_report.exo_loops_after_split,
        verify_report.flatten_version,
        verify_report.dps_checksum,
        verify_report.lir_msl_bytes,
        verify_report.lir_safety_cert.uniform_barriers,
        verify_report.lir_safety_cert.statically_bounded_loops,
    )?;
    writeln!(
        out,
        "Emitted Shaders  : compute(key=0x{:016x}) MSL={} B / WGSL={} B | fragment(key=0x{:016x}) MSL={} B / WGSL={} B",
        shader_report.compute_key.raw(),
        shader_report.compute_msl_bytes,
        shader_report.compute_wgsl_bytes,
        shader_report.fragment_key.raw(),
        shader_report.fragment_msl_bytes,
        shader_report.fragment_wgsl_bytes
    )
}

struct CliArgs {
    use_metal: bool,
    width: usize,
    height: usize,
    samples_per_pixel: u32,
    out_path: String,
}

fn parse_cli_args() -> Result<CliArgs, String> {
    let mut use_metal = false;
    let mut width = WIDTH;
    let mut height = HEIGHT;
    let mut samples_per_pixel = 1u32;
    let mut out_path: Option<String> = None;

    for arg in env::args().skip(1) {
        match arg.as_str() {
            "--metal" => use_metal = true,
            "--cpu" => use_metal = false,
            "--1280x720" => {
                width = 1280;
                height = 720;
            }
            "--1920x1080" => {
                width = 1920;
                height = 1080;
            }
            "--ssaa4" => {
                samples_per_pixel = 4;
            }
            flag if flag.starts_with('-') => {
                return Err(format!(
                    "unknown flag '{flag}' (expected --metal, --cpu, --1280x720, --1920x1080, --ssaa4)"
                ));
            }
            path => {
                out_path = Some(path.to_owned());
            }
        }
    }

    if !use_metal && (width != WIDTH || height != HEIGHT || samples_per_pixel != 1) {
        return Err("--1280x720, --1920x1080 and --ssaa4 require --metal".to_owned());
    }

    Ok(CliArgs {
        use_metal,
        width,
        height,
        samples_per_pixel,
        out_path: out_path.unwrap_or_else(|| "poc_2040_render.png".to_owned()),
    })
}

fn main() -> ExitCode {
    let args = match parse_cli_args() {
        Ok(parsed) => parsed,
        Err(err) => {
            drop(writeln!(std::io::stderr().lock(), "error: {err}"));
            return ExitCode::FAILURE;
        }
    };

    let cam_pos = vec3(0.0, 2.05, 6.20);
    let cam_fwd = normalize(vec3(0.0, 0.95, 0.0) - cam_pos);
    let sun_dir = normalize(vec3(-0.36, 0.09, -0.928));

    // Step 1: Clean-slate `gpu::abi` frame setup (single `RootPtr`, 32-bit `TexId` heap,
    // minimal `HazardTracker` barriers, thin PSO key stability, bounded `spawn_wave`).
    let mut frame_mem = [0u8; 256];
    let mut heap_storage = [TexDesc256::ZERO; 8];
    let mut desc_heap = DescriptorHeap::new(&mut heap_storage, GpuAddr::new(0x0001_8000_0000));
    let (abi_report, scene_root) =
        setup_abi_frame(&mut frame_mem, &mut desc_heap, cam_pos, cam_fwd, sun_dir);

    // Step 2: Static XOR-swizzled layout bank-conflict proofs + Apple M4 schedule verification.
    let verify_report = verify_layouts_and_schedule();

    // Step 3: Build scene geometry (20 crystal + 18 pedestal triangles + 4 procedural spheres).
    let (tris, tri_normals) = build_scene_mesh();
    let (spheres, aabbs) = build_spheres(TexId::new(scene_root.tex_base_gold));
    let tlas = Tlas::from_geometry(&tris, &aabbs);

    if args.use_metal {
        // LIVE Apple Metal GPU path — NO SILENT FALLBACK on failure.
        let (rgb, metal_report) = match render_scene_metal(
            args.width,
            args.height,
            args.samples_per_pixel,
            &scene_root,
            &desc_heap,
            &tris,
            &tri_normals,
            &spheres,
        ) {
            Ok(res) => res,
            Err(err) => {
                drop(writeln!(
                    std::io::stderr().lock(),
                    "error: live Metal GPU render failed: {err}"
                ));
                return ExitCode::FAILURE;
            }
        };

        let png_bytes = match encode_png_rgb24(args.width, args.height, &rgb) {
            Ok(bytes) => bytes,
            Err(err) => {
                drop(writeln!(std::io::stderr().lock(), "error: PNG encoding failed: {err}"));
                return ExitCode::FAILURE;
            }
        };
        if let Err(err) = fs::write(&args.out_path, &png_bytes) {
            drop(writeln!(
                std::io::stderr().lock(),
                "error: failed to write {}: {err}",
                args.out_path
            ));
            return ExitCode::FAILURE;
        }

        let oracle_diff = verify_metal_against_cpu_oracle(
            args.width,
            args.height,
            args.samples_per_pixel,
            &rgb,
            &scene_root,
            &desc_heap,
            &tlas,
            &tri_normals,
            &spheres,
        );
        let shader_report = emit_scene_shaders();
        if write_metal_report(
            &args.out_path,
            png_bytes.len(),
            &metal_report,
            &oracle_diff,
            &abi_report,
            &verify_report,
            &shader_report,
        )
        .is_err()
        {
            return ExitCode::FAILURE;
        }
        return ExitCode::SUCCESS;
    }

    // Default / `--cpu`: existing wave-compacted CPU renderer via `gpu::worklist::run_worklist`.
    let (rgb, wl_stats) = render_scene(&scene_root, &desc_heap, &tlas, &tri_normals, &spheres);

    // Step 4: Zero-dep pure-Rust uncompressed-deflate PNG encoding + write to disk.
    let png_bytes = match encode_png_rgb24(WIDTH, HEIGHT, &rgb) {
        Ok(bytes) => bytes,
        Err(err) => {
            drop(writeln!(std::io::stderr().lock(), "error: PNG encoding failed: {err}"));
            return ExitCode::FAILURE;
        }
    };
    if let Err(err) = fs::write(&args.out_path, &png_bytes) {
        drop(writeln!(std::io::stderr().lock(), "error: failed to write {}: {err}", args.out_path));
        return ExitCode::FAILURE;
    }

    // Step 5: Emit clean-slate MSL 2.4 & WGSL shaders and print concise verification summary.
    let shader_report = emit_scene_shaders();
    if write_report(
        &args.out_path,
        png_bytes.len(),
        &abi_report,
        &verify_report,
        &wl_stats,
        &shader_report,
    )
    .is_err()
    {
        return ExitCode::FAILURE;
    }

    ExitCode::SUCCESS
}
