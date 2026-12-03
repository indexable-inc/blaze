//! Graphical Proof-of-Concept Renderer exercising the full 2040 `gpu` stack:
//! - Aaltonen clean-slate `gpu::abi` (`GpuFrameAlloc`, `RootPtr`, 32-bit bindless `TexId`
//!   `DescriptorHeap`, `HazardTracker` auto-synthesized `BarrierCmd`s, `TimelineSignal` split
//!   barriers, thin PSO `PipelineKey` stability across mirrored `DynamicDrawState`, and
//!   TDR-bounded `UnifiedCmdBuf::spawn_wave`).
//! - CuTe-style XOR-swizzled `gpu::layout` (`check_bank_conflicts` → `ConflictFreeProof` on
//!   `BankConfig::APPLE_32` and `BankConfig::NVIDIA_32`) and multi-vendor `gpu::schedule`
//!   (`verify_schedule` on `TargetModel::APPLE_M4`).
//! - Hardware-style `gpu::ray` (`HostTlas`, `Tlas::trace`, `RayQuery` over triangle mesh +
//!   procedural sphere AABBs) executed wave-by-wave through persistent `gpu::worklist::run_worklist`.
//! - Zero-dependency pure-Rust RGB24 PNG encoder outputting a 640×360 ACES-tonemapped render.
//! - Clean-slate MSL 2.4 & WGSL shader emission via `gpu::emit_abi`.

use core::f32::consts::PI;
use gpu::abi::{
    BarrierCmd, BlendState, CmdError, CullMode, DepthFormat, DepthStencilState, DescriptorHeap, DynamicDrawState,
    GpuAddr, GpuFrameAlloc, HazardFlags, PipelineKey, PixelFormat, RasterState, RootPtr, ScissorRect, StageFlags,
    StageReadKind, StageWriteKind, TexDesc256, TexId, ThinRasterDesc, UnifiedCmdBuf, Viewport,
};
use gpu::emit::StackWriter;
use gpu::emit_abi::{
    RootField, RootFieldTy, UnifiedKernelDesc, UnifiedKernelKind, emit_unified_msl, emit_unified_wgsl,
};
use gpu::layout::{AccessAxis, BankConfig, ConflictFreeProof, Layout, Swizzle, check_bank_conflicts};
use gpu::math::{
    abs, cos, cross, dot, exp, floor, fract, lerp, normalize, pow, reflect, saturate, sin, smoothstep, sqrt,
};
use gpu::ray::{Candidate, Hit, ProceduralAabb, Ray, RayFlags, RayQuery, Tlas, Triangle};
use gpu::schedule::{OptGoal, Schedule, TargetModel, VerifiedSchedule, verify_schedule};
use gpu::vec::{Vec3, Vec4, vec3};
use gpu::worklist::{WorklistStats, run_worklist};
use std::env;
use std::fs;
use std::io::Write as _;
use std::process::ExitCode;

const WIDTH: usize = 640;
const HEIGHT: usize = 360;
const TILE_DIM: usize = 16;
const MAX_BOUNCE_WAVES: u32 = 4;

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
    let raw = addr.raw();
    [raw as u32, (raw >> 32) as u32]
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
    pixel_idx: u32,
    origin: Vec3,
    dir: Vec3,
    throughput: Vec3,
    depth: u8,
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

/// Summary of static layout & multi-vendor schedule proofs.
struct VerificationReport {
    apple_row_proof: ConflictFreeProof,
    apple_col_proof: ConflictFreeProof,
    nvidia_row_proof: ConflictFreeProof,
    nvidia_col_proof: ConflictFreeProof,
    m4_schedule: VerifiedSchedule,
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
    desc_heap
        .write(tex_floor, encode_tex_desc([0.025, 0.032, 0.058, 0.08, 0.88, 1.00, 0.14, 1.0]))
        .expect("TexId(0) fits descriptor heap");
    // TexId(1): Brushed metallic gold/amber [albedo_rgb, metallic, roughness, brush_freq, clearcoat, ior]
    desc_heap
        .write(tex_gold, encode_tex_desc([1.00, 0.75, 0.30, 0.94, 0.16, 48.0, 0.35, 1.5]))
        .expect("TexId(1) fits descriptor heap");
    // TexId(2): Twilight gradient sky [zenith_rgb, horizon_rgb, sun_intensity, glow_power]
    desc_heap
        .write(tex_sky, encode_tex_desc([0.025, 0.042, 0.165, 0.96, 0.35, 0.22, 1.85, 14.0]))
        .expect("TexId(2) fits descriptor heap");

    let tex_floor_addr = desc_heap.gpu_addr_of(tex_floor).expect("floor descriptor addr");
    let tex_gold_addr = desc_heap.gpu_addr_of(tex_gold).expect("gold descriptor addr");
    let tex_sky_addr = desc_heap.gpu_addr_of(tex_sky).expect("sky descriptor addr");

    let tlas_gpu_addr = GpuAddr::new(0x0002_0000_0000);
    let timeline_addr = GpuAddr::new(0x0003_0000_0000);

    let scene_root = SceneRoot {
        camera_pos: cam_pos.extend(42.0 * PI / 180.0),
        camera_fwd: cam_fwd.extend(WIDTH as f32 / HEIGHT as f32),
        sun_dir: sun_dir.extend(1.18),
        desc_heap_addr: split_gpu_addr(desc_heap.gpu_base()),
        tlas_addr: split_gpu_addr(tlas_gpu_addr),
        tex_base_floor: tex_floor.index(),
        tex_base_gold: tex_gold.index(),
        tex_base_sky: tex_sky.index(),
        frame_dims_packed: ((WIDTH as u32) << 16) | (HEIGHT as u32),
    };

    // Bump-allocate `SceneRoot` at 16-byte GPU alignment -> single 64-bit `RootPtr`.
    let mut alloc = GpuFrameAlloc::new(frame_mem, GpuAddr::new(0x0001_0000_0000));
    let root_ptr: RootPtr<'_, SceneRoot> = alloc.alloc(&scene_root).expect("SceneRoot fits GpuFrameAlloc");
    assert!(root_ptr.addr().is_aligned(16), "RootPtr must be 16-byte aligned");

    // Thin PSO state: verify mirroring `DynamicDrawState` keeps `PipelineKey` bit-identical.
    let raster_desc = ThinRasterDesc::single_color(PixelFormat::Rgba16Float, Some(DepthFormat::Depth32Float));
    let normal_raster = RasterState {
        shader_hash: 0x2040_BEEF_CAFE_0001,
        raster: raster_desc,
        depth_stencil: DepthStencilState::REVERSE_Z,
        blend: BlendState::OPAQUE,
        dynamic: DynamicDrawState {
            cull_mode: CullMode::Back,
            front_face_ccw: true,
            viewport: Viewport::new(WIDTH as f32, HEIGHT as f32),
            scissor: ScissorRect::new(WIDTH as u32, HEIGHT as u32),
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
    assert_eq!(pso_key_before, pso_key_after, "mirroring dynamic state must never change PipelineKey");

    // Record GPU-driven frame in `UnifiedCmdBuf<16>` with auto-synthesized minimal barriers.
    let ray_pso = PipelineKey::for_compute(0x2040_C0DE_0001_51AD);
    let mut cmd: UnifiedCmdBuf<'_, 16> = UnifiedCmdBuf::for_frame(&alloc);

    // Wave 0 compute dispatch -> coherent compute->compute barrier (`HazardFlags::NONE`).
    cmd.dispatch(
        ray_pso,
        root_ptr,
        [WIDTH.div_ceil(TILE_DIM) as u32, HEIGHT.div_ceil(TILE_DIM) as u32, 1],
    )
    .expect("primary ray dispatch");
    cmd.hazards_mut().record_write(StageFlags::COMPUTE, StageWriteKind::ComputeBuffer);

    let compute_barrier = cmd
        .auto_barrier(StageFlags::COMPUTE, StageReadKind::ComputeBuffer)
        .expect("compute auto_barrier")
        .expect("compute->compute barrier synthesized");
    assert_eq!(compute_barrier.hazards, HazardFlags::NONE, "coherent LLC requires zero cache flush");

    // Bounded dynamic wave spawn + anti-TDR zero-budget check.
    let spawn_budget_after = cmd.spawn_wave(ray_pso, root_ptr, 3).expect("bounded spawn_wave succeeds");
    let zero_budget_refused = cmd.spawn_wave(ray_pso, root_ptr, 0) == Err(CmdError::WaveBudgetExhausted);
    assert!(zero_budget_refused, "spawn_wave(budget=0) must be refused to prevent GPU TDR");

    // Pointer-based `TimelineSignal` split barrier overlapping compute and raster work.
    cmd.signal_after(StageFlags::COMPUTE, timeline_addr, 1).expect("timeline signal");
    cmd.wait_before(StageFlags::FRAGMENT, timeline_addr, 1).expect("timeline wait");

    // Dynamic draw states + meshlet kick (normal + mirrored draw sharing exact same PSO key).
    cmd.set_dynamic_state(normal_raster.dynamic).expect("set normal dynamic state");
    cmd.set_depth_stencil(normal_raster.depth_stencil).expect("set depth stencil");
    cmd.set_blend_state(normal_raster.blend).expect("set blend state");
    cmd.kick_meshlets(pso_key_before, root_ptr, 16, 126).expect("kick meshlets");
    cmd.set_dynamic_state(mirrored_raster.dynamic).expect("set mirrored dynamic state");

    // Render pass color write -> fragment read (`COLOR_OUT -> FRAGMENT`, `HazardFlags::COLOR_CACHE`).
    cmd.hazards_mut().record_write(StageFlags::COLOR_OUT, StageWriteKind::ColorTarget);
    let color_barrier = cmd
        .auto_barrier(StageFlags::FRAGMENT, StageReadKind::ColorTarget)
        .expect("color auto_barrier")
        .expect("color->fragment barrier synthesized");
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
    let tile_layout = Layout::row_major(32, 32).with_swizzle(swizzle);

    let apple_row_proof =
        check_bank_conflicts(tile_layout, 4, AccessAxis::Row, BankConfig::APPLE_32).expect("Apple M4 row conflict-free");
    let apple_col_proof =
        check_bank_conflicts(tile_layout, 4, AccessAxis::Col, BankConfig::APPLE_32).expect("Apple M4 col conflict-free");
    let nvidia_row_proof =
        check_bank_conflicts(tile_layout, 4, AccessAxis::Row, BankConfig::NVIDIA_32).expect("NVIDIA row conflict-free");
    let nvidia_col_proof =
        check_bank_conflicts(tile_layout, 4, AccessAxis::Col, BankConfig::NVIDIA_32).expect("NVIDIA col conflict-free");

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
    let m4_schedule = verify_schedule(tile_schedule, &TargetModel::APPLE_M4).expect("schedule valid for Apple M4");

    VerificationReport {
        apple_row_proof,
        apple_col_proof,
        nvidia_row_proof,
        nvidia_col_proof,
        m4_schedule,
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
            f_idx as u32,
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
        let angle = (i as f32) * (PI / 3.0) + (PI / 6.0);
        let (ca, sa) = (cos(angle), sin(angle));
        *bot = vec3(ca * 1.08, 0.0, sa * 1.08);
        *top = vec3(ca * 0.86, 0.42, sa * 0.86);
    }

    for i in 0..6 {
        let next = (i + 1) % 6;
        // Top cap triangle
        let t_top = make_outward_triangle(top_center, top_ring[next], top_ring[i], ped_ref, GEOM_PEDESTAL, idx as u32);
        normals[idx] = normalize(cross(t_top.v1 - t_top.v0, t_top.v2 - t_top.v0));
        tris[idx] = t_top;
        idx += 1;

        // Side beveled quad -> 2 triangles
        let t_s0 = make_outward_triangle(bot_ring[i], top_ring[i], top_ring[next], ped_ref, GEOM_PEDESTAL, idx as u32);
        normals[idx] = normalize(cross(t_s0.v1 - t_s0.v0, t_s0.v2 - t_s0.v0));
        tris[idx] = t_s0;
        idx += 1;

        let t_s1 = make_outward_triangle(bot_ring[i], top_ring[next], bot_ring[next], ped_ref, GEOM_PEDESTAL, idx as u32);
        normals[idx] = normalize(cross(t_s1.v1 - t_s1.v0, t_s1.v2 - t_s1.v0));
        tris[idx] = t_s1;
        idx += 1;
    }

    (tris, normals)
}

fn build_spheres(tex_gold: TexId) -> ([Sphere; 4], [ProceduralAabb; 4]) {
    let spheres = [
        // 0: Mirror chrome sphere (left foreground)
        Sphere { center: vec3(-2.20, 0.86, 0.55), radius: 0.86, material: SphereMaterial::MirrorChrome },
        // 1: Brushed metallic gold/amber sphere (right foreground, bindless TexId(1))
        Sphere { center: vec3(2.05, 0.80, 0.45), radius: 0.80, material: SphereMaterial::BrushedGold(tex_gold) },
        // 2: Iridescent cyan glass/coated-metal sphere (midground back-left)
        Sphere { center: vec3(-1.22, 0.62, -1.55), radius: 0.62, material: SphereMaterial::IridescentCyan },
        // 3: Glowing rim accent orb (floating back-right)
        Sphere { center: vec3(1.25, 1.95, -1.25), radius: 0.34, material: SphereMaterial::EmissiveOrb },
    ];

    let mut aabbs = [ProceduralAabb::new(Vec3::splat(0.0), Vec3::splat(0.0)); 4];
    for (i, (slot, s)) in aabbs.iter_mut().zip(spheres.iter()).enumerate() {
        let r = Vec3::splat(s.radius);
        *slot = ProceduralAabb::new(s.center - r, s.center + r).with_geometry(GEOM_SPHERE, i as u32);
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
        if let Candidate::Procedural { primitive_index, tmin, tmax, .. } = cand
            && let Some(sphere) = spheres.get(primitive_index as usize)
            && let Some(t) = intersect_sphere(ray.origin, ray.dir, tmin, tmax, sphere)
        {
            q.commit_at(t);
        }
    }
    q.committed()
}

/// Shadow visibility query through `gpu::ray::RayQuery` (`TERMINATE_ON_FIRST_HIT`), optionally
/// skipping the emissive accent orb (`ignore_sphere_idx`).
fn scene_occluded(tlas: &Tlas, spheres: &[Sphere; 4], ray: Ray, ignore_sphere_idx: Option<u32>) -> bool {
    if !ray_hits_aabb(ray.origin, ray.dir, ray.tmin, ray.tmax, SCENE_AABB_MIN, SCENE_AABB_MAX) {
        return false;
    }
    let flags = RayFlags::FORCE_OPAQUE | RayFlags::TERMINATE_ON_FIRST_HIT;
    let mut q = RayQuery::with_mask(tlas, ray, flags, 0xFF);
    while let Some(cand) = q.proceed() {
        if let Candidate::Procedural { primitive_index, tmin, tmax, .. } = cand
            && ignore_sphere_idx != Some(primitive_index)
            && let Some(sphere) = spheres.get(primitive_index as usize)
            && let Some(t) = intersect_sphere(ray.origin, ray.dir, tmin, tmax, sphere)
        {
            q.commit_at(t);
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
    let major = (1.0 - smoothstep(0.013, 0.013 + fw, gx)).max(1.0 - smoothstep(0.013, 0.013 + fw, gz));

    let mx = abs(fract(p.x * scale * 4.0 + 0.5) - 0.5);
    let mz = abs(fract(p.z * scale * 4.0 + 0.5) - 0.5);
    let minor_raw =
        (1.0 - smoothstep(0.022, 0.022 + fw * 3.5, mx)).max(1.0 - smoothstep(0.022, 0.022 + fw * 3.5, mz));
    let minor = minor_raw * exp(-t * 0.14);

    // Subtle warm-magenta accent along major axes + cyan halo ring around the central pedestal.
    let r = sqrt(p.x * p.x + p.z * p.z);
    let ring_d = r - 1.38;
    let pedestal_ring = exp(-(ring_d * ring_d) * 75.0);
    let fade = exp(-t * 0.052);

    // Subtle checker micro-contrast in dark obsidian floor tiles.
    let cx = floor(p.x * scale) as i32;
    let cz = floor(p.z * scale) as i32;
    let checker = if ((cx + cz) & 1) == 0 { 1.0 } else { 0.72 };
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
    (gamma * 255.0 + 0.5).clamp(0.0, 255.0) as u8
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
    let frame_w = (scene_root.frame_dims_packed >> 16) as usize;
    let frame_h = (scene_root.frame_dims_packed & 0xFFFF) as usize;
    assert_eq!((frame_w, frame_h), (WIDTH, HEIGHT));

    let floor_params = decode_tex_desc(
        desc_heap
            .read(TexId::new(scene_root.tex_base_floor))
            .expect("TexId(0) present"),
    );
    let sky_params = decode_tex_desc(
        desc_heap
            .read(TexId::new(scene_root.tex_base_sky))
            .expect("TexId(2) present"),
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
    let center_probe = tlas.trace(
        Ray { origin: cam_pos, dir: cam_fwd, tmin: 1e-3, tmax: 100.0 },
        0xFF,
    );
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
                let ndc_y = 1.0 - 2.0 * ((py as f32 + 0.5) / HEIGHT as f32);
                for px in x0..x1 {
                    let ndc_x = 2.0 * ((px as f32 + 0.5) / WIDTH as f32) - 1.0;
                    let dir = normalize(
                        cam_fwd + cam_right * (ndc_x * aspect * tan_half_fov) + cam_up * (ndc_y * tan_half_fov),
                    );
                    initial[count] = RayTask {
                        pixel_idx: (py * WIDTH + px) as u32,
                        origin: cam_pos,
                        dir,
                        throughput: Vec3::splat(1.0),
                        depth: 0,
                    };
                    count += 1;
                }
            }

            let tile_stats = run_worklist::<RayTask, 512, _>(&initial[..count], MAX_BOUNCE_WAVES, |task, spawn| {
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

                let px_slot = &mut hdr_fb[task.pixel_idx as usize];

                if hit_floor {
                    let p = task.origin + task.dir * closest_t;
                    let n = vec3(0.0, 1.0, 0.0);
                    let view_dir = -task.dir;
                    let (albedo, emissive, roughness, grid_fade) = eval_floor_material(p, closest_t, &floor_params);
                    let direct =
                        eval_direct_pbr(p, n, view_dir, albedo, 0.15, roughness, sun_dir, tlas, spheres, None);
                    let fog = exp(-closest_t * 0.026);
                    let horizon_sky = eval_sky(normalize(vec3(task.dir.x, 0.015, task.dir.z)), &sky_params, sun_dir);
                    let shaded = lerp(horizon_sky, direct + emissive, fog);
                    *px_slot += task.throughput * shaded;

                    // Spawn specular reflection ray off glossy cyber floor within foreground range.
                    if task.depth + 1 < MAX_BOUNCE_WAVES as u8 && closest_t < 18.0 {
                        let ndotv = saturate(dot(n, view_dir));
                        let fres = schlick_fresnel(ndotv, vec3(0.08, 0.09, 0.12)) * (0.62 * grid_fade * fog);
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
                        let mut n = tri_normals[hit.primitive_index as usize];
                        if dot(n, task.dir) > 0.0 {
                            n = -n;
                        }
                        // Use Möller–Trumbore barycentrics for a crisp faceted holographic bevel glow.
                        let u = hit.barycentrics.x;
                        let v = hit.barycentrics.y;
                        let edge = u.min(v).min(1.0 - u - v);
                        let edge_glow = 1.0 - smoothstep(0.0, 0.045, edge);

                        let ndotv = saturate(dot(n, view_dir));
                        let irid = lerp(vec3(0.24, 0.72, 1.00), vec3(0.84, 0.34, 1.00), pow(1.0 - ndotv, 2.2));
                        let albedo = irid * 0.75;
                        let direct =
                            eval_direct_pbr(p, n, view_dir, albedo, 0.65, 0.08, sun_dir, tlas, spheres, None);
                        let emissive = vec3(0.35, 0.92, 1.15) * (edge_glow * 0.75) + irid * 0.14;
                        *px_slot += task.throughput * (direct + emissive);

                        if task.depth + 1 < MAX_BOUNCE_WAVES as u8 {
                            let fres = schlick_fresnel(ndotv, lerp(vec3(0.18, 0.24, 0.35), irid, 0.55));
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
                        let mut n = tri_normals[hit.primitive_index as usize];
                        if dot(n, task.dir) > 0.0 {
                            n = -n;
                        }
                        let ndotv = saturate(dot(n, view_dir));
                        let albedo = vec3(0.11, 0.13, 0.18);
                        let direct =
                            eval_direct_pbr(p, n, view_dir, albedo, 0.72, 0.24, sun_dir, tlas, spheres, None);
                        // Subtle glowing trim line along top bezel of the pedestal.
                        let trim = smoothstep(0.39, 0.42, p.y) * smoothstep(0.76, 0.86, sqrt(p.x * p.x + p.z * p.z));
                        let emissive = vec3(0.18, 0.85, 1.00) * (trim * 0.85);
                        *px_slot += task.throughput * (direct + emissive);

                        if task.depth + 1 < MAX_BOUNCE_WAVES as u8 {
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
                        let s_idx = hit.primitive_index as usize;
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

                                if task.depth + 1 < MAX_BOUNCE_WAVES as u8 {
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
                                let gold_params = decode_tex_desc(desc_heap.read(tex_id).expect("TexId(1) present"));
                                let brush = 0.92 + 0.08 * sin(n.y * gold_params[5] + n.x * 6.0);
                                let albedo = vec3(gold_params[0], gold_params[1], gold_params[2]) * brush;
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

                                if task.depth + 1 < MAX_BOUNCE_WAVES as u8 {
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
                                *px_slot += task.throughput * direct;

                                if task.depth + 1 < MAX_BOUNCE_WAVES as u8 {
                                    let fres = schlick_fresnel(ndotv, lerp(vec3(0.14, 0.35, 0.42), albedo, 0.65));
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
                                let glow = lerp(vec3(2.8, 0.65, 0.32), vec3(5.8, 2.8, 1.2), core);
                                *px_slot += task.throughput * glow;
                            }
                        }
                    }
                    _ => {}
                }
            });

            total_stats.processed = total_stats.processed.saturating_add(tile_stats.processed);
            total_stats.spawned = total_stats.spawned.saturating_add(tile_stats.spawned);
            total_stats.waves = total_stats.waves.saturating_add(tile_stats.waves);
            total_stats.dropped_on_cap = total_stats.dropped_on_cap.saturating_add(tile_stats.dropped_on_cap);
        }
    }

    // ACES filmic tonemapping + subtle photographic vignette + sRGB gamma -> RGB24.
    let mut rgb = vec![0u8; WIDTH * HEIGHT * 3];
    for py in 0..HEIGHT {
        let vy = (py as f32 + 0.5) / HEIGHT as f32 - 0.5;
        for px in 0..WIDTH {
            let vx = (px as f32 + 0.5) / WIDTH as f32 - 0.5;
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

fn push_png_chunk(out: &mut Vec<u8>, chunk_type: &[u8; 4], data: &[u8]) {
    out.extend_from_slice(&(data.len() as u32).to_be_bytes());
    out.extend_from_slice(chunk_type);
    out.extend_from_slice(data);
    out.extend_from_slice(&crc32_ieee(chunk_type, data).to_be_bytes());
}

fn encode_png_rgb24(width: u32, height: u32, rgb: &[u8]) -> Vec<u8> {
    let w = width as usize;
    let h = height as usize;
    assert_eq!(rgb.len(), w * h * 3, "RGB24 buffer size must equal width * height * 3");

    // Raw PNG scanlines: filter byte `0` (None) followed by `width * 3` RGB bytes per row.
    let stride = w * 3;
    let mut raw = Vec::with_capacity(h * (1 + stride));
    for row in rgb.chunks_exact(stride) {
        raw.push(0u8);
        raw.extend_from_slice(row);
    }

    // Zlib stream (RFC 1950) wrapping uncompressed DEFLATE stored blocks (RFC 1951).
    let block_count = raw.len().div_ceil(65_535).max(1);
    let mut zlib = Vec::with_capacity(2 + raw.len() + block_count * 5 + 4);
    zlib.push(0x78); // CMF: DEFLATE, 32 KiB window
    zlib.push(0x01); // FLG: no preset dict, FCHECK satisfies (0x7801 % 31 == 0)

    let mut offset = 0usize;
    while offset < raw.len() {
        let end = (offset + 65_535).min(raw.len());
        let is_final = end == raw.len();
        let len = (end - offset) as u16;
        zlib.push(u8::from(is_final));
        zlib.extend_from_slice(&len.to_le_bytes());
        zlib.extend_from_slice(&(!len).to_le_bytes());
        zlib.extend_from_slice(&raw[offset..end]);
        offset = end;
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
    push_png_chunk(&mut png, b"IHDR", &ihdr);
    push_png_chunk(&mut png, b"IDAT", &zlib);
    push_png_chunk(&mut png, b"IEND", &[]);
    png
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
        kind: UnifiedKernelKind::Compute { workgroup: [TILE_DIM as u32, TILE_DIM as u32, 1] },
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
    emit_unified_msl(&compute_desc, &mut compute_msl).expect("compute MSL fits StackWriter<4096>");
    emit_unified_wgsl(&compute_desc, &mut compute_wgsl).expect("compute WGSL fits StackWriter<4096>");

    let mut fragment_msl = StackWriter::<4096>::new();
    let mut fragment_wgsl = StackWriter::<4096>::new();
    emit_unified_msl(&fragment_desc, &mut fragment_msl).expect("fragment MSL fits StackWriter<4096>");
    emit_unified_wgsl(&fragment_desc, &mut fragment_wgsl).expect("fragment WGSL fits StackWriter<4096>");

    assert!(compute_msl.as_str().contains("const device SceneRoot* root [[buffer(0)]]"));
    assert!(!compute_msl.as_str().contains("[[buffer(1)]]"));
    assert!(compute_wgsl.as_str().contains("@group(0) @binding(0) var<storage, read> root: SceneRoot;"));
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
        "Bank Conflicts   : 32x32 Swizzle::xor(5,0,5) APPLE_32(row={:?}, col={:?}) NVIDIA_32(row={:?}, col={:?})",
        verify_report.apple_row_proof,
        verify_report.apple_col_proof,
        verify_report.nvidia_row_proof,
        verify_report.nvidia_col_proof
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

fn main() -> ExitCode {
    let out_path = env::args().nth(1).unwrap_or_else(|| "poc_2040_render.png".to_owned());

    let cam_pos = vec3(0.0, 2.05, 6.20);
    let cam_fwd = normalize(vec3(0.0, 0.95, 0.0) - cam_pos);
    let sun_dir = normalize(vec3(-0.36, 0.09, -0.928));

    // Step 1: Clean-slate `gpu::abi` frame setup (single `RootPtr`, 32-bit `TexId` heap,
    // minimal `HazardTracker` barriers, thin PSO key stability, bounded `spawn_wave`).
    let mut frame_mem = [0u8; 256];
    let mut heap_storage = [TexDesc256::ZERO; 8];
    let mut desc_heap = DescriptorHeap::new(&mut heap_storage, GpuAddr::new(0x0001_8000_0000));
    let (abi_report, scene_root) = setup_abi_frame(&mut frame_mem, &mut desc_heap, cam_pos, cam_fwd, sun_dir);

    // Step 2: Static XOR-swizzled layout bank-conflict proofs + Apple M4 schedule verification.
    let verify_report = verify_layouts_and_schedule();

    // Step 3: Build HostTlas (crystal icosahedron + pedestal + 4 procedural spheres) and execute
    // wave-compacted primary + reflection bounce rays via `gpu::worklist::run_worklist`.
    let (tris, tri_normals) = build_scene_mesh();
    let (spheres, aabbs) = build_spheres(TexId::new(scene_root.tex_base_gold));
    let tlas = Tlas::from_geometry(&tris, &aabbs);
    let (rgb, wl_stats) = render_scene(&scene_root, &desc_heap, &tlas, &tri_normals, &spheres);

    // Step 4: Zero-dep pure-Rust uncompressed-deflate PNG encoding + write to disk.
    let png_bytes = encode_png_rgb24(WIDTH as u32, HEIGHT as u32, &rgb);
    if let Err(err) = fs::write(&out_path, &png_bytes) {
        drop(writeln!(std::io::stderr().lock(), "error: failed to write {out_path}: {err}"));
        return ExitCode::FAILURE;
    }

    // Step 5: Emit clean-slate MSL 2.4 & WGSL shaders and print concise verification summary.
    let shader_report = emit_scene_shaders();
    if write_report(&out_path, png_bytes.len(), &abi_report, &verify_report, &wl_stats, &shader_report).is_err() {
        return ExitCode::FAILURE;
    }

    ExitCode::SUCCESS
}
