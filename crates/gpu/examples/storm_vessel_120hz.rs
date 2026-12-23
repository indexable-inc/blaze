//! **NORTH SEA v4** — Photorealistic 90–120 Hz ProMotion XDR HDR North Atlantic Storm Showcase
//! (**100% Pure Rust** — zero handwritten MSL strings, ZERO HUD, ZERO UI clutter,
//! 16,384-frequency 128×128 On-Chip `threadgroup` SRAM Radix-2 Cooley-Tukey GPU Tessendorf JONSWAP
//! IFFT Ocean + Persistent Content-Addressed `MTLBinaryArchive` AGX Pipeline Cache + Compile-Time
//! Format-Typed Resources & `PassGraph` + Single-Source-of-Truth `gpu::vessel_blueprint` +
//! `gpu::diff` Symbolic Rogue Swells + Exact GPU-Coupled 5-Point Buoyancy + Watertight Hull-Volume
//! Ocean Clipping + 128×128 Ship-Local Exterior Hull Wake PDE + 64×128 Well-Balanced On-Deck
//! Shallow-Water Equations ("Green Water") + Multi-Floor Walk-In Vessel + Hardware-RT Refractive
//! Wet Glass + Hardware-RT Roof-Occluded 360° `atan2` 3D Rain!).
//!
//! Architecture (8 Pipelined Metal 3.2 Compute Passes in One `PassGraph` Command Buffer):
//! - **Pass 0 (`ocean_ifft_rows`) & Pass 1 (`ocean_ifft_cols`)**: True 2-pass separable 128×128
//!   7-stage Radix-2 Cooley-Tukey DIT IFFT in 4 KB of on-chip Apple Silicon `threadgroup` SRAM
//!   (`128×1` threads/TG, `128` TGs, `16,384` simultaneous JONSWAP wave frequencies, `L = 68 m`,
//!   `U10 = 26 m/s` force-10 North Atlantic gale) producing `ocean_field_tex` (`TypedTex2d<Rgba32F>`:
//!   `height_y, slope_dx, slope_dz, folding_foam`) in <0.10 ms on Apple Silicon!
//! - **Pass 2 (`sample_buoyancy_pass`)**: Evaluates the exact combined GPU ocean surface
//!   (Cascade A IFFT + Cascade B rotated IFFT + trochoidal crest sharpening + `storm_ocean` + wake)
//!   at all 5 hull hydrostatic stations into a 4-slot zero-stall `ReadbackRing<Vec4, 4>`!
//! - **Pass 3 (`hull_wake_step`)**: 128×128 ship-local 2D damped wave PDE (`PingPongTex2d<Rgba16F>`)
//!   with Neumann solid-hull reflection (`gpu::vessel_blueprint::hull_waterline_sdf`), semi-Lagrangian
//!   ship advection, bow cutwater crest, heave/roll wave-slamming radiation, stern wake turbulence &
//!   sponge absorbing borders!
//! - **Pass 4a & 4b (`deck_swe_step`, 2 CFL-stable substeps)**: 64×128 ship-local conservative
//!   well-balanced Audusse hydrostatic-reconstruction 2D Shallow-Water Equations
//!   (`PingPongTex2d<Rgba32F>`) on the Main Weather Deck & Forecastle — coupled directly to live
//!   ocean wave overtopping, live ship pitch/roll gravity tilt, solid obstacle reflection
//!   (`gpu::vessel_blueprint::is_deck_swe_obstacle`), dynamic bore foam & side scupper drainage!
//! - **Pass 5 (`storm_world_pass`)**: Hybrid Hardware-RT 3-Floor Walk-In Vessel (`9` Compacted BLASes)
//!   with mathematically air-tight hull-volume ocean clipping
//!   (`gpu::vessel_blueprint::is_inside_watertight_hull` + exact ray-OBB slab), wake-coupled exterior
//!   waves, 3D height-slab marched flowing on-deck water (Beer–Lambert absorption, Fresnel, lantern
//!   glints, bore foam), real hardware-RT wet refractive glass (`mat_kind == 8`, TLAS mask `0x02`) &
//!   RT roof-occluded 360° `atan2` 3D rain!
//! - **Pass 6 (`storm_cinema_present_pass`)**: Dual-radius anamorphic HDR bloom, outdoor-only subtle
//!   lens mist, Nordic Filmic ACES XDR HDR grade & film grain — ZERO HUD!

#[path = "support/numeric.rs"]
pub mod numeric;
#[path = "storm_vessel/shipyard.rs"]
mod shipyard;
#[path = "storm_vessel/quarters.rs"]
mod quarters;

use blaze_silicon::{
    FRAME_RING_LEN, LiveMetalWindow, MTL_INSTANCE_OPTION_OPAQUE, MetalAccelStruct, MetalBuf,
    MetalDevice, MetalKernel, MetalLanguageVersion, MetalPipelineCache, MtlInstanceDescriptor,
    PassGraph, PingPongTex2d, ReadbackRing, Rgba16F, Rgba32F, RtComputePass, TypedTex2d,
    WindowInputState,
};
use core::f32::consts::{PI, TAU};
use gpu::diff::{EvalVal, emit_msl_symbolic_grad, eval_symbolic_grad_fn};
use gpu::emit::{IrEntry, IrTy, ShaderModule, emit_msl};
use gpu::fft::bit_reverse_7;
use gpu::math::{round_f32, to_usize};
use gpu::prelude::{
    RawOut, RtHit, Texture2d, Texture2dWrite, Thread, Tlas, UVec3, UVec4, Vec2, Vec3, Vec4,
    abs, asfloat, asuint, at, atan2, cos, cross, dot, exp, floor, fract, length, mix, normalize,
    pow, reflect, select, sin, smoothstep, sqrt, to_f32, to_u32, uvec2, uvec4, vec2, vec3, vec4,
    workgroup_barrier, workgroup_shared,
};
use gpu::vessel_blueprint::{
    bulwark_top_y, hull_half_beam, hull_waterline_sdf, is_deck_swe_obstacle,
    is_inside_rain_shelter, is_inside_watertight_hull, main_deck_y, weather_deck_y,
};
use numeric::{f32_from_usize, f64_from_u64, f64_from_usize, u32_from_usize};
use std::env;
use std::process::ExitCode;
use std::time::Instant;

// =============================================================================
// 1. Bandwidth-Optimal 16-Byte Aligned GPU Structs (ONLY Vec4 / UVec4)
// =============================================================================

/// 16-byte triangle vertex read directly by hardware BLAS (`vertex_stride = 16`):
/// `pos_oct.xyz` = local 3D position; `pos_oct.w` = `asfloat(oct_encode(n))`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, gpu::Pod, gpu::ShaderStruct)]
pub struct RtVertex {
    pub pos_oct: Vec4,
}

/// Per-BLAS vertex/index offsets inside unified scene geometry buffers:
/// `offsets = (vertex_offset, index_offset, tri_count, 0)`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, gpu::Pod, gpu::ShaderStruct)]
pub struct MeshRange {
    pub offsets: UVec4,
}

/// 64-byte per-instance quaternion orientation & weathered maritime PBR material descriptor.
/// `flags = (mesh_id, mat_kind, sub_id, 0)` where `mat_kind`:
/// - `0`: Multi-floor hull, wet exterior main deck, dry lower-deck interior & stairs
/// - `1`: Enclosed walk-in Wheelhouse Bridge (dry mahogany interior, wet exterior roof, console)
/// - `2`: Brigantine spars, shrouds and standing rigging
/// - `3`: Square forecourse, topsail, gaff mainsail and jib
/// - `4`: 8-spoke brass & mahogany helm wheel
/// - `5`: Ornate hanging brass storm lantern cage
/// - `6`: Exterior deck props + lower-deck captain's furniture
/// - `7`: Glowing 2600K incandescent lantern bulbs, chart lamp & amber bridge gauges
/// - `8`: Real hardware-RT wet refractive & reflective maritime glass panes!
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, gpu::Pod, gpu::ShaderStruct)]
pub struct InstanceMeta {
    pub quat: Vec4,
    pub albedo_rough: Vec4,
    pub emissive_meta: Vec4,
    pub flags: UVec4,
}

/// Per-frame uniform state streamed via a triple-buffered zero-bubble ring (`FRAME_RING_LEN == 3`).
/// - `cam_pos`       = `(eye.x, eye.y, eye.z, fov_tan)`
/// - `cam_right`     = `(right.x, right.y, right.z, aspect)`
/// - `cam_up`        = `(up.x, up.y, up.z, edr_headroom)`
/// - `cam_fwd`       = `(fwd.x, fwd.y, fwd.z, sim_time)`
/// - `dims`          = `(width, height, frame_idx, is_indoors_u32)`
/// - `ship_pos_yaw`  = `(ship.x, ship.y, ship.z, ship_yaw)`
/// - `ship_inv_q`    = inverse ship quaternion (world -> ship-local)
/// - `storm_sky`     = `(break_dir.x, break_dir.y, break_dir.z, storm_gust)`
/// - `lightning_dir` = `(l_dir.x, l_dir.y, l_dir.z, lightning_intensity)`
/// - `lantern0`      = `(bow_lantern_xyz, intensity)`
/// - `lantern1`      = `(mast_lantern_xyz, intensity)`
/// - `lantern2`      = `(lower_deck_lantern_xyz, intensity)`
/// - `cabin_glow`    = `(bridge_overhead_lantern_xyz, intensity)`
/// - `ship_motion`   = `(ship_vel_local_x, ship_vel_local_z, ship_roll, ship_pitch)`
/// - `sim_params`    = `(dt, ship_y_vel, ship_roll_vel, ship_pitch_vel)`
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, gpu::Pod, gpu::ShaderStruct)]
pub struct StormFrameRoot {
    pub cam_pos: Vec4,
    pub cam_right: Vec4,
    pub cam_up: Vec4,
    pub cam_fwd: Vec4,
    pub dims: UVec4,
    pub ship_pos_yaw: Vec4,
    pub ship_inv_q: Vec4,
    pub storm_sky: Vec4,
    pub lightning_dir: Vec4,
    pub lantern0: Vec4,
    pub lantern1: Vec4,
    pub lantern2: Vec4,
    pub cabin_glow: Vec4,
    pub ship_motion: Vec4,
    pub sim_params: Vec4,
}

const _: () = {
    assert!(core::mem::size_of::<RtVertex>() == 16);
    assert!(core::mem::size_of::<MeshRange>() == 16);
    assert!(core::mem::size_of::<InstanceMeta>() == 64);
    assert!(core::mem::size_of::<StormFrameRoot>() == 240);
    assert!(FRAME_RING_LEN == 3);
};

// =============================================================================
// 2. Compact Symbolic Rogue North Atlantic Macro Swells (`gpu::diff`)
//    Drives exact CPU 4-point ship buoyancy & adds massive rogue peaks on top of
//    the 16,384-frequency 128x128 GPU JONSWAP IFFT ocean spectrum!
// =============================================================================

/// 3 heavy long-wavelength North Atlantic rogue storm swells (`p = vec3(x, z, time)`).
/// Synthesizes `grad_storm_ocean_p(float3 p) -> float3` = `(d/dx, d/dz, d/dt)`.
#[gpu::helper]
pub fn storm_ocean(p: Vec3) -> f32 {
    let x: f32 = p.x;
    let z: f32 = p.y;
    let t: f32 = p.z;

    let s1: f32 = sin(x * 0.056 - z * 0.058 + t * 0.78);
    let w1: f32 = 0.92 * (s1 + 0.28 * (s1 * s1 - 0.5));

    let s2: f32 = sin(x * -0.090 - z * 0.084 + t * 1.06 + 1.4);
    let w2: f32 = 0.60 * (s2 + 0.24 * (s2 * s2 - 0.5));

    let s3: f32 = cos(x * 0.138 + z * 0.146 + t * 1.42 + 2.5);
    let w3: f32 = 0.34 * (s3 + 0.20 * (s3 * s3 - 0.5));

    w1 + w2 + w3
}

// =============================================================================
// 3. Pure-Rust GPU Math, IFFT Ocean Cascades, Glass, Rain, Sky & Multi-Floor PBR
//    (Zero `let x = if ...`, zero complex expr inside `Vec3::splat`, <= 7 params!)
// =============================================================================

#[gpu::helper]
pub fn oct_decode(packed_f: f32) -> Vec3 {
    let bits: u32 = asuint(packed_f);
    let qx: u32 = bits & 0xFFFFu32;
    let qy: u32 = (bits >> 16u32) & 0xFFFFu32;
    let ex: f32 = (to_f32(qx) - 16384.0) * (1.0 / 16000.0);
    let ey: f32 = (to_f32(qy) - 16384.0) * (1.0 / 16000.0);
    let ez: f32 = 1.0 - abs(ex) - abs(ey);
    let mut rx: f32 = ex;
    let mut ry: f32 = ey;
    if ez < 0.0 {
        let mut sx: f32 = -1.0;
        if ex >= 0.0 {
            sx = 1.0;
        }
        let mut sy: f32 = -1.0;
        if ey >= 0.0 {
            sy = 1.0;
        }
        rx = (1.0 - abs(ey)) * sx;
        ry = (1.0 - abs(ex)) * sy;
    }
    normalize(vec3(rx, ry, ez))
}

#[gpu::helper]
pub fn quat_rotate(q: Vec4, v: Vec3) -> Vec3 {
    let qv: Vec3 = q.xyz();
    let t: Vec3 = cross(qv, v) * 2.0;
    v + t * q.w + cross(qv, t)
}

#[gpu::helper]
pub fn quat_conj_gpu(q: Vec4) -> Vec4 {
    vec4(-q.x, -q.y, -q.z, q.w)
}

#[gpu::helper]
pub fn bary_pos(v0: Vec4, v1: Vec4, v2: Vec4, bary: Vec2) -> Vec3 {
    let bw: f32 = 1.0 - bary.x - bary.y;
    v0.xyz() * bw + v1.xyz() * bary.x + v2.xyz() * bary.y
}

#[gpu::helper]
pub fn bary_norm(v0: Vec4, v1: Vec4, v2: Vec4, bary: Vec2) -> Vec3 {
    let bw: f32 = 1.0 - bary.x - bary.y;
    normalize(oct_decode(v0.w) * bw + oct_decode(v1.w) * bary.x + oct_decode(v2.w) * bary.y)
}

#[gpu::helper]
pub fn hash21(p: Vec2) -> f32 {
    let h: f32 = dot(p, vec2(127.1, 311.7));
    fract(sin(h) * 43758.5453)
}

#[gpu::helper]
pub fn value_noise_2d(p: Vec2) -> f32 {
    let ix: f32 = floor(p.x);
    let iy: f32 = floor(p.y);
    let fx: f32 = p.x - ix;
    let fy: f32 = p.y - iy;
    let ux: f32 = fx * fx * (3.0 - 2.0 * fx);
    let uy: f32 = fy * fy * (3.0 - 2.0 * fy);
    let a: f32 = hash21(vec2(ix, iy));
    let b: f32 = hash21(vec2(ix + 1.0, iy));
    let c: f32 = hash21(vec2(ix, iy + 1.0));
    let d: f32 = hash21(vec2(ix + 1.0, iy + 1.0));
    mix(mix(a, b, ux), mix(c, d, ux), uy)
}

#[gpu::helper]
pub fn storm_fbm(p: Vec2) -> f32 {
    let n1: f32 = value_noise_2d(p);
    let p2: Vec2 = vec2(p.x * 1.64 - p.y * 1.22, p.x * 1.22 + p.y * 1.64) + vec2(4.1, 2.3);
    let n2: f32 = value_noise_2d(p2);
    let p3: Vec2 = vec2(p2.x * 1.70 + p2.y * 1.15, -p2.x * 1.15 + p2.y * 1.70) + vec2(7.8, 5.1);
    let n3: f32 = value_noise_2d(p3);
    n1 * 0.55 + n2 * 0.30 + n3 * 0.15
}

#[gpu::helper]
pub fn fresnel_schlick(cos_t: f32, f0: Vec3) -> Vec3 {
    let m: f32 = (1.0 - cos_t).clamp(0.0, 1.0);
    let m2: f32 = m * m;
    let m5: f32 = m2 * m2 * m;
    f0 + (Vec3::splat(1.0) - f0) * m5
}

#[gpu::helper]
pub fn ggx_spec(n: Vec3, v: Vec3, l: Vec3, rough: f32, f0: Vec3) -> Vec3 {
    let h: Vec3 = normalize(v + l);
    let ndh: f32 = dot(n, h).max(0.0);
    let ndv: f32 = dot(n, v).max(0.001);
    let ndl: f32 = dot(n, l).max(0.0);
    let vdh: f32 = dot(v, h).max(0.0);
    let r: f32 = rough.max(0.028);
    let a: f32 = r * r;
    let a2: f32 = a * a;
    let denom: f32 = ndh * ndh * (a2 - 1.0) + 1.0;
    let d: f32 = a2 / (3.14159265 * denom * denom + 0.0001);
    let k: f32 = (r + 1.0) * (r + 1.0) * 0.125;
    let g: f32 = (ndv / (ndv * (1.0 - k) + k)) * (ndl / (ndl * (1.0 - k) + k));
    let f: Vec3 = fresnel_schlick(vdh, f0);
    f * (d * g / (4.0 * ndv * ndl + 0.0001))
}

#[gpu::helper]
pub fn luma_hdr(c: Vec3) -> f32 {
    dot(c, vec3(0.2126, 0.7152, 0.0722))
}

#[gpu::helper]
pub fn bloom_tap(c: Vec3, th: f32) -> Vec3 {
    let l: f32 = luma_hdr(c);
    let knee: f32 = (l - th).max(0.0) / (l + 0.001);
    c * knee.clamp(0.0, 1.0)
}

/// Ray-AABB slab intersection around the brig's watertight volume.
/// Returns `vec2(t_enter, t_exit)` (if miss, `t_enter > t_exit`).
#[gpu::helper]
pub fn ray_ship_obb(lro: Vec3, lrd: Vec3) -> Vec2 {
    let mut rx: f32 = lrd.x;
    if abs(rx) < 0.00001 {
        rx = 0.00001;
    }
    let mut ry: f32 = lrd.y;
    if abs(ry) < 0.00001 {
        ry = 0.00001;
    }
    let mut rz: f32 = lrd.z;
    if abs(rz) < 0.00001 {
        rz = 0.00001;
    }
    let ix: f32 = 1.0 / rx;
    let iy: f32 = 1.0 / ry;
    let iz: f32 = 1.0 / rz;

    let tx0: f32 = (-4.35 - lro.x) * ix;
    let tx1: f32 = (4.35 - lro.x) * ix;
    let ty0: f32 = (-2.8 - lro.y) * iy;
    let ty1: f32 = (4.8 - lro.y) * iy;
    let tz0: f32 = (-11.0 - lro.z) * iz;
    let tz1: f32 = (9.2 - lro.z) * iz;

    let tmin: f32 = tx0.min(tx1).max(ty0.min(ty1)).max(tz0.min(tz1));
    let tmax: f32 = tx0.max(tx1).min(ty0.max(ty1)).min(tz0.max(tz1));
    vec2(tmin, tmax)
}

/// Exact Ray-AABB slab bounds for the open Main Weather Deck & Forecastle shallow-water fluid
/// volume `[-4.08..4.08, 0.68..1.88, -10.30..3.42]`, clamped to `[0.04, t_max]`.
#[gpu::helper]
pub fn ray_deck_slab_bounds(lro: Vec3, lrd: Vec3, t_max: f32) -> Vec2 {
    let mut rx: f32 = lrd.x;
    if abs(rx) < 0.00001 {
        rx = 0.00001;
    }
    let mut ry: f32 = lrd.y;
    if abs(ry) < 0.00001 {
        ry = 0.00001;
    }
    let mut rz: f32 = lrd.z;
    if abs(rz) < 0.00001 {
        rz = 0.00001;
    }
    let ix: f32 = 1.0 / rx;
    let iy: f32 = 1.0 / ry;
    let iz: f32 = 1.0 / rz;

    let tx0: f32 = (-4.08 - lro.x) * ix;
    let tx1: f32 = (4.08 - lro.x) * ix;
    let ty0: f32 = (0.68 - lro.y) * iy;
    let ty1: f32 = (1.88 - lro.y) * iy;
    let tz0: f32 = (-10.30 - lro.z) * iz;
    let tz1: f32 = (3.42 - lro.z) * iz;

    let tmin: f32 = tx0.min(tx1).max(ty0.min(ty1)).max(tz0.min(tz1)).max(0.04);
    let tmax: f32 = tx0.max(tx1).min(ty0.max(ty1)).min(tz0.max(tz1)).min(t_max);
    vec2(tmin, tmax)
}

/// Maps ship-local XZ `[-24..24, -28..28]` to `128x128` wake bilinear coords `vec4(ix, iz, fx, fz)`.
#[gpu::helper]
pub fn wake_uv_bilerp(lxz: Vec2) -> Vec4 {
    let u: f32 = ((lxz.x + 24.0) * (127.0 / 48.0)).clamp(0.0, 126.999);
    let v: f32 = ((lxz.y + 28.0) * (127.0 / 56.0)).clamp(0.0, 126.999);
    let ix: f32 = floor(u);
    let iz: f32 = floor(v);
    vec4(ix, iz, u - ix, v - iz)
}

/// Maps ship-local XZ `[-4.16..4.16, -10.80..4.20]` to `64x128` deck SWE bilinear coords `vec4(ix, iz, fx, fz)`.
#[gpu::helper]
pub fn deck_uv_bilerp(lxz: Vec2) -> Vec4 {
    let u: f32 = ((lxz.x + 4.16) * (63.0 / 8.32)).clamp(0.0, 62.999);
    let v: f32 = ((lxz.y + 10.80) * (127.0 / 15.0)).clamp(0.0, 126.999);
    let ix: f32 = floor(u);
    let iz: f32 = floor(v);
    vec4(ix, iz, u - ix, v - iz)
}

/// Rotates a ship-local XZ gradient `(d/dlx, d/dlz)` into world XZ `(d/dwx, d/dwz)`.
#[gpu::helper]
pub fn rotate_local_slope_to_world(sl: Vec2, yaw: f32) -> Vec2 {
    let sy: f32 = sin(yaw);
    let cy: f32 = cos(yaw);
    vec2(sl.x * cy - sl.y * sy, sl.x * sy + sl.y * cy)
}

/// Well-balanced positivity-preserving 1D Audusse hydrostatic-reconstruction Rusanov SWE flux.
/// `db = bed_r - bed_l`. Returns `vec3(flux_h, flux_q_normal, flux_q_tangent)`.
#[gpu::helper]
pub fn swe_flux_1d(hl: f32, vnl: f32, vtl: f32, hr: f32, vnr: f32, vtr: f32, db: f32) -> Vec3 {
    let h_ls: f32 = (hl - db.max(0.0)).max(0.0);
    let h_rs: f32 = (hr - (-db).max(0.0)).max(0.0);
    let c_l: f32 = sqrt(9.81 * h_ls);
    let c_r: f32 = sqrt(9.81 * h_rs);
    let a_max: f32 = (abs(vnl) + c_l).max(abs(vnr) + c_r);
    let qn_l: f32 = h_ls * vnl;
    let qn_r: f32 = h_rs * vnr;
    let fh: f32 = 0.5 * (qn_l + qn_r) - 0.5 * a_max * (h_rs - h_ls);
    let pn_l: f32 = qn_l * vnl + 4.905 * h_ls * h_ls;
    let pn_r: f32 = qn_r * vnr + 4.905 * h_rs * h_rs;
    let fqn: f32 = 0.5 * (pn_l + pn_r) - 0.5 * a_max * (qn_r - qn_l);
    let fqt: f32 = 0.5 * (qn_l * vtl + qn_r * vtr) - 0.5 * a_max * (h_rs * vtr - h_ls * vtl);
    vec3(fh, fqn, fqt)
}

/// Computes exact wrap-around `128x128` bilinear texel index + fractional weights:
/// returns `vec4(ix0_f, iz0_f, fx, fz)` with `ix0_f, iz0_f in [0.0, 127.0]`.
#[gpu::helper]
pub fn ocean_uv_bilerp(xz: Vec2, inv_l: f32) -> Vec4 {
    let ux: f32 = xz.x * inv_l;
    let uz: f32 = xz.y * inv_l;
    let u: f32 = (ux - floor(ux)) * 128.0;
    let v: f32 = (uz - floor(uz)) * 128.0;
    let ix: f32 = floor(u);
    let iz: f32 = floor(v);
    vec4(ix, iz, u - ix, v - iz)
}

/// Rotates ocean XZ by `37 deg` for Cascade B (`L = 17.5 m`) so ZERO tiling is ever visible!
#[gpu::helper]
pub fn ocean_rot_b(xz: Vec2) -> Vec2 {
    vec2(xz.x * 0.7986355 - xz.y * 0.6018150, xz.x * 0.6018150 + xz.y * 0.7986355)
}

/// Exact combined ocean elevation shared identically by `sample_buoyancy_pass`, `hull_wake_step`,
/// `deck_swe_step`, and `storm_world_pass`: Cascade A + rotated Cascade B + trochoidal crest
/// sharpening + symbolic rogue `storm_ocean` swells!
#[gpu::helper]
pub fn ocean_combined_height(ha: f32, hb: f32, macro_h: f32) -> f32 {
    let ifft_h: f32 = ha + hb * 0.26;
    let pos_h: f32 = ifft_h.max(0.0);
    let sharp: f32 = 0.12 * pos_h * pos_h / (1.0 + 0.35 * pos_h);
    ifft_h + sharp + macro_h
}

/// Combines Cascade A (`L = 68 m`) + rotated Cascade B (`L = 17.5 m`, distance-faded) +
/// trochoidal crest sharpening derivative + exact symbolic `grad_storm_ocean_p` rogue swells +
/// close-range capillary gale shimmer! Returns `vec4(gx, gz, jacobian_folding_foam, macro_vy)`.
#[gpu::helper]
pub fn combine_ocean_grad(
    fa: Vec4,
    fb: Vec4,
    macro_g: Vec3,
    xz: Vec2,
    dist: f32,
    time: f32,
) -> Vec4 {
    let fade_b: f32 = exp(-dist * 0.0085);
    let fade_c: f32 = exp(-dist * 0.032);
    // Rotate Cascade B spectral slope back from 37-deg frame into world XZ frame
    let sb_x: f32 = (fb.y * 0.7986355 + fb.z * 0.6018150) * (0.62 * fade_b);
    let sb_z: f32 = (-fb.y * 0.6018150 + fb.z * 0.7986355) * (0.62 * fade_b);

    // Exact trochoidal crest slope amplification matching `ocean_combined_height`
    let pos_h: f32 = (fa.x + fb.x * (0.26 * fade_b)).max(0.0);
    let den: f32 = 1.0 + 0.35 * pos_h;
    let sharp_k: f32 = 1.0 + 0.12 * pos_h * (2.0 + 0.35 * pos_h) / (den * den);

    // Fine close-range rain-pocked wind shimmer (~0.35 m) right beside the hull
    let p1: f32 = xz.x * 9.8 - xz.y * 7.6 + time * 8.4;
    let p2: f32 = xz.x * -8.2 - xz.y * 10.4 + time * 9.6;
    let cap_x: f32 = (cos(p1) * 0.032 - sin(p2) * 0.026) * fade_c;
    let cap_z: f32 = (-cos(p1) * 0.028 - sin(p2) * 0.030) * fade_c;

    let gx: f32 = (fa.y + sb_x) * sharp_k + macro_g.x + cap_x;
    let gz: f32 = (fa.z + sb_z) * sharp_k + macro_g.y + cap_z;
    let fold: f32 = fa.w * 0.95 + fb.w * (0.55 * fade_b);
    vec4(gx, gz, fold, macro_g.z)
}

/// Towering brooding multi-layer volumetric North Atlantic storm clouds with pale silver dusk
/// breaks and dramatic internal electric-blue sheet-lightning illumination!
#[gpu::helper]
pub fn eval_storm_clouds(rd: Vec3, storm_sky: Vec4, lightning_dir: Vec4, time: f32) -> Vec4 {
    if rd.y <= 0.005 {
        return vec4(0.0, 0.0, 0.0, 0.0);
    }
    let break_d: Vec3 = storm_sky.xyz();
    let l_dir: Vec3 = lightning_dir.xyz();
    let l_int: f32 = lightning_dir.w;

    let t_lo: f32 = 7.5 / (rd.y + 0.13);
    let uv_lo: Vec2 = vec2(rd.x * t_lo, rd.z * t_lo) * 0.052 + vec2(time * 0.048, -time * 0.022);
    let w_lo: f32 = value_noise_2d(uv_lo * 1.45 + vec2(2.3, -1.9));
    let d_lo: f32 = storm_fbm(uv_lo + vec2(w_lo * 0.46, -w_lo * 0.34));

    let t_hi: f32 = 15.0 / (rd.y + 0.22);
    let uv_hi: Vec2 = vec2(rd.x * t_hi, rd.z * t_hi) * 0.028 + vec2(time * 0.018, -time * 0.010);
    let d_hi: f32 = storm_fbm(uv_hi + vec2(d_lo * 0.32, w_lo * 0.24));

    let raw_d: f32 = d_lo * 0.65 + d_hi * 0.52;
    let horiz_fade: f32 = smoothstep(0.005, 0.11, rd.y);
    let density: f32 = smoothstep(0.24, 0.72, raw_d) * horiz_fade;
    if density <= 0.001 {
        return vec4(0.0, 0.0, 0.0, 0.0);
    }

    let break_uv: Vec2 = uv_lo + vec2(break_d.x, break_d.z) * 0.22;
    let d_toward_break: f32 = storm_fbm(break_uv);
    let edge_trans: f32 = exp(-d_toward_break * 2.85);
    let break_dot: f32 = dot(rd, break_d).max(0.0);
    let silver_rim: f32 = pow(break_dot, 4.5) * 0.65 + pow(break_dot, 18.0) * 1.15;

    let belly_col: Vec3 = vec3(0.004, 0.007, 0.014);
    let rim_col: Vec3 = vec3(0.068, 0.105, 0.155);
    let mut col: Vec3 = mix(belly_col, rim_col, (edge_trans * 0.85).clamp(0.0, 1.0));
    col += vec3(0.16, 0.23, 0.32) * (silver_rim * (0.22 + 0.78 * edge_trans));

    if l_int > 0.005 {
        let l_dot: f32 = dot(rd, l_dir).max(0.0);
        let cell_glow: f32 = pow(l_dot, 5.0) * 1.10 + pow(l_dot, 18.0) * 2.80 + 0.025;
        let cavity: f32 = (1.0 - smoothstep(0.36, 0.76, d_lo)) * 0.88 + 0.12;
        let bolt_core: f32 = pow(l_dot, 48.0) * smoothstep(0.32, 0.62, d_hi) * 2.6;
        col += vec3(0.46, 0.68, 1.28) * (l_int * (cell_glow * cavity * 0.58 + bolt_core));
    }

    vec4(col.x, col.y, col.z, (density * 0.96).clamp(0.0, 0.98))
}

#[gpu::helper]
pub fn eval_storm_sky(rd: Vec3, storm_sky: Vec4, lightning_dir: Vec4, time: f32) -> Vec3 {
    let y: f32 = rd.y.max(0.0);
    let break_d: Vec3 = storm_sky.xyz();
    let break_dot: f32 = dot(rd, break_d).max(0.0);
    let l_int: f32 = lightning_dir.w;

    let zenith: Vec3 = vec3(0.004, 0.008, 0.018);
    let mid_sky: Vec3 = vec3(0.012, 0.022, 0.038);
    let horizon: Vec3 = vec3(0.032, 0.052, 0.074);
    let h_blend: f32 = pow(1.0 - y, 3.8);
    let z_blend: f32 = pow(y, 0.52);

    let mut sky: Vec3 = mix(mid_sky, zenith, z_blend);
    sky = mix(sky, horizon, h_blend);

    let break_haze: f32 = pow(break_dot, 4.5) * 0.42 + pow(break_dot, 22.0) * 0.72;
    let break_band: f32 = exp(-abs(y - 0.10) * 7.5);
    sky += vec3(0.14, 0.21, 0.28) * (break_haze * (0.42 + 0.58 * break_band));

    if l_int > 0.005 {
        let l_dot: f32 = dot(rd, lightning_dir.xyz()).max(0.0);
        let l_scat: f32 = 0.018 + 0.36 * pow(l_dot, 4.0) + 1.05 * pow(l_dot, 16.0);
        sky += vec3(0.42, 0.62, 1.18) * (l_int * l_scat * 0.38);
    }

    let clouds: Vec4 = eval_storm_clouds(rd, storm_sky, lightning_dir, time);
    mix(sky, clouds.xyz(), clouds.w)
}

#[gpu::helper]
pub fn storm_fog_apply(
    col: Vec3,
    dist: f32,
    rd: Vec3,
    storm_sky: Vec4,
    lightning_dir: Vec4,
) -> Vec3 {
    let break_dot: f32 = dot(rd, storm_sky.xyz()).max(0.0);
    let l_int: f32 = lightning_dir.w;
    let mut fog_col: Vec3 = vec3(0.028, 0.044, 0.062)
        + vec3(0.055, 0.082, 0.112) * pow(break_dot, 4.0);
    if l_int > 0.005 {
        let l_dot: f32 = dot(rd, lightning_dir.xyz()).max(0.0);
        fog_col += vec3(0.24, 0.34, 0.58) * (l_int * (0.14 + 0.32 * pow(l_dot, 3.0)));
    }
    let low_mist: f32 = 1.0 + 0.55 * exp(-abs(rd.y) * 9.0);
    let fog_f: f32 = 1.0 - exp(-dist * 0.0048 * low_mist);
    mix(col, fog_col, fog_f.clamp(0.0, 0.96))
}

/// Churning whitewater boiling along the curved oak hull, bow cutwater & stern wake!
#[gpu::helper]
pub fn hull_waterline_foam(p: Vec3, ship_pos: Vec3, ship_inv_q: Vec4, time: f32) -> f32 {
    let rel_w: Vec3 = p - ship_pos;
    if dot(rel_w, rel_w) > 420.0 {
        return 0.0;
    }
    let lp: Vec3 = quat_rotate(ship_inv_q, rel_w);
    if lp.z < -14.5 || lp.z > 17.5 || abs(lp.x) > 8.8 {
        return 0.0;
    }

    let hb: f32 = hull_half_beam(lp.z);
    let side_dist: f32 = (abs(lp.x) - hb).max(0.0);
    let z_outside: f32 = (-10.6 - lp.z).max(0.0) + (lp.z - 8.8).max(0.0);
    let hull_d: f32 = sqrt(side_dist * side_dist + z_outside * z_outside);

    let foam_n: f32 = storm_fbm(vec2(lp.x * 1.45, lp.z * 0.85 - time * 2.6));
    let boil: f32 = exp(-hull_d * 0.85) * smoothstep(0.22, 0.72, foam_n + 0.26 * exp(-hull_d * 1.7));

    let bow_dz: f32 = lp.z + 9.0;
    let bow_dx: f32 = abs(lp.x) - 1.15;
    let bow_d2: f32 = bow_dz * bow_dz * 0.16 + bow_dx * bow_dx * 0.40;
    let bow_wash: f32 = exp(-bow_d2) * smoothstep(0.18, 0.75, foam_n + 0.24) * 0.95;

    let mut wake: f32 = 0.0;
    if lp.z > 7.5 {
        let aft: f32 = lp.z - 7.5;
        let wake_w: f32 = 2.8 + aft * 0.30;
        let in_wake: f32 = exp(-(lp.x * lp.x) / (wake_w * wake_w));
        wake = in_wake * exp(-aft * 0.15) * smoothstep(0.30, 0.78, foam_n) * 0.75;
    }

    (boil * 0.94 + bow_wash + wake).clamp(0.0, 0.96)
}

#[gpu::helper]
pub fn eval_lantern_ocean_glint(p: Vec3, n: Vec3, view_d: Vec3, lantern: Vec4) -> Vec3 {
    let to_l: Vec3 = lantern.xyz() - p;
    let d2: f32 = dot(to_l, to_l);
    if d2 > 1600.0 || lantern.w <= 0.01 {
        return Vec3::splat(0.0);
    }
    let dist: f32 = sqrt(d2 + 0.04);
    let l_dir: Vec3 = to_l / dist;
    let ndl: f32 = dot(n, l_dir).max(0.0);
    if ndl <= 0.001 {
        return Vec3::splat(0.0);
    }
    let atten: f32 = lantern.w / (1.0 + d2 * 0.028);
    let spec_sharp: Vec3 = ggx_spec(n, view_d, l_dir, 0.055, Vec3::splat(0.04));
    let spec_trail: Vec3 = ggx_spec(n, view_d, l_dir, 0.22, Vec3::splat(0.03));
    let warm: Vec3 = vec3(1.06, 0.56, 0.18);
    warm * (spec_sharp * 2.5 + spec_trail * 0.75) * (ndl * atten)
}

/// Photorealistic 16,384-Frequency JONSWAP North Atlantic Ocean Shader:
/// - Deep dark petrol-slate troughs + restrained emerald-teal backlit crest SSS
/// - Physical Fresnel (`F0 = 0.02`) reflecting real hardware-RT ship, glowing bridge windows & storm sky
/// - True spectral Jacobian crest-folding whitecaps + downwind spindrift windrows + hull whitewater!
#[gpu::helper]
pub fn shade_storm_ocean(
    p: Vec3,
    n: Vec3,
    wave_meta: Vec4,
    rd: Vec3,
    refl_col: Vec3,
    l_dir_int: Vec4,
    storm_sky: Vec4,
) -> Vec3 {
    let time: f32 = wave_meta.x;
    let fold_j: f32 = wave_meta.y;
    let slope_w: f32 = wave_meta.z;
    let hull_foam: f32 = wave_meta.w;

    let view_d: Vec3 = -rd;
    let ndv: f32 = dot(n, view_d).clamp(0.001, 1.0);
    let break_d: Vec3 = storm_sky.xyz();
    let l_dir: Vec3 = l_dir_int.xyz();
    let l_int: f32 = l_dir_int.w;

    // 1. Cold abyssal petrol-slate North Atlantic body
    let deep_slate: Vec3 = vec3(0.004, 0.012, 0.020);
    let shallow_crest: Vec3 = vec3(0.009, 0.036, 0.044);
    let crest_h: f32 = smoothstep(-0.30, 2.35, p.y);
    let mut water_body: Vec3 = mix(deep_slate, shallow_crest, crest_h * 0.70);

    // 2. Moody Nordic emerald-teal SSS ONLY through sharp backlit breaking wave crests!
    let break_fwd: f32 = pow(dot(rd, break_d).max(0.0), 2.4);
    let grazing: f32 = pow(1.0 - ndv, 2.0);
    let crest_thin: f32 = smoothstep(0.25, 2.15, p.y) * smoothstep(0.12, 0.75, fold_j + slope_w * 0.55);
    let sss_energy: f32 = crest_thin * (0.24 + 0.95 * break_fwd + 0.70 * l_int) * (0.35 + 0.65 * grazing);
    water_body += vec3(0.022, 0.205, 0.175) * (sss_energy * 0.48);

    // 3. Physical water Fresnel (`F0 = 0.02`) -> liquid dark mirror at grazing angles!
    let fres: Vec3 = fresnel_schlick(ndv, Vec3::splat(0.02));
    let mut col: Vec3 = mix(water_body, refl_col, fres.x.clamp(0.02, 0.97));

    // 4. Thousands of sparkling wet specular facets from storm-break & electric lightning!
    let ndl_b: f32 = dot(n, break_d).max(0.0);
    let spec_b1: Vec3 = ggx_spec(n, view_d, break_d, 0.036, Vec3::splat(0.032));
    let spec_b2: Vec3 = ggx_spec(n, view_d, break_d, 0.15, Vec3::splat(0.025));
    col += (spec_b1 * 1.25 + spec_b2 * 0.36) * vec3(0.38, 0.50, 0.68) * (ndl_b + 0.10);

    if l_int > 0.005 {
        let ndl_l: f32 = dot(n, l_dir).max(0.0);
        let spec_l1: Vec3 = ggx_spec(n, view_d, l_dir, 0.038, Vec3::splat(0.042));
        let spec_l2: Vec3 = ggx_spec(n, view_d, l_dir, 0.18, Vec3::splat(0.03));
        col += (spec_l1 * 2.4 + spec_l2 * 0.70) * vec3(0.65, 0.84, 1.42) * (l_int * (ndl_l + 0.08));
    }

    // 5. True spectral Jacobian crest-folding whitecaps + downwind spindrift streaks + hull boil!
    let xz: Vec2 = vec2(p.x, p.z);
    let w_along: f32 = xz.x * 0.78 - xz.y * 0.63;
    let w_across: f32 = xz.x * 0.63 + xz.y * 0.78;
    let lace_n: f32 = storm_fbm(vec2(w_along * 0.62 - time * 0.55, w_across * 1.38 + time * 0.14));
    let streak_n: f32 = storm_fbm(vec2(w_along * 0.15 - time * 0.32, w_across * 1.75));
    let jac_foam: f32 = smoothstep(0.18, 0.82, fold_j * 1.35 + slope_w * 0.42 + (lace_n - 0.46) * 0.45);
    let spindrift: f32 = smoothstep(0.56, 0.85, streak_n) * smoothstep(0.18, 0.62, lace_n) * 0.42;
    let total_foam: f32 = (jac_foam * 0.84 + spindrift + hull_foam * 0.96).clamp(0.0, 0.96);

    let mut foam_lit: Vec3 = vec3(0.12, 0.16, 0.21) * (0.62 + 0.38 * n.y.max(0.0));
    foam_lit += vec3(0.20, 0.26, 0.33) * (ndl_b * 0.78);
    if l_int > 0.005 {
        let ndl_fl: f32 = dot(n, l_dir).max(0.15);
        foam_lit += vec3(0.55, 0.70, 1.12) * (l_int * ndl_fl * 0.58);
    }
    mix(col, foam_lit, total_foam)
}

/// Velocity-advected turbulent micro-normal for rushing on-deck shallow water!
#[gpu::helper]
pub fn eval_deck_water_local_n(lp: Vec3, vel: Vec2, grad_h: Vec2, h: f32, time: f32) -> Vec3 {
    let spd: f32 = length(vel);
    let flow_p: f32 = lp.x * vel.x + lp.z * vel.y;
    let u1: Vec2 = vec2(lp.x * 4.2 + time * 1.6, lp.z * 4.2 - time * 1.3);
    let r1: f32 = value_noise_2d(u1) - 0.5;
    let r2: f32 = value_noise_2d(u1 * 2.2 + vec2(3.7, -2.1)) - 0.5;
    let w_wave: f32 = sin(flow_p * 3.2 - time * 8.5) * 0.045 * smoothstep(0.35, 2.2, spd);
    let rip_s: f32 = 0.08 + 0.14 * smoothstep(0.01, 0.22, h) + 0.10 * smoothstep(0.4, 2.5, spd);
    let nx: f32 = -grad_h.x * 1.45 + r1 * rip_s + w_wave;
    let nz: f32 = -grad_h.y * 1.45 + r2 * rip_s - w_wave;
    normalize(vec3(nx, 1.0, nz))
}

/// Photorealistic shading for flowing on-deck shallow seawater:
/// Beer-Lambert optical absorption over wet oak, Schlick Fresnel reflections,
/// storm/lightning GGX glints & aerated white bore/splash foam!
/// `dw_meta = vec4(path_h, speed, foam_sim, time)`.
#[gpu::helper]
pub fn shade_deck_flowing_water(
    under_col: Vec3,
    wn: Vec3,
    rd: Vec3,
    refl_col: Vec3,
    dw_meta: Vec4,
    storm_sky: Vec4,
    lightning_dir: Vec4,
) -> Vec3 {
    let path_h: f32 = dw_meta.x;
    let spd: f32 = dw_meta.y;
    let foam_sim: f32 = dw_meta.z;
    let time: f32 = dw_meta.w;

    let vd: Vec3 = -rd;
    let ndv: f32 = dot(wn, vd).clamp(0.001, 1.0);
    let break_d: Vec3 = storm_sky.xyz();
    let l_dir: Vec3 = lightning_dir.xyz();
    let l_int: f32 = lightning_dir.w;

    // 1. Beer-Lambert optical absorption through rushing North Atlantic green water
    let trans: Vec3 = vec3(exp(-path_h * 4.6), exp(-path_h * 1.95), exp(-path_h * 1.45));
    let sea_scatter: Vec3 = vec3(0.008, 0.042, 0.048) * (1.0 + l_int * 0.45);
    let refr_col: Vec3 = under_col * trans + sea_scatter * (Vec3::splat(1.0) - trans);

    // 2. Schlick Fresnel (F0 = 0.025) reflecting storm sky & lightning
    let fres: Vec3 = fresnel_schlick(ndv, Vec3::splat(0.025));
    let mut col: Vec3 = mix(refr_col, refl_col, fres.x.clamp(0.025, 0.94));

    // 3. Crisp wet specular glints from storm break & electric sheet lightning
    let ndl_b: f32 = dot(wn, break_d).max(0.0);
    let spec_b: Vec3 = ggx_spec(wn, vd, break_d, 0.042, Vec3::splat(0.032));
    col += spec_b * vec3(0.42, 0.56, 0.74) * (ndl_b + 0.10);
    if l_int > 0.005 {
        let ndl_l: f32 = dot(wn, l_dir).max(0.0);
        let spec_l: Vec3 = ggx_spec(wn, vd, l_dir, 0.045, Vec3::splat(0.04));
        col += spec_l * vec3(0.68, 0.86, 1.45) * (l_int * (ndl_l + 0.08) * 1.8);
    }

    // 4. Lace-textured aerated white bore foam ONLY on active surging flows (never a flat white carpet!)
    let edge_foam: f32 = smoothstep(0.010, 0.032, path_h) * (1.0 - smoothstep(0.045, 0.14, path_h)) * smoothstep(0.65, 2.2, spd);
    let froth_n: f32 = storm_fbm(vec2(wn.x * 11.5 + time * 1.1, wn.z * 11.5 - time * 0.8));
    let lace: f32 = smoothstep(0.32, 0.78, froth_n);
    let surge_gate: f32 = smoothstep(0.012, 0.048, path_h);
    let total_foam: f32 = ((foam_sim * 0.55 + edge_foam * 0.60) * lace * surge_gate).clamp(0.0, 0.72);
    let mut foam_col: Vec3 = vec3(0.10, 0.15, 0.19) * (0.65 + 0.35 * wn.y.max(0.0));
    foam_col += vec3(0.16, 0.22, 0.28) * (ndl_b * 0.65);
    if l_int > 0.005 {
        foam_col += vec3(0.32, 0.44, 0.72) * (l_int * 0.32);
    }
    let edge_blend: f32 = smoothstep(0.004, 0.030, path_h);
    mix(under_col, mix(col, foam_col, total_foam), edge_blend)
}

/// Exterior animated rain-droplet beads + gravity-sliding rainwater rivulets on wet maritime glass!
/// Returns perturbed local-space unit normal for Mesh 8 Glass Panes (`mat_kind == 8`).
#[gpu::helper]
pub fn eval_glass_rain_local_n(obj_p: Vec3, obj_n: Vec3, time: f32) -> Vec3 {
    let mut uv: Vec2 = vec2(obj_p.z, obj_p.y);
    let mut is_z_pane: f32 = 0.0;
    if abs(obj_n.z) > 0.5 {
        uv = vec2(obj_p.x, obj_p.y);
        is_z_pane = 1.0;
    }

    // Layer 1: Gravity-sliding beaded water rivulets slowly trickling down the exterior glass!
    let col_u: f32 = uv.x * 11.5;
    let col_id: f32 = floor(col_u);
    let col_rnd: f32 = hash21(vec2(col_id, 4.7));
    let speed: f32 = 0.34 + 0.42 * col_rnd;
    let row_v: f32 = uv.y * 2.2 + time * speed + col_rnd * 9.0;
    let row_id: f32 = floor(row_v);
    let f_u: f32 = fract(col_u) - 0.5;
    let f_v: f32 = fract(row_v);
    let wobble: f32 = sin(uv.y * 14.0 + col_rnd * 6.28) * 0.14;
    let drop_x: f32 = f_u - wobble;
    let drop_y: f32 = (f_v - 0.22) * 3.2;
    let d_bead: f32 = sqrt(drop_x * drop_x + drop_y * drop_y);
    let bead_m: f32 = (1.0 - smoothstep(0.05, 0.26, d_bead)) * smoothstep(0.25, 0.75, hash21(vec2(col_id, row_id)));
    let trail_m: f32 = exp(-drop_x * drop_x * 65.0) * smoothstep(0.22, 0.85, f_v) * (1.0 - smoothstep(0.85, 1.0, f_v)) * 0.45;

    // Layer 2: Fine clinging storm mist rain droplets beaded across the glass
    let bu: f32 = uv.x * 26.0;
    let bv: f32 = uv.y * 26.0 + time * 0.08;
    let b_cell: Vec2 = vec2(floor(bu), floor(bv));
    let b_rnd: f32 = hash21(b_cell + vec2(11.3, 23.7));
    let b_fx: f32 = fract(bu) - 0.5 + (b_rnd - 0.5) * 0.36;
    let b_fy: f32 = fract(bv) - 0.5 + (fract(b_rnd * 17.1) - 0.5) * 0.36;
    let b_r: f32 = sqrt(b_fx * b_fx + b_fy * b_fy);
    let fine_m: f32 = (1.0 - smoothstep(0.04, 0.22, b_r)) * smoothstep(0.42, 0.85, b_rnd);

    let du: f32 = drop_x * (bead_m * 1.45 + trail_m * 0.55) + b_fx * (fine_m * 0.85);
    let dv: f32 = drop_y * (bead_m * 0.65) + b_fy * (fine_m * 0.85);

    let mut pert: Vec3 = vec3(obj_n.x, obj_n.y + dv * 0.55, obj_n.z + du * 0.55);
    if is_z_pane > 0.5 {
        pert = vec3(obj_n.x + du * 0.55, obj_n.y + dv * 0.55, obj_n.z);
    }
    normalize(pert)
}

/// Waterline Porthole Wave Submersion Shader:
/// When a towering North Atlantic wave rises above a Lower-Deck porthole (`sub_depth > -0.10`),
/// renders churning dark emerald underwater turbulence, rising bubbles & bright foaming meniscus!
#[gpu::helper]
pub fn shade_underwater_porthole(rd: Vec3, sub_depth: f32, time: f32, l_int: f32) -> Vec4 {
    if sub_depth <= -0.12 {
        return vec4(0.0, 0.0, 0.0, 0.0);
    }
    let uv: Vec2 = vec2(rd.z * 3.8 + rd.x * 2.6, rd.y * 4.5 - time * 1.65);
    let turb: f32 = storm_fbm(uv);
    let bub: f32 = smoothstep(0.64, 0.88, value_noise_2d(uv * 3.4 + vec2(time * 0.8, -time * 2.4)));

    // Bright frothy white waterline meniscus surging right across the glass!
    let meniscus: f32 = exp(-sub_depth * sub_depth * 95.0) * (0.55 + 0.45 * turb);
    let deep_f: f32 = smoothstep(-0.04, 0.24, sub_depth);
    let depth_atten: f32 = exp(-sub_depth.max(0.0) * 0.85);

    let mut water_c: Vec3 = mix(vec3(0.008, 0.042, 0.048), vec3(0.025, 0.165, 0.145), turb * depth_atten);
    water_c += vec3(0.12, 0.24, 0.26) * (bub * 0.55 * depth_atten);
    if l_int > 0.01 {
        water_c += vec3(0.14, 0.34, 0.46) * (l_int * depth_atten * (0.35 + 0.65 * turb));
    }
    let foam_c: Vec3 = vec3(0.32, 0.40, 0.46) * (1.0 + l_int * 0.55);
    let col: Vec3 = mix(water_c, foam_c, meniscus.clamp(0.0, 0.88));
    let alpha: f32 = (deep_f * 0.93 + meniscus * 0.78).clamp(0.0, 0.96);
    vec4(col.x, col.y, col.z, alpha)
}

#[gpu::helper]
pub fn eval_rain_ripple_cell(uv: Vec2, time: f32, seed: f32) -> Vec2 {
    let cell: Vec2 = vec2(floor(uv.x), floor(uv.y));
    let loc: Vec2 = vec2(fract(uv.x), fract(uv.y));
    let rnd: f32 = hash21(cell + vec2(seed * 13.7, seed * 29.3));
    let cx: f32 = 0.24 + 0.52 * hash21(cell + vec2(3.1, 7.7));
    let cy: f32 = 0.24 + 0.52 * hash21(cell + vec2(9.4, 2.5));
    let life: f32 = fract(time * 1.45 + rnd);
    let d_vec: Vec2 = loc - vec2(cx, cy);
    let r: f32 = length(d_vec) + 0.001;
    let ring_r: f32 = life * 0.42;
    let dr: f32 = r - ring_r;
    let env: f32 = exp(-dr * dr * 220.0) * (1.0 - life) * smoothstep(0.0, 0.08, life);
    let wave: f32 = sin(dr * 48.0) * env;
    vec2(d_vec.x / r * wave, d_vec.y / r * wave)
}

/// Evaluates ship-local wet planked oak deck seams, organic rain puddles & live raindrop ripples.
/// STRICTLY exterior Main Weather Deck & Forecastle (`y in 0.64..1.38`, outside Wheelhouse)!
/// Lower Deck (`y = -1.55`) & Wheelhouse Bridge (`y = +1.85`) are 100% BONE-DRY (`puddle = 0.0`)!
#[gpu::helper]
pub fn eval_deck_surface(obj_p: Vec3, obj_n: Vec3, time: f32) -> Vec4 {
    let in_bridge_foot: bool = obj_p.z > 3.35 && abs(obj_p.x) < 2.48;
    if obj_n.y < 0.65 || obj_p.y < 0.64 || obj_p.y > 1.38 || in_bridge_foot {
        return vec4(0.0, 0.0, 0.0, 1.0);
    }
    let plank_id: f32 = floor(obj_p.x * 3.25);
    let plank_u: f32 = fract(obj_p.x * 3.25);
    let seam_x: f32 = smoothstep(0.0, 0.075, plank_u) * (1.0 - smoothstep(0.925, 1.0, plank_u));
    let butt_off: f32 = hash21(vec2(plank_id, 5.2)) * 3.0;
    let butt_u: f32 = fract((obj_p.z + butt_off) * 0.34);
    let seam_z: f32 = smoothstep(0.0, 0.014, butt_u) * (1.0 - smoothstep(0.986, 1.0, butt_u));
    let seam: f32 = seam_x * seam_z;
    let plank_var: f32 = 0.76 + 0.38 * hash21(vec2(plank_id, floor((obj_p.z + butt_off) * 0.34)));

    let p_uv: Vec2 = vec2(obj_p.x * 0.58, obj_p.z * 0.40);
    let pn: f32 = storm_fbm(p_uv + vec2(1.4, -2.2));
    let raw_puddle: f32 = smoothstep(0.44, 0.63, pn);
    let puddle: f32 = (raw_puddle * (0.35 + 0.65 * seam)).clamp(0.0, 1.0);

    let mut rip: Vec2 = Vec2::splat(0.0);
    if puddle > 0.12 {
        let r1: Vec2 = eval_rain_ripple_cell(vec2(obj_p.x * 2.1, obj_p.z * 2.1), time, 1.0);
        let r2: Vec2 = eval_rain_ripple_cell(vec2(obj_p.x * 3.1 + 4.3, obj_p.z * 3.1 - 2.7), time * 1.12, 2.0);
        rip = (r1 + r2 * 0.72) * (0.14 * puddle);
    }

    vec4(puddle, rip.x, rip.y, plank_var * (0.34 + 0.66 * seam))
}

/// Brass liner and mullion within each of the two longitudinal porthole openings.
#[gpu::helper]
pub fn porthole_brass_mask(p: Vec3) -> f32 {
    let opening: f32 = abs(abs(p.z - 1.30) - 2.90);
    let vertical: f32 = abs(p.y + 0.05);
    let rim_outer: Vec2 = vec2(opening / 0.543, vertical / 0.319);
    let rim_inner: Vec2 = vec2(opening / 0.463, vertical / 0.244);
    let rim: f32 = smoothstep(0.94, 1.0, dot(rim_inner, rim_inner)) * (1.0 - smoothstep(1.0, 1.07, dot(rim_outer, rim_outer)));
    if abs(p.x) > hull_half_beam(p.z) * 0.96 {
        return rim;
    }
    let liner: f32 = (1.0 - smoothstep(0.58, 0.62, opening)) * (1.0 - smoothstep(0.35, 0.40, abs(p.y + 0.05)));
    let edge: f32 = smoothstep(0.49, 0.53, opening).max(smoothstep(0.286, 0.32, abs(p.y + 0.05)));
    let mullion: f32 = (1.0 - smoothstep(0.030, 0.052, opening)) * (1.0 - smoothstep(0.035, 0.06, abs(abs(p.x) - 2.84)));
    smoothstep(2.58, 2.64, abs(p.x)) * liner * edge.max(mullion)
}

/// Painted strakes follow the rising sheer. The edge stroke is widest on a
/// fresh plane cut and broken where a board's grain meets that cut.
#[gpu::helper]
pub fn brig_planking(along: f32, across: f32) -> Vec3 {
    let warp: f32 = value_noise_2d(vec2(along * 0.52, across * 1.8));
    let plank: f32 = across * 3.05 + 0.10 * warp;
    let row: f32 = floor(plank);
    let phase: f32 = fract(plank);
    let joint: f32 = along * 0.30 + hash21(vec2(row, 2.7));
    let end: f32 = fract(joint);
    let ingrain: f32 = value_noise_2d(vec2(along * 1.22 + row, across * 18.0 + warp));
    let relief: f32 = smoothstep(0.012, 0.065, phase) * smoothstep(0.0, 0.013, end);
    let wear: f32 = smoothstep(0.84, 0.94, phase) * (1.0 - smoothstep(0.97, 1.0, phase)) * smoothstep(0.28, 0.67, ingrain);
    let tint: f32 = 0.7 * hash21(vec2(row, floor(joint))) + 0.3 * ingrain;
    let heartwood: Vec3 = mix(vec3(0.138, 0.043, 0.025), vec3(0.43, 0.192, 0.064), tint);
    mix(heartwood * (0.32 + 0.68 * relief), vec3(0.55, 0.31, 0.117), wear * 0.70)
}

/// Finish index for the separate joinery and provisions mesh. Assignments
/// follow the local profiles in quarters.rs, including the raised cask hoops.
#[gpu::helper]
pub fn brig_prop_finish(p: Vec3) -> u32 {
    if p.x < -1.30 && p.z > 5.30 && p.z < 7.12 && p.y < 0.18 {
        return 1u32;
    }
    if p.x > 1.30 && p.z > 5.50 && p.z < 7.55 && p.y < 0.53 {
        if p.z < 6.37 && p.y > -0.66 { return 2u32; }
        if p.z > 6.62 && p.y > -0.09 { return 3u32; }
        if p.z < 6.74 { return 4u32; }
    }
    if p.x > 1.27 && p.z > 3.75 && p.z < 4.68 && p.y > -0.712 && p.y < -0.48 { return 5u32; }
    if p.x < -1.30 && p.z > 5.65 && p.z < 7.32 && p.y > 2.788 {
        if p.z > 6.65 { return 6u32; }
        if p.z < 6.36 { return 7u32; }
    }
    if p.x < -1.25 && p.z < -2.55 && p.y < -0.67 {
        if abs(abs(p.x + 1.90) - 0.33) < 0.05 || (abs(p.x + 1.90) < 0.082 && p.z > -2.81) { return 6u32; }
    }
    if p.x > 1.30 && p.z < -1.95 && p.y < -0.67 {
        if abs(p.y + 1.34) < 0.042 || abs(p.y + 0.89) < 0.043 { return 4u32; }
    }
    return 0u32;
}

/// Ship-local linear reflectance and roughness, shared by primary and reflected rays.
#[gpu::helper]
pub fn eval_ship_albedo_rough(
    obj_p: Vec3,
    obj_n: Vec3,
    meta_ar: Vec4,
    mat_kind: u32,
    deck_info: Vec4,
) -> Vec4 {
    let mut albedo: Vec3 = meta_ar.xyz();
    let mut rough: f32 = meta_ar.w;

    if mat_kind == 0u32 {
        let grain: f32 = value_noise_2d(vec2(obj_p.x * 19.0 + obj_p.y * 11.0, obj_p.z * 0.88));
        let is_lower_int: bool = obj_p.y < 0.62 && obj_p.y > -1.65 && obj_p.z > -3.95 && obj_p.z < 7.80 && abs(obj_p.x) < 2.80;
        if is_lower_int {
            // Warm dry oiled oak interior of Floor 0 Lower-Deck Captain's Quarters!
            let plank_s: f32 = smoothstep(0.0, 0.024, abs(fract(obj_p.x * 6.25) - 0.5));
            let is_floor: f32 = smoothstep(0.65, 0.85, obj_n.y);
            let wall_oak: Vec3 = mix(vec3(0.088, 0.056, 0.032), vec3(0.148, 0.096, 0.054), grain);
            let flr_oak: Vec3 = mix(vec3(0.105, 0.068, 0.038), vec3(0.165, 0.112, 0.064), grain) * (0.72 + 0.28 * plank_s);
            albedo = mix(wall_oak, flr_oak, is_floor);
            rough = 0.42;
        } else {
            let bow: f32 = ((-obj_p.z - 3.0) / 7.6).clamp(0.0, 1.0);
            let stern: f32 = ((obj_p.z - 3.0) / 5.8).clamp(0.0, 1.0);
            let sheer: f32 = 0.36 * bow * bow + 0.40 * stern * stern;
            let along: f32 = obj_p.z + obj_p.x * abs(obj_n.z);
            let oak: Vec3 = brig_planking(along, obj_p.y - sheer);
            let upper: f32 = obj_p.y - sheer - 0.46;
            let lower: f32 = obj_p.y + 0.80 - 0.53 * bow * bow - 0.31 * stern * stern;
            let wale: f32 = 1.0 - smoothstep(0.075, 0.115, abs(lower).min(abs(upper)));
            let gilt: f32 = 1.0 - smoothstep(0.014, 0.041, abs(upper - 0.07));
            let topsides: Vec3 = mix(oak, oak * vec3(0.19, 1.20, 1.55), smoothstep(0.05, 0.18, upper) * 0.76);
            let trim: Vec3 = mix(vec3(0.046, 0.049, 0.055), vec3(0.69, 0.358, 0.067), gilt);
            let prow: f32 = smoothstep(10.0, 10.25, -obj_p.z) * (1.0 - smoothstep(0.47, 0.59, abs(obj_p.x))) * smoothstep(0.06, 0.20, obj_p.y);
            let shell: Vec3 = mix(mix(topsides, trim, wale), mix(vec3(0.37, 0.143, 0.039), vec3(0.76, 0.46, 0.088), grain), prow);
            let deck_y: f32 = main_deck_y(obj_p.z);
            let is_deck: f32 = smoothstep(0.60, 0.85, abs(obj_n.y)) * (1.0 - smoothstep(0.10, 0.21, abs(obj_p.y - deck_y)));
            let teak: Vec3 = mix(vec3(0.27, 0.113, 0.045), vec3(0.43, 0.245, 0.089), grain) * deck_info.w;
            albedo = mix(shell, teak * (1.0 - 0.38 * deck_info.x), is_deck);
            rough = mix(0.43 + grain * 0.09, mix(0.47, 0.085, deck_info.x), is_deck);
        }
        let brass: f32 = porthole_brass_mask(obj_p);
        albedo = mix(albedo, vec3(0.60, 0.42, 0.16), brass);
        rough = mix(rough, 0.20, brass);
        // The winged transom badge projects beyond the planking. A dark
        // verdigris backplate separates the faceted gold star from its wings.
        if obj_p.z > 8.846 && obj_p.y < 2.12 {
            let radial: f32 = length(vec2(obj_p.x, obj_p.y - 1.08));
            let inset: f32 = (1.0 - smoothstep(0.58, 0.64, radial)) * (1.0 - smoothstep(8.963, 8.977, obj_p.z));
            albedo = mix(vec3(0.72, 0.35, 0.064), vec3(0.025, 0.145, 0.132), inset);
            rough = 0.28 + 0.12 * inset;
        }
    } else if mat_kind == 1u32 {
        // Walk-In Wheelhouse / Bridge: Warm dry mahogany walls & varnished oak floor inside, wet tarred roof outside!
        let grain: f32 = 0.5 + 0.5 * sin(obj_p.x * 16.0 + obj_p.z * 14.0 + obj_p.y * 6.0);
        let in_bridge_int: bool = obj_p.y > 1.78 && obj_p.y < 4.32 && obj_p.z > 3.46 && obj_p.z < 8.18 && abs(obj_p.x) < 2.38;
        if in_bridge_int {
            let is_flr: f32 = smoothstep(0.75, 0.92, obj_n.y) * (1.0 - smoothstep(1.88, 2.02, obj_p.y));
            let flr_plank: f32 = smoothstep(-0.90, -0.72, sin(obj_p.x * 26.0));
            let oak_flr: Vec3 = mix(vec3(0.135, 0.088, 0.048), vec3(0.205, 0.138, 0.075), grain) * (0.76 + 0.24 * flr_plank);
            let mahog: Vec3 = mix(vec3(0.125, 0.048, 0.026), vec3(0.210, 0.082, 0.042), grain);
            albedo = mix(mahog, oak_flr, is_flr);
            // Brass binnacle hood & helm bezel on front console (`z in 3.72..4.08`, `y > 2.82`)
            let is_brass: f32 = smoothstep(2.82, 2.90, obj_p.y) * (1.0 - smoothstep(4.06, 4.18, obj_p.z)) * (1.0 - smoothstep(0.65, 0.85, abs(obj_p.x + 0.35)));
            albedo = mix(albedo, vec3(0.64, 0.44, 0.18), is_brass);
            rough = mix(0.36, 0.18, is_brass);
        } else {
            let wood: Vec3 = brig_planking(obj_p.x + obj_p.z, obj_p.y);
            let moulding: f32 = 1.0 - smoothstep(0.025, 0.065, abs(obj_p.y - 2.72).min(abs(obj_p.y - 4.21)));
            let roof: f32 = smoothstep(4.32, 4.39, obj_p.y);
            let gingerbread: Vec3 = mix(wood * vec3(0.90, 0.76, 0.86), vec3(0.62, 0.32, 0.066), moulding);
            albedo = mix(gingerbread, wood * vec3(0.20, 1.23, 1.67), roof);
            rough = mix(0.40, 0.53, roof);
        }
    } else if mat_kind == 2u32 {
        let fibre: f32 = value_noise_2d(vec2(obj_p.x * 14.0 + obj_p.z * 8.0, obj_p.y * 0.65));
        let spruce: Vec3 = mix(vec3(0.195, 0.105, 0.043), vec3(0.30, 0.185, 0.083), fibre);
        let in_stays: f32 = smoothstep(0.38, 0.64, abs(obj_p.x));
        albedo = mix(spruce, vec3(0.039, 0.048, 0.048), in_stays);
        rough = mix(0.33, 0.58, in_stays);
    } else if mat_kind == 3u32 {
        let dressing: f32 = value_noise_2d(vec2(obj_p.x + obj_p.z * 0.8, obj_p.y * 1.4));
        let teal: Vec3 = mix(vec3(0.025, 0.176, 0.164), vec3(0.08, 0.33, 0.276), dressing);
        let crimson: Vec3 = mix(vec3(0.32, 0.037, 0.052), vec3(0.56, 0.105, 0.096), dressing);
        albedo = mix(teal, crimson, smoothstep(9.42, 9.77, obj_p.y));
        // A forked lightning pennant flanks the diamond on the great forecourse.
        if obj_p.z < -2.80 && obj_p.z > -5.75 && obj_p.y > 5.65 && obj_p.y < 8.95 {
            let ax: f32 = abs(obj_p.x);
            let h: f32 = obj_p.y - 7.36;
            let lozenge: f32 = ax * 1.10 + abs(h) * 0.77;
            let border: f32 = 1.0 - smoothstep(0.065, 0.095, abs(lozenge - 0.96));
            let barb: f32 = (1.0 - smoothstep(0.045, 0.13, abs(h - ax * 0.54 + 0.48))) * smoothstep(0.47, 0.58, ax) * (1.0 - smoothstep(1.58, 1.69, ax));
            albedo = mix(albedo, vec3(0.83, 0.61, 0.28), border.max(barb) * (0.81 + dressing * 0.16));
        }
        rough = 0.72 + 0.10 * dressing;
    } else if mat_kind == 4u32 {
        let r_hub: f32 = length(vec2(obj_p.x, obj_p.y));
        let is_brass: f32 = (1.0 - smoothstep(0.12, 0.16, r_hub))
            + smoothstep(0.36, 0.38, r_hub) * (1.0 - smoothstep(0.41, 0.43, r_hub));
        let brass_m: f32 = is_brass.clamp(0.0, 1.0);
        albedo = mix(vec3(0.18, 0.075, 0.036), vec3(0.74, 0.52, 0.20), brass_m);
        rough = mix(0.22, 0.15, brass_m);
    } else if mat_kind == 5u32 {
        albedo = vec3(0.62, 0.43, 0.17);
        rough = 0.19;
    } else if mat_kind == 6u32 {
        let plank_c: f32 = 0.5 + 0.5 * sin(obj_p.y * 18.0 + obj_p.z * 12.0);
        if obj_p.y < 0.35 {
            // Dry Lower-Deck Captain's Table, Bunk, Bench & Sea Chests!
            albedo = mix(vec3(0.115, 0.072, 0.040), vec3(0.185, 0.118, 0.064), plank_c);
            rough = 0.44;
        } else {
            let is_iron: f32 = (1.0 - smoothstep(-6.2, -5.6, obj_p.z)) + smoothstep(2.65, 2.85, abs(obj_p.x));
            let iron_m: f32 = is_iron.clamp(0.0, 1.0);
            let crate_wood: Vec3 = mix(vec3(0.068, 0.048, 0.032), vec3(0.115, 0.082, 0.052), plank_c);
            albedo = mix(crate_wood, vec3(0.10, 0.11, 0.125), iron_m);
            rough = mix(0.32, 0.22, iron_m);
        }
        let finish: u32 = brig_prop_finish(obj_p);
        if finish == 1u32 {
            albedo = mix(vec3(0.069, 0.23, 0.166), vec3(0.46, 0.115, 0.071), smoothstep(-0.74, -0.65, obj_p.y));
            rough = 0.84;
        }
        if finish == 2u32 {
            albedo = vec3(0.66, 0.248, 0.092);
            rough = 0.32;
        }
        if finish == 3u32 {
            albedo = vec3(0.035, 0.225, 0.147);
            rough = 0.12;
        }
        if finish == 4u32 {
            albedo = vec3(0.094, 0.091, 0.103);
            rough = 0.48;
        }
        if finish == 5u32 {
            albedo = vec3(0.43, 0.56, 0.49);
            rough = 0.29;
        }
        if finish == 6u32 {
            albedo = vec3(0.73, 0.411, 0.106);
            rough = 0.28;
        }
        if finish == 7u32 {
            let ink: f32 = smoothstep(2.81, 2.814, obj_p.y) * (1.0 - smoothstep(0.16, 0.18, abs(obj_p.z - 6.04)));
            albedo = mix(vec3(0.73, 0.556, 0.292), vec3(0.109, 0.073, 0.052), ink);
            rough = 0.77;
        }
    }

    vec4(albedo.x, albedo.y, albedo.z, rough)
}

#[gpu::helper]
pub fn eval_ship_metal_emit(
    obj_p: Vec3,
    obj_n: Vec3,
    meta_em: Vec4,
    mat_kind: u32,
    time: f32,
) -> Vec4 {
    let emit: Vec3 = meta_em.xyz();
    let mut metal: f32 = 0.0;
    let _unused: f32 = obj_n.y + time * 0.0;

    if mat_kind == 0u32 {
        metal = porthole_brass_mask(obj_p) * 0.85;
        if obj_p.z > 8.846 && obj_p.y < 2.12 {
            metal = 0.78;
        }
    } else if mat_kind == 1u32 {
        if obj_p.y > 2.82 && obj_p.z < 4.18 && obj_p.z > 3.65 && abs(obj_p.x + 0.35) < 0.72 {
            metal = 0.86;
        }
    } else if mat_kind == 4u32 {
        let r_hub: f32 = length(vec2(obj_p.x, obj_p.y));
        let is_brass: f32 = (1.0 - smoothstep(0.12, 0.16, r_hub))
            + smoothstep(0.36, 0.38, r_hub) * (1.0 - smoothstep(0.41, 0.43, r_hub));
        metal = is_brass.clamp(0.0, 1.0) * 0.92;
    } else if mat_kind == 5u32 {
        metal = 0.88;
    } else if mat_kind == 6u32 {
        let finish: u32 = brig_prop_finish(obj_p);
        if finish == 2u32 || finish == 4u32 || finish == 6u32 {
            metal = 0.87;
        } else if finish == 0u32 && obj_p.y >= 0.35 {
            let is_iron: f32 = (1.0 - smoothstep(-6.2, -5.6, obj_p.z)) + smoothstep(2.65, 2.85, abs(obj_p.x));
            metal = is_iron.clamp(0.0, 1.0) * 0.82;
        }
    }

    vec4(emit.x, emit.y, emit.z, metal + _unused * 0.0)
}

#[gpu::helper]
pub fn eval_point_light(
    p: Vec3,
    n: Vec3,
    view_d: Vec3,
    albedo: Vec3,
    rm_vis: Vec3,
    light: Vec4,
    l_col: Vec3,
) -> Vec3 {
    let to_l: Vec3 = light.xyz() - p;
    let d2: f32 = dot(to_l, to_l);
    if d2 > 340.0 || light.w <= 0.001 || rm_vis.z <= 0.001 {
        return Vec3::splat(0.0);
    }
    let dist: f32 = sqrt(d2 + 0.03);
    let l_dir: Vec3 = to_l / dist;
    let ndl: f32 = dot(n, l_dir).max(0.0);
    if ndl <= 0.001 {
        return Vec3::splat(0.0);
    }
    let rough: f32 = rm_vis.x;
    let metal: f32 = rm_vis.y;
    let vis: f32 = rm_vis.z;
    let f0: Vec3 = mix(Vec3::splat(0.04), albedo, metal);
    let diff: Vec3 = albedo * ((1.0 - metal) * (1.0 / 3.14159265));
    let spec: Vec3 = ggx_spec(n, view_d, l_dir, rough, f0);
    let atten: f32 = light.w / (1.0 + d2 * 0.14 + dist * 0.12);
    l_col * (diff + spec) * (ndl * atten * vis)
}

/// Evaluates base hemisphere ambient (warm cozy interior bounce vs cold storm sky outdoors),
/// pale storm-break directional rim, and sheet-lightning key light with RT shadow visibility `sh_l`.
#[gpu::helper]
pub fn shade_ship_sky_and_bolt(
    wn: Vec3,
    vd: Vec3,
    ar: Vec4,
    em_m: Vec4,
    storm_sky: Vec4,
    lightning_dir: Vec4,
    sh_in: Vec2,
) -> Vec3 {
    let albedo: Vec3 = ar.xyz();
    let rough: f32 = ar.w;
    let metal: f32 = em_m.w;
    let sh_l: f32 = sh_in.x;
    let in_sh: f32 = sh_in.y;

    let hemi: f32 = wn.y * 0.5 + 0.5;
    let ext_amb: Vec3 = mix(vec3(0.014, 0.024, 0.036), vec3(0.064, 0.095, 0.136), hemi);
    let int_amb: Vec3 = mix(vec3(0.024, 0.013, 0.006), vec3(0.052, 0.028, 0.012), hemi);
    let amb: Vec3 = mix(ext_amb, int_amb, in_sh);
    let mut col: Vec3 = albedo * amb * (0.95 - 0.35 * metal);

    let f0: Vec3 = mix(Vec3::splat(0.04), albedo, metal);
    let ext_scale: f32 = 1.0 - 0.80 * in_sh;
    let break_d: Vec3 = storm_sky.xyz();
    let ndl_b: f32 = dot(wn, break_d).max(0.0);
    let spec_b: Vec3 = ggx_spec(wn, vd, break_d, rough, f0);
    col += vec3(0.14, 0.21, 0.30) * (albedo * ((1.0 - metal) * 0.3183) + spec_b) * (ndl_b * ext_scale);

    let l_int: f32 = lightning_dir.w;
    if l_int > 0.015 {
        let l_dir: Vec3 = lightning_dir.xyz();
        let ndl_l: f32 = dot(wn, l_dir).max(0.0);
        if ndl_l > 0.005 {
            let spec_l: Vec3 = ggx_spec(wn, vd, l_dir, rough, f0);
            let diff_l: Vec3 = albedo * ((1.0 - metal) * (1.0 / 3.14159265));
            col += vec3(0.68, 0.84, 1.42) * (diff_l + spec_l) * (ndl_l * l_int * sh_l * 1.15);
        }
        let sky_l_w: f32 = mix(0.28 + 0.42 * hemi, 0.14, in_sh);
        col += albedo * vec3(0.18, 0.25, 0.42) * (l_int * sky_l_w * (1.0 - metal * 0.5));
    }

    col
}

/// Fast direct shading for 1-bounce hardware-RT reflection hits (in glass, wet puddles & ocean!).
#[gpu::helper]
pub fn shade_refl_surface(
    obj_p: Vec3,
    wn: Vec3,
    view_d: Vec3,
    ar: Vec4,
    em_m: Vec4,
    storm_sky: Vec4,
    lightning_dir: Vec4,
) -> Vec3 {
    let albedo: Vec3 = ar.xyz();
    let rough: f32 = ar.w;
    let emit: Vec3 = em_m.xyz();
    let metal: f32 = em_m.w;

    let hemi: f32 = wn.y * 0.5 + 0.5;
    let sky_amb: Vec3 = mix(vec3(0.016, 0.025, 0.038), vec3(0.068, 0.098, 0.138), hemi);
    let mut col: Vec3 = albedo * sky_amb * 0.95;

    let warm_fill: f32 = (1.0 - smoothstep(0.0, 9.5, abs(obj_p.z))) * (1.0 - smoothstep(0.5, 7.5, obj_p.y));
    col += albedo * vec3(0.36, 0.18, 0.055) * (warm_fill * 0.72);

    let l_int: f32 = lightning_dir.w;
    if l_int > 0.005 {
        let l_dir: Vec3 = lightning_dir.xyz();
        let ndl: f32 = dot(wn, l_dir).max(0.0);
        let f0: Vec3 = mix(Vec3::splat(0.04), albedo, metal);
        let spec: Vec3 = ggx_spec(wn, view_d, l_dir, rough, f0);
        col += vec3(0.65, 0.82, 1.38) * (albedo * 0.30 + spec) * (ndl * l_int * 0.85);
    }

    let ndl_b: f32 = dot(wn, storm_sky.xyz()).max(0.0);
    col += albedo * vec3(0.12, 0.17, 0.24) * (ndl_b * 0.45);
    col + emit
}

/// Evaluates thin, fast, singularity-free 360-deg cylindrical slanted North Atlantic rain needles
/// (`0.0` for >95% of pixels so RT roof-occlusion rays ONLY fire on active rain streaks!).
#[gpu::helper]
pub fn eval_rain_needle(sp: Vec3, rain_rd: Vec3, shell_r: f32, lf: f32, time: f32) -> f32 {
    // Exact 360-deg cylindrical rain arc-length using first-class `atan2(hz, hx)`!
    let h_len: f32 = length(vec2(rain_rd.x, rain_rd.z)).max(0.001);
    let hx: f32 = rain_rd.x / h_len;
    let hz: f32 = rain_rd.z / h_len;
    let ang: f32 = atan2(hz, hx);
    // Wind slant projected onto cylinder tangent so rain leans naturally with the 3D gale
    let wind_tan: f32 = -hz * 0.22 + hx * 0.15;
    let u: f32 = ang * shell_r - sp.y * wind_tan + lf * 3.7;
    let v: f32 = sp.y + time * (21.0 + lf * 3.4) + lf * 5.3;
    let gx: f32 = u * (16.0 + lf * 4.5);
    let gy: f32 = v * (0.72 + lf * 0.12);
    let ix: f32 = floor(gx);
    let iy: f32 = floor(gy);
    let rnd: f32 = hash21(vec2(ix + lf * 23.0, iy));
    if rnd <= 0.87 {
        return 0.0;
    }
    let fx: f32 = fract(gx) - 0.5;
    let fy: f32 = fract(gy);
    let streak_x: f32 = exp(-fx * fx * 420.0);
    let streak_y: f32 = smoothstep(0.0, 0.16, fy) * (1.0 - smoothstep(0.42, 1.0, fy));
    streak_x * streak_y * (0.48 + 0.52 * fract(rnd * 27.1))
}

/// Shades a confirmed exterior, roof-unoccluded 3D rain needle illuminated strongly by the warm
/// cones of the deck lanterns & bridge glow, and flashing crisp silver during lightning!
#[gpu::helper]
pub fn shade_rain_needle(
    sp: Vec3,
    drop_a: f32,
    lf: f32,
    l_int: f32,
    l0: Vec4,
    l1: Vec4,
    cg: Vec4,
) -> Vec3 {
    let d0: f32 = dot(sp - l0.xyz(), sp - l0.xyz());
    let d1: f32 = dot(sp - l1.xyz(), sp - l1.xyz());
    let dc: f32 = dot(sp - cg.xyz(), sp - cg.xyz());
    let warm_l: f32 = (l0.w / (1.0 + d0 * 0.28))
        + (l1.w / (1.0 + d1 * 0.28))
        + (cg.w / (1.0 + dc * 0.22)) * 0.55;
    let rain_col: Vec3 = vec3(0.036, 0.056, 0.084)
        + vec3(0.62, 0.80, 1.38) * (l_int * 0.55)
        + vec3(1.18, 0.64, 0.22) * (warm_l * 0.28);
    let depth_w: f32 = 0.28 / (1.0 + lf * 0.42);
    rain_col * (drop_a * depth_w)
}

#[gpu::helper]
pub fn aces_hdr_tonemap(x: Vec3, peak: f32) -> Vec3 {
    let p: f32 = peak.max(1.0);
    let s: Vec3 = x * (1.0 / p);
    let num: Vec3 = s * (s * 2.51 + Vec3::splat(0.03));
    let den: Vec3 = s * (s * 2.43 + Vec3::splat(0.59)) + Vec3::splat(0.14);
    (num / den).clamp(Vec3::splat(0.0), Vec3::splat(1.0)) * p
}

#[gpu::helper]
pub fn linear_srgb_to_p3(c: Vec3) -> Vec3 {
    vec3(
        c.x * 0.822462 + c.y * 0.177538,
        c.x * 0.033194 + c.y * 0.966806,
        c.x * 0.017083 + c.y * 0.072397 + c.z * 0.910520,
    )
}

#[gpu::helper]
pub fn cinema_grade(c: Vec3) -> Vec3 {
    let l: f32 = luma_hdr(c);
    let shadow_w: f32 = 1.0 - smoothstep(0.0, 0.26, l);
    let hi_w: f32 = smoothstep(0.35, 1.35, l);
    let mut out: Vec3 = c * vec3(0.98, 1.00, 1.03);
    out += vec3(-0.002, 0.001, 0.006) * shadow_w;
    out *= mix(Vec3::splat(1.0), vec3(1.04, 1.00, 0.96), hi_w * 0.35);
    out.max(Vec3::splat(0.0))
}

// =============================================================================
// 4. CPU-Side Symbolic Gradient Wrapper (GPU side synthesized via gpu::diff!)
// =============================================================================

fn grad_storm_ocean_p(p: Vec3) -> Vec3 {
    match eval_symbolic_grad_fn(&storm_ocean::IR, "p", &[("p", EvalVal::Vec3(p))]) {
        Ok(value) => match value.as_vec3() {
            Some(grad) => return grad,
            None => eprintln!("storm_ocean gradient expected Vec3, got {value:?}"),
        },
        Err(e) => eprintln!("storm_ocean gradient failed at {p:?}: {e}"),
    }
    Vec3::splat(0.0)
}

// =============================================================================
// 5. Four-Pass Pipelined 90-120 Hz GPU IFFT Ocean + Hardware-RT Glass & Storm
// =============================================================================

/// Pass 0: Separable 128x128 GPU Tessendorf JONSWAP IFFT — Horizontal Row Pass!
/// Runs a true 7-stage 128-point Radix-2 Cooley-Tukey DIT IFFT in 4 KB of Apple Silicon on-chip
/// `threadgroup` SRAM (`128x1` threads/TG, `128` TGs — 1 TG per spectral row) for all 16,384 wave
/// frequencies (`h(k, t)`, spectral `i*kx*h`, `i*kz*h`, and Jacobian crest-folding `k_fold*h`).
#[gpu::kernel(threads = (128, 1), ir)]
pub fn ocean_ifft_rows(
    t: Thread,
    root: &StormFrameRoot,
    h0_buf: &[Vec4],
    ifft_row_h: &Texture2dWrite,
    ifft_row_z: &Texture2dWrite,
) {
    let mut sh_re: [f32; 128] = workgroup_shared();
    let mut sh_im: [f32; 128] = workgroup_shared();
    let mut sdx_re: [f32; 128] = workgroup_shared();
    let mut sdx_im: [f32; 128] = workgroup_shared();
    let mut sdz_re: [f32; 128] = workgroup_shared();
    let mut sdz_im: [f32; 128] = workgroup_shared();
    let mut sf_re: [f32; 128] = workgroup_shared();
    let mut sf_im: [f32; 128] = workgroup_shared();

    let tid: u32 = t.local().x;
    let lane = gpu::math::to_usize(tid);
    let ky: u32 = t.group().x;
    if ky >= 128u32 {
        return;
    }

    let time: f32 = root.cam_fwd.w;
    let mut ny: f32 = to_f32(ky);
    if ky >= 64u32 {
        ny -= 128.0;
    }
    let kz_val: f32 = ny * 0.09239978;
    let kz2: f32 = kz_val * kz_val;

    let kx: u32 = bit_reverse_7(tid);
    let h0: Vec4 = at(h0_buf, ky * 128u32 + kx);
    let mut nx: f32 = to_f32(kx);
    if kx >= 64u32 {
        nx -= 128.0;
    }
    let kx_val: f32 = nx * 0.09239978;
    let k_len: f32 = sqrt(kx_val * kx_val + kz2);
    let omega: f32 = sqrt(9.81 * k_len);
    let wt: f32 = omega * time;
    let cw: f32 = cos(wt);
    let sw: f32 = sin(wt);

    // Hermitian-symmetric traveling wave spectrum: h0(k)*e^{-i*w*t} + conj(h0(-k))*e^{+i*w*t}
    let h_re: f32 = (h0.x + h0.z) * cw + (h0.y + h0.w) * sw;
    let h_im: f32 = (h0.z - h0.x) * sw + (h0.y - h0.w) * cw;
    let k_fold: f32 = k_len / (1.0 + 0.22 * k_len);

    sh_re[lane] = h_re;
    sh_im[lane] = h_im;
    sdx_re[lane] = -h_im * kx_val;
    sdx_im[lane] = h_re * kx_val;
    sdz_re[lane] = -h_im * kz_val;
    sdz_im[lane] = h_re * kz_val;
    sf_re[lane] = h_re * k_fold;
    sf_im[lane] = h_im * k_fold;
    workgroup_barrier();

    for stage in 0u32..7u32 {
        let half_span: u32 = 1u32 << stage;
        let is_upper: bool = (tid & half_span) == 0u32;
        let partner: u32 = tid ^ half_span;
        let even_idx = gpu::math::to_usize(select(is_upper, tid, partner));
        let odd_idx = gpu::math::to_usize(select(is_upper, partner, tid));
        let j: u32 = tid & (half_span - 1u32);
        let ang: f32 = 3.14159265 * (to_f32(j) / to_f32(half_span));
        let c: f32 = cos(ang);
        let s: f32 = sin(ang);

        let u_hr: f32 = sh_re[even_idx];
        let u_hi: f32 = sh_im[even_idx];
        let v_hr: f32 = sh_re[odd_idx];
        let v_hi: f32 = sh_im[odd_idx];
        let t_hr: f32 = v_hr * c - v_hi * s;
        let t_hi: f32 = v_hr * s + v_hi * c;
        let out_hr: f32 = select(is_upper, u_hr + t_hr, u_hr - t_hr);
        let out_hi: f32 = select(is_upper, u_hi + t_hi, u_hi - t_hi);

        let u_dxr: f32 = sdx_re[even_idx];
        let u_dxi: f32 = sdx_im[even_idx];
        let v_dxr: f32 = sdx_re[odd_idx];
        let v_dxi: f32 = sdx_im[odd_idx];
        let t_dxr: f32 = v_dxr * c - v_dxi * s;
        let t_dxi: f32 = v_dxr * s + v_dxi * c;
        let out_dxr: f32 = select(is_upper, u_dxr + t_dxr, u_dxr - t_dxr);
        let out_dxi: f32 = select(is_upper, u_dxi + t_dxi, u_dxi - t_dxi);

        let u_dzr: f32 = sdz_re[even_idx];
        let u_dzi: f32 = sdz_im[even_idx];
        let v_dzr: f32 = sdz_re[odd_idx];
        let v_dzi: f32 = sdz_im[odd_idx];
        let t_dzr: f32 = v_dzr * c - v_dzi * s;
        let t_dzi: f32 = v_dzr * s + v_dzi * c;
        let out_dzr: f32 = select(is_upper, u_dzr + t_dzr, u_dzr - t_dzr);
        let out_dzi: f32 = select(is_upper, u_dzi + t_dzi, u_dzi - t_dzi);

        let u_fr: f32 = sf_re[even_idx];
        let u_fi: f32 = sf_im[even_idx];
        let v_fr: f32 = sf_re[odd_idx];
        let v_fi: f32 = sf_im[odd_idx];
        let t_fr: f32 = v_fr * c - v_fi * s;
        let t_fi: f32 = v_fr * s + v_fi * c;
        let out_fr: f32 = select(is_upper, u_fr + t_fr, u_fr - t_fr);
        let out_fi: f32 = select(is_upper, u_fi + t_fi, u_fi - t_fi);

        workgroup_barrier();
        sh_re[lane] = out_hr;
        sh_im[lane] = out_hi;
        sdx_re[lane] = out_dxr;
        sdx_im[lane] = out_dxi;
        sdz_re[lane] = out_dzr;
        sdz_im[lane] = out_dzi;
        sf_re[lane] = out_fr;
        sf_im[lane] = out_fi;
        workgroup_barrier();
    }

    ifft_row_h.store(
        uvec2(tid, ky),
        vec4(sh_re[lane], sh_im[lane], sdx_re[lane], sdx_im[lane]),
    );
    ifft_row_z.store(
        uvec2(tid, ky),
        vec4(sdz_re[lane], sdz_im[lane], sf_re[lane], sf_im[lane]),
    );
}

/// Pass 1: Separable 128x128 GPU Tessendorf JONSWAP IFFT — Vertical Column Pass!
/// Runs the matching 7-stage 128-point Radix-2 Cooley-Tukey DIT IFFT in 4 KB of on-chip
/// `threadgroup` SRAM (`128x1` threads/TG, `128` TGs) and outputs `ocean_field_tex`
/// (`Rgba32Float`: `height_y, slope_dx, slope_dz, folding_foam`).
#[gpu::kernel(threads = (128, 1), ir)]
pub fn ocean_ifft_cols(
    t: Thread,
    ifft_row_h: &Texture2d,
    ifft_row_z: &Texture2d,
    ocean_field_tex: &Texture2dWrite,
) {
    let mut sh_re: [f32; 128] = workgroup_shared();
    let mut sh_im: [f32; 128] = workgroup_shared();
    let mut sdx_re: [f32; 128] = workgroup_shared();
    let mut sdx_im: [f32; 128] = workgroup_shared();
    let mut sdz_re: [f32; 128] = workgroup_shared();
    let mut sdz_im: [f32; 128] = workgroup_shared();
    let mut sf_re: [f32; 128] = workgroup_shared();
    let mut sf_im: [f32; 128] = workgroup_shared();

    let tid: u32 = t.local().x;
    let lane = gpu::math::to_usize(tid);
    let x: u32 = t.group().x;
    if x >= 128u32 {
        return;
    }

    let ky: u32 = bit_reverse_7(tid);
    let rh: Vec4 = ifft_row_h.load_texel(uvec2(x, ky));
    let rz: Vec4 = ifft_row_z.load_texel(uvec2(x, ky));

    sh_re[lane] = rh.x;
    sh_im[lane] = rh.y;
    sdx_re[lane] = rh.z;
    sdx_im[lane] = rh.w;
    sdz_re[lane] = rz.x;
    sdz_im[lane] = rz.y;
    sf_re[lane] = rz.z;
    sf_im[lane] = rz.w;
    workgroup_barrier();

    for stage in 0u32..7u32 {
        let half_span: u32 = 1u32 << stage;
        let is_upper: bool = (tid & half_span) == 0u32;
        let partner: u32 = tid ^ half_span;
        let even_idx = gpu::math::to_usize(select(is_upper, tid, partner));
        let odd_idx = gpu::math::to_usize(select(is_upper, partner, tid));
        let j: u32 = tid & (half_span - 1u32);
        let ang: f32 = 3.14159265 * (to_f32(j) / to_f32(half_span));
        let c: f32 = cos(ang);
        let s: f32 = sin(ang);

        let u_hr: f32 = sh_re[even_idx];
        let u_hi: f32 = sh_im[even_idx];
        let v_hr: f32 = sh_re[odd_idx];
        let v_hi: f32 = sh_im[odd_idx];
        let t_hr: f32 = v_hr * c - v_hi * s;
        let t_hi: f32 = v_hr * s + v_hi * c;
        let out_hr: f32 = select(is_upper, u_hr + t_hr, u_hr - t_hr);
        let out_hi: f32 = select(is_upper, u_hi + t_hi, u_hi - t_hi);

        let u_dxr: f32 = sdx_re[even_idx];
        let u_dxi: f32 = sdx_im[even_idx];
        let v_dxr: f32 = sdx_re[odd_idx];
        let v_dxi: f32 = sdx_im[odd_idx];
        let t_dxr: f32 = v_dxr * c - v_dxi * s;
        let t_dxi: f32 = v_dxr * s + v_dxi * c;
        let out_dxr: f32 = select(is_upper, u_dxr + t_dxr, u_dxr - t_dxr);
        let out_dxi: f32 = select(is_upper, u_dxi + t_dxi, u_dxi - t_dxi);

        let u_dzr: f32 = sdz_re[even_idx];
        let u_dzi: f32 = sdz_im[even_idx];
        let v_dzr: f32 = sdz_re[odd_idx];
        let v_dzi: f32 = sdz_im[odd_idx];
        let t_dzr: f32 = v_dzr * c - v_dzi * s;
        let t_dzi: f32 = v_dzr * s + v_dzi * c;
        let out_dzr: f32 = select(is_upper, u_dzr + t_dzr, u_dzr - t_dzr);
        let out_dzi: f32 = select(is_upper, u_dzi + t_dzi, u_dzi - t_dzi);

        let u_fr: f32 = sf_re[even_idx];
        let u_fi: f32 = sf_im[even_idx];
        let v_fr: f32 = sf_re[odd_idx];
        let v_fi: f32 = sf_im[odd_idx];
        let t_fr: f32 = v_fr * c - v_fi * s;
        let t_fi: f32 = v_fr * s + v_fi * c;
        let out_fr: f32 = select(is_upper, u_fr + t_fr, u_fr - t_fr);
        let out_fi: f32 = select(is_upper, u_fi + t_fi, u_fi - t_fi);

        workgroup_barrier();
        sh_re[lane] = out_hr;
        sh_im[lane] = out_hi;
        sdx_re[lane] = out_dxr;
        sdx_im[lane] = out_dxi;
        sdz_re[lane] = out_dzr;
        sdz_im[lane] = out_dzi;
        sf_re[lane] = out_fr;
        sf_im[lane] = out_fi;
        workgroup_barrier();
    }

    ocean_field_tex.store(
        uvec2(x, tid),
        vec4(sh_re[lane], sdx_re[lane], sdz_re[lane], sf_re[lane]),
    );
}

/// Pass 2: Exact GPU-Coupled 5-Point Hydrostatic Buoyancy Readback (`8x1` threads).
/// Evaluates the exact combined ocean height (Cascade A IFFT + Cascade B rotated IFFT +
/// trochoidal crest sharpening + `storm_ocean` + damped hull wake) at all 5 hull stations:
/// `0 = midship (0, 0)`, `1 = bow (0, -7.8)`, `2 = stern (0, +7.8)`, `3 = stbd (+3.1, 0)`,
/// `4 = port (-3.1, 0)`.
#[gpu::kernel(threads = (8, 1), ir)]
pub fn sample_buoyancy_pass(
    t: Thread,
    root: &StormFrameRoot,
    ocean_tex: &Texture2d,
    wake_tex: &Texture2d,
    buoyancy_out: &RawOut<Vec4>,
) {
    let idx: u32 = t.global().x;
    if idx >= 5u32 {
        return;
    }

    let ship_xz: Vec2 = vec2(root.ship_pos_yaw.x, root.ship_pos_yaw.z);
    let yaw: f32 = root.ship_pos_yaw.w;
    let time: f32 = root.cam_fwd.w;
    let sy: f32 = sin(yaw);
    let cy: f32 = cos(yaw);

    let mut lx: f32 = 0.0;
    let mut lz: f32 = 0.0;
    let mut wlx: f32 = 4.35;
    let mut wlz: f32 = 0.0;
    if idx == 1u32 {
        lz = -7.8;
        wlx = 0.0;
        wlz = -10.8;
    } else if idx == 2u32 {
        lz = 7.8;
        wlx = 0.0;
        wlz = 9.1;
    } else if idx == 3u32 {
        lx = 3.5;
        wlx = 4.35;
        wlz = 0.0;
    } else if idx == 4u32 {
        lx = -3.5;
        wlx = -4.35;
        wlz = 0.0;
    }

    let wx: f32 = ship_xz.x + lx * cy - lz * sy;
    let wz: f32 = ship_xz.y + lx * sy + lz * cy;
    let xz: Vec2 = vec2(wx, wz);

    let ua: Vec4 = ocean_uv_bilerp(xz, 0.014705882);
    let ax0: u32 = to_u32(ua.x) & 127u32;
    let az0: u32 = to_u32(ua.y) & 127u32;
    let ax1: u32 = (ax0 + 1u32) & 127u32;
    let az1: u32 = (az0 + 1u32) & 127u32;
    let ha: f32 = mix(
        mix(ocean_tex.load_texel(uvec2(ax0, az0)).x, ocean_tex.load_texel(uvec2(ax1, az0)).x, ua.z),
        mix(ocean_tex.load_texel(uvec2(ax0, az1)).x, ocean_tex.load_texel(uvec2(ax1, az1)).x, ua.z),
        ua.w,
    );

    let ub: Vec4 = ocean_uv_bilerp(ocean_rot_b(xz), 0.057142857);
    let bx0: u32 = to_u32(ub.x) & 127u32;
    let bz0: u32 = to_u32(ub.y) & 127u32;
    let bx1: u32 = (bx0 + 1u32) & 127u32;
    let bz1: u32 = (bz0 + 1u32) & 127u32;
    let hb: f32 = mix(
        mix(ocean_tex.load_texel(uvec2(bx0, bz0)).x, ocean_tex.load_texel(uvec2(bx1, bz0)).x, ub.z),
        mix(ocean_tex.load_texel(uvec2(bx0, bz1)).x, ocean_tex.load_texel(uvec2(bx1, bz1)).x, ub.z),
        ub.w,
    );

    let macro_h: f32 = storm_ocean(vec3(wx, wz, time));
    let mut wake_h: f32 = 0.0;
    if root.dims.z > 0u32 {
        let wu: Vec4 = wake_uv_bilerp(vec2(wlx, wlz));
        let wx0: u32 = to_u32(wu.x).min(127u32);
        let wz0: u32 = to_u32(wu.y).min(127u32);
        let wx1: u32 = (wx0 + 1u32).min(127u32);
        let wz1: u32 = (wz0 + 1u32).min(127u32);
        let w_eta: f32 = mix(
            mix(wake_tex.load_texel(uvec2(wx0, wz0)).x, wake_tex.load_texel(uvec2(wx1, wz0)).x, wu.z),
            mix(wake_tex.load_texel(uvec2(wx0, wz1)).x, wake_tex.load_texel(uvec2(wx1, wz1)).x, wu.z),
            wu.w,
        );
        wake_h = (w_eta * 0.14).clamp(-0.22, 0.22);
    }

    let wave_y: f32 = ocean_combined_height(ha, hb, macro_h) + wake_h;
    let out_val: Vec4 = vec4(wave_y, ha, hb, 1.0);
    // SAFETY: One 8×1×1 group writes a dedicated eight-element Vec4 ring slot.
    // Only lanes 0..5 reach this point, each writing its own x index once.
    unsafe {
        buoyancy_out.write(gpu::math::to_usize(idx), out_val);
    }
}

/// Pass 3: Coupled Ship-Local `128x128` Exterior Hull Wake & Wave-Deflection PDE (`Rgba16Float`).
/// Maps `x in [-24..24]`, `z in [-28..28]` and stores `vec4(eta_curr, eta_prev, foam, wave_pileup)`.
#[gpu::kernel(threads = (8, 8), ir)]
pub fn hull_wake_step(
    t: Thread,
    root: &StormFrameRoot,
    ocean_tex: &Texture2d,
    wake_prev: &Texture2d,
    wake_next: &Texture2dWrite,
) {
    let gid: UVec3 = t.global();
    let ix: u32 = gid.x;
    let iz: u32 = gid.y;
    if ix >= 128u32 || iz >= 128u32 {
        return;
    }
    if root.dims.z == 0u32 {
        wake_next.store(uvec2(ix, iz), vec4(0.0, 0.0, 0.0, 0.0));
        return;
    }

    let dx: f32 = 48.0 / 127.0;
    let dz: f32 = 56.0 / 127.0;
    let lx: f32 = -24.0 + to_f32(ix) * dx;
    let lz: f32 = -28.0 + to_f32(iz) * dz;
    let hd: f32 = hull_waterline_sdf(lx, lz);
    if hd <= 0.0 {
        wake_next.store(uvec2(ix, iz), vec4(0.0, 0.0, 0.0, 0.0));
        return;
    }

    let dt: f32 = root.sim_params.x.clamp(0.004, 0.016);
    let mut prev_x: f32 = lx + root.ship_motion.x * dt;
    let mut prev_z: f32 = lz + root.ship_motion.y * dt;
    if hull_waterline_sdf(prev_x, prev_z) <= 0.0 {
        prev_x = lx;
        prev_z = lz;
    }
    let au: Vec4 = wake_uv_bilerp(vec2(prev_x, prev_z));
    let ax0: u32 = to_u32(au.x).min(127u32);
    let az0: u32 = to_u32(au.y).min(127u32);
    let ax1: u32 = (ax0 + 1u32).min(127u32);
    let az1: u32 = (az0 + 1u32).min(127u32);
    let c_adv: Vec4 = mix(
        mix(wake_prev.load_texel(uvec2(ax0, az0)), wake_prev.load_texel(uvec2(ax1, az0)), au.z),
        mix(wake_prev.load_texel(uvec2(ax0, az1)), wake_prev.load_texel(uvec2(ax1, az1)), au.z),
        au.w,
    );

    // 5-Point Neumann solid-hull reflective Laplacian (d_eta / d_n = 0 along curved oak hull!)
    let c0: f32 = wake_prev.load_texel(uvec2(ix, iz)).x;
    let xm: u32 = ix.max(1u32) - 1u32;
    let xp: u32 = (ix + 1u32).min(127u32);
    let zm: u32 = iz.max(1u32) - 1u32;
    let zp: u32 = (iz + 1u32).min(127u32);

    let mut cl: f32 = wake_prev.load_texel(uvec2(xm, iz)).x;
    if hull_waterline_sdf(lx - dx, lz) <= 0.0 {
        cl = c0;
    }
    let mut cr: f32 = wake_prev.load_texel(uvec2(xp, iz)).x;
    if hull_waterline_sdf(lx + dx, lz) <= 0.0 {
        cr = c0;
    }
    let mut cd: f32 = wake_prev.load_texel(uvec2(ix, zm)).x;
    if hull_waterline_sdf(lx, lz - dz) <= 0.0 {
        cd = c0;
    }
    let mut cu: f32 = wake_prev.load_texel(uvec2(ix, zp)).x;
    if hull_waterline_sdf(lx, lz + dz) <= 0.0 {
        cu = c0;
    }
    let lap: f32 = cl + cr + cd + cu - 4.0 * c0;

    let c_dt_dx: f32 = (5.6 * dt) * (1.0 / 0.40);
    let coeff: f32 = (c_dt_dx * c_dt_dx).min(0.21);
    let mut eta_next: f32 = c_adv.x + (c_adv.x - c_adv.y) * (1.0 - 1.15 * dt) + coeff * lap;
    let mut foam_next: f32 = c_adv.z * exp(-0.62 * dt);
    let mut pile_target: f32 = 0.0;

    // Physical Bow Cutwater Crest, Hull Heave/Roll Slamming & Incoming Wave Diffraction (`hd < 0.90`)
    if hd < 0.90 {
        let yaw: f32 = root.ship_pos_yaw.w;
        let sy: f32 = sin(yaw);
        let cy: f32 = cos(yaw);
        let wx: f32 = root.ship_pos_yaw.x + lx * cy - lz * sy;
        let wz: f32 = root.ship_pos_yaw.z + lx * sy + lz * cy;
        let time: f32 = root.cam_fwd.w;
        let ou: Vec4 = ocean_uv_bilerp(vec2(wx, wz), 0.014705882);
        let ha: f32 = ocean_tex.load_texel(uvec2(to_u32(ou.x) & 127u32, to_u32(ou.y) & 127u32)).x;
        let wave_y: f32 = ocean_combined_height(ha, 0.0, storm_ocean(vec3(wx, wz, time)));
        let rel_wave: f32 = (wave_y - root.ship_pos_yaw.y).clamp(-2.0, 2.5);

        let near_w: f32 = 1.0 - smoothstep(0.0, 0.90, hd);
        let spd: f32 = abs(root.ship_motion.y);
        let bow_zone: f32 = smoothstep(-10.9, -9.5, lz) * (1.0 - smoothstep(-6.2, -4.0, lz));
        let bow_push: f32 = bow_zone * near_w * (0.28 + 0.15 * spd) * (0.65 + 0.35 * smoothstep(-0.4, 1.0, rel_wave));
        let slam: f32 = (abs(root.sim_params.y) * 0.45 + abs(root.sim_params.z) * 1.85) * near_w;
        let roll_disp: f32 = (-root.sim_params.z * lx * 0.18) * near_w;
        pile_target = near_w * (rel_wave.max(0.0) * 0.36 + bow_push * 0.90);

        eta_next += (bow_push * 0.65 + roll_disp + pile_target * 0.28) * (dt * 14.0);
        let f_add: f32 = (bow_zone * near_w * 0.95 + near_w * (0.26 + slam * 0.80 + rel_wave.max(0.0) * 0.34)) * (dt * 5.2);
        foam_next = (foam_next + f_add).clamp(0.0, 1.0);
    }

    // Stern Transom & Propeller Turbulent Whitewater Wake (`lz in 8.2..14.0`)
    if lz > 8.2 && lz < 14.0 && abs(lx) < 3.8 {
        let stern_z: f32 = smoothstep(8.2, 9.2, lz) * (1.0 - smoothstep(10.6, 14.0, lz)) * exp(-(lx * lx) * 0.22);
        let prop_w: f32 = sin(lx * 3.8 + root.cam_fwd.w * 7.5) * 0.08 * stern_z;
        eta_next += prop_w * (dt * 12.0);
        foam_next = (foam_next + stern_z * (dt * 3.8)).clamp(0.0, 1.0);
    }

    // Sponge absorbing damping in the outer 12% border so waves exit without box reflections
    let edge_x: f32 = smoothstep(20.5, 24.0, abs(lx));
    let edge_z: f32 = smoothstep(24.0, 28.0, abs(lz));
    let sponge: f32 = 1.0 - edge_x.max(edge_z);

    let eta_out: f32 = (eta_next * sponge).clamp(-1.15, 1.35);
    let eta_prev_out: f32 = (c_adv.x * sponge).clamp(-1.15, 1.35);
    let foam_out: f32 = (foam_next * sponge).clamp(0.0, 1.0);
    let pile_out: f32 = (mix(c_adv.w * exp(-1.8 * dt), pile_target, 0.35) * sponge).clamp(0.0, 1.2);
    wake_next.store(uvec2(ix, iz), vec4(eta_out, eta_prev_out, foam_out, pile_out));
}

/// Pass 4a & 4b: Ship-Local `64x128` Conservative Well-Balanced On-Deck Shallow-Water Equations
/// (Audusse Hydrostatic-Reconstruction Rusanov SWE, 2 CFL-stable substeps per frame!).
/// Covers `x in [-4.16..+4.16]`, `z in [-10.80..+4.20]`; stores `vec4(depth_h, vel_x, vel_z, foam)`.
#[gpu::kernel(threads = (8, 8), ir)]
pub fn deck_swe_step(
    t: Thread,
    root: &StormFrameRoot,
    ocean_tex: &Texture2d,
    wake_tex: &Texture2d,
    deck_prev: &Texture2d,
    deck_next: &Texture2dWrite,
) {
    let gid: UVec3 = t.global();
    let ix: u32 = gid.x;
    let iz: u32 = gid.y;
    if ix >= 64u32 || iz >= 128u32 {
        return;
    }

    let dx: f32 = 8.32 / 63.0;
    let dz: f32 = 15.0 / 127.0;
    let lx: f32 = -4.16 + to_f32(ix) * dx;
    let lz: f32 = -10.80 + to_f32(iz) * dz;
    let is_obs: bool = is_deck_swe_obstacle(lx, lz);
    let hb: f32 = hull_half_beam(lz);

    if root.dims.z == 0u32 {
        let mut h0: f32 = 0.0;
        if !is_obs && abs(lx) > hb - 1.15 && lz > -4.8 && lz < 2.8 {
            h0 = 0.024;
        }
        deck_next.store(uvec2(ix, iz), vec4(h0, 0.0, 0.0, 0.0));
        return;
    }
    if is_obs {
        deck_next.store(uvec2(ix, iz), vec4(0.0, 0.0, 0.0, 0.0));
        return;
    }

    let sub_dt: f32 = (root.sim_params.x * 0.5).clamp(0.002, 0.0085);
    let dt_dx: f32 = sub_dt / dx;
    let dt_dz: f32 = sub_dt / dz;

    let sc: Vec4 = deck_prev.load_texel(uvec2(ix, iz));
    let b0: f32 = weather_deck_y(lx, lz);
    let xm: u32 = ix.max(1u32) - 1u32;
    let xp: u32 = (ix + 1u32).min(63u32);
    let zm: u32 = iz.max(1u32) - 1u32;
    let zp: u32 = (iz + 1u32).min(127u32);

    // Reflective no-flux solid boundaries against bulwarks, hatch coaming, wheelhouse & deck props
    let mut sl: Vec4 = deck_prev.load_texel(uvec2(xm, iz));
    let mut bl: f32 = weather_deck_y(lx - dx, lz);
    if ix == 0u32 || is_deck_swe_obstacle(lx - dx, lz) {
        sl = vec4(sc.x, -sc.y, sc.z, sc.w);
        bl = b0;
    }
    let mut sr: Vec4 = deck_prev.load_texel(uvec2(xp, iz));
    let mut br: f32 = weather_deck_y(lx + dx, lz);
    if ix == 63u32 || is_deck_swe_obstacle(lx + dx, lz) {
        sr = vec4(sc.x, -sc.y, sc.z, sc.w);
        br = b0;
    }
    let mut sd: Vec4 = deck_prev.load_texel(uvec2(ix, zm));
    let mut bd: f32 = weather_deck_y(lx, lz - dz);
    if iz == 0u32 || is_deck_swe_obstacle(lx, lz - dz) {
        sd = vec4(sc.x, sc.y, -sc.z, sc.w);
        bd = b0;
    }
    let mut su: Vec4 = deck_prev.load_texel(uvec2(ix, zp));
    let mut bu: f32 = weather_deck_y(lx, lz + dz);
    if iz == 127u32 || is_deck_swe_obstacle(lx, lz + dz) {
        su = vec4(sc.x, sc.y, -sc.z, sc.w);
        bu = b0;
    }

    // Audusse Well-Balanced Positivity-Preserving Rusanov SWE Flux Update
    let fl_x: Vec3 = swe_flux_1d(sl.x, sl.y, sl.z, sc.x, sc.y, sc.z, b0 - bl);
    let fr_x: Vec3 = swe_flux_1d(sc.x, sc.y, sc.z, sr.x, sr.y, sr.z, br - b0);
    let fl_z: Vec3 = swe_flux_1d(sd.x, sd.z, sd.y, sc.x, sc.z, sc.y, b0 - bd);
    let fr_z: Vec3 = swe_flux_1d(sc.x, sc.z, sc.y, su.x, su.z, su.y, bu - b0);

    let h_pz: f32 = (sc.x - (bu - b0).max(0.0)).max(0.0);
    let h_mz: f32 = (sc.x - (bd - b0).max(0.0)).max(0.0);
    let h_px: f32 = (sc.x - (br - b0).max(0.0)).max(0.0);
    let h_mx: f32 = (sc.x - (bl - b0).max(0.0)).max(0.0);

    let mut h_new: f32 = sc.x - (fr_x.x - fl_x.x) * dt_dx - (fr_z.x - fl_z.x) * dt_dz;
    let qx_new: f32 = sc.x * sc.y + (fl_x.y - fr_x.y + 4.905 * (h_px * h_px - h_mx * h_mx)) * dt_dx - (fr_z.z - fl_z.z) * dt_dz;
    let qz_new: f32 = sc.x * sc.z
        - (fr_x.z - fl_x.z) * dt_dx
        + (fl_z.y - fr_z.y + 4.905 * (h_pz * h_pz - h_mz * h_mz)) * dt_dz;

    let mut vx: f32 = 0.0;
    let mut vz: f32 = 0.0;
    if h_new > 0.0008 {
        // Exact ship-local gravity projection from live vessel pitch & roll!
        let g_loc: Vec3 = quat_rotate(root.ship_inv_q, vec3(0.0, -9.81, 0.0));
        let drag: f32 = exp(-1.35 * sub_dt);
        vx = (qx_new / h_new + g_loc.x * (1.10 * sub_dt)) * drag;
        vz = (qz_new / h_new + g_loc.z * (1.10 * sub_dt)) * drag;
        let v_len: f32 = length(vec2(vx, vz));
        if v_len > 5.5 {
            let s_cl: f32 = 5.5 / v_len;
            vx *= s_cl;
            vz *= s_cl;
        }
    } else {
        h_new = h_new.max(0.0);
    }

    // Upwind foam advection + hydraulic-jump / bore splash foam generation
    let mut f_x: f32 = sl.w;
    if vx < 0.0 {
        f_x = sr.w;
    }
    let mut f_z: f32 = sd.w;
    if vz < 0.0 {
        f_z = su.w;
    }
    let adv_f: f32 = sc.w - abs(vx) * (sc.w - f_x) * dt_dx - abs(vz) * (sc.w - f_z) * dt_dz;
    let div_v: f32 = (sr.y - sl.y) * (0.5 / dx) + (su.z - sd.z) * (0.5 / dz);
    let spd: f32 = length(vec2(vx, vz));
    let bore_gen: f32 = (smoothstep(1.05, 2.8, spd) * 0.85 + smoothstep(1.4, 5.5, -div_v) * 1.1) * (sub_dt * 1.8);
    let mut foam_new: f32 = ((adv_f.clamp(0.0, 1.0) + bore_gen) * exp(-0.55 * sub_dt)).clamp(0.0, 1.0);

    // Rain sheet film accumulation + gentle baseline deck drainage
    h_new = h_new * exp(-0.07 * sub_dt) + 0.0008 * sub_dt;

    // Coupled Real-Ocean Wave Overtopping (Bow + Rolled Gunwales) & Side Scupper Drains!
    let near_gunwale: bool = abs(lx) > hb - 0.58;
    let near_bow: bool = lz < -8.6;
    if near_gunwale || near_bow {
        let ship_q: Vec4 = quat_conj_gpu(root.ship_inv_q);
        let gun_w: Vec3 = root.ship_pos_yaw.xyz() + quat_rotate(ship_q, vec3(lx, bulwark_top_y(lz), lz));
        let mut ox: f32 = lx;
        if near_gunwale {
            if lx >= 0.0 {
                ox = hb + 0.55;
            } else {
                ox = -hb - 0.55;
            }
        }
        let mut oz: f32 = lz;
        if near_bow {
            oz = lz - 0.65;
        }
        let ext_w: Vec3 = root.ship_pos_yaw.xyz() + quat_rotate(ship_q, vec3(ox, 0.0, oz));
        let exz: Vec2 = vec2(ext_w.x, ext_w.z);
        let ua: Vec4 = ocean_uv_bilerp(exz, 0.014705882);
        let ub: Vec4 = ocean_uv_bilerp(ocean_rot_b(exz), 0.057142857);
        let ha: f32 = ocean_tex.load_texel(uvec2(to_u32(ua.x) & 127u32, to_u32(ua.y) & 127u32)).x;
        let hb_o: f32 = ocean_tex.load_texel(uvec2(to_u32(ub.x) & 127u32, to_u32(ub.y) & 127u32)).x;
        let wu: Vec4 = wake_uv_bilerp(vec2(ox, oz));
        let ws: Vec4 = wake_tex.load_texel(uvec2(to_u32(wu.x).min(127u32), to_u32(wu.y).min(127u32)));
        let ocean_wy: f32 = ocean_combined_height(ha, hb_o, storm_ocean(vec3(ext_w.x, ext_w.z, root.cam_fwd.w)))
            + ws.x
            + ws.w * 0.45;

        // Green water breaching the bow rail or low rolled gunwale!
        if ocean_wy > gun_w.y - 0.35 {
            let overtop: f32 = (ocean_wy - (gun_w.y - 0.35)).clamp(0.0, 2.4);
            let dh_in: f32 = overtop * sub_dt * 1.65;
            h_new = (h_new + dh_in).min(0.58);
            let v_in: f32 = 2.6 + sqrt(overtop) * 2.2;
            let mut dir_x: f32 = 0.0;
            let mut dir_z: f32 = 0.0;
            if near_gunwale {
                if lx >= 0.0 {
                    dir_x = -1.0;
                } else {
                    dir_x = 1.0;
                }
            }
            if near_bow {
                dir_z = 1.0;
            }
            let d_len: f32 = length(vec2(dir_x, dir_z)).max(0.001);
            let blend: f32 = (dh_in / (h_new + 0.015)).clamp(0.0, 0.85);
            vx = mix(vx, (dir_x / d_len) * v_in, blend);
            vz = mix(vz, (dir_z / d_len) * v_in, blend);
            foam_new = foam_new.max(smoothstep(0.02, 0.32, overtop));
        }

        // Physical Side Scupper Drains along port & starboard deck waist (`lz in -5.5..3.0`)
        if abs(lx) > hb - 0.52 && lz > -5.5 && lz < 3.0 {
            if ocean_wy < gun_w.y - 0.45 {
                h_new *= exp(-1.65 * sub_dt);
            } else {
                h_new = (h_new + 0.14 * sub_dt).min(0.58);
            }
        }
    }

    h_new = h_new.clamp(0.0, 0.58);
    if h_new < 0.002 {
        foam_new = 0.0;
    }
    deck_next.store(uvec2(ix, iz), vec4(h_new, vx, vz, foam_new));
}

/// Pass 5: Hybrid Hardware-RT Multi-Floor Vessel + Real Wet Refractive Glass + Watertight
/// Hull-Clipped 2-Cascade IFFT Ocean + Exterior Hull Wake + Flowing On-Deck SWE Water + RT Rain!
#[gpu::kernel(threads = (8, 8), ir)]
pub fn storm_world_pass(
    t: Thread,
    root: &StormFrameRoot,
    scene: &Tlas,
    vertices: &[RtVertex],
    indices: &[u32],
    meshes: &[MeshRange],
    instances: &[InstanceMeta],
    ocean_tex: &Texture2d,
    wake_tex: &Texture2d,
    deck_water_tex: &Texture2d,
    hdr_tex: &Texture2dWrite,
) {
    let gid: UVec3 = t.global();
    let px: u32 = gid.x;
    let py: u32 = gid.y;
    let w: u32 = root.dims.x;
    let h: u32 = root.dims.y;
    if px >= w || py >= h {
        return;
    }

    let ndc_x: f32 = ((to_f32(px) + 0.5) / to_f32(w)) * 2.0 - 1.0;
    let ndc_y: f32 = 1.0 - ((to_f32(py) + 0.5) / to_f32(h)) * 2.0;
    let fov_tan: f32 = root.cam_pos.w;
    let aspect: f32 = root.cam_right.w;
    let time: f32 = root.cam_fwd.w;
    let l_int: f32 = root.lightning_dir.w;
    let cam_indoors: bool = root.dims.w != 0u32;

    let ro: Vec3 = root.cam_pos.xyz();
    let rd: Vec3 = normalize(
        root.cam_fwd.xyz()
            + root.cam_right.xyz() * (ndc_x * aspect * fov_tan)
            + root.cam_up.xyz() * (ndc_y * fov_tan),
    );

    // 1. Primary Hardware-RT Ray (mask 0xFF hits BOTH opaque 0x01 AND wet glass panes 0x02!)
    let mut cur_ro: Vec3 = ro;
    let mut cur_rd: Vec3 = rd;
    let mut rt_hit: RtHit = scene.trace_closest(cur_ro, cur_rd, 0.04, 140.0, 0xFFu32);

    let mut hit_glass: f32 = 0.0;
    let mut glass_t: f32 = 420.0;
    let mut glass_fres: f32 = 0.0;
    let mut glass_refl_col: Vec3 = Vec3::splat(0.0);
    let mut glass_spec_add: Vec3 = Vec3::splat(0.0);
    let mut porthole_uw: Vec4 = vec4(0.0, 0.0, 0.0, 0.0);

    // 1b. REAL HARDWARE-RT WET REFRACTIVE & REFLECTIVE GLASS (`mat_kind == 8u32`)!
    if rt_hit.hit != 0u32 {
        let gmeta: InstanceMeta = at(instances, rt_hit.instance_id);
        if gmeta.flags.y == 8u32 {
            hit_glass = 1.0;
            glass_t = rt_hit.t;
            let p_g: Vec3 = ro + rd * glass_t;
            let gmr: MeshRange = at(meshes, gmeta.flags.x);
            let gbi: u32 = gmr.offsets.y + rt_hit.primitive_id * 3u32;
            let gv0: Vec4 = at(vertices, gmr.offsets.x + at(indices, gbi)).pos_oct;
            let gv1: Vec4 = at(vertices, gmr.offsets.x + at(indices, gbi + 1u32)).pos_oct;
            let gv2: Vec4 = at(vertices, gmr.offsets.x + at(indices, gbi + 2u32)).pos_oct;
            let gobj_p: Vec3 = bary_pos(gv0, gv1, gv2, rt_hit.bary);
            let gobj_n: Vec3 = bary_norm(gv0, gv1, gv2, rt_hit.bary);
            let local_ng: Vec3 = eval_glass_rain_local_n(gobj_p, gobj_n, time);

            let mut wn_base: Vec3 = normalize(quat_rotate(gmeta.quat, gobj_n));
            if dot(wn_base, rd) > 0.0 {
                wn_base = -wn_base;
            }
            let mut n_g: Vec3 = normalize(quat_rotate(gmeta.quat, local_ng));
            if dot(n_g, rd) > 0.0 {
                n_g = -n_g;
            }
            let ndv_g: f32 = dot(n_g, -rd).clamp(0.001, 1.0);
            glass_fres = fresnel_schlick(ndv_g, Vec3::splat(0.045)).x;

            // 1-Bounce Hardware-RT Glass Reflection (mask 0x01 = opaque interior/exterior!)
            let g_refl_d: Vec3 = normalize(reflect(rd, n_g));
            glass_refl_col = eval_storm_sky(g_refl_d, root.storm_sky, root.lightning_dir, time);
            let gr_hit: RtHit = scene.trace_closest(p_g + n_g * 0.04, g_refl_d, 0.04, 48.0, 0x01u32);
            if gr_hit.hit != 0u32 {
                let rmeta: InstanceMeta = at(instances, gr_hit.instance_id);
                let rmr: MeshRange = at(meshes, rmeta.flags.x);
                let rbi: u32 = rmr.offsets.y + gr_hit.primitive_id * 3u32;
                let rv0: Vec4 = at(vertices, rmr.offsets.x + at(indices, rbi)).pos_oct;
                let rv1: Vec4 = at(vertices, rmr.offsets.x + at(indices, rbi + 1u32)).pos_oct;
                let rv2: Vec4 = at(vertices, rmr.offsets.x + at(indices, rbi + 2u32)).pos_oct;
                let robj_p: Vec3 = bary_pos(rv0, rv1, rv2, gr_hit.bary);
                let robj_n: Vec3 = bary_norm(rv0, rv1, rv2, gr_hit.bary);
                let mut rwn: Vec3 = normalize(quat_rotate(rmeta.quat, robj_n));
                if dot(rwn, g_refl_d) > 0.0 {
                    rwn = -rwn;
                }
                if rmeta.flags.y == 7u32 {
                    glass_refl_col = rmeta.emissive_meta.xyz() * 1.4;
                } else {
                    let r_ar: Vec4 = eval_ship_albedo_rough(robj_p, robj_n, rmeta.albedo_rough, rmeta.flags.y, vec4(0.0, 0.0, 0.0, 1.0));
                    let r_em: Vec4 = eval_ship_metal_emit(robj_p, robj_n, rmeta.emissive_meta, rmeta.flags.y, time);
                    glass_refl_col = shade_refl_surface(robj_p, rwn, -g_refl_d, r_ar, r_em, root.storm_sky, root.lightning_dir);
                }
            }

            // Crisp specular highlights on the wet rain droplets from lanterns & lightning!
            let vd_g: Vec3 = -rd;
            glass_spec_add += eval_lantern_ocean_glint(p_g, n_g, vd_g, root.cabin_glow) * 0.45;
            glass_spec_add += eval_lantern_ocean_glint(p_g, n_g, vd_g, root.lantern1) * 0.35;
            if l_int > 0.01 {
                let sg_l: Vec3 = ggx_spec(n_g, vd_g, root.lightning_dir.xyz(), 0.05, Vec3::splat(0.05));
                glass_spec_add += sg_l * vec3(0.55, 0.76, 1.32) * (l_int * 0.45);
            }

            // Snell refraction across thin wet glass pane -> continue tracing past glass (mask 0x01)!
            cur_rd = normalize(rd + (n_g - wn_base) * 0.16);
            cur_ro = p_g + rd * 0.07;

            // Waterline Porthole Wave + Hull-Wake Submersion Check (`gobj_p.y < 0.70`)!
            if gobj_p.y < 0.70 && cam_indoors {
                let pu: Vec4 = ocean_uv_bilerp(vec2(cur_ro.x, cur_ro.z), 0.014705882);
                let pb: Vec4 = ocean_uv_bilerp(ocean_rot_b(vec2(cur_ro.x, cur_ro.z)), 0.057142857);
                let ha_p: f32 = ocean_tex.load_texel(uvec2(to_u32(pu.x) & 127u32, to_u32(pu.y) & 127u32)).x;
                let hb_p: f32 = ocean_tex.load_texel(uvec2(to_u32(pb.x) & 127u32, to_u32(pb.y) & 127u32)).x;
                let mut port_x: f32 = 3.95;
                if gobj_p.x < 0.0 {
                    port_x = -3.95;
                }
                let pwu: Vec4 = wake_uv_bilerp(vec2(port_x, gobj_p.z));
                let pws: Vec4 = wake_tex.load_texel(uvec2(to_u32(pwu.x).min(127u32), to_u32(pwu.y).min(127u32)));
                let h_out: f32 = ocean_combined_height(ha_p, hb_p, storm_ocean(vec3(cur_ro.x, cur_ro.z, time)))
                    + pws.x
                    + pws.w * 0.45;
                porthole_uw = shade_underwater_porthole(cur_rd, h_out - cur_ro.y, time, l_int);
            }

            rt_hit = scene.trace_closest(cur_ro, cur_rd, 0.04, 140.0, 0x01u32);
        }
    }

    let mut t_rt: f32 = 420.0;
    if rt_hit.hit != 0u32 {
        t_rt = rt_hit.t;
    }

    // Transform ray into ship-local coordinates ONCE for OBB hull clipping, wake & deck SWE!
    let lro: Vec3 = quat_rotate(root.ship_inv_q, cur_ro - root.ship_pos_yaw.xyz());
    let lrd: Vec3 = quat_rotate(root.ship_inv_q, cur_rd);
    let obb: Vec2 = ray_ship_obb(lro, lrd);
    let hits_obb: bool = obb.y >= obb.x && obb.y > 0.0;

    // 2. Watertight Hull-Clipped 2-Cascade IFFT + Rogue Swell + Exterior Hull Wake Ocean Marcher!
    let mut oc_hit: bool = false;
    let mut mp: Vec3 = Vec3::splat(0.0);
    let ceiling_y: f32 = 4.95;
    if !(cur_ro.y > ceiling_y && cur_rd.y >= 0.005) && porthole_uw.w < 0.90 {
        let mut dist: f32 = 0.20;
        let mut can_march: bool = true;
        if cur_ro.y > ceiling_y && cur_rd.y < -0.002 {
            let t_en: f32 = (ceiling_y - cur_ro.y) / cur_rd.y;
            if t_en >= t_rt {
                can_march = false;
            } else if t_en > dist {
                dist = t_en;
            }
        }
        if can_march {
            let limit_t: f32 = t_rt.min(340.0);
            let mut p: Vec3 = cur_ro + cur_rd * dist;
            let mut prev_p: Vec3 = p;
            let mut prev_w: f32 = 1.0;

            for step in 0u32..56u32 {
                if dist >= limit_t {
                    break;
                }
                let lp_m: Vec3 = lro + lrd * dist;
                if hits_obb && dist >= obb.x - 0.15 && dist <= obb.y + 0.15 {
                    if is_inside_watertight_hull(lp_m.x, lp_m.y, lp_m.z) {
                        prev_p = p;
                        prev_w = 1.0;
                        p += cur_rd * 0.22;
                        dist += 0.22;
                        continue;
                    }
                }
                let pxz: Vec2 = vec2(p.x, p.z);
                let ua0: Vec4 = ocean_uv_bilerp(pxz, 0.014705882);
                let ha0: f32 = ocean_tex.load_texel(uvec2(to_u32(ua0.x) & 127u32, to_u32(ua0.y) & 127u32)).x;
                let mut hb0: f32 = 0.0;
                if dist < 95.0 {
                    let ub0: Vec4 = ocean_uv_bilerp(ocean_rot_b(pxz), 0.057142857);
                    hb0 = ocean_tex.load_texel(uvec2(to_u32(ub0.x) & 127u32, to_u32(ub0.y) & 127u32)).x;
                }
                let mut wy: f32 = ocean_combined_height(ha0, hb0, storm_ocean(vec3(p.x, p.z, time)));
                if abs(lp_m.x) < 23.6 && abs(lp_m.z) < 27.6 {
                    let wu0: Vec4 = wake_uv_bilerp(vec2(lp_m.x, lp_m.z));
                    wy += wake_tex.load_texel(uvec2(to_u32(wu0.x).min(127u32), to_u32(wu0.y).min(127u32))).x;
                }
                let cur_w: f32 = p.y - wy;
                if step == 0u32 {
                    prev_w = cur_w;
                }
                if cur_w <= 0.0 {
                    let mut hit_p: Vec3 = p;
                    if prev_w > 0.0 {
                        let mut lo: Vec3 = prev_p;
                        let mut hi: Vec3 = p;
                        for _b in 0u32..4u32 {
                            let mid: Vec3 = (lo + hi) * 0.5;
                            let mxz: Vec2 = vec2(mid.x, mid.z);
                            let mu: Vec4 = ocean_uv_bilerp(mxz, 0.014705882);
                            let mb: Vec4 = ocean_uv_bilerp(ocean_rot_b(mxz), 0.057142857);
                            let mha: f32 = ocean_tex.load_texel(uvec2(to_u32(mu.x) & 127u32, to_u32(mu.y) & 127u32)).x;
                            let mhb: f32 = ocean_tex.load_texel(uvec2(to_u32(mb.x) & 127u32, to_u32(mb.y) & 127u32)).x;
                            let mut mwy: f32 = ocean_combined_height(mha, mhb, storm_ocean(vec3(mid.x, mid.z, time)));
                            let mt: f32 = dot(mid - cur_ro, cur_rd);
                            let mlp: Vec3 = lro + lrd * mt;
                            if abs(mlp.x) < 23.6 && abs(mlp.z) < 27.6 {
                                let mwu: Vec4 = wake_uv_bilerp(vec2(mlp.x, mlp.z));
                                mwy += wake_tex.load_texel(uvec2(to_u32(mwu.x).min(127u32), to_u32(mwu.y).min(127u32))).x;
                            }
                            if mid.y - mwy > 0.0 {
                                lo = mid;
                            } else {
                                hi = mid;
                            }
                        }
                        hit_p = (lo + hi) * 0.5;
                    }
                    let t_hit: f32 = dot(hit_p - cur_ro, cur_rd);
                    let lp_hit: Vec3 = lro + lrd * t_hit;
                    if hits_obb && is_inside_watertight_hull(lp_hit.x, lp_hit.y, lp_hit.z) {
                        prev_p = hit_p;
                        prev_w = 1.0;
                        dist = t_hit + 0.22;
                        p = cur_ro + cur_rd * dist;
                        continue;
                    }
                    mp = hit_p;
                    oc_hit = true;
                    break;
                }
                let mut dt: f32 = (cur_w * 0.46).clamp(0.18 + dist * 0.018, 6.8);
                if hits_obb && dist >= obb.x - 1.5 && dist <= obb.y + 1.5 {
                    dt = dt.min(0.32);
                }
                if dist + dt > limit_t {
                    dt = limit_t - dist + 0.02;
                }
                prev_p = p;
                prev_w = cur_w;
                p += cur_rd * dt;
                dist += dt;
            }

            if !oc_hit && cur_rd.y < -0.0012 {
                let t_hor: f32 = (-cur_ro.y) / cur_rd.y;
                if t_hor > dist && t_hor < t_rt && t_hor < 420.0 {
                    let lp_hor: Vec3 = lro + lrd * t_hor;
                    if !is_inside_watertight_hull(lp_hor.x, lp_hor.y, lp_hor.z) {
                        let hp: Vec3 = cur_ro + cur_rd * t_hor;
                        let hu: Vec4 = ocean_uv_bilerp(vec2(hp.x, hp.z), 0.014705882);
                        let hha: f32 = ocean_tex.load_texel(uvec2(to_u32(hu.x) & 127u32, to_u32(hu.y) & 127u32)).x;
                        let hwy: f32 = ocean_combined_height(hha, 0.0, storm_ocean(vec3(hp.x, hp.z, time)));
                        mp = vec3(hp.x, hwy, hp.z);
                        oc_hit = true;
                    }
                }
            }
        }
    }

    let mut col: Vec3 = Vec3::splat(0.0);
    let mut final_dist: f32 = 340.0;

    if oc_hit {
        let dist_w: f32 = length(mp - cur_ro);
        final_dist = dist_w;
        let xz: Vec2 = vec2(mp.x, mp.z);

        // 4-Tap Bilinear Wrap-Around Sampling of Cascade A (68 m) & Rotated Cascade B (17.5 m)!
        let ua: Vec4 = ocean_uv_bilerp(xz, 0.014705882);
        let ax0: u32 = to_u32(ua.x) & 127u32;
        let az0: u32 = to_u32(ua.y) & 127u32;
        let ax1: u32 = (ax0 + 1u32) & 127u32;
        let az1: u32 = (az0 + 1u32) & 127u32;
        let fa: Vec4 = mix(
            mix(ocean_tex.load_texel(uvec2(ax0, az0)), ocean_tex.load_texel(uvec2(ax1, az0)), ua.z),
            mix(ocean_tex.load_texel(uvec2(ax0, az1)), ocean_tex.load_texel(uvec2(ax1, az1)), ua.z),
            ua.w,
        );

        let ub: Vec4 = ocean_uv_bilerp(ocean_rot_b(xz), 0.057142857);
        let bx0: u32 = to_u32(ub.x) & 127u32;
        let bz0: u32 = to_u32(ub.y) & 127u32;
        let bx1: u32 = (bx0 + 1u32) & 127u32;
        let bz1: u32 = (bz0 + 1u32) & 127u32;
        let fb: Vec4 = mix(
            mix(ocean_tex.load_texel(uvec2(bx0, bz0)), ocean_tex.load_texel(uvec2(bx1, bz0)), ub.z),
            mix(ocean_tex.load_texel(uvec2(bx0, bz1)), ocean_tex.load_texel(uvec2(bx1, bz1)), ub.z),
            ub.w,
        );

        let mg: Vec3 = grad_storm_ocean_p(vec3(xz.x, xz.y, time));
        let og: Vec4 = combine_ocean_grad(fa, fb, mg, xz, dist_w, time);
        let mut og_x: f32 = og.x;
        let mut og_z: f32 = og.y;
        let mut wake_foam: f32 = 0.0;

        // Couple ship-local 128x128 exterior Kelvin wake slope & advected whitewater foam!
        let lp_oc: Vec3 = lro + lrd * dist_w;
        if abs(lp_oc.x) < 23.4 && abs(lp_oc.z) < 27.4 {
            let wu: Vec4 = wake_uv_bilerp(vec2(lp_oc.x, lp_oc.z));
            let wx0: u32 = to_u32(wu.x).min(127u32);
            let wz0: u32 = to_u32(wu.y).min(127u32);
            let wx1: u32 = (wx0 + 1u32).min(127u32);
            let wz1: u32 = (wz0 + 1u32).min(127u32);
            let w00: Vec4 = wake_tex.load_texel(uvec2(wx0, wz0));
            let w10: Vec4 = wake_tex.load_texel(uvec2(wx1, wz0));
            let w01: Vec4 = wake_tex.load_texel(uvec2(wx0, wz1));
            let w11: Vec4 = wake_tex.load_texel(uvec2(wx1, wz1));
            let wc: Vec4 = mix(mix(w00, w10, wu.z), mix(w01, w11, wu.z), wu.w);
            let d_wx: f32 = (w10.x - w00.x) * (127.0 / 48.0);
            let d_wz: f32 = (w01.x - w00.x) * (127.0 / 56.0);
            let w_sl: Vec2 = rotate_local_slope_to_world(vec2(d_wx, d_wz), root.ship_pos_yaw.w);
            og_x += w_sl.x * 0.90;
            og_z += w_sl.y * 0.90;
            wake_foam = wc.z;
        }
        let nw: Vec3 = normalize(vec3(-og_x, 1.0, -og_z));

        // Real 1-Bounce Hardware-RT Ship Reflection on the Dark Storm Waves!
        let raw_r: Vec3 = reflect(cur_rd, nw);
        let refl_d: Vec3 = normalize(vec3(raw_r.x, raw_r.y.max(0.015), raw_r.z));
        let mut refl_col: Vec3 = eval_storm_sky(refl_d, root.storm_sky, root.lightning_dir, time);
        let r_hit: RtHit = scene.trace_closest(mp + nw * 0.06, refl_d, 0.06, 68.0, 0x01u32);
        if r_hit.hit != 0u32 {
            let rmeta: InstanceMeta = at(instances, r_hit.instance_id);
            let rmr: MeshRange = at(meshes, rmeta.flags.x);
            let rbi: u32 = rmr.offsets.y + r_hit.primitive_id * 3u32;
            let rv0: Vec4 = at(vertices, rmr.offsets.x + at(indices, rbi)).pos_oct;
            let rv1: Vec4 = at(vertices, rmr.offsets.x + at(indices, rbi + 1u32)).pos_oct;
            let rv2: Vec4 = at(vertices, rmr.offsets.x + at(indices, rbi + 2u32)).pos_oct;
            let robj_p: Vec3 = bary_pos(rv0, rv1, rv2, r_hit.bary);
            let robj_n: Vec3 = bary_norm(rv0, rv1, rv2, r_hit.bary);
            let mut rwn: Vec3 = normalize(quat_rotate(rmeta.quat, robj_n));
            if dot(rwn, refl_d) > 0.0 {
                rwn = -rwn;
            }
            let r_ar: Vec4 = eval_ship_albedo_rough(robj_p, robj_n, rmeta.albedo_rough, rmeta.flags.y, vec4(0.0, 0.0, 0.0, 1.0));
            let r_em: Vec4 = eval_ship_metal_emit(robj_p, robj_n, rmeta.emissive_meta, rmeta.flags.y, time);
            let rc: Vec3 = shade_refl_surface(robj_p, rwn, -refl_d, r_ar, r_em, root.storm_sky, root.lightning_dir);
            refl_col = storm_fog_apply(rc, r_hit.t, refl_d, root.storm_sky, root.lightning_dir);
        }

        let base_hf: f32 = hull_waterline_foam(mp, root.ship_pos_yaw.xyz(), root.ship_inv_q, time);
        let hull_f: f32 = (base_hf * 0.62 + wake_foam * 0.94).clamp(0.0, 0.98);
        col = shade_storm_ocean(
            mp,
            nw,
            vec4(time, og.z, length(vec2(og_x, og_z)), hull_f),
            cur_rd,
            refl_col,
            root.lightning_dir,
            root.storm_sky,
        );

        let vd: Vec3 = -cur_rd;
        col += eval_lantern_ocean_glint(mp, nw, vd, root.lantern0);
        col += eval_lantern_ocean_glint(mp, nw, vd, root.lantern1);
        col += eval_lantern_ocean_glint(mp, nw, vd, root.cabin_glow) * 0.85;

        if hull_f > 0.04 {
            let d0: f32 = dot(mp - root.lantern0.xyz(), mp - root.lantern0.xyz());
            let d1: f32 = dot(mp - root.lantern1.xyz(), mp - root.lantern1.xyz());
            let glow_w: f32 = (root.lantern0.w / (1.0 + d0 * 0.09)) + (root.lantern1.w / (1.0 + d1 * 0.09));
            col += vec3(0.45, 0.22, 0.07) * (hull_f * glow_w * 0.15);
        }
        col = storm_fog_apply(col, dist_w, cur_rd, root.storm_sky, root.lightning_dir);
    } else if rt_hit.hit != 0u32 {
        final_dist = t_rt;
        let p_rt: Vec3 = cur_ro + cur_rd * t_rt;
        let meta: InstanceMeta = at(instances, rt_hit.instance_id);
        let mr: MeshRange = at(meshes, meta.flags.x);
        let bi: u32 = mr.offsets.y + rt_hit.primitive_id * 3u32;
        let v0: Vec4 = at(vertices, mr.offsets.x + at(indices, bi)).pos_oct;
        let v1: Vec4 = at(vertices, mr.offsets.x + at(indices, bi + 1u32)).pos_oct;
        let v2: Vec4 = at(vertices, mr.offsets.x + at(indices, bi + 2u32)).pos_oct;
        let obj_p: Vec3 = bary_pos(v0, v1, v2, rt_hit.bary);
        let obj_n: Vec3 = bary_norm(v0, v1, v2, rt_hit.bary);
        let mat_kind: u32 = meta.flags.y;
        let vd: Vec3 = -cur_rd;

        if mat_kind == 7u32 {
            let mut wn_e: Vec3 = normalize(quat_rotate(meta.quat, obj_n));
            if dot(wn_e, cur_rd) > 0.0 {
                wn_e = -wn_e;
            }
            let ndv_e: f32 = dot(wn_e, vd).clamp(0.0, 1.0);
            col = meta.emissive_meta.xyz() * (0.65 + 1.15 * pow(ndv_e, 1.3));
        } else {
            let mut deck_info: Vec4 = vec4(0.0, 0.0, 0.0, 1.0);
            let mut local_n: Vec3 = obj_n;
            if mat_kind == 0u32 {
                deck_info = eval_deck_surface(obj_p, obj_n, time);
                if deck_info.x > 0.05 {
                    local_n = normalize(vec3(obj_n.x + deck_info.y, obj_n.y, obj_n.z + deck_info.z));
                }
            }
            let mut wn: Vec3 = normalize(quat_rotate(meta.quat, local_n));
            if dot(wn, cur_rd) > 0.0 {
                wn = -wn;
            }

            let ar: Vec4 = eval_ship_albedo_rough(obj_p, obj_n, meta.albedo_rough, mat_kind, deck_info);
            let em_m: Vec4 = eval_ship_metal_emit(obj_p, obj_n, meta.emissive_meta, mat_kind, time);
            let albedo: Vec3 = ar.xyz();
            let rough: f32 = ar.w;
            let metal: f32 = em_m.w;
            let s_orig: Vec3 = p_rt + wn * 0.032;

            let hit_lp: Vec3 = quat_rotate(root.ship_inv_q, p_rt - root.ship_pos_yaw.xyz());
            let in_sh: f32 = select(is_inside_rain_shelter(hit_lp.x, hit_lp.y, hit_lp.z), 1.0, 0.0);
            let mut sh_l: f32 = 1.0;
            if l_int > 0.015 && dot(wn, root.lightning_dir.xyz()) > 0.005 {
                if scene.trace_occluded(s_orig, root.lightning_dir.xyz(), 0.04, 42.0, 0x01u32) {
                    sh_l = 0.08;
                }
            }
            col = shade_ship_sky_and_bolt(wn, vd, ar, em_m, root.storm_sky, root.lightning_dir, vec2(sh_l, in_sh));

            // 4 Dynamic Warm Tungsten Lights (Bow, Mast, Lower-Deck Oil Lantern, Bridge Overhead)
            // Shadow rays use mask 0x01 so light passes straight through real glass windows!
            let tungsten: Vec3 = vec3(1.08, 0.56, 0.17);
            let to0: Vec3 = root.lantern0.xyz() - p_rt;
            let d0: f32 = length(to0);
            if d0 < 18.0 && dot(wn, to0) > 0.0 {
                let mut v0s: f32 = 1.0;
                if d0 > 0.42 && scene.trace_occluded(s_orig, to0 / d0, 0.03, d0 - 0.34, 0x01u32) {
                    v0s = 0.06;
                }
                col += eval_point_light(p_rt, wn, vd, albedo, vec3(rough, metal, v0s), root.lantern0, tungsten);
            }

            let to1: Vec3 = root.lantern1.xyz() - p_rt;
            let d1: f32 = length(to1);
            if d1 < 18.0 && dot(wn, to1) > 0.0 {
                let mut v1s: f32 = 1.0;
                if d1 > 0.42 && scene.trace_occluded(s_orig, to1 / d1, 0.03, d1 - 0.34, 0x01u32) {
                    v1s = 0.06;
                }
                col += eval_point_light(p_rt, wn, vd, albedo, vec3(rough, metal, v1s), root.lantern1, tungsten);
            }

            let to2: Vec3 = root.lantern2.xyz() - p_rt;
            let d2: f32 = length(to2);
            if d2 < 14.0 && dot(wn, to2) > 0.0 {
                let mut v2s: f32 = 1.0;
                if d2 > 0.38 && scene.trace_occluded(s_orig, to2 / d2, 0.03, d2 - 0.30, 0x01u32) {
                    v2s = 0.04;
                }
                col += eval_point_light(p_rt, wn, vd, albedo, vec3(rough, metal, v2s), root.lantern2, vec3(1.12, 0.54, 0.15));
            }

            let to_c: Vec3 = root.cabin_glow.xyz() - p_rt;
            let dc: f32 = length(to_c);
            if dc < 14.0 && dot(wn, to_c) > 0.0 {
                let mut vcs: f32 = 1.0;
                if dc > 0.42 && scene.trace_occluded(s_orig, to_c / dc, 0.03, dc - 0.34, 0x01u32) {
                    vcs = 0.05;
                }
                col += eval_point_light(p_rt, wn, vd, albedo, vec3(rough, metal, vcs), root.cabin_glow, vec3(1.12, 0.56, 0.18));
            }

            // 1-Bounce Hardware-RT Exterior Wet Deck Puddle & Metallic Reflections
            let puddle_m: f32 = deck_info.x;
            if puddle_m > 0.16 || metal > 0.45 {
                let refl_d: Vec3 = normalize(reflect(cur_rd, wn));
                let mut env_r: Vec3 = eval_storm_sky(refl_d, root.storm_sky, root.lightning_dir, time);
                if puddle_m > 0.16 {
                    let pr_hit: RtHit = scene.trace_closest(s_orig, refl_d, 0.04, 52.0, 0x01u32);
                    if pr_hit.hit != 0u32 {
                        let pmeta: InstanceMeta = at(instances, pr_hit.instance_id);
                        let pmr: MeshRange = at(meshes, pmeta.flags.x);
                        let pbi: u32 = pmr.offsets.y + pr_hit.primitive_id * 3u32;
                        let pv0: Vec4 = at(vertices, pmr.offsets.x + at(indices, pbi)).pos_oct;
                        let pv1: Vec4 = at(vertices, pmr.offsets.x + at(indices, pbi + 1u32)).pos_oct;
                        let pv2: Vec4 = at(vertices, pmr.offsets.x + at(indices, pbi + 2u32)).pos_oct;
                        let pobj_p: Vec3 = bary_pos(pv0, pv1, pv2, pr_hit.bary);
                        let pobj_n: Vec3 = bary_norm(pv0, pv1, pv2, pr_hit.bary);
                        let mut pwn: Vec3 = normalize(quat_rotate(pmeta.quat, pobj_n));
                        if dot(pwn, refl_d) > 0.0 {
                            pwn = -pwn;
                        }
                        if pmeta.flags.y == 7u32 {
                            env_r = pmeta.emissive_meta.xyz() * 1.45;
                        } else {
                            let par: Vec4 = eval_ship_albedo_rough(pobj_p, pobj_n, pmeta.albedo_rough, pmeta.flags.y, vec4(0.0, 0.0, 0.0, 1.0));
                            let pem: Vec4 = eval_ship_metal_emit(pobj_p, pobj_n, pmeta.emissive_meta, pmeta.flags.y, time);
                            env_r = shade_refl_surface(pobj_p, pwn, -refl_d, par, pem, root.storm_sky, root.lightning_dir);
                        }
                    }
                    let ndv_p: f32 = dot(wn, vd).clamp(0.001, 1.0);
                    let fres_p: Vec3 = fresnel_schlick(ndv_p, Vec3::splat(0.032));
                    col = mix(col, env_r, (fres_p.x * 1.35 * puddle_m).clamp(0.0, 0.90));
                } else {
                    let f0m: Vec3 = mix(Vec3::splat(0.04), albedo, metal);
                    let fres_m: Vec3 = fresnel_schlick(dot(wn, vd).clamp(0.001, 1.0), f0m);
                    col += env_r * fres_m * (metal * (0.65 - 0.45 * in_sh));
                }
            }

            col += em_m.xyz();
            if in_sh < 0.5 {
                col = storm_fog_apply(col, t_rt, cur_rd, root.storm_sky, root.lightning_dir);
            }
        }

        // 2b. REAL 3D HEIGHT-SLAB MARCHED ON-DECK SHALLOW-WATER FLUID ("GREEN WATER" ON DECK!)
        let slab: Vec2 = ray_deck_slab_bounds(lro, lrd, t_rt);
        if slab.y > slab.x {
            let mut dw_hit: bool = false;
            let mut dw_t: f32 = t_rt;
            let mut dw_lp: Vec3 = lro + lrd * t_rt;
            let mut prev_t: f32 = slab.x;
            let mut prev_diff: f32 = 1.0;

            for s in 0u32..6u32 {
                let sf: f32 = (to_f32(s) + 0.5) * (1.0 / 6.0);
                let ts: f32 = mix(slab.x, slab.y, sf);
                let lps: Vec3 = lro + lrd * ts;
                let du: Vec4 = deck_uv_bilerp(vec2(lps.x, lps.z));
                let sx0: u32 = to_u32(du.x).min(63u32);
                let sz0: u32 = to_u32(du.y).min(127u32);
                let sx1: u32 = (sx0 + 1u32).min(63u32);
                let sz1: u32 = (sz0 + 1u32).min(127u32);
                let dh_s: f32 = mix(
                    mix(deck_water_tex.load_texel(uvec2(sx0, sz0)).x, deck_water_tex.load_texel(uvec2(sx1, sz0)).x, du.z),
                    mix(deck_water_tex.load_texel(uvec2(sx0, sz1)).x, deck_water_tex.load_texel(uvec2(sx1, sz1)).x, du.z),
                    du.w,
                );
                let surf_y: f32 = weather_deck_y(lps.x, lps.z) + dh_s;
                let cur_diff: f32 = lps.y - surf_y;
                if dh_s > 0.004 && cur_diff <= 0.0 && !is_deck_swe_obstacle(lps.x, lps.z) {
                    let mut hit_t: f32 = ts;
                    if s > 0u32 && prev_diff > 0.0 {
                        let w_i: f32 = (prev_diff / (prev_diff - cur_diff + 0.0001)).clamp(0.0, 1.0);
                        hit_t = mix(prev_t, ts, w_i);
                    }
                    dw_t = hit_t;
                    dw_lp = lro + lrd * hit_t;
                    dw_hit = true;
                    break;
                }
                prev_t = ts;
                prev_diff = cur_diff;
            }

            if !dw_hit {
                let hl: Vec3 = lro + lrd * t_rt;
                if hl.z > -10.30 && hl.z < 3.42 && abs(hl.x) < 4.08 && hl.y > 0.65 && hl.y < 1.85 && !is_deck_swe_obstacle(hl.x, hl.z) {
                    let du: Vec4 = deck_uv_bilerp(vec2(hl.x, hl.z));
                    let hx0: u32 = to_u32(du.x).min(63u32);
                    let hz0: u32 = to_u32(du.y).min(127u32);
                    let hx1: u32 = (hx0 + 1u32).min(63u32);
                    let hz1: u32 = (hz0 + 1u32).min(127u32);
                    let dh_h: f32 = mix(
                        mix(deck_water_tex.load_texel(uvec2(hx0, hz0)).x, deck_water_tex.load_texel(uvec2(hx1, hz0)).x, du.z),
                        mix(deck_water_tex.load_texel(uvec2(hx0, hz1)).x, deck_water_tex.load_texel(uvec2(hx1, hz1)).x, du.z),
                        du.w,
                    );
                    if dh_h > 0.004 && hl.y <= weather_deck_y(hl.x, hl.z) + dh_h + 0.025 {
                        dw_t = t_rt;
                        dw_lp = hl;
                        dw_hit = true;
                    }
                }
            }

            if dw_hit {
                let du: Vec4 = deck_uv_bilerp(vec2(dw_lp.x, dw_lp.z));
                let dx0: u32 = to_u32(du.x).min(63u32);
                let dz0: u32 = to_u32(du.y).min(127u32);
                let dx1: u32 = (dx0 + 1u32).min(63u32);
                let dz1: u32 = (dz0 + 1u32).min(127u32);
                let d00: Vec4 = deck_water_tex.load_texel(uvec2(dx0, dz0));
                let d10: Vec4 = deck_water_tex.load_texel(uvec2(dx1, dz0));
                let d01: Vec4 = deck_water_tex.load_texel(uvec2(dx0, dz1));
                let d11: Vec4 = deck_water_tex.load_texel(uvec2(dx1, dz1));
                let dw: Vec4 = mix(mix(d00, d10, du.z), mix(d01, d11, du.z), du.w);
                if dw.x > 0.0035 {
                    let grad_h: Vec2 = vec2((d10.x - d00.x) * (63.0 / 8.32), (d01.x - d00.x) * (127.0 / 15.0));
                    let dw_ln: Vec3 = eval_deck_water_local_n(dw_lp, vec2(dw.y, dw.z), grad_h, dw.x, time);
                    let ship_q: Vec4 = quat_conj_gpu(root.ship_inv_q);
                    let mut dw_wn: Vec3 = normalize(quat_rotate(ship_q, dw_ln));
                    if dot(dw_wn, cur_rd) > 0.0 {
                        dw_wn = -dw_wn;
                    }
                    let pw: Vec3 = cur_ro + cur_rd * dw_t;
                    let raw_wr: Vec3 = reflect(cur_rd, dw_wn);
                    let dw_rd: Vec3 = normalize(vec3(raw_wr.x, raw_wr.y.max(0.02), raw_wr.z));
                    let dw_refl: Vec3 = eval_storm_sky(dw_rd, root.storm_sky, root.lightning_dir, time);
                    let path_h: f32 = (dw.x / abs(lrd.y).max(0.28)).clamp(0.0, 0.85);
                    let dw_spd: f32 = length(vec2(dw.y, dw.z));
                    col = shade_deck_flowing_water(
                        col,
                        dw_wn,
                        cur_rd,
                        dw_refl,
                        vec4(path_h, dw_spd, dw.w, time),
                        root.storm_sky,
                        root.lightning_dir,
                    );
                    col += eval_lantern_ocean_glint(pw, dw_wn, vd, root.lantern0) * 1.15;
                    col += eval_lantern_ocean_glint(pw, dw_wn, vd, root.lantern1) * 1.15;
                    col += eval_lantern_ocean_glint(pw, dw_wn, vd, root.cabin_glow) * 0.65;
                    if dw.w > 0.05 {
                        let dl0: f32 = dot(pw - root.lantern0.xyz(), pw - root.lantern0.xyz());
                        let dl1: f32 = dot(pw - root.lantern1.xyz(), pw - root.lantern1.xyz());
                        let lg: f32 = (root.lantern0.w / (1.0 + dl0 * 0.14)) + (root.lantern1.w / (1.0 + dl1 * 0.14));
                        col += vec3(0.48, 0.24, 0.08) * (dw.w * lg * 0.16);
                    }
                    final_dist = dw_t;
                }
            }
        }
    } else {
        col = eval_storm_sky(cur_rd, root.storm_sky, root.lightning_dir, time);
    }

    // 3. Depth-Clipped, Shelter-Clipped & Hardware-RT Roof-Occluded 3D Storm Rain!
    //    - If indoors looking OUT through glass: rain renders outside glass BEFORE glass composite!
    //    - If outdoors looking IN through glass: rain renders ONLY in front of glass AFTER composite!
    let mut rain_ro: Vec3 = ro;
    let mut rain_rd: Vec3 = rd;
    let mut rain_max: f32 = final_dist;
    let mut rain_before_glass: bool = false;
    if hit_glass > 0.5 {
        if cam_indoors {
            rain_ro = cur_ro;
            rain_rd = cur_rd;
            rain_max = final_dist;
            rain_before_glass = true;
        } else {
            rain_max = glass_t;
        }
    }

    let mut rain_col_acc: Vec3 = Vec3::splat(0.0);
    let h_len: f32 = length(vec2(rain_rd.x, rain_rd.z));
    if h_len > 0.20 && porthole_uw.w < 0.85 {
        let pitch_f: f32 = 1.0 - smoothstep(0.68, 0.95, abs(rain_rd.y));
        let rain_up: Vec3 = normalize(vec3(0.24, 0.94, 0.18));
        for layer in 0u32..4u32 {
            let lf: f32 = to_f32(layer);
            let shell_r: f32 = 1.55 + lf * (1.75 + lf * 0.48);
            let t_s: f32 = shell_r / h_len;
            if t_s < rain_max && t_s > 0.28 {
                let sp: Vec3 = rain_ro + rain_rd * t_s;
                let lp: Vec3 = quat_rotate(root.ship_inv_q, sp - root.ship_pos_yaw.xyz());
                if !is_inside_rain_shelter(lp.x, lp.y, lp.z) {
                    let drop_a: f32 = eval_rain_needle(sp, rain_rd, shell_r, lf, time);
                    if drop_a > 0.02 {
                        let mut blocked: bool = false;
                        if dot(lp, lp) < 210.0 {
                            blocked = scene.trace_occluded(sp, rain_up, 0.05, 16.0, 0x01u32);
                        }
                        if !blocked {
                            rain_col_acc += shade_rain_needle(sp, drop_a, lf, l_int, root.lantern0, root.lantern1, root.cabin_glow) * pitch_f;
                        }
                    }
                }
            }
        }
    }

    if rain_before_glass {
        col += rain_col_acc;
    }
    if hit_glass > 0.5 {
        if porthole_uw.w > 0.005 {
            col = mix(col, porthole_uw.xyz(), porthole_uw.w);
        }
        let trans: Vec3 = col * vec3(0.91, 0.96, 0.98);
        col = mix(trans, glass_refl_col, glass_fres.clamp(0.05, 0.92)) + glass_spec_add;
    }
    if !rain_before_glass {
        col += rain_col_acc;
    }

    hdr_tex.store(uvec2(px, py), vec4(col.x, col.y, col.z, 1.0));
}

/// Pass 6: Pure AAA Cinema Post-Processing (ZERO HUD!) —
/// Dual-radius anamorphic HDR bloom, outdoor-only subtle edge lens mist (100% disabled indoors!),
/// Nordic Filmic ACES XDR HDR grade & subtle film grain.
#[gpu::kernel(threads = (8, 8), ir)]
pub fn storm_cinema_present_pass(
    t: Thread,
    root: &StormFrameRoot,
    hdr_tex: &Texture2d,
    out_tex: &Texture2dWrite,
) {
    let gid: UVec3 = t.global();
    let px: u32 = gid.x;
    let py: u32 = gid.y;
    let w: u32 = root.dims.x;
    let h: u32 = root.dims.y;
    if px >= w || py >= h {
        return;
    }

    let wm1: u32 = w - 1u32;
    let hm1: u32 = h - 1u32;
    let c0: Vec3 = hdr_tex.load_texel(uvec2(px, py)).xyz();

    let xl3: u32 = px.max(3u32) - 3u32;
    let xr3: u32 = (px + 3u32).min(wm1);
    let xl9: u32 = px.max(9u32) - 9u32;
    let xr9: u32 = (px + 9u32).min(wm1);
    let xl17: u32 = px.max(17u32) - 17u32;
    let xr17: u32 = (px + 17u32).min(wm1);
    let yu2: u32 = py.max(2u32) - 2u32;
    let yd2: u32 = (py + 2u32).min(hm1);
    let yu5: u32 = py.max(5u32) - 5u32;
    let yd5: u32 = (py + 5u32).min(hm1);

    let th: f32 = 0.85;
    let mut bloom: Vec3 = Vec3::splat(0.0);
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(xl3, py)).xyz(), th) * 0.14;
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(xr3, py)).xyz(), th) * 0.14;
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(px, yu2)).xyz(), th) * 0.11;
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(px, yd2)).xyz(), th) * 0.11;
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(xl9, py)).xyz(), th) * 0.10;
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(xr9, py)).xyz(), th) * 0.10;
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(xl17, py)).xyz(), th) * 0.06;
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(xr17, py)).xyz(), th) * 0.06;
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(xl9, yu5)).xyz(), th) * 0.045;
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(xr9, yu5)).xyz(), th) * 0.045;
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(xl9, yd5)).xyz(), th) * 0.045;
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(xr9, yd5)).xyz(), th) * 0.045;

    let mut hdr: Vec3 = c0 + bloom * 0.62;

    let px_f: f32 = to_f32(px);
    let py_f: f32 = to_f32(py);
    let w_f: f32 = to_f32(w);
    let h_f: f32 = to_f32(h);
    let vx: f32 = (px_f / w_f) * 2.0 - 1.0;
    let vy: f32 = (py_f / h_f) * 2.0 - 1.0;
    let r2: f32 = vx * vx * 0.62 + vy * vy;

    // Subtle peripheral storm-mist lens sheen ONLY when outdoors (`dims.w == 0`)!
    if root.dims.w == 0u32 {
        let edge_wet: f32 = smoothstep(0.62, 1.40, r2);
        if edge_wet > 0.01 {
            let time: f32 = root.cam_fwd.w;
            let streak: f32 = value_noise_2d(vec2(vx * 24.0, vy * 4.5 - time * 1.15));
            let drop_glint: f32 = smoothstep(0.70, 0.92, streak) * edge_wet;
            hdr = mix(hdr, hdr * 1.05 + bloom * 0.16, drop_glint * 0.28);
        }
    }

    let vig: f32 = (1.0 - 0.22 * r2).clamp(0.48, 1.0);
    hdr *= vig;

    let f_seed: f32 = to_f32(root.dims.z & 1023u32) * 0.173;
    let grain: f32 = (hash21(vec2(px_f * 0.73 + f_seed, py_f * 0.73 - f_seed)) - 0.5) * 0.013;

    let peak: f32 = root.cam_up.w.clamp(1.0, 4.0);
    let mapped: Vec3 = cinema_grade(aces_hdr_tonemap(hdr * 1.18, peak) + Vec3::splat(grain));
    let p3: Vec3 = linear_srgb_to_p3(mapped).max(Vec3::splat(0.0));
    out_tex.store(uvec2(px, py), vec4(p3.x, p3.y, p3.z, 1.0));
}

/// Optional Pass 7 (`--capture <path.ppm>`): Cinema sRGB 8-bit GPU frame capture pass.
/// Dispatched only on the target capture frame (zero overhead during live 120 Hz play).
#[gpu::kernel(threads = (8, 8), ir)]
pub fn storm_capture_srgb_pass(
    t: Thread,
    root: &StormFrameRoot,
    hdr_tex: &Texture2d,
    out_rgba: &RawOut<u32>,
) {
    let gid: UVec3 = t.global();
    let px: u32 = gid.x;
    let py: u32 = gid.y;
    let w: u32 = root.dims.x;
    let h: u32 = root.dims.y;
    if px >= w || py >= h {
        return;
    }

    let wm1: u32 = w - 1u32;
    let hm1: u32 = h - 1u32;
    let c0: Vec3 = hdr_tex.load_texel(uvec2(px, py)).xyz();

    let xl3: u32 = px.max(3u32) - 3u32;
    let xr3: u32 = (px + 3u32).min(wm1);
    let xl9: u32 = px.max(9u32) - 9u32;
    let xr9: u32 = (px + 9u32).min(wm1);
    let xl17: u32 = px.max(17u32) - 17u32;
    let xr17: u32 = (px + 17u32).min(wm1);
    let yu2: u32 = py.max(2u32) - 2u32;
    let yd2: u32 = (py + 2u32).min(hm1);
    let yu5: u32 = py.max(5u32) - 5u32;
    let yd5: u32 = (py + 5u32).min(hm1);

    let th: f32 = 0.85;
    let mut bloom: Vec3 = Vec3::splat(0.0);
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(xl3, py)).xyz(), th) * 0.14;
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(xr3, py)).xyz(), th) * 0.14;
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(px, yu2)).xyz(), th) * 0.11;
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(px, yd2)).xyz(), th) * 0.11;
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(xl9, py)).xyz(), th) * 0.10;
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(xr9, py)).xyz(), th) * 0.10;
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(xl17, py)).xyz(), th) * 0.06;
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(xr17, py)).xyz(), th) * 0.06;
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(xl9, yu5)).xyz(), th) * 0.045;
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(xr9, yu5)).xyz(), th) * 0.045;
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(xl9, yd5)).xyz(), th) * 0.045;
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(xr9, yd5)).xyz(), th) * 0.045;

    let mut hdr: Vec3 = c0 + bloom * 0.62;
    let px_f: f32 = to_f32(px);
    let py_f: f32 = to_f32(py);
    let vx: f32 = (px_f / to_f32(w)) * 2.0 - 1.0;
    let vy: f32 = (py_f / to_f32(h)) * 2.0 - 1.0;
    let r2: f32 = vx * vx * 0.62 + vy * vy;
    let vig: f32 = (1.0 - 0.18 * r2).clamp(0.52, 1.0);
    hdr *= vig;

    let mapped: Vec3 = cinema_grade(aces_hdr_tonemap(hdr * 1.48, 1.0)).clamp(Vec3::splat(0.0), Vec3::splat(1.0));
    let r: u32 = to_u32((pow(mapped.x, 0.45454545) * 255.0 + 0.5).clamp(0.0, 255.0));
    let g: u32 = to_u32((pow(mapped.y, 0.45454545) * 255.0 + 0.5).clamp(0.0, 255.0));
    let b: u32 = to_u32((pow(mapped.z, 0.45454545) * 255.0 + 0.5).clamp(0.0, 255.0));
    let packed: u32 = r + g * 256u32 + b * 65536u32;
    let out_idx: u32 = py * w + px;
    // SAFETY: The host checks w*h fits u32 and binds that many dedicated pixels.
    // With one z layer and the bounds guard, each (px, py) owns a distinct index.
    unsafe {
        out_rgba.write(gpu::math::to_usize(out_idx), packed);
    }
}

/// Unified Pure-Rust ShaderModule compiled to Metal 3.2 MSL (+ exact `gpu::diff` ocean gradient!).
const STORM_SHADER_MODULE: ShaderModule<'static> = ShaderModule {
    structs: &[
        RtVertex::IR,
        MeshRange::IR,
        InstanceMeta::IR,
        StormFrameRoot::IR,
    ],
    helpers: &[
        bit_reverse_7::IR,
        gpu::vessel_blueprint::hull_half_beam::IR,
        gpu::vessel_blueprint::main_deck_y::IR,
        gpu::vessel_blueprint::weather_deck_y::IR,
        gpu::vessel_blueprint::bulwark_top_y::IR,
        gpu::vessel_blueprint::companionway_stair_y::IR,
        gpu::vessel_blueprint::bridge_stair_y::IR,
        gpu::vessel_blueprint::is_in_porthole_pocket::IR,
        gpu::vessel_blueprint::is_inside_watertight_hull::IR,
        gpu::vessel_blueprint::is_inside_rain_shelter::IR,
        gpu::vessel_blueprint::is_deck_swe_obstacle::IR,
        gpu::vessel_blueprint::hull_waterline_sdf::IR,
        storm_ocean::IR,
        oct_decode::IR,
        quat_rotate::IR,
        quat_conj_gpu::IR,
        bary_pos::IR,
        bary_norm::IR,
        hash21::IR,
        value_noise_2d::IR,
        storm_fbm::IR,
        fresnel_schlick::IR,
        ggx_spec::IR,
        luma_hdr::IR,
        bloom_tap::IR,
        ray_ship_obb::IR,
        ray_deck_slab_bounds::IR,
        wake_uv_bilerp::IR,
        deck_uv_bilerp::IR,
        rotate_local_slope_to_world::IR,
        swe_flux_1d::IR,
        ocean_uv_bilerp::IR,
        ocean_rot_b::IR,
        ocean_combined_height::IR,
        combine_ocean_grad::IR,
        eval_storm_clouds::IR,
        eval_storm_sky::IR,
        storm_fog_apply::IR,
        hull_waterline_foam::IR,
        eval_lantern_ocean_glint::IR,
        shade_storm_ocean::IR,
        eval_deck_water_local_n::IR,
        shade_deck_flowing_water::IR,
        eval_glass_rain_local_n::IR,
        shade_underwater_porthole::IR,
        eval_rain_ripple_cell::IR,
        eval_deck_surface::IR,
        porthole_brass_mask::IR,
        brig_planking::IR,
        brig_prop_finish::IR,
        eval_ship_albedo_rough::IR,
        eval_ship_metal_emit::IR,
        eval_point_light::IR,
        shade_ship_sky_and_bolt::IR,
        shade_refl_surface::IR,
        eval_rain_needle::IR,
        shade_rain_needle::IR,
        aces_hdr_tonemap::IR,
        linear_srgb_to_p3::IR,
        cinema_grade::IR,
    ],
    entries: &[
        IrEntry {
            desc: &ocean_ifft_rows::ENTRY,
            param_types: &[
                IrTy::Void,                     // t: Thread
                IrTy::Struct("StormFrameRoot"), // root: &StormFrameRoot
                IrTy::Vec4,                     // h0_buf: &[Vec4]
                IrTy::Void,                     // ifft_row_h: &Texture2dWrite
                IrTy::Void,                     // ifft_row_z: &Texture2dWrite
            ],
            body: ocean_ifft_rows::IR_BODY,
        },
        IrEntry {
            desc: &ocean_ifft_cols::ENTRY,
            param_types: &[
                IrTy::Void, // t: Thread
                IrTy::Void, // ifft_row_h: &Texture2d
                IrTy::Void, // ifft_row_z: &Texture2d
                IrTy::Void, // ocean_field_tex: &Texture2dWrite
            ],
            body: ocean_ifft_cols::IR_BODY,
        },
        IrEntry {
            desc: &sample_buoyancy_pass::ENTRY,
            param_types: &[
                IrTy::Void,                     // t: Thread
                IrTy::Struct("StormFrameRoot"), // root: &StormFrameRoot
                IrTy::Void,                     // ocean_tex: &Texture2d
                IrTy::Void,                     // wake_tex: &Texture2d
                IrTy::Vec4,                     // buoyancy_out: &RawOut<Vec4>
            ],
            body: sample_buoyancy_pass::IR_BODY,
        },
        IrEntry {
            desc: &hull_wake_step::ENTRY,
            param_types: &[
                IrTy::Void,                     // t: Thread
                IrTy::Struct("StormFrameRoot"), // root: &StormFrameRoot
                IrTy::Void,                     // ocean_tex: &Texture2d
                IrTy::Void,                     // wake_prev: &Texture2d
                IrTy::Void,                     // wake_next: &Texture2dWrite
            ],
            body: hull_wake_step::IR_BODY,
        },
        IrEntry {
            desc: &deck_swe_step::ENTRY,
            param_types: &[
                IrTy::Void,                     // t: Thread
                IrTy::Struct("StormFrameRoot"), // root: &StormFrameRoot
                IrTy::Void,                     // ocean_tex: &Texture2d
                IrTy::Void,                     // wake_tex: &Texture2d
                IrTy::Void,                     // deck_prev: &Texture2d
                IrTy::Void,                     // deck_next: &Texture2dWrite
            ],
            body: deck_swe_step::IR_BODY,
        },
        IrEntry {
            desc: &storm_world_pass::ENTRY,
            param_types: &[
                IrTy::Void,                     // t: Thread
                IrTy::Struct("StormFrameRoot"), // root: &StormFrameRoot
                IrTy::Void,                     // scene: &Tlas
                IrTy::Struct("RtVertex"),       // vertices: &[RtVertex]
                IrTy::U32,                      // indices: &[u32]
                IrTy::Struct("MeshRange"),      // meshes: &[MeshRange]
                IrTy::Struct("InstanceMeta"),   // instances: &[InstanceMeta]
                IrTy::Void,                     // ocean_tex: &Texture2d
                IrTy::Void,                     // wake_tex: &Texture2d
                IrTy::Void,                     // deck_water_tex: &Texture2d
                IrTy::Void,                     // hdr_tex: &Texture2dWrite
            ],
            body: storm_world_pass::IR_BODY,
        },
        IrEntry {
            desc: &storm_cinema_present_pass::ENTRY,
            param_types: &[
                IrTy::Void,                     // t: Thread
                IrTy::Struct("StormFrameRoot"), // root: &StormFrameRoot
                IrTy::Void,                     // hdr_tex: &Texture2d
                IrTy::Void,                     // out_tex: &Texture2dWrite
            ],
            body: storm_cinema_present_pass::IR_BODY,
        },
        IrEntry {
            desc: &storm_capture_srgb_pass::ENTRY,
            param_types: &[
                IrTy::Void,                     // t: Thread
                IrTy::Struct("StormFrameRoot"), // root: &StormFrameRoot
                IrTy::Void,                     // hdr_tex: &Texture2d
                IrTy::U32,                      // out_rgba: &RawOut<u32>
            ],
            body: storm_capture_srgb_pass::IR_BODY,
        },
    ],
};

// =============================================================================
// 6. CPU JONSWAP Phillips-Spectrum Generator (`128 x 128 = 16,384` Frequencies!)
// =============================================================================

/// Generates exact Hermitian-paired initial ocean wave spectrum `h0(k)` + `h0(-k)` on a `128x128`
/// grid (`L = 68.0 m`, wind `U10 = 26.0 m/s` force-10 North Atlantic gale, directional alignment,
/// JONSWAP peak enhancement `gamma = 3.3`, exact RMS wave-height calibration `sigma = 0.68 m`).
fn generate_jonswap_h0_spectrum() -> Vec<Vec4> {
    const N: usize = 128;
    const L: f32 = 68.0;
    const G: f32 = 9.81;
    const U10: f32 = 26.0;
    const LP: f32 = (U10 * U10) / G;
    const SMALL_L: f32 = 0.08;
    let wind = vec2(0.7776, -0.6288); // Force-10 North Atlantic gale direction
    let omega_p: f32 = 0.855 * G / U10;

    // Deterministic Box-Muller Gaussian PRNG
    let mut rng: u64 = 0x517C_C1B7_2722_0A95;
    let mut next_u01 = || -> f32 {
        rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let [_, _, _, _, _, lo, mid, hi] = rng.to_le_bytes();
        let bits = u32::from_le_bytes([lo, mid, hi, 0]).max(1);
        to_f32(bits) / 16_777_216.0
    };

    let mut h0_raw: Vec<[f32; 2]> = vec![[0.0, 0.0]; N * N];
    let mut sum_var: f64 = 0.0;

    for kz_u in 0..N {
        for kx_u in 0..N {
            // Zero DC and Nyquist modes so Hermitian symmetry is strictly exact!
            if (kx_u == 0 && kz_u == 0) || kx_u == N / 2 || kz_u == N / 2 {
                continue;
            }
            let frequency = |i: usize| {
                let bin = f32_from_usize(i);
                let mode = if i < N / 2 { bin } else { bin - f32_from_usize(N) };
                mode * (TAU / L)
            };
            let kx = frequency(kx_u);
            let kz = frequency(kz_u);
            let k2 = kx * kx + kz * kz;
            let k = k2.sqrt();
            if k < 1e-4 {
                continue;
            }
            let kw = (kx * wind.x + kz * wind.y) / k;
            // Strong wind alignment with realistic 3D short-crested crossing chop
            let kw_abs = kw.abs();
            let kw4 = kw_abs * kw_abs * kw_abs * kw_abs;
            let opp_damp = if kw < 0.0 { 0.22 } else { 1.0 };
            let dir_factor = kw4 * opp_damp + 0.035;

            let kl = k * LP;
            let phillips = (-1.0 / (kl * kl)).exp() / (k2 * k2) * dir_factor * (-k2 * SMALL_L * SMALL_L).exp();

            // JONSWAP peak-enhancement factor (sharpens North Atlantic fetch-limited swells!)
            let omega = (G * k).sqrt();
            let sigma_j = if omega <= omega_p { 0.07 } else { 0.09 };
            let diff_w = (omega - omega_p) / (sigma_j * omega_p);
            let jonswap = 3.3_f32.powf((-0.5 * diff_w * diff_w).exp());

            let p_spec = (phillips * jonswap).max(0.0);
            let amp = (p_spec * 0.5).sqrt();

            let u1 = next_u01().clamp(1e-6, 0.999999);
            let u2 = next_u01();
            let mag = (-2.0 * u1.ln()).sqrt();
            let (s_g, c_g) = (TAU * u2).sin_cos();
            let re = mag * c_g * amp;
            let im = mag * s_g * amp;
            h0_raw[kz_u * N + kx_u] = [re, im];
            let (re, im) = (f64::from(re), f64::from(im));
            sum_var += re * re + im * im;
        }
    }

    // Exact RMS wave height calibration: Var(H) = 2 * sum(|h0|^2) -> calibrate to sigma = 0.68 m
    // (significant wave height Hs = 2.72 m from IFFT + rogue swells = towering 4.5 m storm seas!)
    let cur_rms = round_f32((2.0 * sum_var).sqrt().max(1e-6));
    let scale = 0.68 / cur_rms;
    for v in &mut h0_raw {
        v[0] *= scale;
        v[1] *= scale;
    }

    // Pack `vec4(h0(k).re, h0(k).im, h0(-k).re, h0(-k).im)` for single-fetch GPU row IFFT!
    let mut packed = Vec::with_capacity(N * N);
    for kz_u in 0..N {
        let neg_kz = (N - kz_u) & (N - 1);
        for kx_u in 0..N {
            let neg_kx = (N - kx_u) & (N - 1);
            let hk = h0_raw[kz_u * N + kx_u];
            let hnk = h0_raw[neg_kz * N + neg_kx];
            packed.push(vec4(hk[0], hk[1], hnk[0], hnk[1]));
        }
    }
    packed
}

// =============================================================================
// 7. Host Octahedral Packing, Quaternion Math & 9 Multi-Floor Maritime Meshes
// =============================================================================

fn oct_encode(n: Vec3) -> u32 {
    let l1 = n.x.abs() + n.y.abs() + n.z.abs();
    let inv = if l1 > 1e-8 { 1.0 / l1 } else { 1.0 };
    let mut ox = n.x * inv;
    let mut oy = n.y * inv;
    if n.z < 0.0 {
        let tx = (1.0 - oy.abs()) * if ox >= 0.0 { 1.0 } else { -1.0 };
        let ty = (1.0 - ox.abs()) * if oy >= 0.0 { 1.0 } else { -1.0 };
        ox = tx;
        oy = ty;
    }
    // Rounded components plus bias are exact integers in 384..=32384.
    let quantize = |v: f32| to_u32((v.clamp(-1.0, 1.0) * 16000.0).round() + 16384.0);
    quantize(ox) | (quantize(oy) << 16)
}

#[inline]
fn make_vertex(pos: [f32; 3], n: [f32; 3]) -> RtVertex {
    let len = (n[0] * n[0] + n[1] * n[1] + n[2] * n[2]).sqrt();
    let nn = if len > 1e-6 {
        vec3(n[0] / len, n[1] / len, n[2] / len)
    } else {
        vec3(0.0, 1.0, 0.0)
    };
    RtVertex { pos_oct: vec4(pos[0], pos[1], pos[2], asfloat(oct_encode(nn))) }
}

fn quat_mul(a: Vec4, b: Vec4) -> Vec4 {
    vec4(
        a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
        a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
        a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w,
        a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
    )
}

fn quat_conj(q: Vec4) -> Vec4 {
    vec4(-q.x, -q.y, -q.z, q.w)
}

fn quat_axis_angle(axis: Vec3, angle: f32) -> Vec4 {
    let (s, c) = (angle * 0.5).sin_cos();
    let a = normalize(axis);
    vec4(a.x * s, a.y * s, a.z * s, c)
}

fn quat_from_ypr(yaw: f32, pitch: f32, roll: f32) -> Vec4 {
    let qy = quat_axis_angle(vec3(0.0, 1.0, 0.0), -yaw);
    let qp = quat_axis_angle(vec3(1.0, 0.0, 0.0), pitch);
    let qr = quat_axis_angle(vec3(0.0, 0.0, 1.0), -roll);
    normalize(quat_mul(quat_mul(qy, qp), qr))
}

fn make_transform_quat_scale3(pos: [f32; 3], q: Vec4, scale: [f32; 3]) -> [[f32; 3]; 4] {
    let (x, y, z, w) = (q.x, q.y, q.z, q.w);
    let c0 = [1.0 - 2.0 * (y * y + z * z), 2.0 * (x * y + w * z), 2.0 * (x * z - w * y)];
    let c1 = [2.0 * (x * y - w * z), 1.0 - 2.0 * (x * x + z * z), 2.0 * (y * z + w * x)];
    let c2 = [2.0 * (x * z + w * y), 2.0 * (y * z - w * x), 1.0 - 2.0 * (x * x + y * y)];
    [
        [c0[0] * scale[0], c0[1] * scale[0], c0[2] * scale[0]],
        [c1[0] * scale[1], c1[1] * scale[1], c1[2] * scale[1]],
        [c2[0] * scale[2], c2[1] * scale[2], c2[2] * scale[2]],
        pos,
    ]
}

// All geometry is fixed by the scene below. Reject a future mesh that exceeds
// the shader's 32-bit address space instead of wrapping into an earlier mesh.
fn mesh_len<T>(items: &[T]) -> u32 {
    u32_from_usize(items.len())
}

fn push_quad(
    verts: &mut Vec<RtVertex>,
    idxs: &mut Vec<u32>,
    base_v: u32,
    p0: [f32; 3],
    p1: [f32; 3],
    p2: [f32; 3],
    p3: [f32; 3],
) {
    let a = vec3(p0[0], p0[1], p0[2]);
    let b = vec3(p1[0], p1[1], p1[2]);
    let c = vec3(p2[0], p2[1], p2[2]);
    let n = cross(b - a, c - a);
    let na = [n.x, n.y, n.z];
    let lb = mesh_len(verts) - base_v;
    verts.push(make_vertex(p0, na));
    verts.push(make_vertex(p1, na));
    verts.push(make_vertex(p2, na));
    verts.push(make_vertex(p3, na));
    idxs.extend_from_slice(&[lb, lb + 1, lb + 2, lb, lb + 2, lb + 3]);
}

fn push_box(
    verts: &mut Vec<RtVertex>,
    idxs: &mut Vec<u32>,
    base_v: u32,
    center: [f32; 3],
    half: [f32; 3],
) {
    let [cx, cy, cz] = center;
    let [hx, hy, hz] = half;
    let faces: [([f32; 3], [[f32; 3]; 4]); 6] = [
        ([0.0, 1.0, 0.0], [[cx - hx, cy + hy, cz - hz], [cx - hx, cy + hy, cz + hz], [cx + hx, cy + hy, cz + hz], [cx + hx, cy + hy, cz - hz]]),
        ([0.0, -1.0, 0.0], [[cx - hx, cy - hy, cz + hz], [cx - hx, cy - hy, cz - hz], [cx + hx, cy - hy, cz - hz], [cx + hx, cy - hy, cz + hz]]),
        ([0.0, 0.0, 1.0], [[cx - hx, cy - hy, cz + hz], [cx + hx, cy - hy, cz + hz], [cx + hx, cy + hy, cz + hz], [cx - hx, cy + hy, cz + hz]]),
        ([0.0, 0.0, -1.0], [[cx + hx, cy - hy, cz - hz], [cx - hx, cy - hy, cz - hz], [cx - hx, cy + hy, cz - hz], [cx + hx, cy + hy, cz - hz]]),
        ([1.0, 0.0, 0.0], [[cx + hx, cy - hy, cz + hz], [cx + hx, cy - hy, cz - hz], [cx + hx, cy + hy, cz - hz], [cx + hx, cy + hy, cz + hz]]),
        ([-1.0, 0.0, 0.0], [[cx - hx, cy - hy, cz - hz], [cx - hx, cy - hy, cz + hz], [cx - hx, cy + hy, cz + hz], [cx - hx, cy + hy, cz - hz]]),
    ];
    for (n, corners) in faces {
        let lb = mesh_len(verts) - base_v;
        for c in corners {
            verts.push(make_vertex(c, n));
        }
        idxs.extend_from_slice(&[lb, lb + 1, lb + 2, lb, lb + 2, lb + 3]);
    }
}

fn push_tapered_cyl(
    verts: &mut Vec<RtVertex>,
    idxs: &mut Vec<u32>,
    base_v: u32,
    p0: Vec3,
    p1: Vec3,
    r0: f32,
    r1: f32,
    segs: u32,
) {
    let axis = p1 - p0;
    if segs == 0 || dot(axis, axis) == 0.0 {
        return;
    }
    let axis_n = normalize(axis);
    let up_ref = if axis_n.y.abs() < 0.92 { vec3(0.0, 1.0, 0.0) } else { vec3(1.0, 0.0, 0.0) };
    let u = normalize(cross(axis_n, up_ref));
    let v = normalize(cross(axis_n, u));
    let lb = mesh_len(verts) - base_v;
    for k in 0..=segs {
        let a = TAU * to_f32(k) / to_f32(segs);
        let dir = u * a.cos() + v * a.sin();
        let q0 = p0 + dir * r0;
        let q1 = p1 + dir * r1;
        verts.push(make_vertex([q0.x, q0.y, q0.z], [dir.x, dir.y, dir.z]));
        verts.push(make_vertex([q1.x, q1.y, q1.z], [dir.x, dir.y, dir.z]));
    }
    for k in 0..segs {
        let a = lb + k * 2;
        idxs.extend_from_slice(&[a, a + 1, a + 2, a + 2, a + 1, a + 3]);
    }
}

fn push_disc_cap(
    verts: &mut Vec<RtVertex>,
    idxs: &mut Vec<u32>,
    base_v: u32,
    center: Vec3,
    normal: Vec3,
    radius: f32,
    segs: u32,
) {
    if segs == 0 || dot(normal, normal) == 0.0 {
        return;
    }
    let nn = normalize(normal);
    let up_ref = if nn.y.abs() < 0.92 { vec3(0.0, 1.0, 0.0) } else { vec3(1.0, 0.0, 0.0) };
    let u = normalize(cross(nn, up_ref));
    let v = normalize(cross(nn, u));
    let c_idx = mesh_len(verts) - base_v;
    verts.push(make_vertex([center.x, center.y, center.z], [nn.x, nn.y, nn.z]));
    for k in 0..=segs {
        let a = TAU * to_f32(k) / to_f32(segs);
        let q = center + (u * a.cos() + v * a.sin()) * radius;
        verts.push(make_vertex([q.x, q.y, q.z], [nn.x, nn.y, nn.z]));
    }
    for k in 0..segs {
        idxs.extend_from_slice(&[c_idx, c_idx + 1 + k, c_idx + 2 + k]);
    }
}

/// Brigantine half-breadth over the design stations, in metres (8.08 m maximum beam).
fn hull_half_beam_cpu(z: f32) -> f32 {
    gpu::vessel_blueprint::hull_half_beam(z)
}

/// Main Weather Deck elevation in ship-local Y: waist at `0.72 m`, rising smoothly onto the
/// raised bow forecastle (`1.25 m` for `z <= -6.2`).
fn main_deck_y_cpu(z: f32) -> f32 {
    gpu::vessel_blueprint::main_deck_y(z)
}

/// Bulwark cap-rail sheer elevation (rises majestically at the flared North Atlantic storm bow!).
fn bulwark_top_cpu(z: f32) -> f32 {
    gpu::vessel_blueprint::bulwark_top_y(z)
}

/// Companionway Staircase 1 elevation (`Floor 1 Main Deck 0.72 m` -> `Floor 0 Lower Deck -1.55 m`).
fn companionway_stair_y(z: f32) -> f32 {
    gpu::vessel_blueprint::companionway_stair_y(z)
}

/// Exterior Aft Bridge Staircase 2 elevation (`Floor 1 Main Deck 0.72 m` -> `Floor 2 Bridge 1.85 m`).
fn bridge_stair_y(z: f32) -> f32 {
    gpu::vessel_blueprint::bridge_stair_y(z)
}

/// Mesh 0: Multi-Floor North Atlantic Vessel Hull, Wet Main Weather Deck (with Companionway Hatch
/// Cutout), Dry Lower-Deck Floor & Ceiling Beams, 4 Open Waterline Porthole Cutouts & Brass-Lined
/// Tunnel Frames, Companionway Stairs (Floor 1 <-> Floor 0), Exterior Bridge Stairs (Floor 1 <->
/// Floor 2), Bulwarks, Turned Balusters, Bow Arch & Projecting Storm Bowsprit!
fn build_storm_vessel_hull(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) -> (MeshRange, usize) {
    let base_v = mesh_len(verts);
    let base_i = mesh_len(idxs);

    // Exact sorted hull stations including porthole edges (-2.15..-1.05, +3.65..+4.75) & hatch (-1.20..+2.20)!
    let zs: [f32; 28] = [
        -10.60, -10.00, -9.25, -8.40, -7.55, -6.70, -6.20, -5.40, -4.60, -3.80,
        -3.00, -2.15, -1.20, -1.05, -0.10, 0.85, 1.80, 2.20, 2.85, 3.45,
        3.65, 4.75, 5.55, 6.35, 7.15, 7.60, 8.20, 8.80,
    ];

    // Sample the design stations while retaining every edge of the deck and window openings.
    let mut stations = Vec::with_capacity(zs.len() * 3);
    for span in zs.windows(2) {
        for i in 0..3 {
            stations.push(span[0] + (span[1] - span[0]) * to_f32(i) / 3.0);
        }
    }
    stations.push(zs[zs.len() - 1]);
    shipyard::shell(verts, idxs, base_v, &stations);
    for span in stations.windows(2) {
        let z0 = span[0];
        let z1 = span[1];
        let z_mid = 0.5 * (z0 + z1);
        let w0 = hull_half_beam_cpu(z0);
        let w1 = hull_half_beam_cpu(z1);

        // Main Weather Deck planking — skipping the Companionway Hatchway (`x in -1.55..0.35, z in -1.20..2.20`)
        // and skipping the interior Wheelhouse footprint (`x in -2.40..2.40, z in 3.45..8.20`)!
        let in0 = (w0 - 0.14).max(0.0);
        let in1 = (w1 - 0.14).max(0.0);
        if z_mid > -1.20 && z_mid < 2.20 {
            // Port walkway beside hatchway
            shipyard::deck_strip(verts, idxs, base_v, z0, z1, [-in0, -1.55], [-in1, -1.55]);
            // Starboard walkway beside hatchway
            shipyard::deck_strip(verts, idxs, base_v, z0, z1, [0.35, in0], [0.35, in1]);
            // Underside ceiling for Floor 0 (`y = 0.58 m`) skipping hatchway!
            push_quad(verts, idxs, base_v, [-1.55, 0.58, z0], [-1.55, 0.58, z1], [-2.62, 0.58, z1], [-2.62, 0.58, z0]);
            push_quad(verts, idxs, base_v, [2.62, 0.58, z0], [2.62, 0.58, z1], [0.35, 0.58, z1], [0.35, 0.58, z0]);
        } else if z_mid > 3.45 && z_mid < 8.20 {
            // Narrow exterior gunwale side decks flanking the Wheelhouse Bridge!
            if in0 > 2.42 && in1 > 2.42 {
                shipyard::deck_strip(verts, idxs, base_v, z0, z1, [-in0, -2.40], [-in1, -2.40]);
                shipyard::deck_strip(verts, idxs, base_v, z0, z1, [2.40, in0], [2.40, in1]);
            }
            // Underside ceiling for Floor 0 under the Wheelhouse (`y = 0.58 m`)
            if z_mid < 7.62 {
                push_quad(verts, idxs, base_v, [2.62, 0.58, z0], [2.62, 0.58, z1], [-2.62, 0.58, z1], [-2.62, 0.58, z0]);
            }
        } else {
            // Full-beam planked weather deck strip
            shipyard::deck_strip(verts, idxs, base_v, z0, z1, [-in0, in0], [-in1, in1]);
            // Underside ceiling for Floor 0 (`z in -3.80..7.60`)
            if z_mid > -3.80 && z_mid < 7.60 {
                push_quad(verts, idxs, base_v, [2.62, 0.58, z0], [2.62, 0.58, z1], [-2.62, 0.58, z1], [-2.62, 0.58, z0]);
            }
        }

    }

    // 4. Bow Timber Lantern Arch (`z = -7.60`) + Projecting Storm Bowsprit + Forecastle Steps!
    shipyard::bow_fittings(verts, idxs, base_v);
    // 3 wide oak forecastle steps (`z = -5.45 .. -6.15`)
    for st in 0..3 {
        let f = (to_f32(st) + 0.5) / 3.0;
        push_box(verts, idxs, base_v, [0.0, 0.72 + f * 0.50, -5.42 - f * 0.72], [2.15, 0.08, 0.16]);
    }

    // =========================================================================
    // 5. FLOOR 0 — WALK-IN LOWER-DECK CAPTAIN'S QUARTERS (`y = -1.55 .. +0.58 m`)
    //    Dry oak planked floor, front & aft bulkheads, curved hull ribs, ceiling
    //    beams, and 4 CLEAN OPEN WATERLINE PORTHOLE TUNNELS!
    // =========================================================================
    // Dry lower-deck oak floor (`x in -2.65..2.65`, `z in -3.85..7.65`, `y = -1.55`)
    push_quad(verts, idxs, base_v, [-2.65, -1.55, -3.85], [-2.65, -1.55, 7.65], [2.65, -1.55, 7.65], [2.65, -1.55, -3.85]);
    // Forward bulkhead (`z = -3.80`) & Aft bulkhead (`z = +7.60`)
    push_box(verts, idxs, base_v, [0.0, -0.45, -3.84], [2.85, 1.15, 0.08]);
    push_box(verts, idxs, base_v, [0.0, -0.45, 7.64], [2.85, 1.15, 0.08]);

    // Port (`x = -2.60`) & Starboard (`x = +2.60`) inner Lower-Deck walls WITH clean porthole cutouts!
    let port_z_spans: [(f32, f32, bool); 5] = [
        (-3.80, -2.15, false),
        (-2.15, -1.05, true),  // Forward waterline porthole cutout!
        (-1.05, 3.65, false),
        (3.65, 4.75, true),    // Aft waterline porthole cutout!
        (4.75, 7.60, false),
    ];
    for side in [-1.0_f32, 1.0] {
        let wx = side * 2.60;
        for (za, zb, has_port) in port_z_spans {
            let zc = 0.5 * (za + zb);
            let hz = 0.5 * (zb - za);
            if has_port {
                // Lower wainscot below porthole (`y in -1.55..-0.38`) & upper header (`y in +0.28..+0.64`)
                push_box(verts, idxs, base_v, [wx, -0.965, zc], [0.06, 0.585, hz]);
                push_box(verts, idxs, base_v, [wx, 0.46, zc], [0.06, 0.18, hz]);
                // Deep beveled brass-lined tunnel framing from inner wall (`2.60`) out to curved outer hull (`hb`)!
                let out_x = hull_half_beam_cpu(zc) * 1.01;
                let tx = side * 0.5 * (2.60 + out_x);
                let thx = 0.5 * (out_x - 2.60) + 0.04;
                push_box(verts, idxs, base_v, [tx, -0.41, zc], [thx, 0.045, hz + 0.04]); // bottom sill
                push_box(verts, idxs, base_v, [tx, 0.31, zc], [thx, 0.045, hz + 0.04]);  // top lintel
                push_box(verts, idxs, base_v, [tx, -0.05, za - 0.03], [thx, 0.37, 0.045]); // fore jamb
                push_box(verts, idxs, base_v, [tx, -0.05, zb + 0.03], [thx, 0.37, 0.045]); // aft jamb
                // Vertical center brass mullion bar dividing each wide waterline porthole cleanly
                push_box(verts, idxs, base_v, [side * 2.84, -0.05, zc], [0.035, 0.34, 0.035]);
            } else {
                push_box(verts, idxs, base_v, [wx, -0.45, zc], [0.06, 1.12, hz]);
            }
        }
        // Heavy curved oak structural hull ribs along Port & Starboard lower-deck walls!
        for rib_z in [-3.1_f32, -0.5, 1.2, 2.8, 5.2, 6.6] {
            push_box(verts, idxs, base_v, [side * 2.48, -0.48, rib_z], [0.09, 1.08, 0.08]);
        }
    }
    // Overhead heavy transverse oak ceiling beams inside Floor 0 (`y = +0.51 m`, skipping hatchway!)
    for beam_z in [-3.1_f32, -1.8, 2.6, 4.1, 5.5, 6.8] {
        push_box(verts, idxs, base_v, [0.0, 0.51, beam_z], [2.56, 0.085, 0.09]);
    }

    // =========================================================================
    // 6. STAIRCASE 1 — COMPANIONWAY STAIRS (Floor 1 `y = +0.72` <-> Floor 0 `y = -1.55`)
    //    `x in [-1.45, +0.25]`, `z in [-1.00, +2.00]` (11 wide oak treads + coaming rails!)
    // =========================================================================
    for step in 0..11 {
        let f = (to_f32(step) + 0.5) / 11.0;
        let sz = -1.00 + f * 3.00;
        let sy = companionway_stair_y(sz);
        push_box(verts, idxs, base_v, [-0.60, sy - 0.03, sz], [0.84, 0.038, 0.16]);
    }
    // Diagonal oak stair stringers on left (`x = -1.48`) & right (`x = +0.28`)
    push_tapered_cyl(verts, idxs, base_v, vec3(-1.48, 0.68, -1.05), vec3(-1.48, -1.55, 2.05), 0.075, 0.075, 8);
    push_tapered_cyl(verts, idxs, base_v, vec3(0.28, 0.68, -1.05), vec3(0.28, -1.55, 2.05), 0.075, 0.075, 8);
    // Protective Main-Deck Companionway Coaming & Waist Railings (left, right & aft; FRONT OPEN!)
    push_box(verts, idxs, base_v, [-1.56, 0.88, 0.50], [0.06, 0.18, 1.74]);
    push_box(verts, idxs, base_v, [0.36, 0.88, 0.50], [0.06, 0.18, 1.74]);
    push_box(verts, idxs, base_v, [-0.60, 0.88, 2.22], [1.02, 0.18, 0.06]);
    // Companionway top safety handrails & stanchion posts
    push_box(verts, idxs, base_v, [-1.56, 1.56, 0.50], [0.05, 0.045, 1.74]);
    push_box(verts, idxs, base_v, [0.36, 1.56, 0.50], [0.05, 0.045, 1.74]);
    push_box(verts, idxs, base_v, [-0.60, 1.56, 2.22], [1.02, 0.045, 0.05]);
    for pz in [-1.15_f32, 0.50, 2.20] {
        push_tapered_cyl(verts, idxs, base_v, vec3(-1.56, 0.96, pz), vec3(-1.56, 1.56, pz), 0.04, 0.038, 8);
        push_tapered_cyl(verts, idxs, base_v, vec3(0.36, 0.96, pz), vec3(0.36, 1.56, pz), 0.04, 0.038, 8);
    }

    // =========================================================================
    // 7. STAIRCASE 2 — EXTERIOR AFT BRIDGE STAIRS (Floor 1 `0.72` <-> Floor 2 `1.85`)
    //    `x in [+1.25, +2.55]`, `z in [+1.40, +3.45]` leading into open Bridge Doorway!
    // =========================================================================
    for step in 0..6 {
        let f = (to_f32(step) + 0.5) / 6.0;
        let sz = 1.40 + f * 2.05;
        let sy = bridge_stair_y(sz);
        push_box(verts, idxs, base_v, [1.90, sy - 0.03, sz], [0.64, 0.042, 0.19]);
    }
    // Bridge stair stringers & waist-high timber handrails
    for sx in [1.26_f32, 2.54] {
        push_tapered_cyl(verts, idxs, base_v, vec3(sx, 0.68, 1.38), vec3(sx, 1.84, 3.46), 0.065, 0.065, 8);
        push_tapered_cyl(verts, idxs, base_v, vec3(sx, 1.62, 1.38), vec3(sx, 2.76, 3.46), 0.042, 0.042, 8);
        push_tapered_cyl(verts, idxs, base_v, vec3(sx, 0.72, 1.40), vec3(sx, 1.62, 1.40), 0.042, 0.042, 8);
        push_tapered_cyl(verts, idxs, base_v, vec3(sx, 1.28, 2.42), vec3(sx, 2.18, 2.42), 0.042, 0.042, 8);
        push_tapered_cyl(verts, idxs, base_v, vec3(sx, 1.85, 3.44), vec3(sx, 2.76, 3.44), 0.042, 0.042, 8);
    }

    let tris = (mesh_len(idxs) - base_i) / 3;
    (MeshRange { offsets: uvec4(base_v, base_i, tris, 0) }, to_usize(tris))
}

/// Mesh 1: Walk-In Enclosed Wheelhouse / Bridge (`y = 1.85..4.35 m`, `x = -2.40..2.40`, `z = 3.45..8.20`)
/// with wide open doorway (`x in +1.28..+2.32`), CLEAN open panoramic window cutouts on all 4 sides
/// (filled by Mesh 8 Glass Panes!), dry varnished oak floor, overhanging roof + interior ceiling beams,
/// mahogany helm console, brass binnacle pedestal, navigator's chart table & iron stove flue chimney!
fn build_walk_in_wheelhouse(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) -> (MeshRange, usize) {
    let base_v = mesh_len(verts);
    let base_i = mesh_len(idxs);

    // 1. Subfloor pedestal base bridging Main Deck (`y = 0.65`) up to Bridge Floor (`y = 1.85`)
    push_box(verts, idxs, base_v, [0.0, 1.24, 5.825], [2.42, 0.61, 2.38]);

    // 2. Dry Varnished Oak Wheelhouse Interior Floor (`y = 1.85 m`)
    push_quad(verts, idxs, base_v, [-2.40, 1.85, 3.45], [-2.40, 1.85, 8.20], [2.40, 1.85, 8.20], [2.40, 1.85, 3.45]);

    // 3. Overhanging Storm Roof (`y = 4.35..4.54 m`) + Interior Mahogany Ceiling Beams (`y = 4.28 m`)
    shipyard::sterncastle(verts, idxs, base_v);
    for bz in [4.15_f32, 5.25, 6.35, 7.45] {
        push_box(verts, idxs, base_v, [0.0, 4.27, bz], [2.36, 0.07, 0.08]);
    }

    // 4. FORWARD BULKHEAD (`z = 3.45`):
    //    - Solid lower wall from `x = -2.40 .. +1.28` (`y = 1.85..2.92`), OPEN DOORWAY at `x = +1.28 .. +2.32`!
    //    - Full upper header across entire front (`y = 4.05..4.35`)
    //    - Corner posts + slim mullions framing 3 HUGE forward panoramic glass windows (`x in -2.26..+1.16, y in 2.92..4.05`)!
    push_box(verts, idxs, base_v, [-0.56, 2.385, 3.45], [1.84, 0.535, 0.075]); // lower front wall left of doorway
    push_box(verts, idxs, base_v, [2.36, 3.10, 3.45], [0.08, 1.25, 0.085]);    // right corner post beside doorway
    push_box(verts, idxs, base_v, [0.0, 4.20, 3.45], [2.44, 0.15, 0.08]);      // full front top header
    push_box(verts, idxs, base_v, [1.80, 4.00, 3.45], [0.54, 0.06, 0.085]);    // doorway lintel trim
    // Vertical front window mullions (`x = -2.34, -1.12, +0.02, +1.22`)
    for mx in [-2.34_f32, -1.12, 0.02, 1.22] {
        push_box(verts, idxs, base_v, [mx, 3.485, 3.45], [0.055, 0.57, 0.075]);
    }
    // Front window sill & header molding
    push_box(verts, idxs, base_v, [-0.55, 2.91, 3.45], [1.82, 0.04, 0.11]);
    push_box(verts, idxs, base_v, [-0.55, 4.06, 3.45], [1.82, 0.04, 0.11]);

    // 5. PORT (`x = -2.40`) & STARBOARD (`x = +2.40`) BULKHEADS WITH PANORAMIC GLASS CUTOUTS!
    for side in [-1.0_f32, 1.0] {
        let wx = side * 2.40;
        // Solid lower mahogany wainscot (`y = 1.85..2.92`) & upper header (`y = 4.05..4.35`)
        push_box(verts, idxs, base_v, [wx, 2.385, 5.825], [0.075, 0.535, 2.38]);
        push_box(verts, idxs, base_v, [wx, 4.20, 5.825], [0.075, 0.15, 2.38]);
        // Window sill & top frame lip
        push_box(verts, idxs, base_v, [wx, 2.91, 5.825], [0.11, 0.04, 2.28]);
        push_box(verts, idxs, base_v, [wx, 4.06, 5.825], [0.11, 0.04, 2.28]);
        // Corner posts & 2 slim side window mullions dividing `z = 3.65..7.95` into 3 wide glass panes!
        for mz in [3.55_f32, 5.08, 6.52, 8.08] {
            push_box(verts, idxs, base_v, [wx, 3.485, mz], [0.075, 0.57, 0.055]);
        }
    }

    // 6. REAR WHEELHOUSE BULKHEAD (`z = 8.20`) WITH AFT LOOKOUT GLASS WINDOW (`x in -1.05..1.05, y in 2.95..3.95`)!
    push_box(verts, idxs, base_v, [0.0, 2.40, 8.20], [2.42, 0.55, 0.075]);      // lower aft wall
    push_box(verts, idxs, base_v, [0.0, 4.15, 8.20], [2.42, 0.20, 0.075]);      // upper aft header
    push_box(verts, idxs, base_v, [-1.74, 3.45, 8.20], [0.69, 0.52, 0.075]);    // aft left wall
    push_box(verts, idxs, base_v, [1.74, 3.45, 8.20], [0.69, 0.52, 0.075]);     // aft right wall

    // 7. WHEELHOUSE BRIDGE INTERIOR: MAHOGANY HELM CONSOLE, BRASS BINNACLE & CHART TABLE!
    // Front Helm Console Desk (`x = -1.55..+0.90, z = +3.58..+4.18, y = 1.85..2.84`)
    push_box(verts, idxs, base_v, [-0.32, 2.34, 3.88], [1.22, 0.49, 0.30]);
    push_box(verts, idxs, base_v, [-0.32, 2.86, 3.86], [1.28, 0.04, 0.34]);
    // Brass Binnacle Compass Pedestal & Hood mounted directly ahead of the Helm Wheel (`x = -0.35, z = 3.92`)
    push_tapered_cyl(verts, idxs, base_v, vec3(-0.35, 2.86, 3.92), vec3(-0.35, 3.16, 3.92), 0.145, 0.115, 12);
    push_disc_cap(verts, idxs, base_v, vec3(-0.35, 3.16, 3.92), vec3(0.0, 1.0, 0.0), 0.115, 12);
    // Horizontal brass helm wheel axle shaft projecting aft to the spinning wheel (`z = 4.28`)
    push_tapered_cyl(verts, idxs, base_v, vec3(-0.35, 2.98, 3.92), vec3(-0.35, 2.98, 4.28), 0.052, 0.046, 10);

    // Navigator's Chart Table along Port Wall (`x = -2.30..-1.42, z = 5.65..7.35, y = 1.85..2.78`)
    push_box(verts, idxs, base_v, [-1.86, 2.75, 6.50], [0.44, 0.04, 0.85]);
    push_box(verts, idxs, base_v, [-1.86, 2.30, 5.75], [0.40, 0.44, 0.06]);
    push_box(verts, idxs, base_v, [-1.86, 2.30, 7.25], [0.40, 0.44, 0.06]);
    // Brass Chart Desk Lamp Stand (`(-1.82, 2.78..3.12, 6.35)`)
    push_tapered_cyl(verts, idxs, base_v, vec3(-1.82, 2.78, 6.35), vec3(-1.82, 3.12, 6.35), 0.07, 0.025, 10);
    push_tapered_cyl(verts, idxs, base_v, vec3(-1.82, 3.12, 6.35), vec3(-1.82, 3.22, 6.35), 0.14, 0.05, 10);

    // Iron Cabin Stove Flue Chimney Pipe & Storm Cap on Wheelhouse Roof
    push_tapered_cyl(verts, idxs, base_v, vec3(1.55, 4.50, 7.35), vec3(1.55, 5.55, 7.35), 0.11, 0.095, 10);
    push_tapered_cyl(verts, idxs, base_v, vec3(1.55, 5.60, 7.35), vec3(1.55, 5.76, 7.35), 0.21, 0.04, 10);

    let tris = (mesh_len(idxs) - base_i) / 3;
    (MeshRange { offsets: uvec4(base_v, base_i, tris, 0) }, to_usize(tris))
}

/// Corners of the cut cloth in the vessel's centreplane. The spars share these
/// points with the sail loft so their rake, peak and foot always agree.
#[derive(Clone, Copy)]
struct SailCut {
    tack: Vec3,
    clew: Vec3,
    throat: Vec3,
    peak: Vec3,
}

fn mast_axis(step_z: f32, height: f32) -> Vec3 {
    vec3(0.0, height, step_z + 0.047 * (height - 0.7))
}

fn gaff_cut(step_z: f32, foot: f32, throat: f32, chord: f32) -> SailCut {
    let tack = mast_axis(step_z, foot) + vec3(0.0, 0.0, 0.18);
    let throat = mast_axis(step_z, throat) + vec3(0.0, 0.0, 0.15);
    SailCut {
        tack,
        clew: tack + vec3(0.0, 0.36, chord),
        throat,
        peak: throat + vec3(0.0, chord * 0.52, chord * 0.79),
    }
}

fn square_sails() -> [SailCut; 2] {
    let cut = |foot: f32, head: f32, foot_width: f32, head_width: f32| {
        let edge = |height, x| mast_axis(-3.5, height) + vec3(x, 0.0, -0.29);
        SailCut {
            tack: edge(foot, -foot_width),
            clew: edge(foot, foot_width),
            throat: edge(head, -head_width),
            peak: edge(head, head_width),
        }
    };
    [cut(5.10, 9.30, 4.68, 4.32), cut(9.90, 13.40, 3.64, 2.98)]
}

fn mainsail_cut() -> SailCut {
    gaff_cut(2.72, 6.35, 12.05, 5.95)
}

fn jib_cut() -> SailCut {
    let head = mast_axis(-3.5, 13.55);
    SailCut {
        tack: vec3(0.0, 3.30, -14.00),
        clew: vec3(0.0, 5.30, -4.18),
        throat: head,
        peak: head + vec3(0.0, -0.035, 0.065),
    }
}

/// Raked spruce spars, mast hoops, shroud ladders and peak lifts.
fn build_brigantine_rig(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) -> (MeshRange, usize) {
    let base_v = mesh_len(verts);
    let base_i = mesh_len(idxs);
    let mut spar = |a, b, r1, r2, sides| push_tapered_cyl(verts, idxs, base_v, a, b, r1, r2, sides);
    for (step, height) in [(-3.50, 14.75), (2.72, 16.20)] {
        let heel = mast_axis(step, main_deck_y_cpu(step) - 0.05);
        let truck = mast_axis(step, height);
        let hounds = mast_axis(step, height * 0.83);
        spar(heel, hounds, 0.31, 0.185, 16);
        spar(hounds, truck, 0.185, 0.072, 12);
        spar(heel, heel + vec3(0.0, 0.24, 0.0), 0.34, 0.28, 20);
        for hoop in 0..8 {
            let y = 2.6 + to_f32(hoop) * 1.18;
            let radius = 0.36 - 0.115 * (y / hounds.y);
            spar(mast_axis(step, y), mast_axis(step, y + 0.105), radius, radius, 14);
        }
        for side in [-1.0_f32, 1.0] {
            let anchor = |offset: f32| {
                let z = step + offset;
                vec3(side * (hull_half_beam_cpu(z) - 0.18), bulwark_top_cpu(z) - 0.10, z)
            };
            let eye = hounds + vec3(side * 0.12, 0.0, 0.0);
            for offset in [-0.55, 0.15, 0.85] {
                let foot = anchor(offset);
                let deadeye = foot + (eye - foot) * 0.055;
                let swivel = deadeye - (eye - foot) * 0.022;
                spar(foot, swivel, 0.065, 0.055, 8);
                spar(swivel, deadeye, 0.14, 0.115, 8);
                spar(deadeye, eye, 0.040, 0.031, 6);
            }
            for rung in 1..19 {
                let t = to_f32(rung) / 23.0;
                let end = |offset| anchor(offset) + (eye - anchor(offset)) * t;
                spar(end(-0.55), end(0.85), 0.023, 0.021, 5);
            }
        }
    }
    let main = mainsail_cut();
    for (root, tip, radius) in [(main.tack, main.clew, 0.155), (main.throat, main.peak, 0.14)] {
        let sling = root + (tip - root) * 0.38;
        spar(root, sling, radius, radius * 1.10, 14);
        spar(sling, tip, radius * 1.10, radius * 0.56, 14);
    }
    spar(mast_axis(2.72, 16.0), main.peak, 0.033, 0.028, 6);
    spar(mast_axis(2.72, 14.5), main.throat, 0.031, 0.030, 6);
    for (level, square) in square_sails().into_iter().enumerate() {
        let middle = (square.throat + square.peak) * 0.5;
        for (side, corner, clew) in [(-1.0, square.throat, square.tack), (1.0, square.peak, square.clew)] {
            let end = corner + vec3(side * 0.36, 0.0, 0.0);
            let quarter = middle + (end - middle) * 0.64;
            spar(middle, quarter, 0.19, 0.15, 14);
            spar(quarter, end, 0.15, 0.075, 12);
            spar(end, mast_axis(-3.5, square.peak.y + 1.15), 0.032, 0.030, 6);
            let block = end + vec3(0.0, -0.29, 0.07);
            spar(end, block, 0.057, 0.10, 10);
            let landing = if level == 0 {
                vec3(side * (hull_half_beam_cpu(-2.05) - 0.18), bulwark_top_cpu(-2.05), -2.05)
            } else {
                square_sails()[0].peak * vec3(side, 1.0, 1.0)
            };
            spar(clew, landing, 0.032, 0.032, 6);
            spar(block, mast_axis(2.72, square.peak.y - 1.80), 0.026, 0.021, 6);
        }
    }
    let jib = jib_cut();
    spar(jib.tack, jib.throat, 0.027, 0.019, 8);
    spar(mast_axis(-3.5, 13.6), mast_axis(2.72, 15.8), 0.019, 0.018, 6);
    for side in [-1.0_f32, 1.0] {
        spar(mast_axis(2.72, 15.7), vec3(side * (hull_half_beam_cpu(8.35) - 0.2), bulwark_top_cpu(8.35), 8.35), 0.021, 0.024, 6);
    }
    // Lantern davit shares the suspension point with the independently swinging lantern.
    let hook = vec3(0.84, 4.15, -3.20);
    spar(mast_axis(-3.50, 4.15), hook, 0.049, 0.034, 10);
    spar(mast_axis(-3.50, 3.60), hook, 0.033, 0.027, 8);

    let tris = (mesh_len(idxs) - base_i) / 3;
    (MeshRange { offsets: uvec4(base_v, base_i, tris, 0) }, to_usize(tris))
}

impl SailCut {
    /// A loft of asymmetric airfoil sections with draft forward, a lapped
    /// broadseam in each cloth, and progressively flatter sections at the head.
    fn surface(self, u: f32, v: f32) -> Vec3 {
        let luff = self.tack + (self.throat - self.tack) * v;
        let leech = self.clew + (self.peak - self.clew) * v;
        let chord = leech - luff;
        if chord.x > 0.0 {
            // The broad-footed course and topsail belly forward. Scallops turn
            // back up toward their reef points while the clews stay sheeted.
            let arch = (PI * u).sin();
            let foot = (1.0 - v).powi(3);
            let scallop = (4.0 * PI * u).sin().powi(2);
            let flutes = (9.0 * PI * u).sin().powi(2);
            let belly = chord.x * arch * (0.034 * (1.0 - v) + 0.145 * (PI * v).sin());
            let patchwork = 0.065 * flutes * arch * (PI * v).sin();
            return luff + chord * u + vec3(0.0, foot * (arch * 0.65 + scallop * 0.34), -belly - patchwork);
        }
        let draft = 4.0 * u * (1.0 - u) * (1.22 - 0.50 * u);
        let seam = (PI * 9.0 * v).sin().powi(2);
        let belly = chord.z * draft * (0.105 + 0.008 * seam) * (PI * v).sin() * (1.0 - 0.22 * v);
        let hollow = 0.085 * chord.z * u.powi(3) * (PI * v).sin();
        luff + chord * u + vec3(belly, 0.0, -hollow)
    }
}

/// Square forecourse, topsail, gaff mainsail and jib.
fn build_brigantine_canvas(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) -> (MeshRange, usize) {
    let base_v = mesh_len(verts);
    let base_i = mesh_len(idxs);
    const CHORD: u32 = 36;
    const SPAN: u32 = 36;
    for cut in square_sails().into_iter().chain([mainsail_cut(), jib_cut()]) {
        let start = mesh_len(verts) - base_v;
        for row in 0..=SPAN {
            let v = to_f32(row) / to_f32(SPAN);
            for col in 0..=CHORD {
                let u = to_f32(col) / to_f32(CHORD);
                let p = cut.surface(u, v);
                let du = cut.surface((u + 0.001).min(1.0), v) - cut.surface((u - 0.001).max(0.0), v);
                let dv = cut.surface(u, (v + 0.001).min(1.0)) - cut.surface(u, (v - 0.001).max(0.0));
                // make_vertex checks the length before normalizing.
                let n = cross(dv, du);
                verts.push(make_vertex([p.x, p.y, p.z], [n.x, n.y, n.z]));
                if row < SPAN && col < CHORD {
                    let a = start + row * (CHORD + 1) + col;
                    let b = a + CHORD + 1;
                    idxs.extend_from_slice(&[a, b, a + 1, a + 1, b, b + 1]);
                }
            }
        }
        // Swept foot ropes make the scalloped lower silhouette visible edge-on.
        for column in 0..CHORD {
            let a = cut.surface(to_f32(column) / to_f32(CHORD), 0.0);
            let b = cut.surface(to_f32(column + 1) / to_f32(CHORD), 0.0);
            push_tapered_cyl(verts, idxs, base_v, a, b, 0.035, 0.035, 7);
        }
        for row in 0..SPAN {
            let a = cut.surface(1.0, to_f32(row) / to_f32(SPAN));
            let b = cut.surface(1.0, to_f32(row + 1) / to_f32(SPAN));
            push_tapered_cyl(verts, idxs, base_v, a, b, 0.018, 0.018, 6);
        }
    }
    let tris = (mesh_len(idxs) - base_i) / 3;
    (MeshRange { offsets: uvec4(base_v, base_i, tris, 0) }, to_usize(tris))
}

/// Mesh 4: Detailed 8-Spoke Brass & Mahogany Helm Wheel (mounted inside the Wheelhouse Bridge!).
fn build_helm_wheel(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) -> (MeshRange, usize) {
    let base_v = mesh_len(verts);
    let base_i = mesh_len(idxs);

    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, 0.0, -0.09), vec3(0.0, 0.0, 0.09), 0.125, 0.115, 14);
    push_disc_cap(verts, idxs, base_v, vec3(0.0, 0.0, 0.09), vec3(0.0, 0.0, 1.0), 0.115, 14);
    push_disc_cap(verts, idxs, base_v, vec3(0.0, 0.0, -0.09), vec3(0.0, 0.0, -1.0), 0.125, 14);

    let segs: u32 = 24;
    for k in 0..segs {
        let a0 = TAU * to_f32(k) / to_f32(segs);
        let a1 = TAU * to_f32(k + 1) / to_f32(segs);
        push_tapered_cyl(verts, idxs, base_v, vec3(a0.cos() * 0.48, a0.sin() * 0.48, 0.0), vec3(a1.cos() * 0.48, a1.sin() * 0.48, 0.0), 0.038, 0.038, 8);
        push_tapered_cyl(verts, idxs, base_v, vec3(a0.cos() * 0.39, a0.sin() * 0.39, 0.0), vec3(a1.cos() * 0.39, a1.sin() * 0.39, 0.0), 0.016, 0.016, 6);
    }
    for s in 0..8 {
        let a = TAU * to_f32(s) / 8.0;
        let dir = vec3(a.cos(), a.sin(), 0.0);
        push_tapered_cyl(verts, idxs, base_v, dir * 0.10, dir * 0.65, 0.022, 0.028, 8);
        push_tapered_cyl(verts, idxs, base_v, dir * 0.65, dir * 0.72, 0.028, 0.014, 8);
    }

    let tris = (mesh_len(idxs) - base_i) / 3;
    (MeshRange { offsets: uvec4(base_v, base_i, tris, 0) }, to_usize(tris))
}

/// Mesh 5: Ornate Hanging Brass Storm Lantern Cage (origin = suspension hook, hangs `-Y`).
fn build_brass_lantern_cage(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) -> (MeshRange, usize) {
    let base_v = mesh_len(verts);
    let base_i = mesh_len(idxs);

    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, 0.0, 0.0), vec3(0.0, -0.14, 0.0), 0.018, 0.018, 8);
    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, -0.13, 0.0), vec3(0.0, -0.22, 0.0), 0.055, 0.165, 12);
    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, -0.22, 0.0), vec3(0.0, -0.26, 0.0), 0.195, 0.145, 12);
    push_disc_cap(verts, idxs, base_v, vec3(0.0, -0.13, 0.0), vec3(0.0, 1.0, 0.0), 0.055, 10);

    for k in 0..4 {
        let a = to_f32(k) * (PI * 0.5) + PI * 0.25;
        let dx = a.cos();
        let dz = a.sin();
        push_tapered_cyl(verts, idxs, base_v, vec3(dx * 0.135, -0.25, dz * 0.135), vec3(dx * 0.155, -0.40, dz * 0.155), 0.013, 0.013, 6);
        push_tapered_cyl(verts, idxs, base_v, vec3(dx * 0.155, -0.40, dz * 0.155), vec3(dx * 0.135, -0.55, dz * 0.135), 0.013, 0.013, 6);
    }

    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, -0.54, 0.0), vec3(0.0, -0.64, 0.0), 0.145, 0.165, 12);
    push_disc_cap(verts, idxs, base_v, vec3(0.0, -0.64, 0.0), vec3(0.0, -1.0, 0.0), 0.165, 12);

    let tris = (mesh_len(idxs) - base_i) / 3;
    (MeshRange { offsets: uvec4(base_v, base_i, tris, 0) }, to_usize(tris))
}

/// Mesh 6: Exterior Deck Props (Anchor Capstan, Cargo Crates, Barrels, Rope Coils, Bollards)
/// + Dry Lower-Deck Captain's Quarters Furniture (Captain's Oak Table, Bench, Bunk & Barrels)!
fn build_deck_and_quarters_props(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) -> (MeshRange, usize) {
    let base_v = mesh_len(verts);
    let base_i = mesh_len(idxs);

    // 1. Iron Anchor Capstan on the raised forecastle (`z = -7.20`)
    let cap_y = main_deck_y_cpu(-7.20);
    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, cap_y, -7.20), vec3(0.0, cap_y + 0.14, -7.20), 0.50, 0.42, 14);
    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, cap_y + 0.14, -7.20), vec3(0.0, cap_y + 0.72, -7.20), 0.34, 0.28, 14);
    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, cap_y + 0.72, -7.20), vec3(0.0, cap_y + 0.96, -7.20), 0.40, 0.38, 14);
    push_disc_cap(verts, idxs, base_v, vec3(0.0, cap_y + 0.96, -7.20), vec3(0.0, 1.0, 0.0), 0.38, 14);
    push_tapered_cyl(verts, idxs, base_v, vec3(-0.76, cap_y + 0.85, -7.20), vec3(0.76, cap_y + 0.85, -7.20), 0.044, 0.044, 8);
    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, cap_y + 0.85, -7.96), vec3(0.0, cap_y + 0.85, -6.44), 0.044, 0.044, 8);

    // 2. Exterior Cargo Crates along Port Waist Bulwark
    let cr_y = main_deck_y_cpu(-3.90);
    push_box(verts, idxs, base_v, [-2.48, cr_y + 0.42, -3.90], [0.42, 0.42, 0.46]);
    push_box(verts, idxs, base_v, [-2.42, cr_y + 1.10, -3.82], [0.30, 0.28, 0.32]);
    push_box(verts, idxs, base_v, [-2.60, 0.72 + 0.38, 1.45], [0.40, 0.38, 0.48]);

    // 3. Exterior Iron-Bound Provision Barrels along Starboard Waist
    for [bx, bz] in [[2.58_f32, -2.85], [2.62, -1.95]] {
        let by = main_deck_y_cpu(bz);
        push_tapered_cyl(verts, idxs, base_v, vec3(bx, by, bz), vec3(bx, by + 0.44, bz), 0.30, 0.36, 12);
        push_tapered_cyl(verts, idxs, base_v, vec3(bx, by + 0.44, bz), vec3(bx, by + 0.88, bz), 0.36, 0.30, 12);
        push_disc_cap(verts, idxs, base_v, vec3(bx, by + 0.88, bz), vec3(0.0, 1.0, 0.0), 0.30, 12);
    }

    // 4. Exterior Coiled Hemp Rope Drums & Twin Iron Mooring Bollards
    for [rx, rz] in [[1.25_f32, -3.20], [-1.35, -4.60]] {
        let ry = main_deck_y_cpu(rz);
        push_tapered_cyl(verts, idxs, base_v, vec3(rx, ry, rz), vec3(rx, ry + 0.24, rz), 0.34, 0.30, 12);
        push_disc_cap(verts, idxs, base_v, vec3(rx, ry + 0.24, rz), vec3(0.0, 1.0, 0.0), 0.30, 12);
    }
    for &bz in &[-5.0_f32, 0.2, 4.8] {
        let wb = hull_half_beam_cpu(bz) - 0.38;
        for side in [-1.0_f32, 1.0] {
            let bx = side * wb;
            let by = main_deck_y_cpu(bz);
            push_box(verts, idxs, base_v, [bx, by + 0.06, bz], [0.14, 0.06, 0.28]);
            push_tapered_cyl(verts, idxs, base_v, vec3(bx, by + 0.10, bz - 0.13), vec3(bx, by + 0.44, bz - 0.13), 0.082, 0.092, 10);
            push_tapered_cyl(verts, idxs, base_v, vec3(bx, by + 0.10, bz + 0.13), vec3(bx, by + 0.44, bz + 0.13), 0.082, 0.092, 10);
            push_disc_cap(verts, idxs, base_v, vec3(bx, by + 0.44, bz - 0.13), vec3(0.0, 1.0, 0.0), 0.092, 10);
            push_disc_cap(verts, idxs, base_v, vec3(bx, by + 0.44, bz + 0.13), vec3(0.0, 1.0, 0.0), 0.092, 10);
        }
    }

    // 5. FLOOR 0 LOWER-DECK CAPTAIN'S QUARTERS FURNITURE (`y = -1.55 m` floor!)
    // Heavy Oak Captain's Table right beside the Aft Starboard Waterline Porthole (`x = +1.55, z = +4.20`)
    push_box(verts, idxs, base_v, [1.58, -0.76, 4.20], [0.58, 0.045, 0.56]);
    for dx in [-0.46_f32, 0.46] {
        for dz in [-0.44_f32, 0.44] {
            push_box(verts, idxs, base_v, [1.58 + dx, -1.16, 4.20 + dz], [0.05, 0.39, 0.05]);
        }
    }
    // Wooden Captain's Bench facing the table & porthole
    push_box(verts, idxs, base_v, [0.76, -1.08, 4.20], [0.20, 0.04, 0.52]);
    push_box(verts, idxs, base_v, [0.76, -1.32, 3.82], [0.18, 0.22, 0.04]);
    push_box(verts, idxs, base_v, [0.76, -1.32, 4.58], [0.18, 0.22, 0.04]);

    quarters::furnish(verts, idxs, base_v);

    let tris = (mesh_len(idxs) - base_i) / 3;
    (MeshRange { offsets: uvec4(base_v, base_i, tris, 0) }, to_usize(tris))
}

/// Mesh 7: Smooth UV Sphere for incandescent lantern bulbs, chart lamp & glowing bridge gauges!
fn build_uv_sphere(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) -> (MeshRange, usize) {
    let (segs, rings) = (18_u32, 10_u32);
    let base_v = mesh_len(verts);
    let base_i = mesh_len(idxs);
    for r in 0..=rings {
        let phi = to_f32(r) / to_f32(rings) * PI;
        let sp = phi.sin();
        let cp = phi.cos();
        for s in 0..=segs {
            let th = to_f32(s) / to_f32(segs) * TAU;
            let nx = sp * th.cos();
            let ny = cp;
            let nz = sp * th.sin();
            verts.push(make_vertex([nx, ny, nz], [nx, ny, nz]));
        }
    }
    let stride = segs + 1;
    for r in 0..rings {
        for s in 0..segs {
            let a = r * stride + s;
            idxs.extend_from_slice(&[a, a + stride, a + 1, a + 1, a + stride, a + stride + 1]);
        }
    }
    let tris = (mesh_len(idxs) - base_i) / 3;
    (MeshRange { offsets: uvec4(base_v, base_i, tris, 0) }, to_usize(tris))
}

/// Mesh 8: REAL HARDWARE-RT WET REFRACTIVE & REFLECTIVE GLASS PANES (`mat_kind == 8`, mask `0x02`)!
/// Fills EVERY open cutout in the Wheelhouse Bridge (Forward, Port, Starboard & Rear panoramic
/// windows) and all 4 Lower-Deck Waterline Portholes with ZERO opaque geometry behind them!
fn build_ship_glass_panes(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) -> (MeshRange, usize) {
    let base_v = mesh_len(verts);
    let base_i = mesh_len(idxs);

    // 1. Wheelhouse Forward Panoramic Glass Panes (`z = +3.45`, `y = 2.92..4.05`)
    for (xa, xb) in [(-2.28_f32, -1.17), (-1.07, -0.03), (0.07, 1.17)] {
        push_quad(verts, idxs, base_v, [xa, 2.92, 3.45], [xb, 2.92, 3.45], [xb, 4.05, 3.45], [xa, 4.05, 3.45]);
    }
    // 2. Wheelhouse Port (`x = -2.40`) & Starboard (`x = +2.40`) Panoramic Glass Panes (`y = 2.92..4.05`)
    for side in [-1.0_f32, 1.0] {
        let gx = side * 2.40;
        for (za, zb) in [(3.60_f32, 5.03), (5.13, 6.47), (6.57, 8.03)] {
            push_quad(verts, idxs, base_v, [gx, 2.92, za], [gx, 2.92, zb], [gx, 4.05, zb], [gx, 4.05, za]);
        }
    }
    // 3. Wheelhouse Rear Lookout Glass Pane (`z = +8.20`, `x = -1.06..+1.06`, `y = 2.95..3.95`)
    push_quad(verts, idxs, base_v, [-1.06, 2.95, 8.20], [1.06, 2.95, 8.20], [1.06, 3.95, 8.20], [-1.06, 3.95, 8.20]);

    // 4. 4 Large Lower-Deck Waterline Porthole Glass Panes (`|x| = 2.84`, `y = -0.38..+0.28`)!
    for side in [-1.0_f32, 1.0] {
        let px = side * 2.84;
        for (za, zb) in [(-2.15_f32, -1.05), (3.65, 4.75)] {
            push_quad(verts, idxs, base_v, [px, -0.38, za], [px, -0.38, zb], [px, 0.28, zb], [px, 0.28, za]);
        }
    }

    let tris = (mesh_len(idxs) - base_i) / 3;
    (MeshRange { offsets: uvec4(base_v, base_i, tris, 0) }, to_usize(tris))
}

// =============================================================================
// 8. 4-Point Buoyancy, Pendulum Lanterns, Multi-Floor Player Physics & Lightning
// =============================================================================

struct BuoyancyTarget {
    y: f32,
    pitch: f32,
    roll: f32,
}

fn buoyancy_from_heights(h_mid: f32, h_bow: f32, h_stern: f32, h_stbd: f32, h_port: f32) -> BuoyancyTarget {
    let half_len = 7.8_f32;
    let half_beam = 3.1_f32;
    let weighted_h = h_mid * 0.36 + (h_bow + h_stern + h_stbd + h_port) * 0.16;
    // Realistic maritime freeboard: Main Weather Deck (+0.72 m) rides ~1.06 m above calm waves,
    // while Floor 0 waterline portholes (-0.38..+0.28 m) sit right at the churning waterline!
    let y = weighted_h + 0.34;
    let pitch = ((h_bow - h_stern) / (2.0 * half_len)).atan() * 0.80;
    let roll = ((h_port - h_stbd) / (2.0 * half_beam)).atan() * 0.74;
    BuoyancyTarget {
        y,
        pitch: pitch.clamp(-0.26, 0.26),
        roll: roll.clamp(-0.30, 0.30),
    }
}

fn eval_storm_buoyancy(ship_xz: Vec2, yaw: f32, time: f32) -> BuoyancyTarget {
    let fwd = vec2(yaw.sin(), -yaw.cos());
    let right = vec2(yaw.cos(), yaw.sin());
    let half_len = 7.8_f32;
    let half_beam = 3.1_f32;

    let p_mid = ship_xz;
    let p_bow = ship_xz + fwd * half_len;
    let p_stern = ship_xz - fwd * half_len;
    let p_stbd = ship_xz + right * half_beam;
    let p_port = ship_xz - right * half_beam;

    let h_mid = storm_ocean(vec3(p_mid.x, p_mid.y, time));
    let h_bow = storm_ocean(vec3(p_bow.x, p_bow.y, time));
    let h_stern = storm_ocean(vec3(p_stern.x, p_stern.y, time));
    let h_stbd = storm_ocean(vec3(p_stbd.x, p_stbd.y, time));
    let h_port = storm_ocean(vec3(p_port.x, p_port.y, time));

    buoyancy_from_heights(h_mid, h_bow, h_stern, h_stbd, h_port)
}

struct LanternPendulum {
    anchor_local: Vec3,
    ax: f32,
    az: f32,
    vx: f32,
    vz: f32,
    length: f32,
    phase: f32,
}

impl LanternPendulum {
    fn new(anchor_local: Vec3, length: f32, phase: f32) -> Self {
        Self { anchor_local, ax: 0.0, az: 0.0, vx: 0.0, vz: 0.0, length, phase }
    }

    fn step(&mut self, dt: f32, ship_roll: f32, ship_pitch: f32, roll_acc: f32, gust: f32, time: f32) {
        let g_over_l = 9.81 / self.length;
        let wind_x = gust * (0.36 + 0.26 * (time * 3.1 + self.phase).sin());
        let wind_z = gust * (0.20 + 0.16 * (time * 2.5 + self.phase * 1.4).cos());
        let acc_x = -g_over_l * (self.ax - ship_pitch) - 2.35 * self.vx + wind_z;
        let acc_z = -g_over_l * (self.az - ship_roll) - 2.25 * self.vz - roll_acc * 1.75 + wind_x;
        self.vx += acc_x * dt;
        self.vz += acc_z * dt;
        self.ax = (self.ax + self.vx * dt).clamp(-0.58, 0.58);
        self.az = (self.az + self.vz * dt).clamp(-0.64, 0.64);
    }

    fn world_pose(&self, ship_pos: Vec3, ship_q: Vec4) -> (Vec3, Vec4, Vec3) {
        let anchor_w = ship_pos + quat_rotate(ship_q, self.anchor_local);
        let q_swing = normalize(quat_mul(
            quat_axis_angle(vec3(1.0, 0.0, 0.0), -self.ax),
            quat_axis_angle(vec3(0.0, 0.0, 1.0), self.az),
        ));
        let q_w = normalize(quat_mul(ship_q, q_swing));
        let bulb_w = anchor_w + quat_rotate(q_w, vec3(0.0, -0.40, 0.0));
        (anchor_w, q_w, bulb_w)
    }
}

/// Pushes a 2D point out of an axis-aligned rectangle `[x0..x1, z0..z1]`.
fn push_out_rect(mut p: Vec2, x0: f32, x1: f32, z0: f32, z1: f32) -> Vec2 {
    if p.x > x0 && p.x < x1 && p.y > z0 && p.y < z1 {
        let dl = p.x - x0;
        let dr = x1 - p.x;
        let df = p.y - z0;
        let db = z1 - p.y;
        let m = dl.min(dr).min(df).min(db);
        if m == dl {
            p.x = x0;
        } else if m == dr {
            p.x = x1;
        } else if m == df {
            p.y = z0;
        } else {
            p.y = z1;
        }
    }
    p
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum WalkSurface {
    LowerDeck,
    WeatherDeck,
    Quarterdeck,
    Companionway,
    QuarterdeckStairs,
}

struct ShipWalker {
    pos: Vec2,     // ship-local (x, z)
    vel: Vec2,
    floor_y: f32,
    surface: WalkSurface,
}

impl ShipWalker {
    fn new() -> Self {
        // Start on the open Main Weather Deck facing the foredeck, mast & stairs!
        Self {
            pos: vec2(0.75, 0.65),
            vel: vec2(0.0, 0.0),
            floor_y: shipyard::deck_height(0.75, 0.65),
            surface: WalkSurface::WeatherDeck,
        }
    }

    fn is_indoors(&self) -> bool {
        matches!(self.surface, WalkSurface::Quarterdeck | WalkSurface::LowerDeck)
            || (self.surface == WalkSurface::Companionway && self.floor_y < 0.05)
    }

    fn step(&mut self, dt: f32, target_vel: Vec2) {
        self.vel += (target_vel - self.vel) * (dt * 9.8).min(1.0);
        let mut p = self.pos + self.vel * dt;
        let target_y: f32;

        // Change walking surfaces only across an open landing. The side and back
        // of a stair can overlap another deck in plan without sharing its height.
        let crosses_forward = |z: f32| self.pos.y >= z && p.y < z;
        let crosses_aft = |z: f32| self.pos.y <= z && p.y > z;
        let in_hatch = (-1.24..=0.04).contains(&p.x);
        let in_door = (1.55..=2.04).contains(&p.x);
        self.surface = match self.surface {
            WalkSurface::WeatherDeck if in_hatch && crosses_aft(-1.32) => WalkSurface::Companionway,
            WalkSurface::LowerDeck if in_hatch && crosses_forward(2.24) => WalkSurface::Companionway,
            WalkSurface::WeatherDeck if in_door && crosses_aft(1.16) => WalkSurface::QuarterdeckStairs,
            WalkSurface::Quarterdeck if in_door && crosses_forward(3.64) => WalkSurface::QuarterdeckStairs,
            WalkSurface::Companionway if crosses_forward(-1.32) => WalkSurface::WeatherDeck,
            WalkSurface::Companionway if crosses_aft(2.24) => WalkSurface::LowerDeck,
            WalkSurface::QuarterdeckStairs if crosses_forward(1.16) => WalkSurface::WeatherDeck,
            WalkSurface::QuarterdeckStairs if crosses_aft(3.64) => WalkSurface::Quarterdeck,
            WalkSurface::LowerDeck
            | WalkSurface::WeatherDeck
            | WalkSurface::Quarterdeck
            | WalkSurface::Companionway
            | WalkSurface::QuarterdeckStairs => self.surface,
        };

        if self.surface == WalkSurface::Companionway {
            p.x = p.x.clamp(-1.24, 0.04);
            target_y = companionway_stair_y(p.y);
        } else if self.surface == WalkSurface::QuarterdeckStairs {
            p.x = p.x.clamp(1.55, 2.04);
            target_y = bridge_stair_y(p.y);
        } else if self.surface == WalkSurface::Quarterdeck {
            // FLOOR 2 — ENCLOSED WHEELHOUSE BRIDGE (`x in -2.06..2.06, z in 3.80..7.82`)
            let z_lo = if in_door { 3.64 } else { 3.80 };
            p.x = p.x.clamp(-2.06, 2.06);
            p.y = p.y.clamp(z_lo, 7.82);
            // Helm console & Navigator's chart table collision
            p = push_out_rect(p, -1.72, 1.06, 3.40, 4.52);
            p = push_out_rect(p, -2.42, -1.16, 5.42, 7.58);
            p.x = p.x.clamp(-2.06, 2.06);
            p.y = p.y.clamp(z_lo, 7.82);

            target_y = 1.85;
        } else if self.surface == WalkSurface::LowerDeck {
            // FLOOR 0 — LOWER-DECK CAPTAIN'S QUARTERS (`x in -2.24..2.24, z in -3.45..7.22`)
            p.x = p.x.clamp(-2.24, 2.24);
            p.y = p.y.clamp(-3.45, 7.22);

            p = push_out_rect(p, -1.78, 0.58, -1.28, 2.24);
            // Lower-Deck Furniture: Captain's Table & Bench, Captain's Bunk, Forward Chest/Barrels
            p = push_out_rect(p, 0.56, 2.50, 3.45, 4.95);
            p = push_out_rect(p, -2.55, -1.34, 4.98, 7.45);
            p = push_out_rect(p, -2.55, -1.25, -3.80, -2.55);
            p = push_out_rect(p, 1.48, 2.55, -3.80, -1.95);
            p = push_out_rect(p, 1.28, 2.71, 5.31, 7.69);
            p.x = p.x.clamp(-2.24, 2.24);
            p.y = p.y.clamp(-3.45, 7.22);
            target_y = -1.55;
        } else {
            // Open Main Weather Deck & Forecastle (`z in -9.20..+3.12`)
            p.y = p.y.clamp(-9.20, 3.12);
            let max_x = (hull_half_beam_cpu(p.y) - 0.56).max(0.32);
            p.x = p.x.clamp(-max_x, max_x);

            p = push_out_rect(p, -1.78, 0.58, -1.32, 2.48);
            p = push_out_rect(p, 1.02, 2.78, 1.16, 3.70);

            let obstacles: [(f32, f32, f32); 7] = [
                (0.0, -3.50, 0.60),   // Foremast
                (0.0, 2.72, 0.60),    // Mainmast
                (0.0, -7.20, 0.80),   // Iron Anchor Capstan
                (-2.48, -3.90, 0.74), // Port fore crates
                (-2.60, 1.45, 0.72),  // Port aft crate
                (2.58, -2.85, 0.66),  // Starboard barrel 1
                (2.62, -1.95, 0.66),  // Starboard barrel 2
            ];
            for (ox, oz, rad) in obstacles {
                let d = vec2(p.x - ox, p.y - oz);
                let len = length(d);
                if len < rad {
                    let dir = if len > 0.001 { d / len } else { vec2(1.0, 0.0) };
                    p = vec2(ox, oz) + dir * rad;
                }
            }
            p.y = p.y.clamp(-9.20, 3.12);
            let max_x2 = (hull_half_beam_cpu(p.y) - 0.56).max(0.32);
            p.x = p.x.clamp(-max_x2, max_x2);
            target_y = shipyard::deck_height(p.x, p.y);
        }

        self.pos = p;
        self.floor_y += (target_y - self.floor_y) * (dt * 18.0).min(1.0);
    }
}

struct StormLightning {
    countdown: f32,
    flash_age: f32,
    active: bool,
    dir: Vec3,
    rng_state: u32,
}

impl StormLightning {
    fn new() -> Self {
        Self {
            countdown: 3.0,
            flash_age: 0.0,
            active: false,
            dir: normalize(vec3(-0.52, 0.36, -0.77)),
            rng_state: 0x9E37_79B9,
        }
    }

    fn next_rand(&mut self) -> f32 {
        let mut x = self.rng_state;
        x ^= x << 13;
        x ^= x >> 17;
        x ^= x << 5;
        self.rng_state = x;
        to_f32(x & 0x00FF_FFFF) / 16_777_216.0
    }

    fn update(&mut self, dt: f32) -> (Vec3, f32) {
        if !self.active {
            self.countdown -= dt;
            if self.countdown <= 0.0 {
                self.active = true;
                self.flash_age = 0.0;
                let az = (self.next_rand() - 0.5) * 2.45;
                let el = 0.28 + self.next_rand() * 0.22;
                let (sa, ca) = az.sin_cos();
                let (se, ce) = el.sin_cos();
                self.dir = normalize(vec3(sa * ce, se, -ca * ce));
            }
            return (self.dir, 0.0);
        }

        self.flash_age += dt;
        let a = self.flash_age;
        let intensity = if a < 0.045 {
            (a / 0.045) * 3.8
        } else if a < 0.135 {
            let u = (a - 0.045) / 0.090;
            3.8 * (-u * 2.1).exp() + 0.35
        } else if a < 0.205 {
            let u = (a - 0.135) / 0.070;
            0.85 + 3.65 * (u * PI).sin().max(0.0)
        } else if a < 0.88 {
            let u = (a - 0.205) / 0.675;
            1.65 * (-u * 4.4).exp()
        } else {
            self.active = false;
            self.countdown = 6.0 + self.next_rand() * 4.6;
            0.0
        };
        (self.dir, intensity)
    }
}

fn alloc_hdr_texture(metal: &MetalDevice, w: u32, h: u32) -> Result<TypedTex2d<Rgba16F>, String> {
    metal
        .new_typed_texture_2d::<Rgba16F>(w, h)
        .map_err(|e| format!("hdr_tex alloc ({w}x{h}) failed: {e}"))
}

// =============================================================================
// 9. Main 90-120 Hz 4-Pass GPU IFFT Ocean + Multi-Floor Hardware-RT Glass Loop
// =============================================================================

const MAX_INSTANCES: usize = 24;

fn run() -> Result<(), String> {
    let mut smoke_frames: u64 = 0;
    let mut capture_path: Option<String> = None;
    let mut capture_frame = None;
    let mut capture_w = None;
    let mut capture_h = None;
    let mut cam_preset = None;
    let mut lightning_override: Option<f32> = None;
    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        let mut value = || {
            args.next()
                .filter(|v| !v.is_empty() && !v.starts_with("--"))
                .ok_or_else(|| format!("missing value for {arg}"))
        };
        match arg.as_str() {
            "--smoke-frames" => {
                let v = value()?;
                smoke_frames = v.parse::<u64>().map_err(|e| format!("invalid {arg} {v}: {e}"))?;
                if smoke_frames == 0 {
                    return Err("--smoke-frames must be positive".into());
                }
            }
            "--capture" => capture_path = Some(value()?),
            "--capture-frame" => {
                let v = value()?;
                capture_frame = Some(v.parse::<u64>().map_err(|e| format!("invalid {arg} {v}: {e}"))?);
            }
            "--width" | "--height" => {
                let v = value()?;
                let size = v.parse::<u32>().map_err(|e| format!("invalid {arg} {v}: {e}"))?;
                if size == 0 {
                    return Err(format!("{arg} must be positive"));
                }
                if arg == "--width" {
                    capture_w = Some(size);
                } else {
                    capture_h = Some(size);
                }
            }
            "--cam" => {
                cam_preset = Some(match value()?.as_str() {
                    "hero" => (vec3(13.8, 3.05, -13.2), vec3(-0.4, 2.75, 0.9), 0u32),
                    "deck" => (vec3(2.45, 2.38, -4.75), vec3(-0.35, 2.05, 4.4), 0u32),
                    "bridge" => (vec3(0.42, 3.45, 5.85), vec3(-0.25, 2.90, -5.5), 1u32),
                    "quarters" => (vec3(-0.35, 0.02, 1.45), vec3(3.10, -0.10, -1.55), 1u32),
                    preset => return Err(format!("unknown --cam preset '{preset}' (expected hero, deck, bridge or quarters)")),
                });
            }
            "--lightning" => {
                let v = value()?;
                let intensity = v.parse::<f32>().map_err(|e| format!("invalid {arg} {v}: {e}"))?;
                if !intensity.is_finite() {
                    return Err(format!("{arg} must be finite"));
                }
                lightning_override = Some(intensity);
            }
            _ => return Err(format!("unknown argument: {arg}")),
        }
    }
    if smoke_frames > 0 && capture_path.is_some() {
        return Err("--smoke-frames requires a live window and cannot be used with --capture".into());
    }
    if capture_path.is_none() && (capture_frame.is_some() || capture_w.is_some() || capture_h.is_some()) {
        return Err("--capture-frame, --width and --height require --capture".into());
    }
    let capture_frame = capture_frame.unwrap_or(120);
    let capture_w = capture_w.unwrap_or(1920);
    let capture_h = capture_h.unwrap_or(1080);

    let metal = MetalDevice::system_default().map_err(|e| format!("Metal init failed: {e}"))?;
    if !metal.supports_raytracing() {
        return Err("GPU reports supportsRaytracing == false (refusing CPU fallback)".into());
    }
    let gpu_name = metal.info().name.as_str().to_owned();

    // 1. Emit Pure-Rust Shader IR -> Metal 3.2 MSL + synthesize exact symbolic ocean gradient!
    let mut msl_src = String::with_capacity(80 * 1024);
    emit_msl(&STORM_SHADER_MODULE, &mut msl_src)
        .map_err(|e| format!("Rust -> MSL emission failed: {e}"))?;

    let mut diff_msl = String::with_capacity(8 * 1024);
    emit_msl_symbolic_grad(&storm_ocean::IR, "p", &mut diff_msl)
        .map_err(|e| format!("emit_msl_symbolic_grad(storm_ocean) failed: {e}"))?;
    diff_msl.push('\n');

    let insert_at = msl_src
        .find("float storm_ocean(")
        .ok_or_else(|| "emitted MSL missing storm_ocean helper marker".to_owned())?;
    msl_src.insert_str(insert_at, &diff_msl);
    let msl_bytes = msl_src.len();
    let diff_bytes = diff_msl.len();

    let cache_dir = env::var("HOME")
        .map(|h| format!("{h}/.cache/blaze/metal-agx-cache"))
        .unwrap_or_else(|_| "/tmp/blaze-metal-agx-cache".to_owned());
    let pipe_cache = MetalPipelineCache::new(&cache_dir, MetalLanguageVersion::V3_2)
        .map_err(|e| format!("MetalPipelineCache::new({cache_dir}) failed: {e}"))?;

    let mut cache_hits: usize = 0;
    let total_kernels: usize = 8;
    let mut compile_cached = |entry_name: &str, dump_msl: bool| -> Result<MetalKernel, String> {
        let (kernel, stats) =
            pipe_cache.compile_with_stats(&metal, &msl_src, entry_name).map_err(|e| {
                if dump_msl {
                    format!(
                        "Metal 3.2 {entry_name} compile failed: {e}\n--- emitted MSL ---\n{msl_src}"
                    )
                } else {
                    format!("Metal 3.2 {entry_name} compile failed: {e}")
                }
            })?;
        if stats.cache_hit {
            cache_hits += 1;
        }
        Ok(kernel)
    };

    let kernel_ifft_rows = compile_cached(ocean_ifft_rows::ENTRY.name, true)?;
    let kernel_ifft_cols = compile_cached(ocean_ifft_cols::ENTRY.name, false)?;
    let kernel_buoyancy = compile_cached(sample_buoyancy_pass::ENTRY.name, true)?;
    let kernel_hull_wake = compile_cached(hull_wake_step::ENTRY.name, true)?;
    let kernel_deck_swe = compile_cached(deck_swe_step::ENTRY.name, true)?;
    let kernel_world = compile_cached(storm_world_pass::ENTRY.name, true)?;
    let kernel_present = compile_cached(storm_cinema_present_pass::ENTRY.name, false)?;
    let kernel_capture = compile_cached(storm_capture_srgb_pass::ENTRY.name, false)?;

    // 2. Upload 128x128 JONSWAP Phillips-Spectrum Buffer (`h0_buf`) & Allocate Format-Typed
    //    Fluid Textures, Ping-Pong Pairs & Zero-Stall 4-Slot Buoyancy ReadbackRing!
    let h0_data = generate_jonswap_h0_spectrum();
    let h0_buf: MetalBuf<Vec4> = metal
        .new_typed_buffer_from_slice(&h0_data)
        .map_err(|e| format!("h0_buf alloc failed: {e}"))?;
    let ifft_row_h_tex: TypedTex2d<Rgba32F> = metal
        .new_typed_texture_2d::<Rgba32F>(128, 128)
        .map_err(|e| format!("ifft_row_h_tex alloc failed: {e}"))?;
    let ifft_row_z_tex: TypedTex2d<Rgba32F> = metal
        .new_typed_texture_2d::<Rgba32F>(128, 128)
        .map_err(|e| format!("ifft_row_z_tex alloc failed: {e}"))?;
    let ocean_field_tex: TypedTex2d<Rgba32F> = metal
        .new_typed_texture_2d::<Rgba32F>(128, 128)
        .map_err(|e| format!("ocean_field_tex alloc failed: {e}"))?;
    let mut wake_pp: PingPongTex2d<Rgba16F> =
        PingPongTex2d::new(&metal, 128, 128).map_err(|e| format!("wake_pp alloc failed: {e}"))?;
    let mut deck_swe_pp: PingPongTex2d<Rgba32F> =
        PingPongTex2d::new(&metal, 64, 128).map_err(|e| format!("deck_swe_pp alloc failed: {e}"))?;
    let buoyancy_ring: ReadbackRing<Vec4, 4> =
        ReadbackRing::new(&metal, 8).map_err(|e| format!("buoyancy_ring alloc failed: {e}"))?;

    // 3. Build all 9 Multi-Floor Maritime Hardware-RT Triangle Meshes (including Mesh 8 Glass Panes)!
    let mut vertices: Vec<RtVertex> = Vec::with_capacity(14_000);
    let mut indices: Vec<u32> = Vec::with_capacity(38_000);

    let (m_hull, t_hull) = build_storm_vessel_hull(&mut vertices, &mut indices);
    let (m_cabin, t_cabin) = build_walk_in_wheelhouse(&mut vertices, &mut indices);
    let (m_mast, t_mast) = build_brigantine_rig(&mut vertices, &mut indices);
    let (m_sail, t_sail) = build_brigantine_canvas(&mut vertices, &mut indices);
    let (m_wheel, t_wheel) = build_helm_wheel(&mut vertices, &mut indices);
    let (m_cage, t_cage) = build_brass_lantern_cage(&mut vertices, &mut indices);
    let (m_props, t_props) = build_deck_and_quarters_props(&mut vertices, &mut indices);
    let (m_sphere, t_sphere) = build_uv_sphere(&mut vertices, &mut indices);
    let (m_glass, t_glass) = build_ship_glass_panes(&mut vertices, &mut indices);
    let meshes = [m_hull, m_cabin, m_mast, m_sail, m_wheel, m_cage, m_props, m_sphere, m_glass];

    let vtx_stride = core::mem::size_of::<RtVertex>();
    let vtx_buf: MetalBuf<RtVertex> = metal
        .new_typed_buffer_from_slice(&vertices)
        .map_err(|e| format!("vertex buffer alloc failed: {e}"))?;
    let idx_buf: MetalBuf<u32> = metal
        .new_typed_buffer_from_slice(&indices)
        .map_err(|e| format!("index buffer alloc failed: {e}"))?;
    let mesh_buf: MetalBuf<MeshRange> = metal
        .new_typed_buffer_from_slice(&meshes)
        .map_err(|e| format!("mesh buffer alloc failed: {e}"))?;

    let build_blas = |mr: MeshRange, tris: usize| -> Result<(MetalAccelStruct, usize), String> {
        let i_start = to_usize(mr.offsets.y);
        let mesh_indices = tris.checked_mul(3)
            .and_then(|count| indices.get(i_start..)?.get(..count))
            .ok_or_else(|| format!("invalid BLAS index range at {i_start} for {tris} triangles"))?;
        let last = to_usize(mesh_indices.iter().copied().max().ok_or("empty BLAS mesh")?);
        let v_start = to_usize(mr.offsets.x);
        let mesh_vertices = vertices.get(v_start..)
            .and_then(|tail| tail.get(..=last))
            .ok_or_else(|| format!("invalid BLAS vertex range at {v_start} through local {last}"))?;
        let vb = metal
            .new_typed_buffer_from_slice(mesh_vertices)
            .map_err(|e| format!("BLAS vb alloc failed: {e}"))?;
        let ib = metal
            .new_typed_buffer_from_slice(mesh_indices)
            .map_err(|e| format!("BLAS ib alloc failed: {e}"))?;
        metal
            .build_compacted_triangle_blas(vb.raw_buffer_ref(), vtx_stride, ib.raw_buffer_ref(), tris)
            .map_err(|e| format!("build_compacted_triangle_blas failed: {e}"))
    };

    let (blas_hull, raw_0) = build_blas(m_hull, t_hull)?;
    let (blas_cabin, raw_1) = build_blas(m_cabin, t_cabin)?;
    let (blas_mast, raw_2) = build_blas(m_mast, t_mast)?;
    let (blas_sail, raw_3) = build_blas(m_sail, t_sail)?;
    let (blas_wheel, raw_4) = build_blas(m_wheel, t_wheel)?;
    let (blas_cage, raw_5) = build_blas(m_cage, t_cage)?;
    let (blas_props, raw_6) = build_blas(m_props, t_props)?;
    let (blas_sphere, raw_7) = build_blas(m_sphere, t_sphere)?;
    let (blas_glass, raw_8) = build_blas(m_glass, t_glass)?;
    let blas_refs = [
        &blas_hull,
        &blas_cabin,
        &blas_mast,
        &blas_sail,
        &blas_wheel,
        &blas_cage,
        &blas_props,
        &blas_sphere,
        &blas_glass,
    ];
    let total_raw = raw_0 + raw_1 + raw_2 + raw_3 + raw_4 + raw_5 + raw_6 + raw_7 + raw_8;
    let total_comp = blas_hull.size_bytes()
        + blas_cabin.size_bytes()
        + blas_mast.size_bytes()
        + blas_sail.size_bytes()
        + blas_wheel.size_bytes()
        + blas_cage.size_bytes()
        + blas_props.size_bytes()
        + blas_sphere.size_bytes()
        + blas_glass.size_bytes();

    // 4. Allocate Triple-Buffered Zero-Bubble 24-Instance TLAS & Uniform Rings!
    let mut inst_desc_ring: [MetalBuf<MtlInstanceDescriptor>; FRAME_RING_LEN] = [
        metal.new_typed_buffer(MAX_INSTANCES).map_err(|e| format!("inst_desc[0] failed: {e}"))?,
        metal.new_typed_buffer(MAX_INSTANCES).map_err(|e| format!("inst_desc[1] failed: {e}"))?,
        metal.new_typed_buffer(MAX_INSTANCES).map_err(|e| format!("inst_desc[2] failed: {e}"))?,
    ];
    let mut inst_meta_ring: [MetalBuf<InstanceMeta>; FRAME_RING_LEN] = [
        metal.new_typed_buffer(MAX_INSTANCES).map_err(|e| format!("inst_meta[0] failed: {e}"))?,
        metal.new_typed_buffer(MAX_INSTANCES).map_err(|e| format!("inst_meta[1] failed: {e}"))?,
        metal.new_typed_buffer(MAX_INSTANCES).map_err(|e| format!("inst_meta[2] failed: {e}"))?,
    ];
    let mut root_ring: [MetalBuf<StormFrameRoot>; FRAME_RING_LEN] = [
        metal.new_typed_buffer(1).map_err(|e| format!("root_ring[0] failed: {e}"))?,
        metal.new_typed_buffer(1).map_err(|e| format!("root_ring[1] failed: {e}"))?,
        metal.new_typed_buffer(1).map_err(|e| format!("root_ring[2] failed: {e}"))?,
    ];

    let hidden_q = vec4(0.0, 0.0, 0.0, 1.0);
    let hidden_mat = make_transform_quat_scale3([0.0, -500.0, 0.0], hidden_q, [0.001, 0.001, 0.001]);
    let hidden_desc = MtlInstanceDescriptor {
        transformation_matrix: hidden_mat,
        options: MTL_INSTANCE_OPTION_OPAQUE,
        mask: 0x01,
        intersection_function_table_offset: 0,
        acceleration_structure_index: 7,
    };
    for slot in 0..FRAME_RING_LEN {
        inst_desc_ring[slot]
            .try_as_mut_slice()
            .map_err(|e| format!("initial instance descriptors[{slot}]: {e}"))?
            .fill(hidden_desc);
    }

    let (tlas0, scratch0) = metal
        .build_instance_tlas(&blas_refs, inst_desc_ring[0].raw_buffer_ref(), MAX_INSTANCES)
        .map_err(|e| format!("build_instance_tlas[0] failed: {e}"))?;
    let (tlas1, scratch1) = metal
        .build_instance_tlas(&blas_refs, inst_desc_ring[1].raw_buffer_ref(), MAX_INSTANCES)
        .map_err(|e| format!("build_instance_tlas[1] failed: {e}"))?;
    let (tlas2, scratch2) = metal
        .build_instance_tlas(&blas_refs, inst_desc_ring[2].raw_buffer_ref(), MAX_INSTANCES)
        .map_err(|e| format!("build_instance_tlas[2] failed: {e}"))?;
    let tlas_ring = [tlas0, tlas1, tlas2];
    let tlas_scratch_ring = [scratch0, scratch1, scratch2];

    // 5. Open 1440x900 120 Hz ProMotion XDR HDR Window — OR stay 100% HEADLESS for `--capture`!
    let headless = capture_path.is_some();
    let mut window: Option<LiveMetalWindow> = if headless {
        None
    } else {
        let mut win = LiveMetalWindow::open_hdr(&metal, "NORTH SEA", 1440, 900)
            .map_err(|e| format!("LiveMetalWindow::open_hdr failed: {e}"))?;
        if smoke_frames == 0 {
            win.enable_fps_mouse_capture();
        }
        Some(win)
    };

    let mut tex_w = window.as_ref().map(|w| w.width_px().max(1)).unwrap_or(capture_w.max(1));
    let mut tex_h = window.as_ref().map(|w| w.height_px().max(1)).unwrap_or(capture_h.max(1));
    let mut hdr_tex = alloc_hdr_texture(&metal, tex_w, tex_h)?;

    println!(
        "NORTH SEA v4 | {gpu_name} | 128x128 SRAM Radix-2 FFT + 128x128 Wake + 64x128 Deck SWE | \
         AGX Cache {cache_hits}/{total_kernels} hits | \
         {msl_bytes}B Metal 3.2 MSL ({diff_bytes}B gpu::diff) | \
         9 Compacted BLASes {:.1}KB -> {:.1}KB",
        f64_from_usize(total_raw) / 1024.0,
        f64_from_usize(total_comp) / 1024.0,
    );

    // 6. Vessel, Multi-Floor Player Walker, 4 Pendulum Lanterns & Storm State
    let storm_break_dir = normalize(vec3(0.42, 0.14, -0.89));
    let mut ship_xz = vec2(0.0, 0.0);
    let ship_yaw = 0.08_f32;
    let init_b = eval_storm_buoyancy(ship_xz, ship_yaw, 0.0);
    let mut ship_y = init_b.y;
    let mut ship_pitch = init_b.pitch;
    let mut ship_roll = init_b.roll;
    let mut ship_y_vel = 0.0_f32;
    let mut ship_pitch_vel = 0.0_f32;
    let mut ship_roll_vel = 0.0_f32;
    let mut gpu_buoyancy: Option<[f32; 5]> = None;

    let mut walker = ShipWalker::new();
    let mut step_phase = 0.0_f32;
    let mut sway_x = 0.0_f32;
    let mut cam_yaw = ship_yaw - 0.10;
    let mut cam_pitch = -0.04_f32;

    // 4 Live Physically Pendulum-Swinging Brass Lanterns:
    // l0 = Bow Arch, l1 = Mainmast Davit, l2 = Lower-Deck Quarters Ceiling, l3 = Wheelhouse Bridge Ceiling
    let mut lantern0 = LanternPendulum::new(vec3(0.0, 3.70, -7.60), 0.54, 0.2);
    let mut lantern1 = LanternPendulum::new(vec3(0.84, 4.18, -3.20), 0.62, 1.9);
    let mut lantern2 = LanternPendulum::new(vec3(0.45, 0.50, 3.55), 0.44, 3.7);
    let mut lantern3 = LanternPendulum::new(vec3(0.0, 4.24, 5.45), 0.48, 5.1);
    let mut lightning = StormLightning::new();

    let mut sim_time = 0.0_f32;
    let mut frame_idx: u32 = 0;
    let mut total_frames: u64 = 0;
    let mut last_tick = Instant::now();
    let mut title_timer = Instant::now();
    let mut title_frames: u32 = 0;

    loop {
        let now = Instant::now();
        let dt = if capture_path.is_some() {
            1.0 / 60.0
        } else {
            (now - last_tick).as_secs_f32().clamp(0.0005, 0.05)
        };
        last_tick = now;

        let input = if let Some(ref mut win) = window {
            win.poll_events()
        } else {
            WindowInputState {
                drawable_width: tex_w,
                drawable_height: tex_h,
                ..WindowInputState::default()
            }
        };
        if input.should_close {
            if total_frames < smoke_frames {
                return Err(format!("window closed after {total_frames}/{smoke_frames} smoke frames"));
            }
            break;
        }

        // Effortless no-drag 360° mouse look!
        let look_x = if input.look_dx != 0.0 { input.look_dx } else { input.drag_dx };
        let look_y = if input.look_dy != 0.0 { input.look_dy } else { input.drag_dy };
        if look_x != 0.0 || look_y != 0.0 {
            cam_yaw += look_x * 0.0026;
            cam_pitch = (cam_pitch - look_y * 0.0022).clamp(-1.32, 1.28);
        }

        sim_time += dt;

        // Vessel pushes steadily forward through the towering North Atlantic storm swells!
        let ship_fwd_xz = vec2(ship_yaw.sin(), -ship_yaw.cos());
        ship_xz += ship_fwd_xz * (2.25 * dt);

        // Critically-damped heavy vessel 5-point GPU-coupled hydrostatic buoyancy!
        let target_b = if let Some([h_mid, h_bow, h_stern, h_stbd, h_port]) = gpu_buoyancy {
            buoyancy_from_heights(h_mid, h_bow, h_stern, h_stbd, h_port)
        } else {
            eval_storm_buoyancy(ship_xz, ship_yaw, sim_time)
        };
        let y_acc = (target_b.y - ship_y) * 14.0 - ship_y_vel * 5.2;
        let p_acc = (target_b.pitch - ship_pitch) * 11.5 - ship_pitch_vel * 4.4;
        let r_acc = (target_b.roll - ship_roll) * 10.5 - ship_roll_vel * 4.0;
        ship_y_vel += y_acc * dt;
        ship_pitch_vel += p_acc * dt;
        ship_roll_vel += r_acc * dt;
        ship_y += ship_y_vel * dt;
        ship_pitch += ship_pitch_vel * dt;
        ship_roll += ship_roll_vel * dt;

        let ship_pos = vec3(ship_xz.x, ship_y, ship_xz.y);
        let ship_q = quat_from_ypr(ship_yaw, ship_pitch, ship_roll);
        let ship_inv_q = quat_conj(ship_q);

        let storm_gust = 0.65 + 0.35 * (sim_time * 0.62).sin() + 0.22 * (sim_time * 1.48 + 0.8).cos();
        let (mut l_dir, mut l_int) = lightning.update(dt);
        if let Some(ov) = lightning_override {
            l_dir = normalize(vec3(-0.34, 0.38, -0.86));
            l_int = ov;
        }

        // Step all 4 pendulum-swinging brass lanterns (sheltered indoor lanterns have zero wind gust!)
        lantern0.step(dt, ship_roll, ship_pitch, r_acc, storm_gust, sim_time);
        lantern1.step(dt, ship_roll, ship_pitch, r_acc, storm_gust, sim_time);
        lantern2.step(dt, ship_roll, ship_pitch, r_acc, 0.02, sim_time);
        lantern3.step(dt, ship_roll, ship_pitch, r_acc, 0.02, sim_time);

        let (l0_anchor, l0_q, l0_bulb) = lantern0.world_pose(ship_pos, ship_q);
        let (l1_anchor, l1_q, l1_bulb) = lantern1.world_pose(ship_pos, ship_q);
        let (l2_anchor, l2_q, l2_bulb) = lantern2.world_pose(ship_pos, ship_q);
        let (l3_anchor, l3_q, l3_bulb) = lantern3.world_pose(ship_pos, ship_q);

        // First-Person Multi-Floor Walking (`W`/`A`/`S`/`D`) anchored cleanly to the pitching ship!
        let (sy, cy) = cam_yaw.sin_cos();
        let (sp, cp) = cam_pitch.sin_cos();
        let raw_cam_fwd = normalize(vec3(sy * cp, sp, -cy * cp));
        let local_look = quat_rotate(ship_inv_q, raw_cam_fwd);
        let walk_fwd_raw = vec2(local_look.x, local_look.z);
        let walk_fwd = if length(walk_fwd_raw) > 0.01 {
            walk_fwd_raw / length(walk_fwd_raw)
        } else {
            vec2(0.0, -1.0)
        };
        let walk_right = vec2(-walk_fwd.y, walk_fwd.x);

        let mf = (if input.move_fwd { 1.0_f32 } else { 0.0 })
            - (if input.move_back { 1.0_f32 } else { 0.0 });
        let mr = (if input.move_right { 1.0_f32 } else { 0.0 })
            - (if input.move_left { 1.0_f32 } else { 0.0 });
        let move_in = walk_fwd * mf + walk_right * mr;
        let move_len = length(move_in);
        let target_vel = if move_len > 0.01 { (move_in / move_len) * 3.15 } else { vec2(0.0, 0.0) };
        walker.step(dt, target_vel);

        let cur_spd = length(walker.vel);
        let spd_norm = (cur_spd / 3.15).clamp(0.0, 1.0);
        step_phase += dt * (8.6 * spd_norm);
        let foot_bob_y = step_phase.sin().abs() * 0.034 * spd_norm;
        let foot_sway_x = (step_phase * 0.5).sin() * 0.018 * spd_norm;
        sway_x += (-ship_roll_vel * 0.13 - sway_x) * (dt * 4.5).min(1.0);

        let eye_local = vec3(
            walker.pos.x + sway_x + foot_sway_x,
            walker.floor_y + 1.62 + foot_bob_y,
            walker.pos.y,
        );
        let mut cam_pos = ship_pos + quat_rotate(ship_q, eye_local);
        let mut is_indoors_u32: u32 = if walker.is_indoors() { 1 } else { 0 };

        let roll_lean = (ship_roll * 0.14 + ship_roll_vel * 0.04).clamp(-0.075, 0.075);
        let (sl, cl) = roll_lean.sin_cos();
        let mut cam_fwd = raw_cam_fwd;
        if let Some((p_loc, tgt_loc, indoors)) = cam_preset {
            cam_pos = ship_pos + quat_rotate(ship_q, p_loc);
            let tgt_w = ship_pos + quat_rotate(ship_q, tgt_loc);
            cam_fwd = normalize(tgt_w - cam_pos);
            is_indoors_u32 = indoors;
        }
        let base_right = normalize(cross(cam_fwd, vec3(0.0, 1.0, 0.0)));
        let base_up = normalize(cross(base_right, cam_fwd));
        let cam_right = normalize(base_right * cl + base_up * sl);
        let cam_up = normalize(cross(cam_right, cam_fwd));

        let w = input.drawable_width.max(1);
        let h = input.drawable_height.max(1);
        if w != tex_w || h != tex_h {
            hdr_tex = alloc_hdr_texture(&metal, w, h)?;
            tex_w = w;
            tex_h = h;
        }

        let slot = window.as_ref().map(|win| win.ring_slot()).unwrap_or(to_usize(frame_idx) % FRAME_RING_LEN);
        let edr_headroom = window.as_ref().map(|win| win.max_edr_headroom()).unwrap_or(1.0);

        // Populate all Hardware-RT TLAS Instance Descriptors (opaque mask = 0x01, glass mask = 0x02!)
        {
            let descs = inst_desc_ring[slot].try_as_mut_slice()
                .map_err(|e| format!("instance descriptors[{slot}]: {e}"))?;
            let metas = inst_meta_ring[slot].try_as_mut_slice()
                .map_err(|e| format!("instance metadata[{slot}]: {e}"))?;
            descs.fill(hidden_desc);
            metas.fill(InstanceMeta::default());

            let mut put_inst = |idx: usize,
                                blas_id: u32,
                                pos: [f32; 3],
                                q: Vec4,
                                scale: [f32; 3],
                                albedo: [f32; 3],
                                rough: f32,
                                emissive: [f32; 3],
                                mask: u32,
                                mat_kind: u32| {
                descs[idx] = MtlInstanceDescriptor {
                    transformation_matrix: make_transform_quat_scale3(pos, q, scale),
                    options: MTL_INSTANCE_OPTION_OPAQUE,
                    mask,
                    intersection_function_table_offset: 0,
                    acceleration_structure_index: blas_id,
                };
                metas[idx] = InstanceMeta {
                    quat: q,
                    albedo_rough: vec4(albedo[0], albedo[1], albedo[2], rough),
                    emissive_meta: vec4(emissive[0], emissive[1], emissive[2], 0.0),
                    flags: uvec4(blas_id, mat_kind, 0, 0),
                };
            };

            let sp_arr = [ship_pos.x, ship_pos.y, ship_pos.z];
            // 0: Multi-Floor Hull, Wet Main Deck, Dry Lower-Deck Quarters & Stairs (opaque 0x01)
            put_inst(0, 0, sp_arr, ship_q, [1.0, 1.0, 1.0], [0.07, 0.052, 0.036], 0.25, [0.0; 3], 0x01, 0);
            // 1: Enclosed Walk-In Wheelhouse / Bridge & Helm Console (opaque 0x01)
            put_inst(1, 1, sp_arr, ship_q, [1.0, 1.0, 1.0], [0.06, 0.045, 0.032], 0.28, [0.0; 3], 0x01, 1);
            // 2: Tall Rigged Timber Mainmast & Shroud Stays (opaque 0x01)
            put_inst(2, 2, sp_arr, ship_q, [1.0, 1.0, 1.0], [0.065, 0.048, 0.035], 0.34, [0.0; 3], 0x01, 2);

            // Small changes in load stay within the square yards' rope lashings.
            let canvas_pressure = 1.0 + 0.007 * (sim_time * 3.25).sin() * storm_gust;
            put_inst(3, 3, sp_arr, ship_q, [canvas_pressure, 1.0, 1.0], [0.15, 0.14, 0.13], 0.62, [0.0; 3], 0x01, 3);

            // 4: Spinning 8-Spoke Mahogany & Brass Helm Wheel INSIDE the Wheelhouse Bridge!
            let wheel_ang = ship_roll * 1.45 + 0.28 * (sim_time * 0.95).sin();
            let wheel_p = ship_pos + quat_rotate(ship_q, vec3(-0.35, 2.98, 4.28));
            let wheel_q = normalize(quat_mul(ship_q, quat_axis_angle(vec3(0.0, 0.0, 1.0), wheel_ang)));
            put_inst(4, 4, [wheel_p.x, wheel_p.y, wheel_p.z], wheel_q, [1.0, 1.0, 1.0], [0.18, 0.075, 0.038], 0.20, [0.0; 3], 0x01, 4);

            // 5: Exterior Deck Props & Lower-Deck Captain's Furniture
            put_inst(5, 6, sp_arr, ship_q, [1.0, 1.0, 1.0], [0.10, 0.070, 0.046], 0.34, [0.0; 3], 0x01, 6);

            // 6: REAL HARDWARE-RT WET REFRACTIVE GLASS PANES (mask 0x02 — primary hits, shadows pass through!)
            put_inst(6, 8, sp_arr, ship_q, [1.0, 1.0, 1.0], [0.92, 0.96, 0.98], 0.04, [0.0; 3], 0x02, 8);

            // 7..10: 4 Live Swinging Brass Lantern Cages (Bow, Mast, Lower-Deck Quarters, Bridge Overhead)
            put_inst(7, 5, [l0_anchor.x, l0_anchor.y, l0_anchor.z], l0_q, [1.0, 1.0, 1.0], [0.60, 0.42, 0.16], 0.19, [0.0; 3], 0x01, 5);
            put_inst(8, 5, [l1_anchor.x, l1_anchor.y, l1_anchor.z], l1_q, [1.0, 1.0, 1.0], [0.60, 0.42, 0.16], 0.19, [0.0; 3], 0x01, 5);
            put_inst(9, 5, [l2_anchor.x, l2_anchor.y, l2_anchor.z], l2_q, [1.0, 1.0, 1.0], [0.60, 0.42, 0.16], 0.19, [0.0; 3], 0x01, 5);
            put_inst(10, 5, [l3_anchor.x, l3_anchor.y, l3_anchor.z], l3_q, [1.0, 1.0, 1.0], [0.60, 0.42, 0.16], 0.19, [0.0; 3], 0x01, 5);

            // 11..14: 4 Incandescent 2600K Warm Tungsten Lantern Glass Bulbs
            let fl0 = 0.93 + 0.07 * (sim_time * 9.3 + 0.5).sin();
            let fl1 = 0.93 + 0.07 * (sim_time * 8.7 + 2.1).sin();
            let fl2 = 0.95 + 0.05 * (sim_time * 7.4 + 4.0).sin();
            let fl3 = 0.96 + 0.04 * (sim_time * 6.8 + 1.1).sin();
            put_inst(11, 7, [l0_bulb.x, l0_bulb.y, l0_bulb.z], l0_q, [0.088, 0.115, 0.088], [1.0, 0.82, 0.45], 0.08, [7.8 * fl0, 3.8 * fl0, 1.05 * fl0], 0x01, 7);
            put_inst(12, 7, [l1_bulb.x, l1_bulb.y, l1_bulb.z], l1_q, [0.092, 0.120, 0.092], [1.0, 0.82, 0.45], 0.08, [8.4 * fl1, 4.1 * fl1, 1.15 * fl1], 0x01, 7);
            put_inst(13, 7, [l2_bulb.x, l2_bulb.y, l2_bulb.z], l2_q, [0.082, 0.105, 0.082], [1.0, 0.82, 0.45], 0.08, [6.8 * fl2, 3.3 * fl2, 0.88 * fl2], 0x01, 7);
            put_inst(14, 7, [l3_bulb.x, l3_bulb.y, l3_bulb.z], l3_q, [0.085, 0.108, 0.085], [1.0, 0.84, 0.48], 0.08, [7.2 * fl3, 3.6 * fl3, 1.02 * fl3], 0x01, 7);

            // 15: Glowing Brass Binnacle Compass Dial inside the Wheelhouse Bridge
            let dial_p = ship_pos + quat_rotate(ship_q, vec3(-0.35, 3.04, 4.04));
            put_inst(15, 7, [dial_p.x, dial_p.y, dial_p.z], ship_q, [0.065, 0.050, 0.025], [1.0, 0.78, 0.40], 0.10, [3.6, 1.85, 0.52], 0x01, 7);

            // 16: Glowing Warm Brass Chart Desk Lamp Bulb inside the Wheelhouse Bridge
            let desk_p = ship_pos + quat_rotate(ship_q, vec3(-1.82, 3.08, 6.35));
            put_inst(16, 7, [desk_p.x, desk_p.y, desk_p.z], ship_q, [0.055, 0.060, 0.055], [1.0, 0.82, 0.45], 0.08, [4.8, 2.35, 0.65], 0x01, 7);

            // 17..19: 3 Warm Amber Illuminated Instrument Dials set into the Helm Console!
            for (di, gx) in [-1.05_f32, -0.74, 0.24].iter().enumerate() {
                let gp = ship_pos + quat_rotate(ship_q, vec3(*gx, 2.90, 4.00));
                put_inst(17 + di, 7, [gp.x, gp.y, gp.z], ship_q, [0.052, 0.042, 0.022], [1.0, 0.72, 0.30], 0.10, [2.8, 1.35, 0.34], 0x01, 7);
            }
        }

        let fl_a = 0.94 + 0.06 * (sim_time * 9.3).sin();
        let fl_b = 0.94 + 0.06 * (sim_time * 8.7 + 1.8).sin();
        let fl_c = 0.95 + 0.05 * (sim_time * 7.4 + 3.4).sin();
        let fl_d = 0.96 + 0.04 * (sim_time * 6.8 + 1.1).sin();
        let aspect = to_f32(w) / to_f32(h);

        let ship_vel_world = vec3(ship_fwd_xz.x * 2.25, ship_y_vel, ship_fwd_xz.y * 2.25);
        let ship_vel_local = quat_rotate(ship_inv_q, ship_vel_world);

        let root = root_ring[slot].try_as_mut_slice()
            .map_err(|e| format!("frame root[{slot}]: {e}"))?;
        root[0] = StormFrameRoot {
            cam_pos: vec4(cam_pos.x, cam_pos.y, cam_pos.z, 0.60),
            cam_right: vec4(cam_right.x, cam_right.y, cam_right.z, aspect),
            cam_up: vec4(cam_up.x, cam_up.y, cam_up.z, edr_headroom),
            cam_fwd: vec4(cam_fwd.x, cam_fwd.y, cam_fwd.z, sim_time),
            dims: uvec4(w, h, frame_idx, is_indoors_u32),
            ship_pos_yaw: vec4(ship_pos.x, ship_pos.y, ship_pos.z, ship_yaw),
            ship_inv_q,
            storm_sky: vec4(storm_break_dir.x, storm_break_dir.y, storm_break_dir.z, storm_gust),
            lightning_dir: vec4(l_dir.x, l_dir.y, l_dir.z, l_int),
            lantern0: vec4(l0_bulb.x, l0_bulb.y, l0_bulb.z, 16.0 * fl_a),
            lantern1: vec4(l1_bulb.x, l1_bulb.y, l1_bulb.z, 18.5 * fl_b),
            lantern2: vec4(l2_bulb.x, l2_bulb.y, l2_bulb.z, 11.5 * fl_c),
            cabin_glow: vec4(l3_bulb.x, l3_bulb.y, l3_bulb.z, 13.5 * fl_d),
            ship_motion: vec4(ship_vel_local.x, ship_vel_local.z, ship_roll, ship_pitch),
            sim_params: vec4(dt, ship_y_vel, ship_roll_vel, ship_pitch_vel),
        };

        let tg = [to_usize(w.div_ceil(8)), to_usize(h.div_ceil(8)), 1];
        let tg_fft = [128usize, 1, 1];
        let tg_wake = [16usize, 16, 1];
        let tg_swe = [8usize, 16, 1];
        let wake_read = wake_pp.read();
        let wake_write = wake_pp.write();
        let swe_in = deck_swe_pp.read();
        let swe_mid = deck_swe_pp.write();

        let p0_bufs = [
            (ocean_ifft_rows::typed::root.index(), root_ring[slot].raw_buffer_ref()),
            (ocean_ifft_rows::typed::h0_buf.index(), h0_buf.raw_buffer_ref()),
        ];
        let p0_write_tex = [
            (ocean_ifft_rows::typed::ifft_row_h.index(), ifft_row_h_tex.raw()),
            (ocean_ifft_rows::typed::ifft_row_z.index(), ifft_row_z_tex.raw()),
        ];

        let p1_read_tex = [
            (ocean_ifft_cols::typed::ifft_row_h.index(), ifft_row_h_tex.raw()),
            (ocean_ifft_cols::typed::ifft_row_z.index(), ifft_row_z_tex.raw()),
        ];
        let p1_write_tex = [(ocean_ifft_cols::typed::ocean_field_tex.index(), ocean_field_tex.raw())];

        let p2_buoy_bufs = [
            (sample_buoyancy_pass::typed::root.index(), root_ring[slot].raw_buffer_ref()),
            (
                sample_buoyancy_pass::typed::buoyancy_out.index(),
                buoyancy_ring.write_buf(total_frames),
            ),
        ];
        let p2_buoy_read_tex = [
            (sample_buoyancy_pass::typed::ocean_tex.index(), ocean_field_tex.raw()),
            (sample_buoyancy_pass::typed::wake_tex.index(), wake_read),
        ];

        let p3_wake_bufs = [(hull_wake_step::typed::root.index(), root_ring[slot].raw_buffer_ref())];
        let p3_wake_read_tex = [
            (hull_wake_step::typed::ocean_tex.index(), ocean_field_tex.raw()),
            (hull_wake_step::typed::wake_prev.index(), wake_read),
        ];
        let p3_wake_write_tex = [(hull_wake_step::typed::wake_next.index(), wake_write)];

        let p4_swe_bufs = [(deck_swe_step::typed::root.index(), root_ring[slot].raw_buffer_ref())];
        let p4a_swe_read_tex = [
            (deck_swe_step::typed::ocean_tex.index(), ocean_field_tex.raw()),
            (deck_swe_step::typed::wake_tex.index(), wake_write),
            (deck_swe_step::typed::deck_prev.index(), swe_in),
        ];
        let p4a_swe_write_tex = [(deck_swe_step::typed::deck_next.index(), swe_mid)];
        let p4b_swe_read_tex = [
            (deck_swe_step::typed::ocean_tex.index(), ocean_field_tex.raw()),
            (deck_swe_step::typed::wake_tex.index(), wake_write),
            (deck_swe_step::typed::deck_prev.index(), swe_mid),
        ];
        let p4b_swe_write_tex = [(deck_swe_step::typed::deck_next.index(), swe_in)];

        let p5_world_bufs = [
            (storm_world_pass::typed::root.index(), root_ring[slot].raw_buffer_ref()),
            (storm_world_pass::typed::vertices.index(), vtx_buf.raw_buffer_ref()),
            (storm_world_pass::typed::indices.index(), idx_buf.raw_buffer_ref()),
            (storm_world_pass::typed::meshes.index(), mesh_buf.raw_buffer_ref()),
            (storm_world_pass::typed::instances.index(), inst_meta_ring[slot].raw_buffer_ref()),
        ];
        let p5_world_read_tex = [
            (storm_world_pass::typed::ocean_tex.index(), ocean_field_tex.raw()),
            (storm_world_pass::typed::wake_tex.index(), wake_write),
            (storm_world_pass::typed::deck_water_tex.index(), swe_in),
        ];
        let p5_world_write_tex = [(storm_world_pass::typed::hdr_tex.index(), hdr_tex.raw())];

        let p6_present_bufs =
            [(storm_cinema_present_pass::typed::root.index(), root_ring[slot].raw_buffer_ref())];
        let p6_present_read_tex = [(storm_cinema_present_pass::typed::hdr_tex.index(), hdr_tex.raw())];

        let mut graph = PassGraph::<'_, 10>::new();
        // Pass 0: 128x128 On-Chip SRAM Radix-2 GPU JONSWAP IFFT — Horizontal Rows
        graph
            .push(RtComputePass {
                kernel: &kernel_ifft_rows,
                buffers: &p0_bufs,
                read_textures: &[],
                write_textures: &p0_write_tex,
                bind_drawable_slot: None,
                tlas: None,
                threadgroups: tg_fft,
                threads_per_tg: [128, 1, 1],
            })
            .map_err(|e| format!("PassGraph::push(ifft_rows) failed: {e}"))?;
        // Pass 1: 128x128 On-Chip SRAM Radix-2 GPU JONSWAP IFFT — Vertical Columns -> `ocean_field_tex`
        graph
            .push(RtComputePass {
                kernel: &kernel_ifft_cols,
                buffers: &[],
                read_textures: &p1_read_tex,
                write_textures: &p1_write_tex,
                bind_drawable_slot: None,
                tlas: None,
                threadgroups: tg_fft,
                threads_per_tg: [128, 1, 1],
            })
            .map_err(|e| format!("PassGraph::push(ifft_cols) failed: {e}"))?;
        // Pass 2: Exact GPU-Coupled 5-Point Hydrostatic Buoyancy Readback -> `ReadbackRing<Vec4, 4>`
        graph
            .push(RtComputePass {
                kernel: &kernel_buoyancy,
                buffers: &p2_buoy_bufs,
                read_textures: &p2_buoy_read_tex,
                write_textures: &[],
                bind_drawable_slot: None,
                tlas: None,
                threadgroups: [1, 1, 1],
                threads_per_tg: [8, 1, 1],
            })
            .map_err(|e| format!("PassGraph::push(buoyancy) failed: {e}"))?;
        // Pass 3: 128x128 Ship-Local Exterior Hull Wake & Wave-Deflection PDE
        graph
            .push(RtComputePass {
                kernel: &kernel_hull_wake,
                buffers: &p3_wake_bufs,
                read_textures: &p3_wake_read_tex,
                write_textures: &p3_wake_write_tex,
                bind_drawable_slot: None,
                tlas: None,
                threadgroups: tg_wake,
                threads_per_tg: [8, 8, 1],
            })
            .map_err(|e| format!("PassGraph::push(hull_wake) failed: {e}"))?;
        // Pass 4a: 64x128 On-Deck Shallow-Water Equations (Substep 1: `swe_in` -> `swe_mid`)
        graph
            .push(RtComputePass {
                kernel: &kernel_deck_swe,
                buffers: &p4_swe_bufs,
                read_textures: &p4a_swe_read_tex,
                write_textures: &p4a_swe_write_tex,
                bind_drawable_slot: None,
                tlas: None,
                threadgroups: tg_swe,
                threads_per_tg: [8, 8, 1],
            })
            .map_err(|e| format!("PassGraph::push(deck_swe_a) failed: {e}"))?;
        // Pass 4b: 64x128 On-Deck Shallow-Water Equations (Substep 2: `swe_mid` -> `swe_in`)
        graph
            .push(RtComputePass {
                kernel: &kernel_deck_swe,
                buffers: &p4_swe_bufs,
                read_textures: &p4b_swe_read_tex,
                write_textures: &p4b_swe_write_tex,
                bind_drawable_slot: None,
                tlas: None,
                threadgroups: tg_swe,
                threads_per_tg: [8, 8, 1],
            })
            .map_err(|e| format!("PassGraph::push(deck_swe_b) failed: {e}"))?;

        let tlas_rebuild = Some((
            &tlas_ring[slot],
            inst_desc_ring[slot].raw_buffer_ref(),
            MAX_INSTANCES,
            &tlas_scratch_ring[slot],
        ));

        if let Some(ref mut win) = window {
            // Pass 5: Hybrid Hardware-RT Vessel + Watertight Ocean + Wake + On-Deck SWE Water + Glass + RT Rain
            graph
                .push(RtComputePass {
                    kernel: &kernel_world,
                    buffers: &p5_world_bufs,
                    read_textures: &p5_world_read_tex,
                    write_textures: &p5_world_write_tex,
                    bind_drawable_slot: None,
                    tlas: Some((storm_world_pass::typed::scene.index(), &tlas_ring[slot])),
                    threadgroups: tg,
                    threads_per_tg: [8, 8, 1],
                })
                .map_err(|e| format!("PassGraph::push(world) failed: {e}"))?;
            // Pass 6: Pure Cinema XDR HDR Post-Processing (ZERO HUD!)
            graph
                .push(RtComputePass {
                    kernel: &kernel_present,
                    buffers: &p6_present_bufs,
                    read_textures: &p6_present_read_tex,
                    write_textures: &[],
                    bind_drawable_slot: Some(storm_cinema_present_pass::typed::out_tex.index()),
                    tlas: None,
                    threadgroups: tg,
                    threads_per_tg: [8, 8, 1],
                })
                .map_err(|e| format!("PassGraph::push(present) failed: {e}"))?;

            let timing = graph
                .execute_live(win, &metal, &blas_refs, tlas_rebuild)
                .map_err(|e| format!("PassGraph::execute_live failed: {e}"))?;

            if timing.presented {
                // ring_slot() waited for the submission three frames back.
                if let Some(samples) = buoyancy_ring.read_completed(total_frames, 3) {
                    let h0 = samples[0].x;
                    let h1 = samples[1].x;
                    let h2 = samples[2].x;
                    let h3 = samples[3].x;
                    let h4 = samples[4].x;
                    if h0.is_finite()
                        && h1.is_finite()
                        && h2.is_finite()
                        && h3.is_finite()
                        && h4.is_finite()
                        && h0.abs() < 20.0
                        && h1.abs() < 20.0
                        && h2.abs() < 20.0
                        && h3.abs() < 20.0
                        && h4.abs() < 20.0
                    {
                        gpu_buoyancy = Some([h0, h1, h2, h3, h4]);
                    }
                }
                wake_pp.swap();
                deck_swe_pp.swap();
                deck_swe_pp.swap();
                frame_idx = frame_idx.wrapping_add(1);
                title_frames += 1;
                total_frames += 1;
            }

            let title_dt = title_timer.elapsed().as_secs_f64();
            if title_dt >= 1.0 && title_frames > 0 {
                let fps = f64::from(title_frames) / title_dt;
                let title = format!("NORTH SEA | {fps:.0} FPS");
                win.set_title(&title);
                if smoke_frames > 0 {
                    println!("{title}");
                }
                title_timer = Instant::now();
                title_frames = 0;
            }
        } else {
            // 100% HEADLESS GPU mode (ZERO window opened!):
            // - Warmup frames (`0..capture_frame`) run only Passes 0..4b (IFFT + buoyancy + wake + 2x deck SWE)!
            // - Target capture frame adds Pass 5 (RT world) + Pass 7 (sRGB capture) synchronously!
            if total_frames == capture_frame {
                let path = capture_path.as_deref().ok_or("missing headless capture path")?;
                let count = w.checked_mul(h)
                    .ok_or_else(|| format!("capture {w}x{h} exceeds u32 pixel indices"))?;
                let count = to_usize(count);
                let cbuf: MetalBuf<u32> = metal.new_typed_buffer(count)
                    .map_err(|e| format!("capture_buf alloc failed: {e}"))?;
                let p7_cap_bufs = [
                    (storm_capture_srgb_pass::typed::root.index(), root_ring[slot].raw_buffer_ref()),
                    (storm_capture_srgb_pass::typed::out_rgba.index(), cbuf.raw_buffer_ref()),
                ];
                let p7_cap_read_tex = [(storm_capture_srgb_pass::typed::hdr_tex.index(), hdr_tex.raw())];
                graph
                    .push(RtComputePass {
                        kernel: &kernel_world,
                        buffers: &p5_world_bufs,
                        read_textures: &p5_world_read_tex,
                        write_textures: &p5_world_write_tex,
                        bind_drawable_slot: None,
                        tlas: Some((storm_world_pass::typed::scene.index(), &tlas_ring[slot])),
                        threadgroups: tg,
                        threads_per_tg: [8, 8, 1],
                    })
                    .map_err(|e| format!("PassGraph::push(world) failed: {e}"))?;
                graph
                    .push(RtComputePass {
                        kernel: &kernel_capture,
                        buffers: &p7_cap_bufs,
                        read_textures: &p7_cap_read_tex,
                        write_textures: &[],
                        bind_drawable_slot: None,
                        tlas: None,
                        threadgroups: tg,
                        threads_per_tg: [8, 8, 1],
                    })
                    .map_err(|e| format!("PassGraph::push(capture) failed: {e}"))?;

                let gpu_ns = graph
                    .execute_headless(&metal, &blas_refs, tlas_rebuild)
                    .map_err(|e| format!("PassGraph::execute_headless(capture) failed: {e}"))?;
                let pixels = cbuf.try_borrow_slice()
                    .map_err(|e| format!("capture readback failed: {e}"))?;
                let mut bytes = format!("P6\n{w} {h}\n255\n").into_bytes();
                let rgb_len = count.checked_mul(3).ok_or("capture RGB size overflow")?;
                bytes.try_reserve_exact(rgb_len)
                    .map_err(|e| format!("capture PPM allocation failed: {e}"))?;
                for &px in pixels.iter() {
                    let [r, g, b, _] = px.to_le_bytes();
                    bytes.extend_from_slice(&[r, g, b]);
                }
                std::fs::write(path, &bytes)
                    .map_err(|e| format!("failed to write capture PPM {path}: {e}"))?;
                println!(
                    "Headless captured {w}x{h} frame {capture_frame} ({:.2} ms GPU) -> {path}",
                    f64_from_u64(gpu_ns) / 1e6
                );
                break;
            } else {
                // Fast headless fluid-sim warmup (IFFT + buoyancy + wake + 2x deck SWE, ~0.20 ms/frame!)
                graph
                    .execute_headless(&metal, &blas_refs, None)
                    .map_err(|e| format!("PassGraph::execute_headless(warmup) failed: {e}"))?;
                let samples = buoyancy_ring.write_buf_typed(total_frames).try_borrow_slice()
                    .map_err(|e| format!("buoyancy readback failed: {e}"))?;
                let (h0, h1, h2, h3, h4) =
                    (samples[0].x, samples[1].x, samples[2].x, samples[3].x, samples[4].x);
                if h0.is_finite()
                    && h1.is_finite()
                    && h2.is_finite()
                    && h3.is_finite()
                    && h4.is_finite()
                {
                    gpu_buoyancy = Some([h0, h1, h2, h3, h4]);
                }
                wake_pp.swap();
                deck_swe_pp.swap();
                deck_swe_pp.swap();
                frame_idx = frame_idx.wrapping_add(1);
                total_frames += 1;
            }
        }

        if smoke_frames > 0 && total_frames >= smoke_frames {
            println!("NORTH SEA v4 smoke test complete ({total_frames} frames rendered).");
            break;
        }
    }

    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("storm_vessel_120hz error: {err}");
            ExitCode::FAILURE
        }
    }
}
