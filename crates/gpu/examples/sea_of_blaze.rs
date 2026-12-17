//! **SEA OF BLAZE** — Live 120 Hz ProMotion XDR HDR Sea-of-Thieves Pirate Sailing, Naval Combat
//! & Treasure Plunder Game (**100% Pure Rust** — zero handwritten MSL strings, zero finite-difference
//! normals, hybrid Apple Silicon Hardware Ray Tracing + Symbolic Differentiation!).
//!
//! Architecture:
//! - **7 Parametric CAD-Lofted 3D Hardware-RT Meshes** (16-byte octahedral-normal `RtVertex`,
//!   compacted via `build_compacted_triangle_blas`, animated in a 3-slot zero-bubble GPU TLAS ring):
//!   0. CAD-lofted Wooden Pirate Sloop Hull (tumblehome, sheerline, deck, quarterdeck, bowsprit,
//!      mainmast, crow's nest, horizontal yardarm & boom)
//!   1. Billowing Wind-Filled Cloth Sail (`20x16` doubly-arched canvas, dynamically unfurling &
//!      billowing with sail trim; dark crimson-black for enemy Skeleton Galleons!)
//!   2. 8-Spoke Captain's Helm Wheel (physically spins as you steer `A`/`D`!)
//!   3. Turned Brass & Iron Pirate Cannon on wooden naval carriage (port & starboard broadsides!)
//!   4. Ornate Brass-Banded Gold Treasure Chest (on all 5 tropical beaches, floating shipwrecks,
//!      and visibly stacked on your sloop's deck as you plunder them!)
//!   5. Stylized Tropical Palm Tree (curved ringed trunk + 7 arching emerald palm fronds!)
//!   6. Smooth UV Sphere (flying iron cannonballs, fiery explosions, muzzle flashes & lanterns!)
//! - **2 Pure-Rust Symbolically-Differentiated Scalar Fields (`gpu::diff::emit_msl_symbolic_grad`)**:
//!   1. `caribbean_ocean(p: Vec3) -> f32` -> `grad_caribbean_ocean_p(p) -> Vec3`
//!      6 rolling Caribbean swells with deep emerald-teal troughs, luminous backlit aquamarine SSS,
//!      white lace sea-foam, trailing V-wake behind your sloop, expanding cannonball splash rings,
//!      real hardware-RT reflections on every wave, shallow coral lagoons, caustics & Snell's Window!
//!   2. `island_height(xz: Vec2) -> f32` -> `grad_island_height_xz(xz) -> Vec2`
//!      5 sunlit tropical treasure islands (Smuggler's Cove, Golden Sandbar, Skull Spire, Emerald
//!      Lagoon, Captain's Reef) with golden sandy beaches, terracotta sea cliffs & lush hilltops!
//! - **True 4-Point Naval Buoyancy on CPU** using the exact same symbolic ocean field so your sloop
//!   and all 3 patrolling Skeleton Galleons heave, pitch, and roll over the exact waves you see!
//!
//! Objective:
//! - **PLUNDER 5 GOLD TREASURE CHESTS & SINK 3 SKELETON GALLEONS!**
//!
//! Controls:
//! - Mouse Move: Smooth 360° aim & look (`Tab` unlock/relock cursor)
//! - `W` / `S`: Raise / Lower Sails (`0%..100%`)
//! - `A` / `D`: Steer Helm (wheel spins, hull heels into the turn!)
//! - `Left Click` / `Space`: Fire Broadside Cannons! (or Swim Up / Breach when overboard)
//! - `E`: Jump Overboard / Board Ship!
//! - `V`: Toggle 3rd-Person Chase Sloop View <-> 1st-Person Captain's Wheel View
//! - `R`: Start New Voyage
//! - `Esc` / `Q`: Unlock cursor / Quit

#[path = "support/numeric.rs"]
pub mod numeric;

use blaze_silicon::{
    FRAME_RING_LEN, LiveMetalWindow, MTL_INSTANCE_OPTION_OPAQUE, MetalAccelStruct, MetalBuf,
    MetalDevice, MetalLanguageVersion, MetalTexFormat, MetalTexture2d,
    MtlInstanceDescriptor, RtComputePass,
};
use core::f32::consts::{PI, TAU};
use gpu::diff::{EvalVal, emit_msl_symbolic_grad, eval_symbolic_grad_fn};
use gpu::emit::{IrEntry, IrTy, ShaderModule, emit_msl};
use gpu::math::to_usize;
use gpu::prelude::{
    RtHit, Texture2d, Texture2dWrite, Thread, Tlas, UVec3, UVec4, Vec2, Vec3, Vec4, abs, asfloat,
    asuint, at, cos, cross, dot, exp, floor, fract, length, mix, normalize, pow, reflect, refract,
    sin, smoothstep, sqrt, to_f32, to_u32, uvec2, uvec4, vec2, vec3, vec4,
};
use numeric::{f32_from_usize, f64_from_usize};
use std::env;
use std::process::ExitCode;
use std::time::Instant;

// =============================================================================
// 1. Bandwidth-Optimal 16-Byte Aligned GPU Structs (ONLY Vec4 / UVec4 / [Vec4; 8])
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

/// 64-byte per-instance quaternion orientation & stylized pirate PBR material descriptor.
/// `flags = (mesh_id, mat_kind, sub_id, 0)` where `mat_kind`:
/// `0 = weathered pirate wood`, `1 = billowing woven sail`, `2 = turned brass/iron cannon`,
/// `3 = ornate gold treasure chest`, `4 = stylized tropical palm tree`,
/// `5 = emissive glow (lantern / fire / enemy shot)`, `6 = charred Skeleton Galleon hull`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, gpu::Pod, gpu::ShaderStruct)]
pub struct InstanceMeta {
    pub quat: Vec4,
    pub albedo_rough: Vec4,
    pub emissive_meta: Vec4,
    pub flags: UVec4,
}

/// Per-frame uniform state streamed via a triple-buffered zero-bubble ring (`FRAME_RING_LEN == 3`).
/// - `cam_pos`     = `(eye.x, eye.y, eye.z, fov_tan)`
/// - `cam_right`   = `(right.x, right.y, right.z, aspect)`
/// - `cam_up`      = `(up.x, up.y, up.z, edr_headroom)`
/// - `cam_fwd`     = `(fwd.x, fwd.y, fwd.z, sim_time)`
/// - `dims`        = `(width, height, frame_idx, progress_bits)`
/// - `sun_dir`     = `(sun.x, sun.y, sun.z, victory_flash)`
/// - `ship_wake`   = `(ship.x, ship.z, ship_fwd.x, ship_fwd.z)`
/// - `ship_vel_fx` = `(ship_speed_norm, muzzle_flash, hit_flash, plunder_flash)`
/// - `splash0`     = `(sx, sz, age, strength)`
/// - `splash1`     = `(sx, sz, age, strength)`
/// - `hud_bars`    = `(sail_trim, hull_hp, oxygen, cannon_ready_norm)`
/// - `compass`     = `(chest_angle_rad, galleon_angle_rad, galleon_aim_lock, underwater_f)`
/// - `beacons`     = 8 entries `(x, y, z, kind: 0=hidden, 1=gold island chest, 2=captain chest)`
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, gpu::Pod, gpu::ShaderStruct)]
pub struct SeaFrameRoot {
    pub cam_pos: Vec4,
    pub cam_right: Vec4,
    pub cam_up: Vec4,
    pub cam_fwd: Vec4,
    pub dims: UVec4,
    pub sun_dir: Vec4,
    pub ship_wake: Vec4,
    pub ship_vel_fx: Vec4,
    pub splash0: Vec4,
    pub splash1: Vec4,
    pub hud_bars: Vec4,
    pub compass: Vec4,
    pub beacons: [Vec4; 8],
}

const _: () = {
    assert!(core::mem::size_of::<RtVertex>() == 16);
    assert!(core::mem::size_of::<MeshRange>() == 16);
    assert!(core::mem::size_of::<InstanceMeta>() == 64);
    assert!(core::mem::size_of::<SeaFrameRoot>() == 320);
    assert!(FRAME_RING_LEN == 3);
};

// =============================================================================
// 2. Two Pure-Rust Symbolically-Differentiated Scalar Fields (`gpu::diff`)
//    Zero finite differences! Both stay concise & well under DiffArena's 768 nodes.
// =============================================================================

/// Field 1: 6 rolling directional Caribbean swells (`p = vec3(x, z, time)`), yielding juicy
/// ~0.68-1.08 m stylized Sea-of-Thieves waves!
/// Synthesizes `grad_caribbean_ocean_p(float3 p) -> float3` = $(\partial\eta/\partial x, \partial\eta/\partial z, \partial\eta/\partial t)$.
#[gpu::helper]
pub fn caribbean_ocean(p: Vec3) -> f32 {
    let x: f32 = p.x;
    let z: f32 = p.y;
    let t: f32 = p.z;
    let w1: f32 = 0.42 * sin(x * 0.095 + z * 0.135 + t * 1.18);
    let w2: f32 = 0.30 * sin(x * -0.145 + z * 0.110 + t * 1.44 + 1.2);
    let w3: f32 = 0.17 * sin(x * 0.235 - z * 0.195 + t * 1.92 + 2.3);
    let w4: f32 = 0.11 * cos(x * -0.320 - z * 0.275 + t * 2.38 + 0.7);
    let w5: f32 = 0.065 * sin(x * 0.560 + z * 0.440 - t * 2.95 + 1.8);
    let w6: f32 = 0.036 * cos(x * 0.960 - z * 0.780 + t * 3.70 + 0.4);
    w1 + w2 + w3 + w4 + w5 + w6
}

/// Field 2: 5 distinct stylized Tropical Treasure Islands around an open sunlit Caribbean sea:
/// - Island 0 (Smuggler's Cove):  `( 58.0,  -42.0)`
/// - Island 1 (Golden Sandbar):   `(-64.0,  -52.0)`
/// - Island 2 (Skull Spire):      `( 88.0,   58.0)`
/// - Island 3 (Emerald Lagoon):   `(-78.0,   64.0)`
/// - Island 4 (Captain's Reef):   `(  8.0, -112.0)`
/// Synthesizes `grad_island_height_xz(float2 xz) -> float2`.
#[gpu::helper]
pub fn island_height(xz: Vec2) -> f32 {
    let x: f32 = xz.x;
    let z: f32 = xz.y;
    let w1: f32 = sin(x * 0.095 + z * 0.075) * cos(x * 0.065 - z * 0.105);
    let w2: f32 = sin(x * 0.190 - z * 0.160 + 1.1) * cos(x * 0.140 + z * 0.210);
    let ridge: f32 = 1.0 - sqrt(w1 * w1 + 0.012);
    let sculpt: f32 = 0.68 + 0.32 * ridge + 0.14 * w2;

    let d0x: f32 = x - 58.0;
    let d0z: f32 = z + 42.0;
    let r0: f32 = d0x * d0x + d0z * d0z;
    let isl0: f32 = 11.8 * exp(-r0 * 0.0018) + 15.5 * exp(-r0 * 0.0068) * sculpt;

    let d1x: f32 = x + 64.0;
    let d1z: f32 = z + 52.0;
    let r1: f32 = d1x * d1x + d1z * d1z;
    let isl1: f32 = 12.0 * exp(-r1 * 0.0016) + 10.5 * exp(-r1 * 0.0056) * sculpt;

    let d2x: f32 = x - 88.0;
    let d2z: f32 = z - 58.0;
    let r2: f32 = d2x * d2x + d2z * d2z;
    let isl2: f32 = 11.6 * exp(-r2 * 0.0019) + 24.5 * exp(-r2 * 0.0085) * sculpt;

    let d3x: f32 = x + 78.0;
    let d3z: f32 = z - 64.0;
    let r3: f32 = d3x * d3x + d3z * d3z;
    let isl3: f32 = 12.2 * exp(-r3 * 0.0017) + 16.0 * exp(-r3 * 0.0062) * sculpt;

    let d4x: f32 = x - 8.0;
    let d4z: f32 = z + 112.0;
    let r4: f32 = d4x * d4x + d4z * d4z;
    let isl4: f32 = 11.9 * exp(-r4 * 0.0018) + 20.0 * exp(-r4 * 0.0072) * sculpt;

    let seabed: f32 = -9.0 + 0.85 * w1 + 0.40 * w2;
    seabed + isl0 + isl1 + isl2 + isl3 + isl4
}

// =============================================================================
// 3. Pure-Rust GPU Math, Octahedral Normal, PBR, Splash, Wake & Sky Helpers
//    (Zero `let x = if ...`, zero complex expr inside `Vec3::splat(...)`, <= 7 params!)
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
pub fn cloud_fbm(p: Vec2) -> f32 {
    let n1: f32 = value_noise_2d(p);
    let p2: Vec2 = vec2(p.x * 1.62 - p.y * 1.24, p.x * 1.24 + p.y * 1.62) + vec2(3.7, 1.9);
    let n2: f32 = value_noise_2d(p2);
    let p3: Vec2 = vec2(p2.x * 1.68 + p2.y * 1.18, -p2.x * 1.18 + p2.y * 1.68) + vec2(7.1, 4.3);
    let n3: f32 = value_noise_2d(p3);
    n1 * 0.56 + n2 * 0.28 + n3 * 0.16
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
    let r: f32 = rough.max(0.035);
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

/// Live expanding circular cannonball / overboard splash ring height (`splash = (sx, sz, age, strength)`).
#[gpu::helper]
pub fn splash_wave_height(xz: Vec2, splash: Vec4) -> f32 {
    if splash.w <= 0.001 || splash.z > 5.0 {
        return 0.0;
    }
    let dx: f32 = xz.x - splash.x;
    let dz: f32 = xz.y - splash.y;
    let r: f32 = sqrt(dx * dx + dz * dz + 0.08);
    let dr: f32 = r - splash.z * 6.8;
    let env: f32 = exp(-dr * dr * 0.18) * exp(-splash.z * 0.72) * (splash.w / (1.0 + r * 0.11));
    env * cos(dr * 3.1) * 0.55
}

/// Analytic radial gradient `(dh/dx, dh/dz)` + white splash foam `.z` for one splash ring.
#[gpu::helper]
pub fn splash_wave_grad(xz: Vec2, splash: Vec4) -> Vec3 {
    if splash.w <= 0.001 || splash.z > 5.0 {
        return Vec3::splat(0.0);
    }
    let dx: f32 = xz.x - splash.x;
    let dz: f32 = xz.y - splash.y;
    let r: f32 = sqrt(dx * dx + dz * dz + 0.08);
    let dr: f32 = r - splash.z * 6.8;
    let env: f32 = exp(-dr * dr * 0.18) * exp(-splash.z * 0.72) * (splash.w / (1.0 + r * 0.11));
    let ph: f32 = dr * 3.1;
    let c: f32 = cos(ph);
    let s: f32 = sin(ph);
    let dh_dr: f32 = env * (-3.1 * s - 0.36 * dr * c) * 0.55;
    let inv_r: f32 = 1.0 / r;
    let foam: f32 = (env * (0.58 + 0.42 * c) * 1.95).clamp(0.0, 1.0);
    vec3(dx * inv_r * dh_dr, dz * inv_r * dh_dr, foam)
}

/// Trailing V-shaped foaming Kelvin wake & stern wash behind the player's Pirate Sloop!
#[gpu::helper]
pub fn ship_wake_foam(xz: Vec2, ship_wake: Vec4, speed_norm: f32, time: f32) -> f32 {
    if speed_norm < 0.03 {
        return 0.0;
    }
    let rel: Vec2 = xz - vec2(ship_wake.x, ship_wake.y);
    let fwd2: Vec2 = vec2(ship_wake.z, ship_wake.w);
    let right2: Vec2 = vec2(-fwd2.y, fwd2.x);
    let along: f32 = dot(rel, fwd2);
    let across: f32 = abs(dot(rel, right2));

    // Bow spray right around the cutwater (`along` in 2.5..5.5 m) + V-wake trailing behind stern (`along` in -36..1 m).
    let mut wake: f32 = 0.0;
    if along > -36.0 && along < 6.0 && across < 14.0 {
        let behind: f32 = (-along - 1.5).max(0.0);
        let v_arm: f32 = 1.55 + behind * 0.25;
        let arm_dist: f32 = abs(across - v_arm);
        let arm_w: f32 = 0.85 + behind * 0.055;
        let arm_mask: f32 = exp(-(arm_dist * arm_dist) / (arm_w * arm_w));
        let center_wash: f32 = exp(-(across * across) / (1.55 + behind * 0.14)) * 0.62;
        let fade_len: f32 = smoothstep(-36.0, -7.0, along) * (1.0 - smoothstep(0.5, 4.8, along));
        let n_foam: f32 = value_noise_2d(vec2(along * 0.55 + time * 2.2, across * 0.85));
        wake = (arm_mask * 0.92 + center_wash) * fade_len * (0.45 + 0.55 * n_foam);

        // Crisp foaming bow wave kissing the cutwater!
        let bow_d2: f32 = (along - 4.2) * (along - 4.2) * 0.45 + (across - 0.9) * (across - 0.9) * 0.85;
        let bow_spray: f32 = exp(-bow_d2) * (0.6 + 0.4 * n_foam) * 0.85;
        wake = (wake + bow_spray) * (0.35 + 0.65 * speed_norm);
    }
    wake.clamp(0.0, 0.95)
}

/// Sunlit Caribbean puffy cumulus clouds over a vivid turquoise-cerulean sky!
#[gpu::helper]
pub fn eval_clouds(rd: Vec3, sun_dir: Vec3, time: f32) -> Vec4 {
    if rd.y <= 0.015 {
        return vec4(0.0, 0.0, 0.0, 0.0);
    }
    let t_dome: f32 = 9.0 / (rd.y + 0.14);
    let wind: Vec2 = vec2(time * 0.025, -time * 0.014);
    let uv: Vec2 = vec2(rd.x * t_dome, rd.z * t_dome) * 0.048 + wind;
    let warp: f32 = value_noise_2d(uv * 1.3 + vec2(1.7, -2.1));
    let raw_d: f32 = cloud_fbm(uv + vec2(warp * 0.42, -warp * 0.34));
    let density: f32 = smoothstep(0.46, 0.76, raw_d) * smoothstep(0.018, 0.24, rd.y);
    if density <= 0.001 {
        return vec4(0.0, 0.0, 0.0, 0.0);
    }

    let sun_uv: Vec2 = uv + vec2(sun_dir.x, sun_dir.z) * 0.16;
    let d_sun: f32 = smoothstep(0.44, 0.78, cloud_fbm(sun_uv));
    let trans: f32 = exp(-d_sun * 1.65);
    let sun_dot: f32 = dot(rd, sun_dir).max(0.0);
    let silver: f32 = pow(sun_dot, 8.0) * 0.95 + pow(sun_dot, 32.0) * 1.65;

    let shadow_c: Vec3 = vec3(0.46, 0.60, 0.78);
    let lit_c: Vec3 = vec3(1.52, 1.38, 1.12);
    let col: Vec3 = mix(shadow_c, lit_c, (trans * 0.74 + 0.26).clamp(0.0, 1.0))
        + vec3(1.4, 1.15, 0.75) * (silver * 0.35);
    vec4(col.x, col.y, col.z, (density * 0.82).clamp(0.0, 0.90))
}

/// Joyful sunlit Sea-of-Thieves Caribbean Golden-Afternoon tropical sky!
#[gpu::helper]
pub fn eval_sky(rd: Vec3, sun_dir: Vec3, time: f32) -> Vec3 {
    let y: f32 = rd.y.max(0.0);
    let sun_dot: f32 = dot(rd, sun_dir).max(0.0);

    let zenith: Vec3 = vec3(0.065, 0.30, 0.68);
    let mid_sky: Vec3 = vec3(0.28, 0.62, 0.86);
    let horizon: Vec3 = vec3(1.08, 0.86, 0.62);
    let h_blend: f32 = pow(1.0 - y, 3.2);
    let z_blend: f32 = pow(y, 0.55);
    let mut sky: Vec3 = mix(mid_sky, zenith, z_blend);
    sky = mix(sky, horizon, h_blend);

    let mie_wide: f32 = pow(sun_dot, 5.0) * 0.45;
    let mie_tight: f32 = pow(sun_dot, 48.0) * 1.65;
    let sun_disk: f32 = smoothstep(0.9982, 0.9995, sun_dot) * 18.0;
    sky += vec3(1.05, 0.84, 0.52) * mie_wide
        + vec3(1.15, 0.98, 0.72) * mie_tight
        + vec3(1.20, 1.08, 0.86) * sun_disk;

    let clouds: Vec4 = eval_clouds(rd, sun_dir, time);
    mix(sky, clouds.xyz(), clouds.w)
}

/// Warm tropical Caribbean horizon haze & aerial perspective.
#[gpu::helper]
pub fn fog_apply(col: Vec3, dist: f32, rd: Vec3, sun_dir: Vec3) -> Vec3 {
    let sun_dot: f32 = dot(rd, sun_dir).max(0.0);
    let fog_cool: Vec3 = vec3(0.42, 0.72, 0.84);
    let fog_warm: Vec3 = vec3(1.08, 0.88, 0.64);
    let fog_col: Vec3 = mix(fog_cool, fog_warm, pow(sun_dot, 3.5) * 0.65);
    let fog_f: f32 = 1.0 - exp(-dist * 0.0036);
    mix(col, fog_col, fog_f.clamp(0.0, 0.86))
}

// =============================================================================
// 4. Stylized Sea-of-Thieves Terrain, Caustics, Ocean, Hardware-RT & Underwater Shaders
// =============================================================================

/// Dancing underwater symbolic caustics driven by exact `grad_caribbean_ocean_p`!
#[gpu::helper]
pub fn eval_caustics(bed_p: Vec3, sun_dir: Vec3, time: f32) -> f32 {
    let depth: f32 = (-bed_p.y).max(0.05);
    let proj: f32 = depth / sun_dir.y.max(0.32);
    let s_xz: Vec2 = vec2(bed_p.x + sun_dir.x * proj, bed_p.z + sun_dir.z * proj);
    let gw: Vec3 = grad_caribbean_ocean_p(vec3(s_xz.x, s_xz.y, time));
    let slope: f32 = length(vec2(gw.x, gw.y));
    let focus: f32 = (1.0 - slope * 1.35 + abs(gw.z) * 0.85).clamp(0.0, 1.0);

    let w_uv: Vec2 = s_xz * 0.72 + vec2(gw.x, gw.y) * 1.55;
    let c1: f32 = abs(sin(w_uv.x * 1.5 + sin(w_uv.y * 1.3 + time * 1.6) * 1.4 + time));
    let c2: f32 = abs(cos(w_uv.y * 1.7 - sin(w_uv.x * 1.4 - time * 1.3) * 1.3 - time * 0.8));
    let web: f32 = pow((1.0 - c1.min(c2)).clamp(0.0, 1.0), 4.0);
    let atten: f32 = exp(-depth * 0.09);
    (web * 1.55 * (0.45 + 0.85 * focus) + pow(focus, 3.0) * 0.35) * atten
}

/// Stylized Tropical Treasure Island shader (golden beaches, terracotta cliffs, lush tropical grass)
/// powered by exact symbolic `grad_island_height_xz` + hardware-RT shadows!
#[gpu::helper]
pub fn shade_island(
    p: Vec3,
    grad_h: Vec2,
    view_d: Vec3,
    sun_dir: Vec3,
    shadow: f32,
) -> Vec3 {
    let slope: f32 = length(grad_h);
    let n: Vec3 = normalize(vec3(-grad_h.x, 1.0, -grad_h.y));
    let xz: Vec2 = vec2(p.x, p.z);
    let macro_n: f32 = value_noise_2d(xz * 0.14);
    let detail_n: f32 = value_noise_2d(xz * 0.75);
    let strata: f32 = 0.5 + 0.5 * sin(p.y * 1.85 + macro_n * 2.5);

    // Warm golden Caribbean sand -> vibrant lush tropical grass -> sculpted terracotta/sandstone cliffs!
    let sand_col: Vec3 = mix(vec3(0.86, 0.74, 0.48), vec3(0.76, 0.62, 0.38), detail_n);
    let grass_col: Vec3 = mix(vec3(0.14, 0.44, 0.14), vec3(0.26, 0.58, 0.18), macro_n * 0.7 + detail_n * 0.3);
    let cliff_lo: Vec3 = vec3(0.46, 0.32, 0.24);
    let cliff_hi: Vec3 = vec3(0.68, 0.50, 0.36);
    let cliff_col: Vec3 = mix(cliff_lo, cliff_hi, strata * 0.65 + detail_n * 0.25);

    let grass_mask: f32 = smoothstep(2.0, 4.4, p.y);
    let mut albedo: Vec3 = mix(sand_col, grass_col, grass_mask);
    let cliff_mask: f32 = smoothstep(0.44, 0.82, slope + (macro_n - 0.5) * 0.14) * smoothstep(0.9, 2.5, p.y);
    albedo = mix(albedo, cliff_col, cliff_mask);

    let mut rough: f32 = mix(0.76, 0.68, cliff_mask);
    // Wet darkened glossy shoreline rim right along the waves!
    let wet_mask: f32 = 1.0 - smoothstep(-0.15, 1.15, p.y);
    albedo = mix(albedo, albedo * 0.56, wet_mask);
    rough = mix(rough, 0.12, wet_mask);

    let sun_col: Vec3 = vec3(2.45, 2.05, 1.52);
    let sky_amb: Vec3 = vec3(0.24, 0.48, 0.66);
    let gnd_amb: Vec3 = vec3(0.18, 0.16, 0.11);
    let ndl: f32 = dot(n, sun_dir).max(0.0);
    let spec: Vec3 = ggx_spec(n, view_d, sun_dir, rough, Vec3::splat(0.04));
    let mut col: Vec3 = sun_col * (albedo * (1.0 / 3.14159265) + spec) * (ndl * shadow);
    let hemi: f32 = n.y * 0.5 + 0.5;
    col += albedo * mix(gnd_amb, sky_amb, hemi) * 0.52;

    // Luminous turquoise ocean bounce onto beach cliffs!
    let sea_bounce: f32 = exp(-p.y.max(0.0) * 0.15) * (0.5 - 0.5 * n.y).clamp(0.0, 1.0);
    col += albedo * vec3(0.08, 0.62, 0.66) * (sea_bounce * 0.36);
    col
}

/// Sunlit shallow turquoise coral sand & reef seabed shader with blazing symbolic caustics!
#[gpu::helper]
pub fn shade_seabed(p: Vec3, sun_dir: Vec3, time: f32) -> Vec3 {
    let xz: Vec2 = vec2(p.x, p.z);
    let gh: Vec2 = grad_island_height_xz(xz);
    let n: Vec3 = normalize(vec3(-gh.x, 1.0, -gh.y));
    let detail_n: f32 = value_noise_2d(xz * 0.65);
    let ripple: f32 = 0.5 + 0.5 * sin(p.x * 2.8 + p.z * 2.1 + detail_n * 3.0);

    let sand: Vec3 = mix(vec3(0.76, 0.72, 0.52), vec3(0.56, 0.62, 0.50), ripple * 0.5 + detail_n * 0.3);
    let coral: Vec3 = vec3(0.16, 0.48, 0.44);
    let albedo: Vec3 = mix(sand, coral, smoothstep(0.22, 0.62, length(gh)) * 0.55);

    let caustic: f32 = eval_caustics(p, sun_dir, time);
    let depth: f32 = (-p.y).max(0.05);
    let beer_down: Vec3 = vec3(exp(-depth * 0.24), exp(-depth * 0.068), exp(-depth * 0.048));
    let ndl: f32 = dot(n, normalize(vec3(sun_dir.x * 0.5, 0.92, sun_dir.z * 0.5))).max(0.0);
    let sun_u: Vec3 = vec3(1.95, 1.78, 1.45) * beer_down;
    let amb_u: Vec3 = vec3(0.05, 0.28, 0.36) * (0.45 + 0.55 * n.y.max(0.0));
    albedo * (amb_u + sun_u * (ndl * 0.68 + caustic * 2.35 * (0.35 + 0.65 * n.y.max(0.0))))
}

/// Shades a Hardware-RT triangle hit on any of our 7 stylized Sea-of-Thieves 3D meshes using
/// exact object-space coordinates `obj_p`, world normal `n`, and hardware-RT shadow `shadow`!
#[gpu::helper]
pub fn shade_rt_hit(
    obj_p: Vec3,
    n: Vec3,
    view_d: Vec3,
    sun_dir: Vec3,
    albedo_rough: Vec4,
    emissive_meta: Vec4,
    mat_shadow: Vec4,
) -> Vec3 {
    let mat_kind: u32 = to_u32(mat_shadow.x);
    let shadow: f32 = mat_shadow.y;
    let time: f32 = mat_shadow.z;

    if mat_kind == 5u32 {
        // Emissive lantern, fiery explosion puff, or glowing enemy magma cannonball!
        let ndv_e: f32 = dot(n, view_d).clamp(0.0, 1.0);
        let core: f32 = 0.65 + 0.65 * ndv_e;
        return emissive_meta.xyz() * core;
    }

    let mut albedo: Vec3 = albedo_rough.xyz();
    let mut rough: f32 = albedo_rough.w;
    let mut metal: f32 = 0.0;
    let mut sss_col: Vec3 = Vec3::splat(0.0);
    let mut emit: Vec3 = emissive_meta.xyz();

    if mat_kind == 0u32 {
        // Player Pirate Sloop weathered teak planking + lighter pine deck + brass trim!
        let plank: f32 = sin(obj_p.y * 16.0 + sin(obj_p.z * 2.2) * 0.5);
        let grain: f32 = 0.5 + 0.5 * sin(obj_p.z * 9.0 + obj_p.x * 14.0);
        let seam: f32 = smoothstep(-0.92, -0.78, plank);
        let teak: Vec3 = mix(vec3(0.24, 0.13, 0.065), vec3(0.36, 0.21, 0.105), grain) * (0.72 + 0.28 * seam);
        let deck_pine: Vec3 = mix(vec3(0.46, 0.31, 0.17), vec3(0.56, 0.39, 0.22), 0.5 + 0.5 * sin(obj_p.x * 18.0));
        let is_deck: f32 = smoothstep(0.75, 0.92, n.y) * smoothstep(0.45, 0.72, obj_p.y) * (1.0 - smoothstep(1.45, 1.65, obj_p.y));
        albedo = mix(teak, deck_pine, is_deck);
        // Subtle crimson & gold gunwale trim band along the upper hull!
        let trim_band: f32 = smoothstep(1.18, 1.24, obj_p.y) * (1.0 - smoothstep(1.36, 1.44, obj_p.y));
        albedo = mix(albedo, vec3(0.62, 0.14, 0.11), trim_band * 0.75);
        rough = mix(0.62, 0.45, trim_band);
    } else if mat_kind == 6u32 {
        // Charred dark-ebony Skeleton Galleon hull with eerie sea-green curse trim!
        let plank: f32 = 0.5 + 0.5 * sin(obj_p.y * 15.0);
        let dark_wood: Vec3 = mix(vec3(0.055, 0.058, 0.068), vec3(0.11, 0.10, 0.12), plank);
        let trim: f32 = smoothstep(1.15, 1.24, obj_p.y) * (1.0 - smoothstep(1.38, 1.48, obj_p.y));
        albedo = mix(dark_wood, vec3(0.10, 0.36, 0.28), trim * 0.85);
        rough = 0.55;
        emit += vec3(0.06, 0.55, 0.38) * (trim * (0.45 + 0.25 * sin(time * 3.0 + obj_p.z)));
    } else if mat_kind == 1u32 {
        // Billowing woven cloth sail: vertical stitched panels + sunlit cream SSS (or Skeleton crimson-black!)
        let panel: f32 = smoothstep(-0.94, -0.80, sin(obj_p.x * 6.5));
        let weave: f32 = 0.92 + 0.08 * sin(obj_p.y * 28.0);
        let is_skel: f32 = emissive_meta.w;
        if is_skel > 0.5 {
            // Iconic Skeleton Galleon tattered crimson-black sail with bone-gold stripe!
            let stripe: f32 = smoothstep(0.28, 0.36, abs(obj_p.x)) * (1.0 - smoothstep(0.85, 0.95, abs(obj_p.x)));
            let c_sail: Vec3 = mix(vec3(0.075, 0.065, 0.085), vec3(0.48, 0.07, 0.08), stripe);
            albedo = c_sail * (0.78 + 0.22 * panel) * weave;
            sss_col = vec3(0.35, 0.05, 0.05);
        } else {
            // Joyful sunlit cream-gold Pirate Sloop sail with crimson blaze pennant stripe!
            let center_stripe: f32 = 1.0 - smoothstep(0.45, 0.56, abs(obj_p.x));
            let c_sail: Vec3 = mix(vec3(0.95, 0.88, 0.72), vec3(0.76, 0.16, 0.12), center_stripe * 0.82);
            albedo = c_sail * (0.86 + 0.14 * panel) * weave;
            sss_col = vec3(0.92, 0.74, 0.42);
        }
        rough = 0.78;
    } else if mat_kind == 2u32 {
        // Turned Pirate Cannon (wooden carriage below y=0.05, gleaming iron & brass rings above!)
        if obj_p.y < 0.04 {
            albedo = vec3(0.30, 0.17, 0.09);
            rough = 0.64;
            metal = 0.0;
        } else {
            let ring_band: f32 = smoothstep(0.72, 0.88, sin(obj_p.z * 9.5));
            albedo = mix(albedo_rough.xyz(), vec3(0.88, 0.66, 0.24), ring_band * 0.65);
            rough = mix(0.24, 0.16, ring_band);
            metal = 0.92;
        }
    } else if mat_kind == 3u32 {
        // Ornate Brass-Banded Gold Treasure Chest!
        let strap_x: f32 = smoothstep(0.36, 0.40, abs(obj_p.x));
        let lock_x: f32 = 1.0 - smoothstep(0.07, 0.10, abs(obj_p.x));
        let seam_y: f32 = 1.0 - smoothstep(0.03, 0.06, abs(obj_p.y - 0.50));
        let brass: f32 = strap_x.max(lock_x).max(seam_y);
        albedo = mix(vec3(0.28, 0.13, 0.06), vec3(0.98, 0.76, 0.24), brass);
        rough = mix(0.54, 0.14, brass);
        metal = brass * 0.92;
        emit += vec3(1.15, 0.78, 0.16) * (seam_y * 0.85 + lock_x * 0.35);
    } else if mat_kind == 4u32 {
        // Stylized Tropical Palm Tree (curved ringed bark trunk vs lush translucent green fronds!)
        let d_crown: f32 = length(vec2(obj_p.x - 0.82, obj_p.z));
        let is_frond: bool = obj_p.y > 4.45 || (obj_p.y > 3.1 && d_crown > 0.36);
        if is_frond {
            let vein: f32 = 0.5 + 0.5 * sin(d_crown * 12.0 + obj_p.x * 5.0);
            albedo = mix(vec3(0.11, 0.42, 0.11), vec3(0.30, 0.66, 0.16), vein);
            rough = 0.56;
            sss_col = vec3(0.28, 0.65, 0.14);
        } else {
            let bark_ring: f32 = 0.5 + 0.5 * sin(obj_p.y * 11.0);
            albedo = mix(vec3(0.24, 0.16, 0.09), vec3(0.38, 0.26, 0.15), bark_ring);
            rough = 0.78;
        }
    }

    let f0: Vec3 = mix(Vec3::splat(0.04), albedo, metal);
    let diff_scale: f32 = 1.0 - metal;
    let sun_col: Vec3 = vec3(2.45, 2.08, 1.56);
    let ndl: f32 = dot(n, sun_dir).max(0.0);
    let spec: Vec3 = ggx_spec(n, view_d, sun_dir, rough, f0);
    let diff: Vec3 = albedo * (diff_scale * (1.0 / 3.14159265));
    let mut col: Vec3 = sun_col * (diff + spec) * (ndl * shadow);

    // Translucent sunlit cloth & palm-frond subsurface scattering!
    let back_sun: f32 = dot(-n, sun_dir).max(0.0) * 0.55 + pow(dot(-view_d, sun_dir).max(0.0), 3.0) * 0.45;
    col += sss_col * sun_col * (back_sun * 0.34 * (0.4 + 0.6 * shadow));

    // Caribbean sky + turquoise sea bounce hemisphere lighting!
    let hemi: f32 = n.y * 0.5 + 0.5;
    let amb: Vec3 = mix(vec3(0.08, 0.34, 0.38), vec3(0.28, 0.52, 0.74), hemi);
    col += albedo * amb * (0.42 + 0.22 * diff_scale);

    // Metallic sky specular reflection!
    if metal > 0.1 {
        let refl_d: Vec3 = reflect(-view_d, n);
        let env_c: Vec3 = eval_sky(refl_d, sun_dir, time);
        let fres: Vec3 = fresnel_schlick(dot(n, view_d).clamp(0.0, 1.0), f0);
        col += env_c * fres * (metal * 0.65);
    }

    col + emit
}

/// Iconic Sea-of-Thieves Caribbean Ocean Shader powered by exact symbolic `grad_caribbean_ocean_p`:
/// - Rich emerald-teal troughs -> shallow turquoise lagoons -> vivid sunlit aquamarine wave-crest SSS!
/// - Real hardware-RT reflection tint blended directly onto the rolling wave normal (`rt_refl` param)!
/// - White lace sea-foam along steep crests, island beaches, sloop V-wake & cannonball splash rings!
#[gpu::helper]
pub fn shade_caribbean_ocean(
    p: Vec3,
    n: Vec3,
    wave_meta: Vec4,
    rd: Vec3,
    sun_dir: Vec3,
    refl_col: Vec3,
    wake_splash_sh: Vec4,
) -> Vec3 {
    let time: f32 = wave_meta.x;
    let vy: f32 = wave_meta.y;
    let slope_w: f32 = wave_meta.z;
    let wake_foam: f32 = wake_splash_sh.x;
    let splash_foam: f32 = wake_splash_sh.y;
    let ship_shadow: f32 = wake_splash_sh.z;

    let view_d: Vec3 = -rd;
    let ndv: f32 = dot(n, view_d).clamp(0.001, 1.0);
    let xz: Vec2 = vec2(p.x, p.z);

    // 1. Shallow coral lagoon seabed refraction & caustics around islands!
    let bed_h: f32 = island_height(xz);
    let v_depth: f32 = (p.y - bed_h).max(0.02);
    let deep_teal: Vec3 = vec3(0.012, 0.17, 0.23);
    let mid_turq: Vec3 = vec3(0.022, 0.36, 0.44);
    let shallow_aqua: Vec3 = vec3(0.095, 0.66, 0.64);
    let mut water_body: Vec3 = mix(
        mix(shallow_aqua, mid_turq, smoothstep(0.6, 3.8, v_depth)),
        deep_teal,
        smoothstep(3.5, 8.2, v_depth),
    );
    if v_depth < 6.5 {
        let mut refr_d: Vec3 = refract(rd, n, 0.75);
        if dot(refr_d, refr_d) < 0.001 {
            refr_d = normalize(vec3(rd.x * 0.4, -0.9, rd.z * 0.4));
        } else {
            refr_d = normalize(refr_d);
        }
        let path_len: f32 = (v_depth / (-refr_d.y).max(0.28)).min(10.0);
        let bed_p: Vec3 = p + refr_d * path_len;
        let bed_c: Vec3 = shade_seabed(bed_p, sun_dir, time);
        let beer: Vec3 = vec3(exp(-path_len * 0.40), exp(-path_len * 0.11), exp(-path_len * 0.08));
        water_body = mix(water_body, bed_c * beer, (beer.y * 0.92).clamp(0.0, 1.0));
    }

    // 2. Iconic Sea-of-Thieves backlit luminous aquamarine/jade wave-crest SSS!
    let crest_h: f32 = (p.y + 0.15).clamp(0.0, 1.4);
    let sun_fwd: f32 = pow(dot(rd, sun_dir).max(0.0), 2.2);
    let grazing: f32 = pow(1.0 - ndv, 2.0);
    let sss: f32 = smoothstep(0.06, 0.75, crest_h)
        * (0.55 + 1.45 * sun_fwd)
        * (0.45 + 0.85 * grazing)
        * (0.55 + 0.70 * slope_w)
        * (0.35 + 0.65 * ship_shadow);
    water_body += vec3(0.04, 0.92, 0.72) * (sss * 0.88);
    water_body *= 0.56 + 0.44 * ship_shadow;

    // 3. Fresnel blend with real hardware-RT reflection + dual-lobe GGX tropical sun glitter!
    let fres: Vec3 = fresnel_schlick(ndv, Vec3::splat(0.025));
    let mut col: Vec3 = mix(water_body, refl_col, fres.x.clamp(0.05, 0.92));

    let spec_sharp: Vec3 = ggx_spec(n, view_d, sun_dir, 0.036, Vec3::splat(0.05));
    let spec_wide: Vec3 = ggx_spec(n, view_d, sun_dir, 0.14, Vec3::splat(0.035));
    let ndl_w: f32 = dot(n, sun_dir).max(0.0);
    col += (spec_sharp * 1.35 + spec_wide * 0.36)
        * vec3(3.2, 2.55, 1.72)
        * ((ndl_w * 1.15 + 0.15) * ship_shadow);

    // 4. Stylized crisp white lace sea-foam (island beaches + wave crests + sloop V-wake + splashes)!
    let foam_n: f32 = value_noise_2d(xz * 1.15 + vec2(time * 0.36, -time * 0.28));
    let shore_wave: f32 = 0.5 + 0.5 * sin(v_depth * 13.0 - time * 3.6 + foam_n * 4.0);
    let shore_foam: f32 = (1.0 - smoothstep(0.05, 0.62, v_depth))
        * smoothstep(0.24, 0.72, shore_wave * 0.62 + foam_n * 0.55);
    let crest_foam: f32 =
        smoothstep(0.44, 0.80, vy * 0.78 + slope_w * 0.72 + (foam_n - 0.5) * 0.24);
    let total_foam: f32 =
        (shore_foam * 0.90 + crest_foam * 0.45 + wake_foam * 0.92 + splash_foam * 0.92).clamp(0.0, 0.95);
    let foam_col: Vec3 = vec3(1.04, 1.02, 0.96) * (0.72 + 0.28 * ship_shadow);
    mix(col, foam_col, total_foam)
}

/// Above-water adaptive raymarcher for the symbolic Caribbean ocean + 5 Tropical Islands.
/// Stops cleanly at `max_t` (which is the hardware-RT hit distance `t_rt`)!
/// Returns `vec4(hit_p.x, hit_p.y, hit_p.z, hit_kind)` where `0 = miss, 1 = island, 2 = ocean`.
#[gpu::helper]
pub fn march_above_water(
    ro: Vec3,
    rd: Vec3,
    max_t: f32,
    splash0: Vec4,
    splash1: Vec4,
    time: f32,
) -> Vec4 {
    let mut dist: f32 = 0.18;
    let mut p: Vec3 = ro + rd * dist;
    let mut prev_p: Vec3 = p;
    let init_xz: Vec2 = vec2(p.x, p.z);
    let mut prev_w: f32 = p.y
        - (caribbean_ocean(vec3(init_xz.x, init_xz.y, time))
            + splash_wave_height(init_xz, splash0)
            + splash_wave_height(init_xz, splash1));
    let mut hit_kind: f32 = 0.0;

    for _step in 0u32..68u32 {
        if dist >= max_t {
            break;
        }
        let xz: Vec2 = vec2(p.x, p.z);
        let h_t: f32 = island_height(xz);
        let h_above: f32 = p.y - h_t;

        // 1. Check rolling ocean + splash rings when near sea level (`y < 2.2 m`)!
        let mut cur_w: f32 = p.y;
        if p.y < 2.2 {
            let wy: f32 = caribbean_ocean(vec3(xz.x, xz.y, time))
                + splash_wave_height(xz, splash0)
                + splash_wave_height(xz, splash1);
            cur_w = p.y - wy;
            if cur_w <= 0.0 && prev_w > 0.0 {
                let frac_w: f32 = (prev_w / (prev_w - cur_w + 0.0001)).clamp(0.0, 1.0);
                let wp: Vec3 = mix(prev_p, p, frac_w);
                if wp.y > island_height(vec2(wp.x, wp.z)) {
                    p = wp;
                    hit_kind = 2.0;
                    break;
                }
            }
        }

        // 2. Island crossing with 4-step binary bisection for crisp cliffs & golden beaches!
        if h_above <= 0.0 {
            let mut lo: Vec3 = prev_p;
            let mut hi: Vec3 = p;
            for _b in 0u32..4u32 {
                let mid: Vec3 = (lo + hi) * 0.5;
                if mid.y - island_height(vec2(mid.x, mid.z)) > 0.0 {
                    lo = mid;
                } else {
                    hi = mid;
                }
            }
            p = (lo + hi) * 0.5;
            hit_kind = 1.0;
            break;
        }

        let mut dt: f32 = h_above * 0.48;
        if p.y > 2.2 && rd.y < -0.015 {
            dt = dt.min(((p.y - 1.55) / (-rd.y)).max(0.22));
        }
        dt = dt.clamp(0.14 + dist * 0.011, 5.8);
        if dist + dt > max_t {
            dt = max_t - dist + 0.02;
        }
        prev_p = p;
        prev_w = cur_w;
        p += rd * dt;
        dist += dt;
    }

    vec4(p.x, p.y, p.z, hit_kind)
}

/// Underwater adaptive raymarcher stopping at `max_t` (so hardware-RT sloop keel & chests occlude cleanly!).
/// Returns `vec4(hit_p.x, hit_p.y, hit_p.z, hit_kind)` where `0 = water fog, 1 = seabed, 2 = ocean underside`.
#[gpu::helper]
pub fn march_underwater(
    ro: Vec3,
    rd: Vec3,
    max_t: f32,
    splash0: Vec4,
    splash1: Vec4,
    time: f32,
) -> Vec4 {
    let mut dist: f32 = 0.12;
    let mut p: Vec3 = ro + rd * dist;
    let mut prev_p: Vec3 = p;
    let mut hit_kind: f32 = 0.0;

    for _step in 0u32..48u32 {
        if dist >= max_t {
            break;
        }
        let xz: Vec2 = vec2(p.x, p.z);
        let wy: f32 = caribbean_ocean(vec3(xz.x, xz.y, time))
            + splash_wave_height(xz, splash0)
            + splash_wave_height(xz, splash1);
        let under_surf: f32 = wy - p.y;
        if under_surf <= 0.0 {
            let mut lo: Vec3 = prev_p;
            let mut hi: Vec3 = p;
            for _b in 0u32..3u32 {
                let mid: Vec3 = (lo + hi) * 0.5;
                let mxz: Vec2 = vec2(mid.x, mid.z);
                let mw: f32 = caribbean_ocean(vec3(mxz.x, mxz.y, time))
                    + splash_wave_height(mxz, splash0)
                    + splash_wave_height(mxz, splash1);
                if mw - mid.y > 0.0 {
                    lo = mid;
                } else {
                    hi = mid;
                }
            }
            p = (lo + hi) * 0.5;
            hit_kind = 2.0;
            break;
        }

        let fh: f32 = island_height(xz);
        let above_bed: f32 = p.y - fh;
        if above_bed <= 0.0 {
            let mut lo: Vec3 = prev_p;
            let mut hi: Vec3 = p;
            for _b in 0u32..3u32 {
                let mid: Vec3 = (lo + hi) * 0.5;
                if mid.y - island_height(vec2(mid.x, mid.z)) > 0.0 {
                    lo = mid;
                } else {
                    hi = mid;
                }
            }
            p = (lo + hi) * 0.5;
            hit_kind = 1.0;
            break;
        }

        let mut dt: f32 = above_bed * 0.54;
        if rd.y > 0.015 {
            dt = dt.min((under_surf / rd.y).max(0.10));
        }
        dt = dt.clamp(0.10 + dist * 0.012, 3.2);
        if dist + dt > max_t {
            dt = max_t - dist + 0.02;
        }
        prev_p = p;
        p += rd * dt;
        dist += dt;
    }

    vec4(p.x, p.y, p.z, hit_kind)
}

/// Volumetric underwater crepuscular sun shafts driven directly by overhead `grad_caribbean_ocean_p`!
#[gpu::helper]
pub fn eval_underwater_godrays(
    ro: Vec3,
    rd: Vec3,
    max_t: f32,
    sun_dir: Vec3,
    time: f32,
) -> Vec3 {
    let march_len: f32 = max_t.min(36.0);
    if march_len < 0.6 {
        return Vec3::splat(0.0);
    }
    let step_t: f32 = march_len / 10.0;
    let sun_fwd: f32 = 0.38 + 0.90 * pow(dot(rd, sun_dir).max(0.0), 2.2);
    let mut accum: Vec3 = Vec3::splat(0.0);
    let mut t: f32 = step_t * 0.5;
    for _i in 0u32..10u32 {
        let sp: Vec3 = ro + rd * t;
        let depth: f32 = (-sp.y).max(0.0);
        let proj: f32 = depth / sun_dir.y.max(0.30);
        let surf_xz: Vec2 = vec2(sp.x + sun_dir.x * proj, sp.z + sun_dir.z * proj);
        let gw: Vec3 = grad_caribbean_ocean_p(vec3(surf_xz.x, surf_xz.y, time));
        let slope: f32 = length(vec2(gw.x, gw.y));
        let shaft: f32 = pow((1.0 - slope * 1.40 + abs(gw.z) * 0.72).clamp(0.0, 1.0), 3.2);
        let atten: f32 = exp(-depth * 0.14) * exp(-t * 0.045);
        let shaft_col: Vec3 = mix(vec3(0.16, 0.86, 0.88), vec3(1.20, 1.05, 0.68), exp(-depth * 0.24));
        accum += shaft_col * (shaft * atten * step_t * 0.055 * sun_fwd);
        t += step_t;
    }
    accum
}

/// Shimmering vertical golden treasure glint beacon rising from each unplundered Gold Chest!
#[gpu::helper]
pub fn eval_treasure_beacon(
    ro: Vec3,
    rd: Vec3,
    max_t: f32,
    beacon: Vec4,
    time: f32,
) -> Vec3 {
    if beacon.w < 0.5 {
        return Vec3::splat(0.0);
    }
    let rc: Vec3 = beacon.xyz();
    let ro2: Vec2 = vec2(ro.x, ro.z);
    let rd2: Vec2 = vec2(rd.x, rd.z);
    let rc2: Vec2 = vec2(rc.x, rc.z);
    let rd2_len2: f32 = dot(rd2, rd2);
    if rd2_len2 <= 0.0004 {
        return Vec3::splat(0.0);
    }
    let t_beam: f32 = dot(rc2 - ro2, rd2) / rd2_len2;
    if t_beam <= 0.5 || t_beam >= max_t {
        return Vec3::splat(0.0);
    }
    let bp: Vec3 = ro + rd * t_beam;
    let xz_d: f32 = length(vec2(bp.x - rc.x, bp.z - rc.z));
    let dy: f32 = bp.y - rc.y;
    if xz_d > 2.2 || dy < -0.5 || dy > 32.0 {
        return Vec3::splat(0.0);
    }
    let v_env: f32 = smoothstep(-0.5, 1.2, dy) * (1.0 - smoothstep(6.0, 32.0, dy));
    let shimmer: f32 = 0.72 + 0.28 * sin(dy * 0.9 - time * 3.8 + rc.x * 0.2);
    let core: f32 = exp(-xz_d * xz_d * 5.2) * v_env * shimmer;
    let glint_orb: f32 = exp(-(xz_d * xz_d + (dy - 1.1) * (dy - 1.1)) * 1.4) * (0.75 + 0.25 * sin(time * 5.0));
    let atten: f32 = exp(-t_beam * 0.0028);
    let mut b_col: Vec3 = vec3(2.35, 1.72, 0.42);
    if beacon.w > 1.5 {
        // Floating Captain's Chest from sunk Skeleton Galleon -> emerald-gold ghostly glint!
        b_col = vec3(0.55, 2.35, 1.45);
    }
    b_col * ((core * 0.44 + glint_orb * 0.95) * atten)
}

// =============================================================================
// 5. Tone Mapping, Color Space & Crisp Nautical Brass HUD (Pass 2, Zero Font Deps)
// =============================================================================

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
pub fn sd_round_box(p: Vec2, half_b: Vec2, r: f32) -> f32 {
    let q: Vec2 = vec2(abs(p.x) - half_b.x + r, abs(p.y) - half_b.y + r);
    let q_pos: Vec2 = vec2(q.x.max(0.0), q.y.max(0.0));
    length(q_pos) + q.x.max(q.y).min(0.0) - r
}

/// Clean Readable Nautical Brass HUD composited directly in Pass 2:
/// 1. Center Brass Aiming Reticle (turns blazing crimson-gold when aimed near a Skeleton Galleon!)
/// 2. Top-Edge Brass Compass Bar: Gold Diamond -> nearest Chest + Crimson Triangle -> nearest Galleon!
/// 3. Top-Center Voyage Progress: 5 Gold Chest Pills (left) + 3 Crimson Galleon Skull Pills (right)!
/// 4. Bottom-Left: Sail Trim Bar (cream-gold; switches to Cyan Oxygen Bar when swimming underwater!)
/// 5. Bottom-Right: Hull Integrity Bar (emerald-gold) + Blazing Gold Cannon Ready Pip!
#[gpu::helper]
pub fn overlay_nautical_hud(
    base_col: Vec3,
    px_wh: Vec4,
    hud_bars: Vec4,
    compass: Vec4,
    fx_time: Vec4,
    progress_bits: u32,
) -> Vec3 {
    let px: f32 = px_wh.x;
    let py: f32 = px_wh.y;
    let w: f32 = px_wh.z;
    let h: f32 = px_wh.w;
    let scale: f32 = (h / 900.0).clamp(0.85, 2.2);
    let time: f32 = fx_time.x;
    let hit_flash: f32 = fx_time.y;
    let underwater: f32 = compass.w;

    let mut col: Vec3 = base_col;

    // 1. Center Brass Aiming Reticle (crimson-gold lock when aimed at Skeleton Galleon + hit X flash!)
    let rx: f32 = (px - w * 0.5) / scale;
    let ry: f32 = (py - h * 0.5) / scale;
    let d_ret: f32 = length(vec2(rx, ry));
    if d_ret < 22.0 {
        let aim_lock: f32 = compass.z.clamp(0.0, 1.0);
        let ring: f32 = exp(-abs(d_ret - 9.0) * 1.45);
        let dot_c: f32 = exp(-d_ret * d_ret * 0.65);
        let tick_h: f32 = exp(-abs(ry) * 1.8) * smoothstep(5.0, 7.0, abs(rx)) * (1.0 - smoothstep(13.0, 16.0, abs(rx)));
        let tick_v: f32 = exp(-abs(rx) * 1.8) * smoothstep(5.0, 7.0, abs(ry)) * (1.0 - smoothstep(13.0, 16.0, abs(ry)));
        let brass: Vec3 = vec3(1.15, 0.96, 0.62);
        let lock_c: Vec3 = vec3(2.45, 0.52, 0.18);
        let ret_col: Vec3 = mix(brass, lock_c, aim_lock);
        let alpha: f32 = (ring * (0.45 + 0.45 * aim_lock) + dot_c * 0.62 + (tick_h + tick_v) * 0.48).clamp(0.0, 0.94);
        col = mix(col, ret_col, alpha);
        if hit_flash > 0.02 {
            let diag1: f32 = exp(-abs(rx - ry) * 1.4);
            let diag2: f32 = exp(-abs(rx + ry) * 1.4);
            let hit_x: f32 = (diag1 + diag2) * smoothstep(4.0, 7.0, d_ret) * (1.0 - smoothstep(14.0, 18.0, d_ret));
            col += vec3(2.6, 1.65, 0.30) * (hit_x * hit_flash * 1.25);
        }
    }

    // 2. Top-Edge Brass Compass Bar: Gold Diamond (Chest) + Crimson Triangle (Galleon)!
    let comp_y: f32 = 22.0 * scale;
    let dy_comp: f32 = (py - comp_y) / scale;
    let dx_mid: f32 = (px - w * 0.5) / scale;
    if abs(dy_comp) < 14.0 && abs(dx_mid) < 185.0 {
        let track: f32 = exp(-abs(dy_comp) * 2.0) * (1.0 - smoothstep(140.0, 175.0, abs(dx_mid))) * 0.36;
        col = mix(col, vec3(0.95, 0.80, 0.48), track);

        // Gold Diamond -> nearest unplundered Treasure Chest
        if compass.x < 9.0 {
            let ca: f32 = (compass.x / 1.25).clamp(-1.0, 1.0);
            let cdx: f32 = dx_mid - ca * 150.0;
            let d_dia: f32 = abs(cdx) + abs(dy_comp);
            let fill_d: f32 = 1.0 - smoothstep(4.5, 5.8, d_dia);
            let halo_d: f32 = exp(-d_dia * 0.34) * 0.55;
            col += vec3(2.15, 1.55, 0.32) * halo_d;
            col = mix(col, vec3(2.45, 1.95, 0.52), fill_d * 0.96);
        }

        // Crimson Triangle -> nearest active Skeleton Galleon
        if compass.y < 9.0 {
            let ga: f32 = (compass.y / 1.25).clamp(-1.0, 1.0);
            let gdx: f32 = dx_mid - ga * 150.0;
            let tri_h: f32 = dy_comp + 4.5;
            let in_tri: bool = tri_h >= 0.0 && tri_h <= 9.5 && abs(gdx) <= tri_h * 0.68;
            let d_tri: f32 = length(vec2(gdx, dy_comp));
            col += vec3(2.0, 0.22, 0.16) * (exp(-d_tri * 0.35) * 0.48);
            if in_tri {
                col = mix(col, vec3(2.55, 0.32, 0.22), 0.95);
            }
        }
    }

    // 3. Top-Center Voyage Progress: 5 Gold Chest Pills (left) + 3 Crimson Galleon Skull Pills (right)!
    let pips_y: f32 = 46.0 * scale;
    let dy_pips: f32 = (py - pips_y) / scale;
    if abs(dy_pips) < 14.0 && abs(dx_mid) < 180.0 {
        for i in 0u32..5u32 {
            let pip_x: f32 = -132.0 + to_f32(i) * 26.0;
            let d_pip: f32 = sd_round_box(vec2(dx_mid - pip_x, dy_pips), vec2(9.8, 3.6), 2.8);
            let done: bool = ((progress_bits >> i) & 1u32) != 0u32;
            if d_pip < 6.0 {
                let inside: f32 = 1.0 - smoothstep(-0.6, 0.6, d_pip);
                let rim: f32 = exp(-abs(d_pip) * 1.9);
                if done {
                    let gold: Vec3 = vec3(2.35, 1.68, 0.32);
                    col += gold * (exp(-d_pip.max(0.0) * 0.55) * 0.35);
                    col = mix(col, gold, inside * 0.96);
                } else {
                    col = mix(col, col * 0.32 + vec3(0.10, 0.08, 0.04), inside * 0.58);
                    col = mix(col, vec3(0.95, 0.78, 0.38), rim * 0.52);
                }
            }
        }
        for j in 0u32..3u32 {
            let pip_x: f32 = 42.0 + to_f32(j) * 32.0;
            let d_pip: f32 = sd_round_box(vec2(dx_mid - pip_x, dy_pips), vec2(11.5, 4.0), 3.4);
            let sunk: bool = ((progress_bits >> (8u32 + j)) & 1u32) != 0u32;
            if d_pip < 6.0 {
                let inside: f32 = 1.0 - smoothstep(-0.6, 0.6, d_pip);
                let rim: f32 = exp(-abs(d_pip) * 1.9);
                if sunk {
                    let crim: Vec3 = vec3(2.40, 0.32, 0.24);
                    col += crim * (exp(-d_pip.max(0.0) * 0.55) * 0.38);
                    col = mix(col, crim, inside * 0.96);
                } else {
                    col = mix(col, col * 0.32 + vec3(0.12, 0.04, 0.05), inside * 0.58);
                    col = mix(col, vec3(1.0, 0.38, 0.32), rim * 0.55);
                }
            }
        }
    }

    // 4. Bottom-Left: Sail Trim Bar (cream-gold; Cyan Oxygen Bar when swimming underwater!)
    //    Bottom-Right: Hull Integrity Bar (emerald-gold) + Blazing Gold Cannon Ready Pip!
    let bar_y: f32 = h - 42.0 * scale;
    let dy_bar: f32 = (py - bar_y) / scale;
    if abs(dy_bar) < 20.0 {
        let bar_hw: f32 = 96.0;
        let bar_hh: f32 = 6.0;

        let l_cx: f32 = 136.0 * scale;
        let l_loc: Vec2 = vec2((px - l_cx) / scale, dy_bar);
        let d_l: f32 = sd_round_box(l_loc, vec2(bar_hw, bar_hh), 5.2);
        if d_l < 8.0 {
            let inside: f32 = 1.0 - smoothstep(-0.7, 0.7, d_l);
            let rim: f32 = exp(-abs(d_l) * 1.7);
            let fill_u: f32 = ((l_loc.x + bar_hw) / (bar_hw * 2.0)).clamp(0.0, 1.0);
            let mut val: f32 = hud_bars.x.clamp(0.0, 1.0);
            let mut bar_c: Vec3 = vec3(1.95, 1.62, 0.92);
            if underwater > 0.5 {
                val = hud_bars.z.clamp(0.0, 1.0);
                let low_o2: f32 = 1.0 - smoothstep(0.18, 0.28, val);
                let pulse: f32 = 0.55 + 0.45 * sin(time * 11.0);
                bar_c = mix(vec3(0.14, 1.42, 1.65), vec3(2.35, 0.28, 0.18) * (0.7 + 0.6 * pulse), low_o2);
            }
            let filled: f32 = 1.0 - smoothstep(val - 0.008, val + 0.008, fill_u);
            col = mix(col, col * 0.28 + vec3(0.06, 0.05, 0.03), inside * 0.68);
            col = mix(col, bar_c, inside * filled * 0.94);
            col = mix(col, vec3(0.96, 0.84, 0.54), rim * 0.50);
        }

        let r_cx: f32 = w - 136.0 * scale;
        let r_loc: Vec2 = vec2((px - r_cx) / scale, dy_bar);
        let d_r: f32 = sd_round_box(r_loc, vec2(bar_hw, bar_hh), 5.2);
        if d_r < 8.0 {
            let inside: f32 = 1.0 - smoothstep(-0.7, 0.7, d_r);
            let rim: f32 = exp(-abs(d_r) * 1.7);
            let fill_u: f32 = ((r_loc.x + bar_hw) / (bar_hw * 2.0)).clamp(0.0, 1.0);
            let hull: f32 = hud_bars.y.clamp(0.0, 1.0);
            let filled: f32 = 1.0 - smoothstep(hull - 0.008, hull + 0.008, fill_u);
            let hull_c: Vec3 = mix(vec3(2.25, 0.35, 0.18), vec3(0.32, 1.65, 0.72), smoothstep(0.25, 0.65, hull));
            col = mix(col, col * 0.28 + vec3(0.05, 0.06, 0.04), inside * 0.68);
            col = mix(col, hull_c, inside * filled * 0.94);
            col = mix(col, vec3(0.96, 0.84, 0.54), rim * 0.50);
        }

        // Cannon Ready Pip glowing right beside the Hull Integrity bar!
        let pip_cx: f32 = w - 254.0 * scale;
        let d_can: f32 = length(vec2((px - pip_cx) / scale, dy_bar));
        if d_can < 14.0 {
            let ready_norm: f32 = hud_bars.w.clamp(0.0, 1.0);
            let inside: f32 = 1.0 - smoothstep(6.2, 7.6, d_can);
            let rim: f32 = exp(-abs(d_can - 7.0) * 1.5);
            let pip_c: Vec3 = mix(vec3(0.45, 0.24, 0.12), vec3(2.55, 1.68, 0.28), smoothstep(0.95, 1.0, ready_norm));
            col += pip_c * (exp(-d_can * 0.28) * ready_norm * 0.42);
            col = mix(col, pip_c, inside * 0.92);
            col = mix(col, vec3(1.0, 0.88, 0.55), rim * 0.55);
        }
    }

    col
}

// =============================================================================
// 5b. CPU-Side Symbolic Gradient Wrappers (GPU side synthesized via emit_msl_symbolic_grad!)
// =============================================================================

fn grad_caribbean_ocean_p(p: Vec3) -> Vec3 {
    match eval_symbolic_grad_fn(&caribbean_ocean::IR, "p", &[("p", EvalVal::Vec3(p))]) {
        Ok(value) => match value.as_vec3() {
            Some(grad) => return grad,
            None => eprintln!("caribbean_ocean gradient expected Vec3, got {value:?}"),
        },
        Err(e) => eprintln!("caribbean_ocean gradient failed at {p:?}: {e}"),
    }
    Vec3::splat(0.0)
}

fn grad_island_height_xz(xz: Vec2) -> Vec2 {
    match eval_symbolic_grad_fn(&island_height::IR, "xz", &[("xz", EvalVal::Vec2(xz))]) {
        Ok(value) => match value.as_vec2() {
            Some(grad) => return grad,
            None => eprintln!("island_height gradient expected Vec2, got {value:?}"),
        },
        Err(e) => eprintln!("island_height gradient failed at {xz:?}: {e}"),
    }
    Vec2::splat(0.0)
}

// =============================================================================
// 6. Two-Pass Pipelined 120 Hz Hybrid Hardware-RT + Symbolic Compute Kernels
// =============================================================================

/// Pass 1: Hybrid Hardware BVH Ray Tracing (7 compacted BLASes, 64 live TLAS instances) +
/// Symbolic Caribbean Ocean & 5 Tropical Islands + Real Hardware-RT Wave Reflections & Shadows +
/// Full Underwater Snell's Window & Volumetric God-Rays + Golden Treasure Beacons!
#[gpu::kernel(threads = (8, 8), ir)]
pub fn sea_world_pass(
    t: Thread,
    root: &SeaFrameRoot,
    scene: &Tlas,
    vertices: &[RtVertex],
    indices: &[u32],
    meshes: &[MeshRange],
    instances: &[InstanceMeta],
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
    let sun_dir: Vec3 = root.sun_dir.xyz();

    let ro: Vec3 = root.cam_pos.xyz();
    let rd: Vec3 = normalize(
        root.cam_fwd.xyz()
            + root.cam_right.xyz() * (ndc_x * aspect * fov_tan)
            + root.cam_up.xyz() * (ndc_y * fov_tan),
    );

    // 1. Primary Hardware BVH Ray Trace across all 64 dynamic instances (ships, sails, cannons, chests, palms)!
    let rt_hit: RtHit = scene.trace_closest(ro, rd, 0.05, 250.0, 0xFFu32);
    let mut t_rt: f32 = 250.0;
    if rt_hit.hit != 0u32 {
        t_rt = rt_hit.t;
    }

    let cam_wy: f32 = caribbean_ocean(vec3(ro.x, ro.z, time))
        + splash_wave_height(vec2(ro.x, ro.z), root.splash0)
        + splash_wave_height(vec2(ro.x, ro.z), root.splash1);
    let underwater: bool = ro.y < cam_wy;

    let mut col: Vec3 = Vec3::splat(0.0);
    let mut final_dist: f32 = t_rt;

    if underwater {
        let uw_max: f32 = t_rt.min(78.0);
        let uw_res: Vec4 = march_underwater(ro, rd, uw_max, root.splash0, root.splash1, time);
        let uw_kind: u32 = to_u32(uw_res.w);
        let uw_p: Vec3 = uw_res.xyz();
        let mut surf_col: Vec3 = vec3(0.008, 0.10, 0.17);
        let mut uw_dist: f32 = uw_max;

        if uw_kind == 1u32 {
            surf_col = shade_seabed(uw_p, sun_dir, time);
            uw_dist = length(uw_p - ro);
        } else if uw_kind == 2u32 {
            // Looking UP from underwater -> Snell's Window + Total Internal Reflection!
            uw_dist = length(uw_p - ro);
            let xz: Vec2 = vec2(uw_p.x, uw_p.z);
            let gw: Vec3 = grad_caribbean_ocean_p(vec3(xz.x, xz.y, time));
            let s0: Vec3 = splash_wave_grad(xz, root.splash0);
            let s1: Vec3 = splash_wave_grad(xz, root.splash1);
            let n_down: Vec3 = -normalize(vec3(-(gw.x + s0.x + s1.x), 1.0, -(gw.y + s0.y + s1.y)));
            let tir_d: Vec3 = normalize(reflect(rd, n_down));
            let tir_col: Vec3 = mix(vec3(0.015, 0.19, 0.28), vec3(0.06, 0.50, 0.56), (-tir_d.y).clamp(0.0, 1.0));
            let refr: Vec3 = refract(rd, n_down, 1.333);
            if dot(refr, refr) > 0.001 {
                let air_rd: Vec3 = normalize(refr);
                let mut air_col: Vec3 = eval_sky(air_rd, sun_dir, time);
                let snell_rt: RtHit = scene.trace_closest(uw_p + vec3(0.0, 0.08, 0.0), air_rd, 0.05, 90.0, 0xFFu32);
                if snell_rt.hit != 0u32 {
                    let smeta: InstanceMeta = at(instances, snell_rt.instance_id);
                    air_col = smeta.albedo_rough.xyz() * 1.15 + smeta.emissive_meta.xyz();
                }
                let cos_i: f32 = (-dot(rd, n_down)).clamp(0.0, 1.0);
                let fres_u: f32 = mix(0.95, 0.05, smoothstep(0.64, 0.84, cos_i));
                surf_col = mix(air_col * vec3(0.86, 0.98, 1.02), tir_col, fres_u);
            } else {
                surf_col = tir_col;
            }
        } else if rt_hit.hit != 0u32 && t_rt < 78.0 {
            // Hit submerged 3D wooden sloop keel or underwater chest directly!
            let meta: InstanceMeta = at(instances, rt_hit.instance_id);
            let mr: MeshRange = at(meshes, meta.flags.x);
            let bi: u32 = mr.offsets.y + rt_hit.primitive_id * 3u32;
            let v0: Vec4 = at(vertices, mr.offsets.x + at(indices, bi)).pos_oct;
            let v1: Vec4 = at(vertices, mr.offsets.x + at(indices, bi + 1u32)).pos_oct;
            let v2: Vec4 = at(vertices, mr.offsets.x + at(indices, bi + 2u32)).pos_oct;
            let bu: f32 = rt_hit.bary.x;
            let bv: f32 = rt_hit.bary.y;
            let bw: f32 = 1.0 - bu - bv;
            let obj_p: Vec3 = v0.xyz() * bw + v1.xyz() * bu + v2.xyz() * bv;
            let obj_n: Vec3 = normalize(oct_decode(v0.w) * bw + oct_decode(v1.w) * bu + oct_decode(v2.w) * bv);
            let mut wn: Vec3 = normalize(quat_rotate(meta.quat, obj_n));
            if dot(wn, rd) > 0.0 {
                wn = -wn;
            }
            surf_col = shade_rt_hit(
                obj_p,
                wn,
                -rd,
                sun_dir,
                meta.albedo_rough,
                meta.emissive_meta,
                vec4(to_f32(meta.flags.y), 0.7, time, 0.0),
            );
            uw_dist = t_rt;
        }

        final_dist = uw_dist;
        let fog_tint: Vec3 = vec3(0.018, 0.30, 0.36);
        let trans: Vec3 = vec3(exp(-uw_dist * 0.095), exp(-uw_dist * 0.036), exp(-uw_dist * 0.026));
        col = surf_col * trans + fog_tint * (Vec3::splat(1.0) - trans);
        col += eval_underwater_godrays(ro, rd, uw_dist, sun_dir, time);
    } else {
        // Above-water hybrid trace: march symbolic ocean & 5 islands up to hardware-RT distance `t_rt`!
        let m_res: Vec4 = march_above_water(ro, rd, t_rt, root.splash0, root.splash1, time);
        let m_kind: u32 = to_u32(m_res.w);
        let mp: Vec3 = m_res.xyz();

        if m_kind == 1u32 {
            // Symbolic Tropical Island beach / terracotta cliff / hilltop + real hardware-RT shadow!
            let dist_i: f32 = length(mp - ro);
            final_dist = dist_i;
            let gh: Vec2 = grad_island_height_xz(vec2(mp.x, mp.z));
            let ni: Vec3 = normalize(vec3(-gh.x, 1.0, -gh.y));
            let mut sh: f32 = 1.0;
            if scene.trace_occluded(mp + ni * 0.08, sun_dir, 0.05, 85.0, 0xFFu32) {
                sh = 0.25;
            }
            col = shade_island(mp, gh, -rd, sun_dir, sh);
            col = fog_apply(col, dist_i, rd, sun_dir);
        } else if m_kind == 2u32 {
            // Iconic Sea-of-Thieves Ocean with exact symbolic gradient + REAL Hardware-RT Reflections!
            let dist_w: f32 = length(mp - ro);
            final_dist = dist_w;
            let xz: Vec2 = vec2(mp.x, mp.z);
            let gw: Vec3 = grad_caribbean_ocean_p(vec3(xz.x, xz.y, time));
            let s0: Vec3 = splash_wave_grad(xz, root.splash0);
            let s1: Vec3 = splash_wave_grad(xz, root.splash1);
            let cap_x: f32 = 0.022 * cos(mp.x * 2.9 + mp.z * 2.1 + time * 4.4);
            let cap_z: f32 = 0.020 * sin(mp.x * 2.4 - mp.z * 3.2 + time * 4.9);
            let gx: f32 = gw.x + s0.x + s1.x;
            let gz: f32 = gw.y + s0.y + s1.y;
            let nw: Vec3 = normalize(vec3(-gx + cap_x, 1.0, -gz + cap_z));
            let raw_r: Vec3 = reflect(rd, nw);
            let refl_d: Vec3 = normalize(vec3(raw_r.x, raw_r.y.max(0.02), raw_r.z));

            // Trace REAL hardware-RT reflection ray off the rolling wave surface!
            let mut refl_col: Vec3 = eval_sky(refl_d, sun_dir, time);
            let r_hit: RtHit = scene.trace_closest(mp + nw * 0.06, refl_d, 0.06, 150.0, 0xFFu32);
            if r_hit.hit != 0u32 {
                let rmeta: InstanceMeta = at(instances, r_hit.instance_id);
                let rmr: MeshRange = at(meshes, rmeta.flags.x);
                let rbi: u32 = rmr.offsets.y + r_hit.primitive_id * 3u32;
                let rv0: Vec4 = at(vertices, rmr.offsets.x + at(indices, rbi)).pos_oct;
                let rv1: Vec4 = at(vertices, rmr.offsets.x + at(indices, rbi + 1u32)).pos_oct;
                let rv2: Vec4 = at(vertices, rmr.offsets.x + at(indices, rbi + 2u32)).pos_oct;
                let rbu: f32 = r_hit.bary.x;
                let rbv: f32 = r_hit.bary.y;
                let rbw: f32 = 1.0 - rbu - rbv;
                let robj_p: Vec3 = rv0.xyz() * rbw + rv1.xyz() * rbu + rv2.xyz() * rbv;
                let robj_n: Vec3 =
                    normalize(oct_decode(rv0.w) * rbw + oct_decode(rv1.w) * rbu + oct_decode(rv2.w) * rbv);
                let mut rwn: Vec3 = normalize(quat_rotate(rmeta.quat, robj_n));
                if dot(rwn, refl_d) > 0.0 {
                    rwn = -rwn;
                }
                let rc: Vec3 = shade_rt_hit(
                    robj_p,
                    rwn,
                    -refl_d,
                    sun_dir,
                    rmeta.albedo_rough,
                    rmeta.emissive_meta,
                    vec4(to_f32(rmeta.flags.y), 1.0, time, 0.0),
                );
                refl_col = fog_apply(rc, r_hit.t, refl_d, sun_dir);
            }

            let mut ship_sh: f32 = 1.0;
            if scene.trace_occluded(mp + vec3(0.0, 0.08, 0.0), sun_dir, 0.06, 75.0, 0xFFu32) {
                ship_sh = 0.28;
            }
            let wake_f: f32 = ship_wake_foam(xz, root.ship_wake, root.ship_vel_fx.x, time);
            let splash_f: f32 = (s0.z + s1.z).clamp(0.0, 1.0);
            col = shade_caribbean_ocean(
                mp,
                nw,
                vec4(time, gw.z, length(vec2(gx, gz)), 0.0),
                rd,
                sun_dir,
                refl_col,
                vec4(wake_f, splash_f, ship_sh, 0.0),
            );
            col = fog_apply(col, dist_w, rd, sun_dir);
        } else if rt_hit.hit != 0u32 {
            // Primary Hardware-RT 3D Mesh Hit (Sloop, Sail, Wheel, Cannons, Chests, Palms, Galleons, Cannonballs)!
            let p_rt: Vec3 = ro + rd * t_rt;
            let meta: InstanceMeta = at(instances, rt_hit.instance_id);
            let mr: MeshRange = at(meshes, meta.flags.x);
            let bi: u32 = mr.offsets.y + rt_hit.primitive_id * 3u32;
            let v0: Vec4 = at(vertices, mr.offsets.x + at(indices, bi)).pos_oct;
            let v1: Vec4 = at(vertices, mr.offsets.x + at(indices, bi + 1u32)).pos_oct;
            let v2: Vec4 = at(vertices, mr.offsets.x + at(indices, bi + 2u32)).pos_oct;
            let bu: f32 = rt_hit.bary.x;
            let bv: f32 = rt_hit.bary.y;
            let bw: f32 = 1.0 - bu - bv;
            let obj_p: Vec3 = v0.xyz() * bw + v1.xyz() * bu + v2.xyz() * bv;
            let obj_n: Vec3 = normalize(oct_decode(v0.w) * bw + oct_decode(v1.w) * bu + oct_decode(v2.w) * bv);
            let mut wn: Vec3 = normalize(quat_rotate(meta.quat, obj_n));
            if dot(wn, rd) > 0.0 {
                wn = -wn;
            }
            let mut sh: f32 = 1.0;
            if meta.flags.y != 5u32 && scene.trace_occluded(p_rt + wn * 0.04, sun_dir, 0.04, 85.0, 0xFFu32) {
                sh = 0.26;
            }
            col = shade_rt_hit(
                obj_p,
                wn,
                -rd,
                sun_dir,
                meta.albedo_rough,
                meta.emissive_meta,
                vec4(to_f32(meta.flags.y), sh, time, 0.0),
            );
            col = fog_apply(col, t_rt, rd, sun_dir);
        } else {
            col = eval_sky(rd, sun_dir, time);
        }
    }

    // Add shimmering vertical golden treasure glint beacons for all active Island & Captain's Chests!
    for i in 0..8 {
        let b: Vec4 = root.beacons[i];
        col += eval_treasure_beacon(ro, rd, final_dist, b, time);
    }

    hdr_tex.store(uvec2(px, py), vec4(col.x, col.y, col.z, 1.0));
}

/// Pass 2: Dual-Radius XDR HDR Bloom + Cannon Muzzle/Plunder/Victory Feedback + ACES XDR Tone
/// Mapping + Extended Linear Display P3 + Crisp Nautical Brass HUD!
#[gpu::kernel(threads = (8, 8), ir)]
pub fn sea_present_pass(
    t: Thread,
    root: &SeaFrameRoot,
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

    let xl2: u32 = px.max(2u32) - 2u32;
    let xr2: u32 = (px + 2u32).min(wm1);
    let yu2: u32 = py.max(2u32) - 2u32;
    let yd2: u32 = (py + 2u32).min(hm1);
    let xl6: u32 = px.max(6u32) - 6u32;
    let xr6: u32 = (px + 6u32).min(wm1);
    let yu6: u32 = py.max(6u32) - 6u32;
    let yd6: u32 = (py + 6u32).min(hm1);

    let th: f32 = 1.02;
    let mut bloom: Vec3 = Vec3::splat(0.0);
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(xl2, py)).xyz(), th) * 0.14;
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(xr2, py)).xyz(), th) * 0.14;
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(px, yu2)).xyz(), th) * 0.14;
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(px, yd2)).xyz(), th) * 0.14;
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(xl6, yu6)).xyz(), th) * 0.08;
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(xr6, yu6)).xyz(), th) * 0.08;
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(xl6, yd6)).xyz(), th) * 0.08;
    bloom += bloom_tap(hdr_tex.load_texel(uvec2(xr6, yd6)).xyz(), th) * 0.08;

    let mut hdr: Vec3 = c0 + bloom * 0.56;

    let px_f: f32 = to_f32(px);
    let py_f: f32 = to_f32(py);
    let w_f: f32 = to_f32(w);
    let h_f: f32 = to_f32(h);
    let vx: f32 = (px_f / w_f) * 2.0 - 1.0;
    let vy: f32 = (py_f / h_f) * 2.0 - 1.0;
    let r2: f32 = vx * vx * 0.65 + vy * vy;
    let edge: f32 = smoothstep(0.40, 1.38, r2);

    let muzzle_flash: f32 = root.ship_vel_fx.y;
    let hit_flash: f32 = root.ship_vel_fx.z;
    let plunder_flash: f32 = root.ship_vel_fx.w;
    let victory_flash: f32 = root.sun_dir.w;

    let vig: f32 = (1.0 - 0.14 * r2).clamp(0.55, 1.0);
    hdr *= vig;

    if muzzle_flash > 0.01 {
        hdr += vec3(1.65, 0.92, 0.25) * (edge * muzzle_flash * 0.42 + muzzle_flash * 0.08);
    }
    if plunder_flash > 0.01 {
        hdr += vec3(2.05, 1.52, 0.26) * (edge * plunder_flash * 0.78 + plunder_flash * 0.15);
    }
    if victory_flash > 0.01 {
        hdr += vec3(2.25, 1.75, 0.45) * (edge * victory_flash * 0.92 + victory_flash * 0.25);
    }

    let peak: f32 = root.cam_up.w.clamp(1.0, 4.0);
    let mut mapped: Vec3 = aces_hdr_tonemap(hdr * 1.06, peak);
    mapped = overlay_nautical_hud(
        mapped,
        vec4(px_f, py_f, w_f, h_f),
        root.hud_bars,
        root.compass,
        vec4(root.cam_fwd.w, hit_flash, 0.0, 0.0),
        root.dims.w,
    );

    let p3: Vec3 = linear_srgb_to_p3(mapped).max(Vec3::splat(0.0));
    out_tex.store(uvec2(px, py), vec4(p3.x, p3.y, p3.z, 1.0));
}

/// Unified Pure-Rust ShaderModule compiled to Metal 3.2 MSL (+ exact `gpu::diff` gradients!).
const SEA_SHADER_MODULE: ShaderModule<'static> = ShaderModule {
    structs: &[
        RtVertex::IR,
        MeshRange::IR,
        InstanceMeta::IR,
        SeaFrameRoot::IR,
    ],
    helpers: &[
        caribbean_ocean::IR,
        island_height::IR,
        oct_decode::IR,
        quat_rotate::IR,
        hash21::IR,
        value_noise_2d::IR,
        cloud_fbm::IR,
        fresnel_schlick::IR,
        ggx_spec::IR,
        luma_hdr::IR,
        bloom_tap::IR,
        splash_wave_height::IR,
        splash_wave_grad::IR,
        ship_wake_foam::IR,
        eval_clouds::IR,
        eval_sky::IR,
        fog_apply::IR,
        eval_caustics::IR,
        shade_island::IR,
        shade_seabed::IR,
        shade_rt_hit::IR,
        shade_caribbean_ocean::IR,
        march_above_water::IR,
        march_underwater::IR,
        eval_underwater_godrays::IR,
        eval_treasure_beacon::IR,
        aces_hdr_tonemap::IR,
        linear_srgb_to_p3::IR,
        sd_round_box::IR,
        overlay_nautical_hud::IR,
    ],
    entries: &[
        IrEntry {
            desc: &sea_world_pass::ENTRY,
            param_types: &[
                IrTy::Void,                   // t: Thread
                IrTy::Struct("SeaFrameRoot"), // root: &SeaFrameRoot
                IrTy::Void,                   // scene: &Tlas
                IrTy::Struct("RtVertex"),     // vertices: &[RtVertex]
                IrTy::U32,                    // indices: &[u32]
                IrTy::Struct("MeshRange"),    // meshes: &[MeshRange]
                IrTy::Struct("InstanceMeta"), // instances: &[InstanceMeta]
                IrTy::Void,                   // hdr_tex: &Texture2dWrite
            ],
            body: sea_world_pass::IR_BODY,
        },
        IrEntry {
            desc: &sea_present_pass::ENTRY,
            param_types: &[
                IrTy::Void,                   // t: Thread
                IrTy::Struct("SeaFrameRoot"), // root: &SeaFrameRoot
                IrTy::Void,                   // hdr_tex: &Texture2d
                IrTy::Void,                   // out_tex: &Texture2dWrite
            ],
            body: sea_present_pass::IR_BODY,
        },
    ],
};

// =============================================================================
// 7. Host Octahedral Packing, Quaternion Math & 7 CAD-Lofted Pirate 3D Meshes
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
    // Round before biasing, keeping both packed lanes in 384..=32384.
    let qx = to_u32((ox.clamp(-1.0, 1.0) * 16000.0).round() + 16384.0);
    let qy = to_u32((oy.clamp(-1.0, 1.0) * 16000.0).round() + 16384.0);
    qx | (qy << 16)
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

fn quat_axis_angle(axis: Vec3, angle: f32) -> Vec4 {
    let (s, c) = (angle * 0.5).sin_cos();
    let a = normalize(axis);
    vec4(a.x * s, a.y * s, a.z * s, c)
}

/// Builds a ship orientation quaternion where local `-Z` = Bow (forward), `+X` = Starboard, `+Y` = Up.
/// Matches camera `fwd_xz(yaw) = (sin(yaw), 0, -cos(yaw))`, `right_xz(yaw) = (cos(yaw), 0, sin(yaw))`.
/// Positive `pitch` lifts the bow; positive `roll` heels starboard downward.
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

fn mesh_offset(len: usize) -> Result<u32, String> {
    u32::try_from(len).map_err(|_| format!("mesh offset {len} exceeds the GPU u32 range"))
}

fn finish_mesh(v0: u32, i0: u32, index_end: usize) -> Result<MeshRange, String> {
    let count = mesh_offset(index_end)?.checked_sub(i0).ok_or("invalid mesh index range")?;
    if count == 0 || count % 3 != 0 {
        return Err(format!("invalid triangle index count {count} at {i0}"));
    }
    Ok(MeshRange { offsets: uvec4(v0, i0, count / 3, 0) })
}

fn push_quad(
    verts: &mut Vec<RtVertex>,
    idxs: &mut Vec<u32>,
    base_v: u32,
    p0: [f32; 3],
    p1: [f32; 3],
    p2: [f32; 3],
    p3: [f32; 3],
) -> Result<(), String> {
    let a = vec3(p0[0], p0[1], p0[2]);
    let b = vec3(p1[0], p1[1], p1[2]);
    let c = vec3(p2[0], p2[1], p2[2]);
    let n = cross(b - a, c - a);
    let na = [n.x, n.y, n.z];
    let lb = mesh_offset(verts.len())? - base_v;
    verts.push(make_vertex(p0, na));
    verts.push(make_vertex(p1, na));
    verts.push(make_vertex(p2, na));
    verts.push(make_vertex(p3, na));
    idxs.extend_from_slice(&[lb, lb + 1, lb + 2, lb, lb + 2, lb + 3]);
    Ok(())
}

fn push_box(
    verts: &mut Vec<RtVertex>,
    idxs: &mut Vec<u32>,
    base_v: u32,
    center: [f32; 3],
    half: [f32; 3],
) -> Result<(), String> {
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
        let lb = mesh_offset(verts.len())? - base_v;
        for c in corners {
            verts.push(make_vertex(c, n));
        }
        idxs.extend_from_slice(&[lb, lb + 1, lb + 2, lb, lb + 2, lb + 3]);
    }
    Ok(())
}

/// Pushes a tapered smooth cylinder/spar between endpoints `p0` and `p1` with radii `r0` and `r1`.
fn push_tapered_cyl(
    verts: &mut Vec<RtVertex>,
    idxs: &mut Vec<u32>,
    base_v: u32,
    p0: Vec3,
    p1: Vec3,
    r0: f32,
    r1: f32,
    segs: u8,
) -> Result<(), String> {
    if segs < 3 {
        return Err("a cylinder needs at least three segments".into());
    }
    let axis = p1 - p0;
    let axis_n = normalize(axis);
    let up_ref = if axis_n.y.abs() < 0.92 { vec3(0.0, 1.0, 0.0) } else { vec3(1.0, 0.0, 0.0) };
    let u = normalize(cross(axis_n, up_ref));
    let v = normalize(cross(axis_n, u));
    let lb = mesh_offset(verts.len())? - base_v;
    for k in 0..=segs {
        let a = TAU * f32::from(k) / f32::from(segs);
        let dir = u * a.cos() + v * a.sin();
        let q0 = p0 + dir * r0;
        let q1 = p1 + dir * r1;
        verts.push(make_vertex([q0.x, q0.y, q0.z], [dir.x, dir.y, dir.z]));
        verts.push(make_vertex([q1.x, q1.y, q1.z], [dir.x, dir.y, dir.z]));
    }
    for k in 0..u32::from(segs) {
        let a = lb + k * 2;
        idxs.extend_from_slice(&[a, a + 1, a + 2, a + 2, a + 1, a + 3]);
    }
    Ok(())
}

/// Mesh 0 — CAD-Lofted Wooden Pirate Sloop Hull (local `-Z` = Bow, `+Z` = Stern, `+Y` = Up):
/// smooth curved tapered bow & raised stern quarterdeck with tumblehome, sheerline, main deck,
/// gunwale rails, angled bowsprit spar, tall mainmast, crow's nest & horizontal yardarm!
fn build_pirate_sloop_hull(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) -> Result<MeshRange, String> {
    let v0 = mesh_offset(verts.len())?;
    let i0 = mesh_offset(idxs.len())?;

    // 1. CAD-lofted outer hull shell across 18 stations (`s = 0` stern `+4.7m` -> `s = 1` pointed bow `-5.1m`)!
    const STATIONS: u32 = 18;
    const PROFILE: u32 = 12; // 0 = keel -> 6 = port gunwale -> 12 = starboard gunwale (symmetric!)

    let hull_point = |s: f32, u_side: f32| -> [f32; 3] {
        // z goes from +4.65 (stern) to -5.15 (bow)
        let z = 4.65 - s * 9.80;
        // Beam envelope: graceful full midships tapering smoothly to sharp pointed bow and rounded stern
        let bow_taper = (1.0 - s).max(0.0).powf(0.58);
        let stern_taper = 0.68 + 0.32 * (s * 3.0).min(1.0);
        let half_beam = 2.08 * bow_taper * stern_taper;
        // Sheerline: rises dramatically at stern quarterdeck (`s < 0.35`) and sweeps upward at bow (`s > 0.72`)!
        let stern_rise = ((0.36 - s) / 0.36).clamp(0.0, 1.0).powf(1.5) * 0.78;
        let bow_rise = ((s - 0.65) / 0.35).clamp(0.0, 1.0).powf(1.6) * 0.56;
        let gunwale_y = 1.38 + stern_rise + bow_rise;
        let keel_y = -1.12 + ((s - 0.75).max(0.0) / 0.25).powf(1.8) * 1.15;

        // `u_side` in [-1.0, +1.0]: 0 = keel, ±1 = gunwale with realistic tumblehome curve!
        let a = u_side.abs();
        let sign = if u_side >= 0.0 { 1.0 } else { -1.0 };
        let w_curve = (a * PI * 0.56).sin() * (1.0 - 0.14 * a * a * a);
        let x = sign * half_beam * w_curve;
        let y = keel_y + (gunwale_y - keel_y) * a.powf(1.38);
        [x, y, z]
    };

    for is in 0..=STATIONS {
        let s = to_f32(is) / to_f32(STATIONS);
        for ip in 0..=PROFILE {
            let u = -1.0 + 2.0 * to_f32(ip) / to_f32(PROFILE);
            let p = hull_point(s, u);
            let ps1 = hull_point((s + 0.015).min(1.0), u);
            let ps0 = hull_point((s - 0.015).max(0.0), u);
            let pu1 = hull_point(s, (u + 0.04).min(1.0));
            let pu0 = hull_point(s, (u - 0.04).max(-1.0));
            let ds = vec3(ps1[0] - ps0[0], ps1[1] - ps0[1], ps1[2] - ps0[2]);
            let du = vec3(pu1[0] - pu0[0], pu1[1] - pu0[1], pu1[2] - pu0[2]);
            let mut n = cross(ds, du);
            if length(n) < 1e-5 {
                n = vec3(u, -0.3, -0.2);
            }
            verts.push(make_vertex(p, [n.x, n.y, n.z]));
        }
    }
    let row = PROFILE + 1;
    for is in 0..STATIONS {
        for ip in 0..PROFILE {
            let a = is * row + ip;
            let b = a + row;
            idxs.extend_from_slice(&[a, b, a + 1, a + 1, b, b + 1]);
        }
    }

    // 2. Main Deck floor (`y = 0.68`) + Raised Stern Quarterdeck (`y = 1.24`, where Captain's Wheel stands!)
    for is in 0..STATIONS {
        let s0 = to_f32(is) / to_f32(STATIONS);
        let s1 = to_f32(is + 1) / to_f32(STATIONS);
        let p0_l = hull_point(s0, -0.82);
        let p0_r = hull_point(s0, 0.82);
        let p1_l = hull_point(s1, -0.82);
        let p1_r = hull_point(s1, 0.82);
        let deck_y0 = if s0 < 0.34 { 1.24 } else { 0.68 };
        let deck_y1 = if s1 < 0.34 { 1.24 } else { 0.68 };
        push_quad(
            verts,
            idxs,
            v0,
            [p0_l[0], deck_y0, p0_l[2]],
            [p1_l[0], deck_y1, p1_l[2]],
            [p1_r[0], deck_y1, p1_r[2]],
            [p0_r[0], deck_y0, p0_r[2]],
        )?;
    }

    // 3. Stern transom wall & quarterdeck bulkhead step + stern rail posts!
    push_box(verts, idxs, v0, [0.0, 0.55, 4.62], [1.38, 1.48, 0.14])?;
    push_box(verts, idxs, v0, [0.0, 0.96, 1.38], [1.75, 0.32, 0.12])?;
    // Stern taffrail & helm pedestal box
    push_box(verts, idxs, v0, [0.0, 2.02, 4.52], [1.42, 0.08, 0.10])?;
    push_box(verts, idxs, v0, [0.0, 1.56, 2.38], [0.22, 0.36, 0.20])?;

    // 4. Angled Carved Bowsprit Spar pointing forward & up over the bow (`-Z`)!
    push_tapered_cyl(
        verts,
        idxs,
        v0,
        vec3(0.0, 1.32, -4.15),
        vec3(0.0, 2.42, -7.85),
        0.16,
        0.075,
        8,
    )?;

    // 5. Tall Tapered Mainmast + Crow's Nest Basket + Horizontal Yardarm + Lower Boom!
    push_tapered_cyl(
        verts,
        idxs,
        v0,
        vec3(0.0, 0.55, -0.45),
        vec3(0.0, 10.2, -0.45),
        0.24,
        0.10,
        10,
    )?;
    // Horizontal Yardarm (`y = 6.75`, `z = -0.68`, spans `x = -3.2 .. +3.2`)
    push_tapered_cyl(
        verts,
        idxs,
        v0,
        vec3(-3.25, 6.75, -0.68),
        vec3(3.25, 6.75, -0.68),
        0.08,
        0.08,
        8,
    )?;
    // Lower Boom spar (`y = 2.48`, `z = -0.68`)
    push_tapered_cyl(
        verts,
        idxs,
        v0,
        vec3(-2.75, 2.48, -0.68),
        vec3(2.75, 2.48, -0.68),
        0.07,
        0.07,
        8,
    )?;
    // Crow's Nest wooden basket at `y = 7.85`
    push_tapered_cyl(
        verts,
        idxs,
        v0,
        vec3(0.0, 7.62, -0.45),
        vec3(0.0, 8.28, -0.45),
        0.54,
        0.64,
        12,
    )?;
    push_box(verts, idxs, v0, [0.0, 7.60, -0.45], [0.52, 0.07, 0.52])?;

    // 6. Masthead Crimson Pennant Flag waving aft (`+Z`) at top of mainmast!
    push_box(verts, idxs, v0, [0.0, 10.0, 0.45], [0.03, 0.24, 0.90])?;

    finish_mesh(v0, i0, idxs.len())
}

/// Mesh 1 — Billowing Wind-Filled Cloth Sail (`20 x 16` smooth doubly-arched canvas sheet!).
/// Origin `(0, 0, 0)` sits at the TOP yardarm attachment so scaling `Y` smoothly unfurls downward
/// and scaling `Z` controls wind belly (`-Z` forward billowing!).
fn build_billowing_sail(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) -> Result<MeshRange, String> {
    let v0 = mesh_offset(verts.len())?;
    let i0 = mesh_offset(idxs.len())?;
    const SEG_U: u32 = 20;
    const SEG_V: u32 = 16;

    let sail_pt = |u: f32, v: f32| -> Vec3 {
        // u in [-1, 1], v in [0 (top yardarm), 1 (bottom clew)]
        let width_scale = 2.95 * (1.0 - 0.08 * v * (1.0 - v) * 4.0);
        let x = u * width_scale;
        // Graceful upward arch along bottom foot so Captain can see clearly over the bow!
        let foot_arch = 0.52 * (1.0 - u * u) * v * v;
        let y = -v * 4.25 + foot_arch;
        // Lush doubly-arched wind-filled forward belly (`-Z` = forward!)
        let belly = -1.28 * (PI * v).sin() * (0.44 * PI * u).cos();
        vec3(x, y, belly)
    };

    for iv in 0..=SEG_V {
        let v = to_f32(iv) / to_f32(SEG_V);
        for iu in 0..=SEG_U {
            let u = -1.0 + 2.0 * to_f32(iu) / to_f32(SEG_U);
            let p = sail_pt(u, v);
            let pu = sail_pt((u + 0.03).min(1.0), v) - sail_pt((u - 0.03).max(-1.0), v);
            let pv = sail_pt(u, (v + 0.03).min(1.0)) - sail_pt(u, (v - 0.03).max(0.0));
            let n = normalize(cross(pv, pu));
            verts.push(make_vertex([p.x, p.y, p.z], [n.x, n.y, n.z]));
        }
    }
    let row = SEG_U + 1;
    for iv in 0..SEG_V {
        for iu in 0..SEG_U {
            let a = iv * row + iu;
            let b = a + row;
            idxs.extend_from_slice(&[a, b, a + 1, a + 1, b, b + 1]);
        }
    }
    finish_mesh(v0, i0, idxs.len())
}

/// Mesh 2 — 8-Spoke Captain's Helm Wheel centered at `(0, 0, 0)` in XY plane (spins around Z!).
fn build_helm_wheel(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) -> Result<MeshRange, String> {
    let v0 = mesh_offset(verts.len())?;
    let i0 = mesh_offset(idxs.len())?;

    // Outer turned wooden wheel rim torus (`R = 0.56`, `tube = 0.055`, `24 x 8`)
    const SEG_U: u32 = 24;
    const SEG_V: u32 = 8;
    let r_maj = 0.56_f32;
    let r_min = 0.055_f32;
    for iu in 0..=SEG_U {
        let a = TAU * to_f32(iu) / to_f32(SEG_U);
        let (sa, ca) = a.sin_cos();
        for iv in 0..=SEG_V {
            let b = TAU * to_f32(iv) / to_f32(SEG_V);
            let (sb, cb) = b.sin_cos();
            let rad = r_maj + r_min * cb;
            let p = [rad * ca, rad * sa, r_min * sb];
            let n = [cb * ca, cb * sa, sb];
            verts.push(make_vertex(p, n));
        }
    }
    let row = SEG_V + 1;
    for iu in 0..SEG_U {
        for iv in 0..SEG_V {
            let a = iu * row + iv;
            let b = a + row;
            idxs.extend_from_slice(&[a, b, a + 1, a + 1, b, b + 1]);
        }
    }

    // Center hub cylinder
    push_tapered_cyl(verts, idxs, v0, vec3(0.0, 0.0, -0.14), vec3(0.0, 0.0, 0.14), 0.13, 0.13, 10)?;

    // 8 radial turned spokes with grip handles extending past the rim!
    for k in 0u8..8 {
        let ang = f32::from(k) * (TAU / 8.0);
        let dir = vec3(ang.sin(), ang.cos(), 0.0);
        let len = if k == 0 { 0.86 } else { 0.78 };
        push_tapered_cyl(verts, idxs, v0, dir * 0.10, dir * len, 0.036, 0.028, 6)?;
    }

    finish_mesh(v0, i0, idxs.len())
}

/// Mesh 3 — Turned Brass & Iron Pirate Cannon on wooden naval gun carriage (muzzle points `-Z`!).
fn build_pirate_cannon(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) -> Result<MeshRange, String> {
    let v0 = mesh_offset(verts.len())?;
    let i0 = mesh_offset(idxs.len())?;

    // 1. Lathe-turned tapered cannon barrel centered at `y = 0.24` (`z = +0.65` breech -> `-1.05` muzzle!)
    let profile: [(f32, f32); 10] = [
        (0.72, 0.06),
        (0.60, 0.11),
        (0.54, 0.23),
        (0.32, 0.22),
        (0.28, 0.25),
        (-0.15, 0.19),
        (-0.20, 0.21),
        (-0.88, 0.155),
        (-0.98, 0.205),
        (-1.05, 0.165),
    ];
    const RAD_S: u32 = 14;
    for &(pz, pr) in &profile {
        for ir in 0..=RAD_S {
            let a = TAU * to_f32(ir) / to_f32(RAD_S);
            let (sa, ca) = a.sin_cos();
            verts.push(make_vertex([pr * ca, 0.24 + pr * sa, pz], [ca, sa, 0.0]));
        }
    }
    let row = RAD_S + 1;
    for ip in 0..mesh_offset(profile.len() - 1)? {
        for ir in 0..RAD_S {
            let a = ip * row + ir;
            let b = a + row;
            idxs.extend_from_slice(&[a, b, a + 1, a + 1, b, b + 1]);
        }
    }

    // 2. Heavy wooden naval carriage cheeks & truck wheels (`y < 0.04` shaded as wood in shader!)
    push_box(verts, idxs, v0, [-0.24, -0.08, 0.06], [0.06, 0.16, 0.56])?;
    push_box(verts, idxs, v0, [0.24, -0.08, 0.06], [0.06, 0.16, 0.56])?;
    push_box(verts, idxs, v0, [0.0, -0.16, 0.06], [0.28, 0.07, 0.54])?;

    finish_mesh(v0, i0, idxs.len())
}

/// Mesh 4 — Ornate Brass-Banded Gold Treasure Chest (base + curved arched domed lid!).
fn build_treasure_chest(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) -> Result<MeshRange, String> {
    let v0 = mesh_offset(verts.len())?;
    let i0 = mesh_offset(idxs.len())?;

    // Box base resting cleanly on `y = 0.0` (`y = 0.0 .. 0.50`)
    push_box(verts, idxs, v0, [0.0, 0.25, 0.0], [0.54, 0.25, 0.36])?;
    // Front gold lockplate
    push_box(verts, idxs, v0, [0.0, 0.48, -0.37], [0.11, 0.14, 0.03])?;

    // Smooth curved domed chest lid (`y = 0.50 .. 0.86`, `10` arch segments along Z, extruded along X!)
    const ARCH: u32 = 10;
    let lb_lid = mesh_offset(verts.len())? - v0;
    for ix in 0..=1 {
        let x = if ix == 0 { -0.55 } else { 0.55 };
        for ia in 0..=ARCH {
            let ang = PI * to_f32(ia) / to_f32(ARCH);
            let z = -0.37 * ang.cos();
            let y = 0.50 + 0.34 * ang.sin();
            verts.push(make_vertex([x, y, z], [0.0, ang.sin(), -ang.cos()]));
        }
    }
    let row = ARCH + 1;
    for ia in 0..ARCH {
        let a = lb_lid + ia;
        let b = a + row;
        idxs.extend_from_slice(&[a, b, a + 1, a + 1, b, b + 1]);
    }
    // End-caps on the curved lid
    for side in [-1.0_f32, 1.0] {
        let x = side * 0.55;
        let center_idx = mesh_offset(verts.len())? - v0;
        verts.push(make_vertex([x, 0.50, 0.0], [side, 0.0, 0.0]));
        for ia in 0..=ARCH {
            let ang = PI * to_f32(ia) / to_f32(ARCH);
            verts.push(make_vertex([x, 0.50 + 0.34 * ang.sin(), -0.37 * ang.cos()], [side, 0.0, 0.0]));
        }
        for ia in 0..ARCH {
            if side > 0.0 {
                idxs.extend_from_slice(&[center_idx, center_idx + 1 + ia, center_idx + 2 + ia]);
            } else {
                idxs.extend_from_slice(&[center_idx, center_idx + 2 + ia, center_idx + 1 + ia]);
            }
        }
    }

    finish_mesh(v0, i0, idxs.len())
}

/// Mesh 5 — Stylized Tropical Palm Tree (curved leaning ringed trunk + 7 arching lush palm fronds!).
fn build_palm_tree(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) -> Result<MeshRange, String> {
    let v0 = mesh_offset(verts.len())?;
    let i0 = mesh_offset(idxs.len())?;

    // 1. Curved leaning segmented trunk (`y = 0.0 -> 4.95`, curving toward `+X = 0.82`)
    const TRUNK_SEGS: u8 = 8;
    let trunk_center = |t: f32| -> Vec3 {
        vec3(0.82 * (t * t * 0.7 + t * 0.3), t * 4.95, 0.14 * (t * PI).sin())
    };
    for s in 0..TRUNK_SEGS {
        let t0 = f32::from(s) / f32::from(TRUNK_SEGS);
        let t1 = f32::from(s + 1) / f32::from(TRUNK_SEGS);
        let r0 = 0.30 * (1.0 - 0.52 * t0);
        let r1 = 0.30 * (1.0 - 0.52 * t1);
        push_tapered_cyl(verts, idxs, v0, trunk_center(t0), trunk_center(t1), r0, r1, 7)?;
    }

    // 2. 7 lush arching V-folded tropical palm fronds radiating from crown `(0.82, 4.90, 0.0)`!
    let crown = vec3(0.82, 4.90, 0.0);
    for f in 0u8..7 {
        let yaw = f32::from(f) * (TAU / 7.0) + 0.25;
        let dir = vec3(yaw.cos(), 0.0, yaw.sin());
        let side = vec3(-yaw.sin(), 0.0, yaw.cos());
        let frond_len = 2.65 + 0.45 * (f32::from(f) * 1.9).sin().abs();

        let frond_spine = |t: f32| -> Vec3 {
            let horiz = t * frond_len;
            let arch_y = 0.92 * (t * PI * 0.72).sin() - 1.15 * t * t;
            crown + dir * horiz + vec3(0.0, arch_y, 0.0)
        };
        for seg in 0u8..5 {
            let t0 = f32::from(seg) / 5.0;
            let t1 = f32::from(seg + 1) / 5.0;
            let s0 = frond_spine(t0);
            let s1 = frond_spine(t1);
            let w0 = 0.52 * (t0 * PI).sin().max(0.08);
            let w1 = 0.52 * (t1 * PI).sin().max(0.05);
            let drop0 = vec3(0.0, -0.14 * w0, 0.0);
            let drop1 = vec3(0.0, -0.14 * w1, 0.0);
            // Left leaflet blade
            let l0 = s0 - side * w0 + drop0;
            let l1 = s1 - side * w1 + drop1;
            push_quad(verts, idxs, v0, [s0.x, s0.y, s0.z], [s1.x, s1.y, s1.z], [l1.x, l1.y, l1.z], [l0.x, l0.y, l0.z])?;
            // Right leaflet blade
            let r0 = s0 + side * w0 + drop0;
            let r1 = s1 + side * w1 + drop1;
            push_quad(verts, idxs, v0, [s0.x, s0.y, s0.z], [r0.x, r0.y, r0.z], [r1.x, r1.y, r1.z], [s1.x, s1.y, s1.z])?;
        }
    }

    finish_mesh(v0, i0, idxs.len())
}

/// Mesh 6 — Smooth UV Sphere (`20 x 12`) reused for flying iron cannonballs, explosions & lanterns!
fn build_uv_sphere(
    verts: &mut Vec<RtVertex>,
    idxs: &mut Vec<u32>,
) -> Result<MeshRange, String> {
    const SEG_U: u32 = 20;
    const SEG_V: u32 = 12;
    let v0 = mesh_offset(verts.len())?;
    let i0 = mesh_offset(idxs.len())?;
    for iv in 0..=SEG_V {
        let phi = PI * to_f32(iv) / to_f32(SEG_V);
        let (sp, cp) = phi.sin_cos();
        for iu in 0..=SEG_U {
            let theta = TAU * to_f32(iu) / to_f32(SEG_U);
            let x = sp * theta.cos();
            let y = cp;
            let z = sp * theta.sin();
            verts.push(make_vertex([x, y, z], [x, y, z]));
        }
    }
    let row = SEG_U + 1;
    for iv in 0..SEG_V {
        for iu in 0..SEG_U {
            let a = iv * row + iu;
            let b = a + row;
            idxs.extend_from_slice(&[a, b, a + 1, a + 1, b, b + 1]);
        }
    }
    finish_mesh(v0, i0, idxs.len())
}

// =============================================================================
// 8. True 4-Point Symbolic Naval Buoyancy, Skeleton Galleons, Cannons & Gameplay
// =============================================================================

const ISLAND_CENTERS: [[f32; 2]; 5] = [
    [58.0, -42.0],  // 0: Smuggler's Cove
    [-64.0, -52.0], // 1: Golden Sandbar
    [88.0, 58.0],   // 2: Skull Spire
    [-78.0, 64.0],  // 3: Emerald Lagoon
    [8.0, -112.0],  // 4: Captain's Reef
];

const MAX_INSTANCES: usize = 64;
const MAX_CANNONBALLS: usize = 12;
const MAX_PUFFS: usize = 6;

#[derive(Clone, Copy)]
struct ShipBuoyancy {
    y: f32,
    pitch: f32,
    roll: f32,
}

/// Evaluates TRUE 4-point naval buoyancy directly on the exact symbolic `caribbean_ocean` surface
/// (bow `+4.2m`, stern `-4.2m`, port `-1.8m`, starboard `+1.8m`) + cross-check with `grad_caribbean_ocean_p`!
fn eval_ship_buoyancy(
    pos_xz: Vec2,
    yaw: f32,
    scale: f32,
    turn_heel: f32,
    time: f32,
) -> ShipBuoyancy {
    let fwd = vec2(yaw.sin(), -yaw.cos());
    let right = vec2(yaw.cos(), yaw.sin());
    let l_half = 4.2 * scale;
    let w_half = 1.8 * scale;

    let bow = pos_xz + fwd * l_half;
    let stern = pos_xz - fwd * l_half;
    let port = pos_xz - right * w_half;
    let stbd = pos_xz + right * w_half;

    let h_bow = caribbean_ocean(vec3(bow.x, bow.y, time));
    let h_stern = caribbean_ocean(vec3(stern.x, stern.y, time));
    let h_port = caribbean_ocean(vec3(port.x, port.y, time));
    let h_stbd = caribbean_ocean(vec3(stbd.x, stbd.y, time));
    let g_mid = grad_caribbean_ocean_p(vec3(pos_xz.x, pos_xz.y, time));

    let avg_y = (h_bow + h_stern + h_port + h_stbd) * 0.25;
    let pitch = ((h_bow - h_stern) / (2.0 * l_half)).atan() * 0.85
        + (g_mid.x * fwd.x + g_mid.y * fwd.y) * 0.15;
    let roll = ((h_port - h_stbd) / (2.0 * w_half)).atan() * 0.85 + turn_heel;
    ShipBuoyancy {
        y: avg_y + 0.08 * scale,
        pitch: pitch.clamp(-0.32, 0.32),
        roll: roll.clamp(-0.42, 0.42),
    }
}

#[derive(Clone, Copy)]
struct SkeletonGalleon {
    pos_xz: Vec2,
    yaw: f32,
    orbit_center: Vec2,
    orbit_radius: f32,
    orbit_phase: f32,
    orbit_speed: f32,
    hp: i32,
    sunk: bool,
    sink_progress: f32,
    fire_timer: f32,
    hit_reel: f32,
    captain_chest_pos: Vec3,
    captain_chest_active: bool,
}

#[derive(Clone, Copy)]
struct Cannonball {
    active: bool,
    from_enemy: bool,
    pos: Vec3,
    vel: Vec3,
    age: f32,
}

#[derive(Clone, Copy)]
struct BlastPuff {
    active: bool,
    pos: Vec3,
    age: f32,
    max_age: f32,
    max_radius: f32,
    color: [f32; 3],
}

#[derive(Clone, Copy)]
struct PalmTreePlacement {
    pos: [f32; 3],
    yaw: f32,
    scale: f32,
}

fn build_island_chests() -> [(Vec3, bool); 5] {
    // Place 1 ornate Gold Treasure Chest on the sunlit golden sandy beach of each island!
    let offsets: [(f32, f32); 5] = [
        (-10.5, 6.8),  // Smuggler's Cove beach facing the spawn sea!
        (10.8, 6.2),   // Golden Sandbar facing center sea
        (-9.6, -7.8),  // Skull Spire south cove
        (10.5, -6.8),  // Emerald Lagoon east sandbar
        (-2.5, 11.4),  // Captain's Reef south beach facing origin!
    ];
    let mut out = [(Vec3::splat(0.0), false); 5];
    for i in 0..5 {
        let cx = ISLAND_CENTERS[i][0] + offsets[i].0;
        let cz = ISLAND_CENTERS[i][1] + offsets[i].1;
        let y = island_height(vec2(cx, cz)).max(0.35);
        out[i] = (vec3(cx, y, cz), false);
    }
    out
}

fn build_palm_trees() -> [PalmTreePlacement; 18] {
    // 18 stylized tropical palm trees dotting the beaches & grassy hilltops across all 5 islands!
    let specs: [(usize, f32, f32, f32, f32); 18] = [
        (0, -6.5, 9.2, 0.4, 1.15),
        (0, 8.8, 5.4, 2.1, 1.05),
        (0, 4.2, -9.5, 4.3, 1.25),
        (0, -9.8, -4.5, 1.2, 0.98),
        (1, 7.2, 9.6, 0.9, 1.20),
        (1, -8.5, 7.2, 3.0, 1.05),
        (1, -5.2, -9.4, 5.1, 1.18),
        (1, 9.6, -4.2, 1.7, 1.00),
        (2, -10.8, -3.5, 2.4, 1.30),
        (2, -4.8, -10.2, 0.6, 1.12),
        (2, 9.2, -6.8, 4.8, 1.22),
        (3, 9.4, -3.6, 1.1, 1.24),
        (3, 4.6, -10.2, 3.7, 1.08),
        (3, -9.2, -5.8, 5.5, 1.15),
        (3, -7.8, 7.4, 2.2, 1.02),
        (4, -7.2, 9.8, 0.3, 1.28),
        (4, 7.8, 9.2, 2.8, 1.18),
        (4, 3.5, -8.8, 4.6, 1.12),
    ];
    let mut palms = [PalmTreePlacement { pos: [0.0; 3], yaw: 0.0, scale: 1.0 }; 18];
    for (idx, &(isl, dx, dz, yaw, scale)) in specs.iter().enumerate() {
        let x = ISLAND_CENTERS[isl][0] + dx;
        let z = ISLAND_CENTERS[isl][1] + dz;
        let y = island_height(vec2(x, z)).max(0.25) - 0.15;
        palms[idx] = PalmTreePlacement { pos: [x, y, z], yaw, scale };
    }
    palms
}

fn build_skeleton_galleons() -> [SkeletonGalleon; 3] {
    // 3 patrolling black-and-crimson Skeleton Galleons!
    // Galleon 0 patrols right in front of your launch course so naval combat begins immediately!
    [
        SkeletonGalleon {
            pos_xz: vec2(22.0, -24.0),
            yaw: -1.1,
            orbit_center: vec2(12.0, -34.0),
            orbit_radius: 26.0,
            orbit_phase: 0.38,
            orbit_speed: 0.19,
            hp: 3,
            sunk: false,
            sink_progress: 0.0,
            fire_timer: 2.8,
            hit_reel: 0.0,
            captain_chest_pos: Vec3::splat(0.0),
            captain_chest_active: false,
        },
        SkeletonGalleon {
            pos_xz: vec2(-32.0, 22.0),
            yaw: 0.6,
            orbit_center: vec2(-22.0, 14.0),
            orbit_radius: 28.0,
            orbit_phase: 2.4,
            orbit_speed: -0.17,
            hp: 3,
            sunk: false,
            sink_progress: 0.0,
            fire_timer: 3.6,
            hit_reel: 0.0,
            captain_chest_pos: Vec3::splat(0.0),
            captain_chest_active: false,
        },
        SkeletonGalleon {
            pos_xz: vec2(44.0, 28.0),
            yaw: 2.1,
            orbit_center: vec2(32.0, 22.0),
            orbit_radius: 30.0,
            orbit_phase: 4.5,
            orbit_speed: 0.16,
            hp: 3,
            sunk: false,
            sink_progress: 0.0,
            fire_timer: 4.2,
            hit_reel: 0.0,
            captain_chest_pos: Vec3::splat(0.0),
            captain_chest_active: false,
        },
    ]
}

fn alloc_hdr_texture(metal: &MetalDevice, w: u32, h: u32) -> Result<MetalTexture2d, String> {
    metal
        .new_texture_2d(w, h, MetalTexFormat::Rgba16Float)
        .map_err(|e| format!("hdr_tex alloc ({w}x{h}) failed: {e}"))
}

fn format_gold(g: u32) -> String {
    if g >= 1000 {
        format!("{},{:03}", g / 1000, g % 1000)
    } else {
        format!("{g}")
    }
}

fn run() -> Result<(), String> {
    let mut smoke_frames: u64 = 0;
    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        if arg != "--smoke-frames" {
            return Err(format!("unknown argument: {arg}"));
        }
        let v = args.next().ok_or("missing --smoke-frames count")?;
        smoke_frames = v.parse::<u64>().map_err(|e| format!("invalid --smoke-frames {v}: {e}"))?;
        if smoke_frames == 0 {
            return Err("--smoke-frames must be positive".into());
        }
    }

    let metal = MetalDevice::system_default().map_err(|e| format!("Metal init failed: {e}"))?;
    if !metal.supports_raytracing() {
        return Err("GPU reports supportsRaytracing == false (refusing CPU fallback)".into());
    }
    let gpu_name = metal.info().name.as_str().to_owned();

    // 1. Compile pure-Rust Shader IR -> Metal 3.2 MSL + synthesize exact symbolic ocean & island gradients!
    let mut msl_src = String::with_capacity(64 * 1024);
    emit_msl(&SEA_SHADER_MODULE, &mut msl_src)
        .map_err(|e| format!("Rust -> MSL emission failed: {e}"))?;

    let mut diff_msl = String::with_capacity(12 * 1024);
    emit_msl_symbolic_grad(&caribbean_ocean::IR, "p", &mut diff_msl)
        .map_err(|e| format!("emit_msl_symbolic_grad(caribbean_ocean) failed: {e}"))?;
    diff_msl.push('\n');
    emit_msl_symbolic_grad(&island_height::IR, "xz", &mut diff_msl)
        .map_err(|e| format!("emit_msl_symbolic_grad(island_height) failed: {e}"))?;
    diff_msl.push('\n');

    let insert_at = msl_src
        .find("float caribbean_ocean(")
        .ok_or_else(|| "emitted MSL missing caribbean_ocean helper marker".to_owned())?;
    msl_src.insert_str(insert_at, &diff_msl);
    let msl_bytes = msl_src.len();
    let diff_bytes = diff_msl.len();

    let kernel_world = metal
        .compile_msl_with_version(&msl_src, sea_world_pass::ENTRY.name, MetalLanguageVersion::V3_2)
        .map_err(|e| {
            format!("Metal 3.2 sea_world_pass compile failed: {e}\n--- emitted MSL ---\n{msl_src}")
        })?;
    let kernel_present = metal
        .compile_msl_with_version(&msl_src, sea_present_pass::ENTRY.name, MetalLanguageVersion::V3_2)
        .map_err(|e| format!("Metal 3.2 sea_present_pass compile failed: {e}"))?;

    // 2. Build all 7 CAD-lofted Pirate 3D triangle meshes & hardware-compacted BLASes!
    let mut vertices: Vec<RtVertex> = Vec::with_capacity(12_000);
    let mut indices: Vec<u32> = Vec::with_capacity(32_000);

    let m_hull = build_pirate_sloop_hull(&mut vertices, &mut indices)?;
    let m_sail = build_billowing_sail(&mut vertices, &mut indices)?;
    let m_wheel = build_helm_wheel(&mut vertices, &mut indices)?;
    let m_cannon = build_pirate_cannon(&mut vertices, &mut indices)?;
    let m_chest = build_treasure_chest(&mut vertices, &mut indices)?;
    let m_palm = build_palm_tree(&mut vertices, &mut indices)?;
    let m_sphere = build_uv_sphere(&mut vertices, &mut indices)?;
    let meshes = [m_hull, m_sail, m_wheel, m_cannon, m_chest, m_palm, m_sphere];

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

    let build_blas = |mr: MeshRange| -> Result<(MetalAccelStruct, usize), String> {
        let tris = to_usize(mr.offsets.z);
        let i_start = to_usize(mr.offsets.y);
        let mesh_indices = tris.checked_mul(3)
            .and_then(|n| indices.get(i_start..)?.get(..n))
            .ok_or_else(|| format!("invalid BLAS index range at {i_start} for {tris} triangles"))?;
        let v_start = to_usize(mr.offsets.x);
        let max_v = to_usize(*mesh_indices.iter().max().ok_or("empty BLAS mesh")?);
        let mesh_vertices = vertices.get(v_start..)
            .and_then(|vs| vs.get(..=max_v))
            .ok_or_else(|| format!("invalid BLAS vertex {max_v} relative to {v_start}"))?;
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

    let (blas_hull, raw_0) = build_blas(m_hull)?;
    let (blas_sail, raw_1) = build_blas(m_sail)?;
    let (blas_wheel, raw_2) = build_blas(m_wheel)?;
    let (blas_cannon, raw_3) = build_blas(m_cannon)?;
    let (blas_chest, raw_4) = build_blas(m_chest)?;
    let (blas_palm, raw_5) = build_blas(m_palm)?;
    let (blas_sphere, raw_6) = build_blas(m_sphere)?;
    let blas_refs = [
        &blas_hull,
        &blas_sail,
        &blas_wheel,
        &blas_cannon,
        &blas_chest,
        &blas_palm,
        &blas_sphere,
    ];
    let total_raw = [raw_0, raw_1, raw_2, raw_3, raw_4, raw_5, raw_6]
        .into_iter()
        .try_fold(0usize, usize::checked_add)
        .ok_or("uncompacted BLAS byte count overflow")?;
    let total_comp = blas_refs
        .iter()
        .map(|blas| blas.size_bytes())
        .try_fold(0usize, usize::checked_add)
        .ok_or("compacted BLAS byte count overflow")?;

    // 3. Allocate triple-buffered zero-bubble 64-instance TLAS & uniform rings!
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
    let mut root_ring: [MetalBuf<SeaFrameRoot>; FRAME_RING_LEN] = [
        metal.new_typed_buffer(1).map_err(|e| format!("root_ring[0] failed: {e}"))?,
        metal.new_typed_buffer(1).map_err(|e| format!("root_ring[1] failed: {e}"))?,
        metal.new_typed_buffer(1).map_err(|e| format!("root_ring[2] failed: {e}"))?,
    ];

    // Pre-populate hidden descriptors so initial TLAS builds are 100% valid on all 3 slots.
    let hidden_q = vec4(0.0, 0.0, 0.0, 1.0);
    let hidden_mat = make_transform_quat_scale3([0.0, -500.0, 0.0], hidden_q, [0.001, 0.001, 0.001]);
    let hidden_desc = MtlInstanceDescriptor {
        transformation_matrix: hidden_mat,
        options: MTL_INSTANCE_OPTION_OPAQUE,
        mask: 0xFF,
        intersection_function_table_offset: 0,
        acceleration_structure_index: 6,
    };
    for (slot, buffer) in inst_desc_ring.iter_mut().enumerate() {
        buffer.try_as_mut_slice()
            .map_err(|e| format!("inst_desc[{slot}] init failed: {e}"))?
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

    // 4. Open 1440x900 120 Hz ProMotion XDR HDR Window!
    let mut window = LiveMetalWindow::open_hdr(&metal, "SEA OF BLAZE", 1440, 900)
        .map_err(|e| format!("LiveMetalWindow::open_hdr failed: {e}"))?;
    if smoke_frames == 0 {
        window.enable_fps_mouse_capture();
    }

    let mut tex_w = window.width_px().max(1);
    let mut tex_h = window.height_px().max(1);
    let mut hdr_tex = alloc_hdr_texture(&metal, tex_w, tex_h)?;

    println!(
        "SEA OF BLAZE opened on {gpu_name} | {msl_bytes}B Metal 3.2 MSL ({diff_bytes}B gpu::diff) | \
         7 Compacted BLASes {:.1}KB -> {:.1}KB | {MAX_INSTANCES} live TLAS instances | \
         W/S=Sails, A/D=Steer, Click/Space=Fire Cannons, E=Overboard/Board, V=1st/3rd Cam, R=New Voyage",
        f64_from_usize(total_raw) / 1024.0,
        f64_from_usize(total_comp) / 1024.0,
    );

    // 5. Initial Voyage State — Start right at the helm of your Pirate Sloop in 3rd-Person Chase View!
    let palms = build_palm_trees();
    let sun_v = normalize(vec3(0.46, 0.44, -0.77));

    let mut ship_xz = vec2(0.0, 12.0);
    let mut ship_yaw = 0.42_f32;
    let mut ship_speed = 5.2_f32;
    let mut sail_trim = 0.48_f32;
    let mut rudder_ang = 0.0_f32;
    let mut wheel_spin = 0.0_f32;
    let mut hull_hp = 1.0_f32;
    let mut cannon_cooldown = 0.0_f32;
    let mut port_recoil = 0.0_f32;
    let mut stbd_recoil = 0.0_f32;
    let mut cam_kick = 0.0_f32;

    let mut cam_yaw = ship_yaw;
    let mut cam_pitch = -0.14_f32;
    let mut first_person = false;
    let mut overboard = false;
    let mut swimmer_pos = Vec3::splat(0.0);
    let mut swimmer_vel = Vec3::splat(0.0);
    let mut oxygen = 1.0_f32;

    let mut island_chests = build_island_chests();
    let mut galleons = build_skeleton_galleons();
    let mut cannonballs = [Cannonball {
        active: false,
        from_enemy: false,
        pos: Vec3::splat(0.0),
        vel: Vec3::splat(0.0),
        age: 0.0,
    }; MAX_CANNONBALLS];
    let mut puffs = [BlastPuff {
        active: false,
        pos: Vec3::splat(0.0),
        age: 0.0,
        max_age: 1.0,
        max_radius: 1.0,
        color: [2.5, 1.2, 0.3],
    }; MAX_PUFFS];

    let mut splash0 = vec4(0.0, 0.0, 9.0, 0.0);
    let mut splash1 = vec4(0.0, 0.0, 9.0, 0.0);
    let mut next_splash = 0usize;

    let mut gold: u32 = 0;
    let mut voyage_num: u32 = 1;
    let mut voyage_time = 0.0_f32;
    let mut best_voyage: Option<f32> = None;
    let mut victory_cooldown = 0.0_f32;

    let mut muzzle_flash = 0.0_f32;
    let mut hit_flash = 0.0_f32;
    let mut plunder_flash = 0.0_f32;
    let mut victory_flash = 0.0_f32;

    let mut sim_time = 0.0_f32;
    let mut frame_idx: u32 = 0;
    let mut total_frames: u64 = 0;
    let mut last_tick = Instant::now();
    let mut hud_timer = Instant::now();
    let mut hud_frames: u32 = 0;

    let spawn_splash = |pos_xz: Vec2, strength: f32, s0: &mut Vec4, s1: &mut Vec4, turn: &mut usize| {
        let v = vec4(pos_xz.x, pos_xz.y, 0.0, strength);
        if *turn == 0 {
            *s0 = v;
        } else {
            *s1 = v;
        }
        *turn = 1 - *turn;
    };

    let spawn_puff = |pos: Vec3, max_radius: f32, max_age: f32, color: [f32; 3], puffs: &mut [BlastPuff; MAX_PUFFS]| {
        let mut pick = 0usize;
        let mut oldest = -1.0_f32;
        for (i, pf) in puffs.iter().enumerate() {
            if !pf.active {
                pick = i;
                break;
            }
            if pf.age > oldest {
                oldest = pf.age;
                pick = i;
            }
        }
        puffs[pick] = BlastPuff { active: true, pos, age: 0.0, max_age, max_radius, color };
    };

    loop {
        let now = Instant::now();
        let dt = (now - last_tick).as_secs_f32().clamp(0.0005, 0.05);
        last_tick = now;

        let input = window.poll_events();
        if input.should_close {
            if total_frames < smoke_frames {
                return Err(format!("window closed after {total_frames}/{smoke_frames} smoke frames"));
            }
            break;
        }

        // Free 360° mouse look / cannon aiming!
        let look_x = if input.look_dx != 0.0 { input.look_dx } else { input.drag_dx };
        let look_y = if input.look_dy != 0.0 { input.look_dy } else { input.drag_dy };
        if look_x != 0.0 || look_y != 0.0 {
            cam_yaw += look_x * 0.0028;
            cam_pitch = (cam_pitch - look_y * 0.0024).clamp(-1.35, 1.28);
        }

        // `V`: Toggle 3rd-Person Chase Sloop View <-> 1st-Person Captain's Wheel View!
        if input.toggle_denoise && !overboard {
            first_person = !first_person;
        }

        // `R` or post-victory auto-reset: Start fresh Voyage!
        let mut reset_voyage = input.reset_camera;
        if victory_cooldown > 0.0 {
            victory_cooldown -= dt;
            if victory_cooldown <= 0.0 {
                voyage_num += 1;
                reset_voyage = true;
            }
        }
        if reset_voyage {
            ship_xz = vec2(0.0, 12.0);
            ship_yaw = 0.42;
            ship_speed = 5.2;
            sail_trim = 0.48;
            rudder_ang = 0.0;
            wheel_spin = 0.0;
            hull_hp = 1.0;
            overboard = false;
            oxygen = 1.0;
            cam_yaw = ship_yaw;
            cam_pitch = -0.14;
            island_chests = build_island_chests();
            galleons = build_skeleton_galleons();
            for cb in &mut cannonballs {
                cb.active = false;
            }
            for pf in &mut puffs {
                pf.active = false;
            }
            voyage_time = 0.0;
            victory_cooldown = 0.0;
        }

        sim_time += dt;
        voyage_time += dt;
        cannon_cooldown = (cannon_cooldown - dt).max(0.0);
        port_recoil = (port_recoil - dt * 2.8).max(0.0);
        stbd_recoil = (stbd_recoil - dt * 2.8).max(0.0);
        cam_kick = (cam_kick - dt * 3.5).max(0.0);
        muzzle_flash = (muzzle_flash - dt * 3.8).max(0.0);
        hit_flash = (hit_flash - dt * 2.8).max(0.0);
        plunder_flash = (plunder_flash - dt * 2.1).max(0.0);
        victory_flash = (victory_flash - dt * 0.65).max(0.0);

        if splash0.w > 0.001 {
            splash0.z += dt;
            if splash0.z > 5.0 {
                splash0.w = 0.0;
            }
        }
        if splash1.w > 0.001 {
            splash1.z += dt;
            if splash1.z > 5.0 {
                splash1.w = 0.0;
            }
        }

        // Evaluate Player Sloop 4-point symbolic ocean buoyancy!
        let ship_b = eval_ship_buoyancy(
            ship_xz,
            ship_yaw,
            1.0,
            -rudder_ang * (ship_speed / 12.5).clamp(0.0, 1.0) * 0.24,
            sim_time,
        );
        let ship_pos = vec3(ship_xz.x, ship_b.y, ship_xz.y);
        let ship_q = quat_from_ypr(ship_yaw, ship_b.pitch, ship_b.roll);
        let ship_right_xz = vec2(ship_yaw.cos(), ship_yaw.sin());

        // `E`: Jump Overboard / Board Ship!
        if input.interact_pressed {
            if !overboard {
                overboard = true;
                swimmer_pos = ship_pos + vec3(ship_right_xz.x * 3.2, 2.2, ship_right_xz.y * 3.2);
                swimmer_vel = vec3(ship_right_xz.x * 6.5, 4.2, ship_right_xz.y * 6.5);
                spawn_splash(vec2(swimmer_pos.x, swimmer_pos.z), 1.35, &mut splash0, &mut splash1, &mut next_splash);
            } else if length(vec2(swimmer_pos.x - ship_xz.x, swimmer_pos.z - ship_xz.y)) < 13.0 {
                overboard = false;
                oxygen = 1.0;
            }
        }

        // Helm Sailing Controls vs Free 3D Swimming/Island Walking!
        if !overboard {
            oxygen = (oxygen + 0.9 * dt).min(1.0);
            if input.move_fwd {
                sail_trim = (sail_trim + 0.58 * dt).clamp(0.0, 1.0);
            }
            if input.move_back {
                sail_trim = (sail_trim - 0.65 * dt).clamp(0.0, 1.0);
            }
            let steer_in = (if input.move_right { 1.0_f32 } else { 0.0 })
                - (if input.move_left { 1.0_f32 } else { 0.0 });
            rudder_ang += (steer_in - rudder_ang) * (dt * 4.5).min(1.0);
            wheel_spin += rudder_ang * dt * 4.8;

            // Ship forward speed builds smoothly up to ~12.4 m/s (~24 knots!) with sail trim!
            let target_spd = sail_trim * 12.4;
            ship_speed += (target_spd - ship_speed) * (dt * 1.15).min(1.0);
            let turn_rate = rudder_ang * (0.42 + 0.42 * (ship_speed / 12.4).clamp(0.0, 1.0));
            ship_yaw += turn_rate * dt;
            // Gentle auto-follow camera yaw slightly when turning the helm so sailing feels effortless!
            cam_yaw += turn_rate * dt * 0.65;
        } else {
            // Unattended sloop glides gently to a slow idle drift while you swim!
            ship_speed *= (-dt * 0.45).exp();
        }

        // Advance sloop across the sea + soft sandy-shoal bounce off all 5 islands!
        let new_fwd = vec2(ship_yaw.sin(), -ship_yaw.cos());
        ship_xz += new_fwd * (ship_speed * dt);
        // Keep voyage within open Caribbean horizon (r < 165 m)
        let r_origin = length(ship_xz);
        if r_origin > 165.0 {
            ship_xz *= 165.0 / r_origin;
        }
        let shoal_h = island_height(ship_xz);
        if shoal_h > -1.15 {
            let gh = grad_island_height_xz(ship_xz);
            let g_len = length(gh).max(0.001);
            let push_out = vec2(-gh.x / g_len, -gh.y / g_len);
            ship_xz += push_out * ((shoal_h + 1.15) * 0.85 + 0.15);
            ship_speed *= 0.84;
        }

        // Camera Basis (3rd-Person Chase Sloop View, 1st-Person Helm View, or Free Overboard Swimmer!)
        let (sy, cy) = cam_yaw.sin_cos();
        let (sp, cp) = (cam_pitch + cam_kick * 0.04).clamp(-1.38, 1.32).sin_cos();
        let cam_fwd = normalize(vec3(sy * cp, sp, -cy * cp));
        let cam_right = normalize(cross(cam_fwd, vec3(0.0, 1.0, 0.0)));
        let cam_up = normalize(cross(cam_right, cam_fwd));

        let cam_pos = if overboard {
            let flat_fwd = vec3(sy, 0.0, -cy);
            let flat_right = vec3(cy, 0.0, sy);
            let mf = (if input.move_fwd { 1.0_f32 } else { 0.0 })
                - (if input.move_back { 1.0_f32 } else { 0.0 });
            let mr = (if input.move_right { 1.0_f32 } else { 0.0 })
                - (if input.move_left { 1.0_f32 } else { 0.0 });
            let swim_xz = vec2(swimmer_pos.x, swimmer_pos.z);
            let wy = caribbean_ocean(vec3(swim_xz.x, swim_xz.y, sim_time));
            let gh = island_height(swim_xz);
            let in_water = swimmer_pos.y < wy + 0.25;
            if in_water {
                if swimmer_pos.y < wy - 0.15 {
                    oxygen = (oxygen - 0.055 * dt).max(0.0);
                    if oxygen <= 0.001 {
                        swimmer_vel.y = swimmer_vel.y.max(12.0);
                    }
                } else {
                    oxygen = (oxygen + 0.75 * dt).min(1.0);
                }
                let thrust = if input.boost_held { 28.0 } else { 15.0 };
                swimmer_vel += (cam_fwd * mf + flat_right * mr) * (thrust * dt);
                if input.move_up || input.jump_pressed {
                    swimmer_vel.y += 18.0 * dt;
                }
                // Gentle surface bobbing when idle near surface
                let sub = wy - swimmer_pos.y;
                if sub > -0.2 && sub < 1.0 && mf.abs() < 0.01 && !input.move_up {
                    swimmer_vel.y += (0.45 - sub) * 5.0 * dt;
                }
                swimmer_vel *= (-dt * 2.4).exp();
            } else {
                oxygen = (oxygen + 0.9 * dt).min(1.0);
                let on_ground = swimmer_pos.y <= gh + 1.85 && swimmer_vel.y <= 1.0;
                if on_ground {
                    let thrust = if input.boost_held { 32.0 } else { 19.0 };
                    swimmer_vel += (flat_fwd * mf + flat_right * mr) * (thrust * dt);
                    swimmer_vel *= (-dt * 3.2).exp();
                    if input.jump_pressed {
                        swimmer_vel.y = 9.5;
                    }
                } else {
                    swimmer_vel.y -= 18.0 * dt;
                }
            }
            swimmer_pos += swimmer_vel * dt;
            let new_gh = island_height(vec2(swimmer_pos.x, swimmer_pos.z));
            if swimmer_pos.y < new_gh + 1.55 {
                swimmer_pos.y = new_gh + 1.55;
                if swimmer_vel.y < 0.0 {
                    swimmer_vel.y = 0.0;
                }
            }
            swimmer_pos
        } else if first_person {
            // 1st-Person Captain's Wheel Camera right behind the spinning 8-spoke wheel!
            ship_pos + quat_rotate(ship_q, vec3(0.0, 2.52, 2.95))
        } else {
            // Iconic 3rd-Person Chase Sloop Camera orbiting freely 360° around your ship!
            let focus = ship_pos + vec3(0.0, 3.65, 0.0);
            let mut eye = focus - cam_fwd * 15.8 + vec3(0.0, 0.95, 0.0);
            let min_eye_y = caribbean_ocean(vec3(eye.x, eye.z, sim_time))
                .max(island_height(vec2(eye.x, eye.z)))
                + 1.35;
            if eye.y < min_eye_y {
                eye.y = min_eye_y;
            }
            eye
        };

        // Fire Broadside Cannons on Left Click or Space when at helm!
        let fire_req = !overboard && (input.left_click_pressed || input.jump_pressed) && cannon_cooldown <= 0.0;
        if fire_req {
            cannon_cooldown = 0.42;
            muzzle_flash = 1.0;
            cam_kick = 1.0;
            // Pick Port (-X) or Starboard (+X) broadside cannon matching camera aim side!
            let aim_side = dot(vec2(cam_fwd.x, cam_fwd.z), ship_right_xz);
            let side_sign = if aim_side >= 0.0 { 1.0_f32 } else { -1.0 };
            if side_sign > 0.0 {
                stbd_recoil = 1.0;
            } else {
                port_recoil = 1.0;
            }
            let muzzle_local = vec3(side_sign * 2.15, 1.55, -0.35);
            let muzzle_world = ship_pos + quat_rotate(ship_q, muzzle_local);
            let shot_dir = normalize(cam_fwd + vec3(0.0, 0.135, 0.0));
            for cb in &mut cannonballs {
                if !cb.active {
                    *cb = Cannonball {
                        active: true,
                        from_enemy: false,
                        pos: muzzle_world,
                        vel: shot_dir * 68.0 + vec3(new_fwd.x, 0.0, new_fwd.y) * (ship_speed * 0.35),
                        age: 0.0,
                    };
                    break;
                }
            }
            spawn_puff(muzzle_world, 1.35, 0.24, [3.2, 1.85, 0.42], &mut puffs);
        }

        // Update 3 Patrolling Enemy Skeleton Galleons (buoyancy, orbit, sinking, enemy cannon fire!)
        for g in &mut galleons {
            g.hit_reel *= (-dt * 3.2).exp();
            if !g.sunk {
                g.orbit_phase += g.orbit_speed * dt;
                let (so, co) = g.orbit_phase.sin_cos();
                let target_xz = g.orbit_center + vec2(co * g.orbit_radius, so * g.orbit_radius);
                let to_t = target_xz - g.pos_xz;
                let d_t = length(to_t).max(0.01);
                let dir_xz = to_t / d_t;
                g.pos_xz += dir_xz * (5.8 * dt);
                g.yaw = dir_xz.x.atan2(-dir_xz.y);

                // Keep Skeleton Galleons clear of islands!
                let gh = island_height(g.pos_xz);
                if gh > -1.4 {
                    let gr = grad_island_height_xz(g.pos_xz);
                    let gl = length(gr).max(0.001);
                    g.pos_xz += vec2(-gr.x / gl, -gr.y / gl) * ((gh + 1.4) * 0.9);
                }

                // Skeleton Galleon fires glowing fiery cannonballs when player is within 68 m!
                let to_player = ship_xz - g.pos_xz;
                let d_player = length(to_player);
                g.fire_timer -= dt;
                if d_player < 68.0 && g.fire_timer <= 0.0 {
                    g.fire_timer = 3.2 + (sim_time * 1.7).sin().abs() * 1.2;
                    let gb = eval_ship_buoyancy(g.pos_xz, g.yaw, 1.35, 0.0, sim_time);
                    let g_origin = vec3(g.pos_xz.x, gb.y + 2.4, g.pos_xz.y);
                    let lead_p = vec3(ship_xz.x, ship_pos.y + 1.0, ship_xz.y) - g_origin;
                    let horiz = length(vec2(lead_p.x, lead_p.z)).max(1.0);
                    let flight_t = (horiz / 42.0).clamp(0.35, 1.8);
                    // Slight pirate spread so active steering lets you dodge cleanly!
                    let spread = (sim_time * 3.1 + g.orbit_phase).sin() * 3.5;
                    let vel = vec3(
                        (lead_p.x + spread) / flight_t,
                        (lead_p.y + 0.5 * 18.0 * flight_t * flight_t) / flight_t,
                        (lead_p.z - spread * 0.6) / flight_t,
                    );
                    for cb in &mut cannonballs {
                        if !cb.active {
                            *cb = Cannonball {
                                active: true,
                                from_enemy: true,
                                pos: g_origin,
                                vel,
                                age: 0.0,
                            };
                            break;
                        }
                    }
                    spawn_puff(g_origin, 1.5, 0.28, [3.0, 0.85, 0.22], &mut puffs);
                }
            } else if g.sink_progress < 1.0 {
                g.sink_progress = (g.sink_progress + dt * 0.28).min(1.0);
            }
        }

        // Update Live Arcing Cannonballs, Galleon Hits, Player Hits & Ocean Splashdowns!
        for cb in &mut cannonballs {
            if !cb.active {
                continue;
            }
            cb.age += dt;
            cb.vel.y -= 18.0 * dt;
            cb.pos += cb.vel * dt;

            if cb.age > 5.0 {
                cb.active = false;
                continue;
            }

            // Check player cannonball hitting Skeleton Galleons!
            if !cb.from_enemy {
                let mut hit_ship = false;
                for g in &mut galleons {
                    if g.sunk {
                        continue;
                    }
                    let gb = eval_ship_buoyancy(g.pos_xz, g.yaw, 1.35, 0.0, sim_time);
                    let g_center = vec3(g.pos_xz.x, gb.y + 2.2, g.pos_xz.y);
                    if length(cb.pos - g_center) < 5.4 {
                        cb.active = false;
                        hit_ship = true;
                        hit_flash = 1.0;
                        g.hp -= 1;
                        g.hit_reel = 0.36;
                        spawn_puff(cb.pos, 3.0, 0.55, [3.6, 1.55, 0.28], &mut puffs);
                        if g.hp <= 0 {
                            g.sunk = true;
                            g.sink_progress = 0.0;
                            g.captain_chest_pos = vec3(g.pos_xz.x, gb.y, g.pos_xz.y);
                            g.captain_chest_active = true;
                            gold += 200;
                            spawn_puff(g_center + vec3(0.0, 1.5, 0.0), 4.8, 0.85, [3.8, 1.35, 0.22], &mut puffs);
                            spawn_splash(g.pos_xz, 1.85, &mut splash0, &mut splash1, &mut next_splash);
                        }
                        break;
                    }
                }
                if hit_ship {
                    continue;
                }
            } else {
                // Enemy cannonball hitting player sloop!
                let p_center = ship_pos + vec3(0.0, 1.6, 0.0);
                if length(cb.pos - p_center) < 3.6 {
                    cb.active = false;
                    hull_hp = (hull_hp - 0.16).max(0.0);
                    cam_kick = 1.2;
                    spawn_puff(cb.pos, 2.2, 0.42, [3.2, 0.95, 0.22], &mut puffs);
                    if hull_hp <= 0.001 {
                        // Instant friendly pirate respawn with full hull so fun never stops!
                        hull_hp = 1.0;
                        ship_xz = vec2(0.0, 12.0);
                        ship_speed = 4.0;
                    }
                    continue;
                }
            }

            // Splashdown into the Caribbean waves or impact on island sand!
            let wy = caribbean_ocean(vec3(cb.pos.x, cb.pos.z, sim_time));
            let ih = island_height(vec2(cb.pos.x, cb.pos.z));
            if cb.pos.y <= wy && wy >= ih {
                cb.active = false;
                spawn_splash(vec2(cb.pos.x, cb.pos.z), 1.45, &mut splash0, &mut splash1, &mut next_splash);
                spawn_puff(vec3(cb.pos.x, wy + 0.4, cb.pos.z), 1.55, 0.35, [1.5, 1.8, 1.9], &mut puffs);
            } else if cb.pos.y <= ih {
                cb.active = false;
                spawn_puff(cb.pos, 1.8, 0.35, [2.4, 1.4, 0.45], &mut puffs);
            }
        }

        for pf in &mut puffs {
            if pf.active {
                pf.age += dt;
                if pf.age >= pf.max_age {
                    pf.active = false;
                }
            }
        }

        // Plunder Island Chests (within 12.5m by ship or 4.5m swimming/on foot) & Floating Captain's Chests!
        let collect_origin = if overboard { swimmer_pos } else { ship_pos };
        let collect_rad = if overboard { 4.8 } else { 13.0 };
        let mut chests_plundered: u32 = 0;
        let mut progress_bits: u32 = 0;
        for (i, (c_pos, collected)) in island_chests.iter_mut().enumerate() {
            if !*collected && length(vec2(collect_origin.x - c_pos.x, collect_origin.z - c_pos.z)) < collect_rad {
                *collected = true;
                gold += 250;
                plunder_flash = 1.0;
                hull_hp = (hull_hp + 0.20).min(1.0);
            }
            if *collected {
                chests_plundered += 1;
                progress_bits |= 1u32 << i;
            }
        }
        let mut ships_sunk: u32 = 0;
        for (j, g) in galleons.iter_mut().enumerate() {
            if g.sunk {
                ships_sunk += 1;
                progress_bits |= 1u32 << (8 + j);
            }
            if g.captain_chest_active {
                let d_cap = length(vec2(
                    collect_origin.x - g.captain_chest_pos.x,
                    collect_origin.z - g.captain_chest_pos.z,
                ));
                if d_cap < collect_rad {
                    g.captain_chest_active = false;
                    gold += 500;
                    plunder_flash = 1.0;
                    hull_hp = 1.0;
                }
            }
        }

        // LEGENDARY PIRATE VICTORY check (all 5 Island Chests plundered AND all 3 Skeleton Galleons sunk)!
        if chests_plundered == 5 && ships_sunk == 3 && victory_cooldown <= 0.0 {
            victory_flash = 1.0;
            victory_cooldown = 4.5;
            gold += 1000;
            best_voyage = Some(match best_voyage {
                Some(prev) => prev.min(voyage_time),
                None => voyage_time,
            });
            println!(
                "LEGENDARY PIRATE VICTORY! Voyage #{voyage_num} cleared in {voyage_time:.1}s | Total Gold: {}",
                format_gold(gold)
            );
        }

        // Compute Brass Compass Bearings (Gold Diamond -> nearest Chest, Crimson Triangle -> nearest Galleon)
        // + Cannon Aim Lock onto living Skeleton Galleons!
        let flat_cam_fwd = vec2(cam_yaw.sin(), -cam_yaw.cos());
        let flat_cam_right = vec2(cam_yaw.cos(), cam_yaw.sin());
        let mut best_chest_d2 = f32::MAX;
        let mut chest_angle = 10.0_f32;
        for (c_pos, collected) in island_chests {
            if !collected {
                let diff = vec2(c_pos.x - cam_pos.x, c_pos.z - cam_pos.z);
                let d2 = dot(diff, diff);
                if d2 < best_chest_d2 {
                    best_chest_d2 = d2;
                    chest_angle = dot(diff, flat_cam_right).atan2(dot(diff, flat_cam_fwd));
                }
            }
        }
        for g in galleons {
            if g.captain_chest_active {
                let diff = vec2(g.captain_chest_pos.x - cam_pos.x, g.captain_chest_pos.z - cam_pos.z);
                let d2 = dot(diff, diff);
                if d2 < best_chest_d2 {
                    best_chest_d2 = d2;
                    chest_angle = dot(diff, flat_cam_right).atan2(dot(diff, flat_cam_fwd));
                }
            }
        }
        let mut best_gal_d2 = f32::MAX;
        let mut galleon_angle = 10.0_f32;
        let mut galleon_aim_lock = 0.0_f32;
        for g in galleons {
            if !g.sunk {
                let diff2 = vec2(g.pos_xz.x - cam_pos.x, g.pos_xz.y - cam_pos.z);
                let d2 = dot(diff2, diff2);
                if d2 < best_gal_d2 {
                    best_gal_d2 = d2;
                    galleon_angle = dot(diff2, flat_cam_right).atan2(dot(diff2, flat_cam_fwd));
                }
                let to_g3 = normalize(vec3(g.pos_xz.x, 2.2, g.pos_xz.y) - cam_pos);
                let align = smoothstep(0.92, 0.985, dot(cam_fwd, to_g3));
                galleon_aim_lock = galleon_aim_lock.max(align);
            }
        }

        // Resize HDR texture if window resized!
        let w = input.drawable_width.max(1);
        let h = input.drawable_height.max(1);
        if w != tex_w || h != tex_h {
            hdr_tex = alloc_hdr_texture(&metal, w, h)?;
            tex_w = w;
            tex_h = h;
        }

        let slot = window.ring_slot();
        let edr_headroom = window.max_edr_headroom();

        // Populate all 64 Hardware-RT TLAS Instance Descriptors + Material Metadata for this ring slot!
        {
            let descs = inst_desc_ring[slot].try_as_mut_slice()
                .map_err(|e| format!("inst_desc[{slot}] mapping failed: {e}"))?;
            let metas = inst_meta_ring[slot].try_as_mut_slice()
                .map_err(|e| format!("inst_meta[{slot}] mapping failed: {e}"))?;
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
                                extra: f32,
                                mat_kind: u32| {
                descs[idx] = MtlInstanceDescriptor {
                    transformation_matrix: make_transform_quat_scale3(pos, q, scale),
                    options: MTL_INSTANCE_OPTION_OPAQUE,
                    mask: 0xFF,
                    intersection_function_table_offset: 0,
                    acceleration_structure_index: blas_id,
                };
                metas[idx] = InstanceMeta {
                    quat: q,
                    albedo_rough: vec4(albedo[0], albedo[1], albedo[2], rough),
                    emissive_meta: vec4(emissive[0], emissive[1], emissive[2], extra),
                    flags: uvec4(blas_id, mat_kind, 0, 0),
                };
            };

            // 0..6: Player Pirate Sloop (Hull, Billowing Sail, Spinning Helm Wheel, Port/Stbd Cannons, Stern Lantern)
            put_inst(0, 0, [ship_pos.x, ship_pos.y, ship_pos.z], ship_q, [1.0, 1.0, 1.0], [0.34, 0.20, 0.10], 0.58, [0.0; 3], 0.0, 0);

            let sail_unfurl = 0.14 + 0.86 * sail_trim;
            let sail_billow = 0.24 + 0.88 * sail_trim + 0.06 * (sim_time * 3.8).sin() * sail_trim;
            let sail_pos = ship_pos + quat_rotate(ship_q, vec3(0.0, 6.68, -0.74));
            put_inst(1, 1, [sail_pos.x, sail_pos.y, sail_pos.z], ship_q, [1.0, sail_unfurl, sail_billow], [0.95, 0.88, 0.72], 0.78, [0.0; 3], 0.0, 1);

            let wheel_pos = ship_pos + quat_rotate(ship_q, vec3(0.0, 1.92, 2.22));
            let wheel_q = normalize(quat_mul(ship_q, quat_axis_angle(vec3(0.0, 0.0, 1.0), wheel_spin)));
            put_inst(2, 2, [wheel_pos.x, wheel_pos.y, wheel_pos.z], wheel_q, [0.85, 0.85, 0.85], [0.42, 0.24, 0.11], 0.45, [0.0; 3], 0.0, 0);

            // Port broadside cannon (faces `-X`, recoils inward when fired!)
            let port_pos = ship_pos + quat_rotate(ship_q, vec3(-1.45 + port_recoil * 0.35, 1.15, -0.35));
            let port_q = normalize(quat_mul(ship_q, quat_axis_angle(vec3(0.0, 1.0, 0.0), PI * 0.5)));
            put_inst(3, 3, [port_pos.x, port_pos.y, port_pos.z], port_q, [0.92, 0.92, 0.92], [0.14, 0.15, 0.17], 0.24, [0.0; 3], 0.0, 2);

            // Starboard broadside cannon (faces `+X`, recoils inward when fired!)
            let stbd_pos = ship_pos + quat_rotate(ship_q, vec3(1.45 - stbd_recoil * 0.35, 1.15, -0.35));
            let stbd_q = normalize(quat_mul(ship_q, quat_axis_angle(vec3(0.0, 1.0, 0.0), -PI * 0.5)));
            put_inst(4, 3, [stbd_pos.x, stbd_pos.y, stbd_pos.z], stbd_q, [0.92, 0.92, 0.92], [0.14, 0.15, 0.17], 0.24, [0.0; 3], 0.0, 2);

            // Warm glowing Pirate Sloop stern lantern
            let lant_pos = ship_pos + quat_rotate(ship_q, vec3(0.0, 2.38, 4.48));
            put_inst(5, 6, [lant_pos.x, lant_pos.y, lant_pos.z], ship_q, [0.22, 0.26, 0.22], [1.0, 0.82, 0.35], 0.1, [3.2, 2.0, 0.55], 0.0, 5);

            // 6..11: Visibly Stacked Plundered Gold Treasure Chests right on your Sloop's deck (1..5)!
            let deck_slots: [[f32; 3]; 5] = [
                [-0.68, 0.68, 0.68],
                [0.68, 0.68, 0.68],
                [0.0, 0.68, 0.82],
                [-0.36, 0.68, -1.55],
                [0.36, 0.68, -1.55],
            ];
            for k in 0..5 {
                if k < to_usize(chests_plundered) {
                    let dp = ship_pos + quat_rotate(ship_q, vec3(deck_slots[k][0], deck_slots[k][1], deck_slots[k][2]));
                    let dq = normalize(quat_mul(ship_q, quat_axis_angle(vec3(0.0, 1.0, 0.0), f32_from_usize(k) * 0.35 - 0.5)));
                    put_inst(6 + k, 4, [dp.x, dp.y, dp.z], dq, [0.76, 0.76, 0.76], [0.92, 0.70, 0.22], 0.18, [0.0; 3], 0.0, 3);
                }
            }

            // 11..20: 3 Patrolling Enemy Skeleton Galleons (scale 1.35x, crimson-black sails, emerald stern lantern!)
            for (gi, g) in galleons.iter().enumerate() {
                let base_idx = 11 + gi * 3;
                if !(g.sunk && g.sink_progress >= 0.99) {
                    let sink_drop = g.sink_progress * g.sink_progress * 11.5;
                    let sink_heel = g.sink_progress * 1.05 + g.hit_reel;
                    let gb = eval_ship_buoyancy(g.pos_xz, g.yaw, 1.35, sink_heel, sim_time);
                    let g_pos = vec3(g.pos_xz.x, gb.y - sink_drop, g.pos_xz.y);
                    let g_q = quat_from_ypr(g.yaw, gb.pitch - g.sink_progress * 0.45, gb.roll);
                    let gs = 1.35_f32;
                    put_inst(base_idx, 0, [g_pos.x, g_pos.y, g_pos.z], g_q, [gs, gs, gs], [0.08, 0.08, 0.10], 0.55, [0.0; 3], 0.0, 6);
                    let gs_pos = g_pos + quat_rotate(g_q, vec3(0.0, 6.68 * gs, -0.74 * gs));
                    put_inst(base_idx + 1, 1, [gs_pos.x, gs_pos.y, gs_pos.z], g_q, [gs, gs * 0.96, gs * 1.05], [0.12, 0.06, 0.08], 0.78, [0.0; 3], 1.0, 1);
                    let gl_pos = g_pos + quat_rotate(g_q, vec3(0.0, 2.45 * gs, 4.55 * gs));
                    put_inst(base_idx + 2, 6, [gl_pos.x, gl_pos.y, gl_pos.z], g_q, [0.34, 0.40, 0.34], [0.2, 1.0, 0.6], 0.1, [0.35, 3.4, 1.65], 0.0, 5);
                }
            }

            // 20..25: 5 Island Beach Gold Treasure Chests
            for (i, &(c_pos, collected)) in island_chests.iter().enumerate() {
                if !collected {
                    let cq = quat_axis_angle(vec3(0.0, 1.0, 0.0), f32_from_usize(i) * 1.1 + 0.4);
                    put_inst(20 + i, 4, [c_pos.x, c_pos.y, c_pos.z], cq, [1.18, 1.18, 1.18], [0.96, 0.74, 0.24], 0.16, [0.0; 3], 0.0, 3);
                }
            }

            // 25..28: 3 Floating Captain's Chests spawned where Skeleton Galleons sank!
            for (j, g) in galleons.iter().enumerate() {
                if g.captain_chest_active {
                    let cy = caribbean_ocean(vec3(g.captain_chest_pos.x, g.captain_chest_pos.z, sim_time)) - 0.10;
                    let cq = quat_from_ypr(sim_time * 0.7 + f32_from_usize(j), 0.12 * (sim_time * 2.0).sin(), 0.12 * (sim_time * 1.7).cos());
                    put_inst(25 + j, 4, [g.captain_chest_pos.x, cy, g.captain_chest_pos.z], cq, [1.28, 1.28, 1.28], [0.98, 0.78, 0.26], 0.14, [0.15, 0.65, 0.35], 0.0, 3);
                }
            }

            // 28..46: 18 Stylized Tropical Palm Trees gently swaying in the Caribbean trade winds!
            for (i, palm) in palms.iter().enumerate() {
                let sway = 0.038 * (sim_time * 1.45 + f32_from_usize(i) * 0.9).sin();
                let pq = quat_from_ypr(palm.yaw, sway, sway * 0.7);
                put_inst(28 + i, 5, palm.pos, pq, [palm.scale, palm.scale, palm.scale], [0.22, 0.52, 0.16], 0.62, [0.0; 3], 0.0, 4);
            }

            // 46..58: 12 Live Arcing Iron & Fiery Cannonballs!
            for (i, cb) in cannonballs.iter().enumerate() {
                if cb.active {
                    if cb.from_enemy {
                        put_inst(46 + i, 6, [cb.pos.x, cb.pos.y, cb.pos.z], hidden_q, [0.36, 0.36, 0.36], [1.0, 0.4, 0.1], 0.2, [3.8, 1.15, 0.22], 0.0, 5);
                    } else {
                        put_inst(46 + i, 6, [cb.pos.x, cb.pos.y, cb.pos.z], hidden_q, [0.32, 0.32, 0.32], [0.12, 0.13, 0.15], 0.22, [0.85, 0.42, 0.12], 0.0, 2);
                    }
                }
            }

            // 58..64: 6 Fiery Explosion & Muzzle Flash Blast Puffs!
            for (i, pf) in puffs.iter().enumerate() {
                if pf.active {
                    let frac = (pf.age / pf.max_age).clamp(0.0, 1.0);
                    let r = pf.max_radius * (0.28 + 0.72 * frac.sqrt()) * (1.0 - 0.55 * frac * frac);
                    let fade = (1.0 - frac).max(0.0);
                    let ec = [pf.color[0] * fade, pf.color[1] * fade, pf.color[2] * fade];
                    put_inst(58 + i, 6, [pf.pos.x, pf.pos.y + frac * 1.4, pf.pos.z], hidden_q, [r, r, r], pf.color, 0.5, ec, 0.0, 5);
                }
            }
        }

        // Pack all 8 Treasure Glint Beacons (5 Island Gold Chests + 3 Floating Captain's Chests)!
        let mut beacons = [Vec4::splat(0.0); 8];
        for i in 0..5 {
            if !island_chests[i].1 {
                let p = island_chests[i].0;
                beacons[i] = vec4(p.x, p.y, p.z, 1.0);
            }
        }
        for j in 0..3 {
            if galleons[j].captain_chest_active {
                let p = galleons[j].captain_chest_pos;
                beacons[5 + j] = vec4(p.x, 0.5, p.z, 2.0);
            }
        }

        let cam_water_y = caribbean_ocean(vec3(cam_pos.x, cam_pos.z, sim_time));
        let is_underwater_f = if cam_pos.y < cam_water_y { 1.0_f32 } else { 0.0 };
        let aspect = to_f32(w) / to_f32(h);

        let root = root_ring[slot].try_as_mut_slice()
            .map_err(|e| format!("root_ring[{slot}] mapping failed: {e}"))?
            .first_mut().ok_or("empty frame root buffer")?;
        *root = SeaFrameRoot {
            cam_pos: vec4(cam_pos.x, cam_pos.y, cam_pos.z, 0.56),
            cam_right: vec4(cam_right.x, cam_right.y, cam_right.z, aspect),
            cam_up: vec4(cam_up.x, cam_up.y, cam_up.z, edr_headroom),
            cam_fwd: vec4(cam_fwd.x, cam_fwd.y, cam_fwd.z, sim_time),
            dims: uvec4(w, h, frame_idx, progress_bits),
            sun_dir: vec4(sun_v.x, sun_v.y, sun_v.z, victory_flash),
            ship_wake: vec4(ship_xz.x, ship_xz.y, new_fwd.x, new_fwd.y),
            ship_vel_fx: vec4((ship_speed / 12.4).clamp(0.0, 1.0), muzzle_flash, hit_flash, plunder_flash),
            splash0,
            splash1,
            hud_bars: vec4(sail_trim, hull_hp, oxygen, (1.0 - cannon_cooldown / 0.42).clamp(0.0, 1.0)),
            compass: vec4(chest_angle, galleon_angle, galleon_aim_lock, is_underwater_f),
            beacons,
        };

        let tg = [to_usize(w.div_ceil(8)), to_usize(h.div_ceil(8)), 1];
        let p1_bufs = [
            (sea_world_pass::typed::root.index(), root_ring[slot].raw_buffer_ref()),
            (sea_world_pass::typed::vertices.index(), vtx_buf.raw_buffer_ref()),
            (sea_world_pass::typed::indices.index(), idx_buf.raw_buffer_ref()),
            (sea_world_pass::typed::meshes.index(), mesh_buf.raw_buffer_ref()),
            (sea_world_pass::typed::instances.index(), inst_meta_ring[slot].raw_buffer_ref()),
        ];
        let p1_write_tex = [(sea_world_pass::typed::hdr_tex.index(), &hdr_tex)];

        let p2_bufs = [(sea_present_pass::typed::root.index(), root_ring[slot].raw_buffer_ref())];
        let p2_read_tex = [(sea_present_pass::typed::hdr_tex.index(), &hdr_tex)];

        let passes = [
            RtComputePass {
                kernel: &kernel_world,
                buffers: &p1_bufs,
                read_textures: &[],
                write_textures: &p1_write_tex,
                bind_drawable_slot: None,
                tlas: Some((sea_world_pass::typed::scene.index(), &tlas_ring[slot])),
                threadgroups: tg,
                threads_per_tg: [8, 8, 1],
            },
            RtComputePass {
                kernel: &kernel_present,
                buffers: &p2_bufs,
                read_textures: &p2_read_tex,
                write_textures: &[],
                bind_drawable_slot: Some(sea_present_pass::typed::out_tex.index()),
                tlas: None,
                threadgroups: tg,
                threads_per_tg: [8, 8, 1],
            },
        ];

        let timing = window
            .present_rt_passes(
                &metal,
                &passes,
                &blas_refs,
                Some((
                    &tlas_ring[slot],
                    inst_desc_ring[slot].raw_buffer_ref(),
                    MAX_INSTANCES,
                    &tlas_scratch_ring[slot],
                )),
            )
            .map_err(|e| format!("present_rt_passes failed: {e}"))?;

        if timing.presented {
            frame_idx = frame_idx.wrapping_add(1);
            hud_frames += 1;
            total_frames += 1;
        }

        let hud_dt = hud_timer.elapsed().as_secs_f64();
        if hud_dt >= 0.25 && hud_frames > 0 {
            let fps = f64::from(hud_frames) / hud_dt;
            let knots = to_u32((ship_speed * 1.94384).round());
            let gold_str = format_gold(gold);
            let mode_tag = if victory_cooldown > 0.0 {
                " | LEGENDARY PIRATE VICTORY!"
            } else if overboard {
                " | SWIMMING (E=Board)"
            } else if !input.cursor_locked && smoke_frames == 0 {
                " | Click/Tab=Lock Mouse"
            } else {
                ""
            };
            let best_tag = match best_voyage {
                Some(b) => format!(" | Best {b:.1}s"),
                None => String::new(),
            };
            let title = format!(
                "SEA OF BLAZE | Chests {chests_plundered}/5 | Ships {ships_sunk}/3 | \
                 {gold_str} Gold | {knots} kts | {fps:.0} FPS{best_tag}{mode_tag}"
            );
            window.set_title(&title);
            if smoke_frames > 0 {
                println!("{title}");
            }
            hud_timer = Instant::now();
            hud_frames = 0;
        }

        if smoke_frames > 0 && total_frames >= smoke_frames {
            println!("SEA OF BLAZE smoke test complete ({total_frames} live hybrid hardware-RT + symbolic frames rendered).");
            break;
        }
    }

    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("sea_of_blaze error: {err}");
            ExitCode::FAILURE
        }
    }
}
