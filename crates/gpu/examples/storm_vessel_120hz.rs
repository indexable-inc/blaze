//! **NORTH SEA** — Uncompromisingly Photorealistic 120 Hz ProMotion XDR HDR North Atlantic Storm
//! Showcase (**100% Pure Rust** — zero handwritten MSL strings, zero finite-difference normals,
//! ZERO HUD, ZERO UI clutter, hybrid Apple Silicon Hardware Ray Tracing + `gpu::diff` Symbolic
//! Differentiation!).
//!
//! Stand in first person on the rain-slicked planked oak deck of a weathered North Atlantic vessel
//! pitching and rolling heavily through 3-4.6 m towering storm swells at dusk/night. Walk freely
//! from the flared storm bow rail and iron anchor capstan all the way aft to the glowing pilot
//! cabin and brass-and-mahogany helm wheel, taking in the terrifying beauty of the storm.
//!
//! Architecture:
//! - **1 Pure-Rust Symbolically-Differentiated Ocean Field (`gpu::diff::emit_msl_symbolic_grad`)**:
//!   `storm_ocean(p: Vec3) -> f32` -> `grad_storm_ocean_p(p) -> Vec3` = `(d/dx, d/dz, d/dt)`
//!   with 6 sharp trochoidal North Atlantic swells layered with 3-octave distance-faded capillary
//!   wind-chop ripples, dark petrol-slate troughs, moody Nordic emerald crest SSS, lacy windrows,
//!   churning ship-hull waterline whitewater, real hardware-RT ship reflections, and shimmering
//!   vertical amber tungsten reflection columns from all 3 swaying deck lanterns.
//! - **8 Super-Detailed Weathered Maritime Hardware-RT Meshes** (16 B octahedral-normal `RtVertex`,
//!   compacted via `build_compacted_triangle_blas`, animated in a 3-slot zero-bubble GPU TLAS ring):
//!   0. Heavy Timber North Atlantic Vessel Hull, Wet Planked Deck, Bulwarks, Balusters, Bow Arch,
//!      Cargo Hatch & Bowsprit
//!   1. Weathered Aft Pilot Cabin / Companionway Deckhouse with Warm Glowing Windows & Brass
//!      Portholes + Binnacle Compass Pedestal
//!   2. Tall Rigged Timber Mainmast (14 m), Cross-Yard, Gaff Boom, Crow's Nest & Shroud Stays
//!   3. Storm-Reefed Heavy Wet Canvas Sail (shuddering dynamically in storm gusts)
//!   4. Detailed 8-Spoke Brass & Mahogany Helm Wheel (gently fighting wave torque)
//!   5. Ornate Hanging Brass Storm Lantern Cage (3 live physically pendulum-swinging lanterns!)
//!   6. Deck Clutter Props (Iron Anchor Capstan, Cargo Crates, Iron-Bound Barrels, Coiled Rope
//!      Drums, Iron Mooring Bollards & Lantern Davits)
//!   7. Smooth UV Sphere (3 glowing 2600K incandescent lantern glass bulbs + binnacle compass dial)
//! - **AAA Wet-Surface PBR + 1-Bounce Hardware-RT Deck Puddle Reflections & Raindrop Ripples** +
//!   **Hardware-RT Dynamic Shadows** from all 3 swinging lanterns & double-flicker sheet lightning!
//! - **Pass 2 Pure Cinema Post**: dual-radius anamorphic HDR bloom, restrained edge lens wetness,
//!   Nordic split-tone ACES XDR HDR grade & subtle film grain — ZERO HUD!

use blaze_silicon::{
    FRAME_RING_LEN, LiveMetalWindow, MTL_INSTANCE_OPTION_OPAQUE, MetalAccelStruct, MetalBuf,
    MetalDevice, MetalLanguageVersion, MetalTexFormat, MetalTexture2d, MtlInstanceDescriptor,
    RtComputePass,
};
use core::f32::consts::{PI, TAU};
use gpu::diff::{EvalVal, emit_msl_symbolic_grad, eval_symbolic_grad_fn};
use gpu::emit::{IrEntry, IrTy, ShaderModule, emit_msl};
use gpu::prelude::*;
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
/// `0 = hull & wet planked deck`, `1 = aft pilot cabin & glowing windows/portholes`,
/// `2 = rigged mainmast, yard & shrouds`, `3 = reefed wet canvas sail`,
/// `4 = mahogany & brass helm wheel`, `5 = ornate brass storm lantern cage`,
/// `6 = deck clutter props (crates, barrels, iron capstan, rope coils, bollards)`,
/// `7 = glowing incandescent tungsten lantern glass / compass dial`.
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
/// - `dims`          = `(width, height, frame_idx, 0)`
/// - `ship_pos_yaw`  = `(ship.x, ship.y, ship.z, ship_yaw)`
/// - `ship_inv_q`    = inverse ship quaternion (world -> ship-local for ocean hull whitewater!)
/// - `storm_sky`     = `(break_dir.x, break_dir.y, break_dir.z, storm_gust)`
/// - `lightning_dir` = `(l_dir.x, l_dir.y, l_dir.z, lightning_intensity)`
/// - `lantern0`      = `(bow_lantern_xyz, intensity)`
/// - `lantern1`      = `(mid_lantern_xyz, intensity)`
/// - `lantern2`      = `(aft_lantern_xyz, intensity)`
/// - `cabin_glow`    = `(cabin_win_xyz, intensity)`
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
}

const _: () = {
    assert!(core::mem::size_of::<RtVertex>() == 16);
    assert!(core::mem::size_of::<MeshRange>() == 16);
    assert!(core::mem::size_of::<InstanceMeta>() == 64);
    assert!(core::mem::size_of::<StormFrameRoot>() == 208);
    assert!(FRAME_RING_LEN == 3);
};

// =============================================================================
// 2. Pure-Rust Symbolically-Differentiated North Atlantic Storm Ocean Field
//    Zero finite differences! Compact `s + k * (s*s - 0.5)` trochoid shaping
//    produces steep 3.0-4.6 m storm crests & wide heavy troughs well under
//    DiffArena's 768-node ceiling.
// =============================================================================

/// 6 heavy directional North Atlantic storm swells (`p = vec3(x, z, time)`).
/// Synthesizes `grad_storm_ocean_p(float3 p) -> float3` = `(d/dx, d/dz, d/dt)`.
#[gpu::helper]
pub fn storm_ocean(p: Vec3) -> f32 {
    let x: f32 = p.x;
    let z: f32 = p.y;
    let t: f32 = p.z;

    let s1: f32 = sin(x * 0.068 - z * 0.072 + t * 0.88);
    let w1: f32 = 0.94 * (s1 + 0.28 * (s1 * s1 - 0.5));

    let s2: f32 = sin(x * -0.105 - z * 0.096 + t * 1.18 + 1.4);
    let w2: f32 = 0.64 * (s2 + 0.26 * (s2 * s2 - 0.5));

    let s3: f32 = sin(x * 0.165 + z * 0.178 + t * 1.62 + 2.7);
    let w3: f32 = 0.38 * (s3 + 0.24 * (s3 * s3 - 0.5));

    let s4: f32 = cos(x * -0.290 + z * 0.255 + t * 2.15 + 0.6);
    let w4: f32 = 0.24 * (s4 + 0.22 * (s4 * s4 - 0.5));

    let s5: f32 = sin(x * 0.485 - z * 0.435 + t * 2.85 + 2.1);
    let w5: f32 = 0.14 * (s5 + 0.18 * (s5 * s5 - 0.5));

    let s6: f32 = cos(x * -0.810 - z * 0.740 + t * 3.65 + 0.9);
    let w6: f32 = 0.075 * (s6 + 0.14 * (s6 * s6 - 0.5));

    w1 + w2 + w3 + w4 + w5 + w6
}

// =============================================================================
// 3. Pure-Rust GPU Math, Noise, Sky, Rain, Ocean & Wet-Deck PBR Helpers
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
    let r: f32 = rough.max(0.032);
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

/// Exact curved hull half-beam contour (matches CPU mesh lofting & deck clamping) for churning
/// hull-waterline whitewater foam right along the ship's submerged oak hull.
#[gpu::helper]
pub fn hull_half_beam_gpu(z: f32) -> f32 {
    let t_bow: f32 = ((z + 9.6) / 8.0).clamp(0.0, 1.0);
    let bow_w: f32 = sqrt(t_bow) * (0.72 + 0.28 * t_bow);
    let t_st: f32 = ((z - 4.0) / 5.0).clamp(0.0, 1.0);
    let stern_w: f32 = 1.0 - 0.26 * t_st * t_st;
    3.40 * bow_w * stern_w
}

/// Towering brooding multi-layer volumetric North Atlantic storm clouds with pale silver dusk/moon
/// breaks and dramatic internal electric-blue sheet-lightning cloud illumination!
#[gpu::helper]
pub fn eval_storm_clouds(rd: Vec3, storm_sky: Vec4, lightning_dir: Vec4, time: f32) -> Vec4 {
    if rd.y <= 0.005 {
        return vec4(0.0, 0.0, 0.0, 0.0);
    }
    let break_d: Vec3 = storm_sky.xyz();
    let l_dir: Vec3 = lightning_dir.xyz();
    let l_int: f32 = lightning_dir.w;

    // Layer 1: heavy low storm scud racing downwind
    let t_lo: f32 = 7.5 / (rd.y + 0.13);
    let uv_lo: Vec2 = vec2(rd.x * t_lo, rd.z * t_lo) * 0.052 + vec2(time * 0.048, -time * 0.022);
    let w_lo: f32 = value_noise_2d(uv_lo * 1.45 + vec2(2.3, -1.9));
    let d_lo: f32 = storm_fbm(uv_lo + vec2(w_lo * 0.46, -w_lo * 0.34));

    // Layer 2: towering upper thunderhead anvil mass
    let t_hi: f32 = 15.0 / (rd.y + 0.22);
    let uv_hi: Vec2 = vec2(rd.x * t_hi, rd.z * t_hi) * 0.028 + vec2(time * 0.018, -time * 0.010);
    let d_hi: f32 = storm_fbm(uv_hi + vec2(d_lo * 0.32, w_lo * 0.24));

    let raw_d: f32 = d_lo * 0.62 + d_hi * 0.50;
    let horiz_fade: f32 = smoothstep(0.008, 0.14, rd.y);
    let density: f32 = smoothstep(0.32, 0.80, raw_d) * horiz_fade;
    if density <= 0.001 {
        return vec4(0.0, 0.0, 0.0, 0.0);
    }

    // Subtle silver-blue rim light from the distant pale dusk storm-break
    let break_uv: Vec2 = uv_lo + vec2(break_d.x, break_d.z) * 0.18;
    let d_toward_break: f32 = storm_fbm(break_uv);
    let edge_trans: f32 = exp(-d_toward_break * 2.15);
    let break_dot: f32 = dot(rd, break_d).max(0.0);
    let silver_rim: f32 = pow(break_dot, 5.0) * 0.55 + pow(break_dot, 20.0) * 0.95;

    let belly_col: Vec3 = vec3(0.009, 0.014, 0.024);
    let rim_col: Vec3 = vec3(0.078, 0.115, 0.165);
    let mut col: Vec3 = mix(belly_col, rim_col, (edge_trans * 0.80).clamp(0.0, 1.0));
    col += vec3(0.14, 0.20, 0.28) * (silver_rim * (0.28 + 0.72 * edge_trans));

    // Electric internal sheet-lightning illumination inside the distant storm cell!
    if l_int > 0.005 {
        let l_dot: f32 = dot(rd, l_dir).max(0.0);
        let cell_glow: f32 = pow(l_dot, 4.0) * 0.95 + pow(l_dot, 16.0) * 2.40 + 0.12;
        let cavity: f32 = (1.0 - smoothstep(0.42, 0.86, d_lo)) * 0.75 + 0.25;
        let bolt_core: f32 = pow(l_dot, 42.0) * smoothstep(0.35, 0.65, d_hi) * 2.2;
        col += vec3(0.52, 0.72, 1.25) * (l_int * (cell_glow * cavity * 0.55 + bolt_core));
    }

    vec4(col.x, col.y, col.z, (density * 0.92).clamp(0.0, 0.95))
}

/// Brooding North Atlantic dusk/night storm sky: slate-indigo zenith, misty steel-blue horizon,
/// pale silver storm-break, volumetric clouds & internal lightning flashes.
#[gpu::helper]
pub fn eval_storm_sky(rd: Vec3, storm_sky: Vec4, lightning_dir: Vec4, time: f32) -> Vec3 {
    let y: f32 = rd.y.max(0.0);
    let break_d: Vec3 = storm_sky.xyz();
    let break_dot: f32 = dot(rd, break_d).max(0.0);
    let l_int: f32 = lightning_dir.w;

    let zenith: Vec3 = vec3(0.009, 0.015, 0.028);
    let mid_sky: Vec3 = vec3(0.022, 0.036, 0.056);
    let horizon: Vec3 = vec3(0.048, 0.072, 0.098);
    let h_blend: f32 = pow(1.0 - y, 3.6);
    let z_blend: f32 = pow(y, 0.55);

    let mut sky: Vec3 = mix(mid_sky, zenith, z_blend);
    sky = mix(sky, horizon, h_blend);

    // Subtle haunting pale dusk / veiled moon storm-break low on the horizon
    let break_haze: f32 = pow(break_dot, 4.5) * 0.42 + pow(break_dot, 22.0) * 0.65;
    let break_band: f32 = exp(-abs(y - 0.11) * 7.5);
    sky += vec3(0.14, 0.21, 0.28) * (break_haze * (0.45 + 0.55 * break_band));

    // Sky atmospheric scatter during lightning strikes
    if l_int > 0.005 {
        let l_dot: f32 = dot(rd, lightning_dir.xyz()).max(0.0);
        let l_scat: f32 = 0.08 + 0.42 * pow(l_dot, 3.0) + 0.95 * pow(l_dot, 14.0);
        sky += vec3(0.45, 0.64, 1.15) * (l_int * l_scat * 0.42);
    }

    let clouds: Vec4 = eval_storm_clouds(rd, storm_sky, lightning_dir, time);
    mix(sky, clouds.xyz(), clouds.w)
}

/// Moody North Sea sea-spray mist & storm horizon aerial perspective.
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
    let fog_f: f32 = 1.0 - exp(-dist * 0.0052 * low_mist);
    mix(col, fog_col, fog_f.clamp(0.0, 0.96))
}

/// 3-octave animated wind-driven capillary micro-ripple normal perturbation layered on top of the
/// exact symbolic gradient `grad_storm_ocean_p`. Cleanly distance-faded so ZERO horizon aliasing!
#[gpu::helper]
pub fn ocean_capillary_grad(xz: Vec2, dist: f32, time: f32) -> Vec2 {
    let fade1: f32 = exp(-dist * 0.011);
    let fade2: f32 = exp(-dist * 0.026);
    let fade3: f32 = exp(-dist * 0.058);

    // Octave 1: crisp ~1.2 m storm wind-chop wavelets
    let p1a: f32 = xz.x * 2.45 - xz.y * 1.95 + time * 4.4;
    let p1b: f32 = xz.x * -1.85 - xz.y * 2.65 + time * 5.1;
    let gx1: f32 = (cos(p1a) * 0.052 - sin(p1b) * 0.042) * fade1;
    let gz1: f32 = (-cos(p1a) * 0.044 - sin(p1b) * 0.050) * fade1;

    // Octave 2: fine crossed capillary ripples (~0.45 m)
    let p2a: f32 = xz.x * 6.40 + xz.y * 4.90 - time * 7.2;
    let p2b: f32 = xz.x * -5.20 + xz.y * 6.80 + time * 8.1;
    let gx2: f32 = (cos(p2a) * 0.036 - cos(p2b) * 0.032) * fade2;
    let gz2: f32 = (cos(p2a) * 0.030 + cos(p2b) * 0.036) * fade2;

    // Octave 3: close-range rain-pocked gale shimmer (~0.18 m) beside the hull!
    let p3a: f32 = xz.x * 15.5 - xz.y * 12.8 + time * 11.4;
    let p3b: f32 = xz.x * 13.2 + xz.y * 16.4 - time * 13.0;
    let gx3: f32 = (cos(p3a) * 0.022 + sin(p3b) * 0.020) * fade3;
    let gz3: f32 = (-cos(p3a) * 0.020 + sin(p3b) * 0.022) * fade3;

    vec2(gx1 + gx2 + gx3, gz1 + gz2 + gz3)
}

/// Churning turbulent whitewater boiling along the ship's submerged curved oak hull contour
/// and slamming outward around the flared storm bow!
#[gpu::helper]
pub fn hull_waterline_foam(p: Vec3, ship_pos: Vec3, ship_inv_q: Vec4, time: f32) -> f32 {
    let rel_w: Vec3 = p - ship_pos;
    if dot(rel_w, rel_w) > 380.0 {
        return 0.0;
    }
    let lp: Vec3 = quat_rotate(ship_inv_q, rel_w);
    if lp.z < -13.5 || lp.z > 16.5 || abs(lp.x) > 8.5 {
        return 0.0;
    }

    let hb: f32 = hull_half_beam_gpu(lp.z);
    let side_dist: f32 = (abs(lp.x) - hb).max(0.0);
    let z_outside: f32 = (-9.6 - lp.z).max(0.0) + (lp.z - 9.0).max(0.0);
    let hull_d: f32 = sqrt(side_dist * side_dist + z_outside * z_outside);

    let foam_n: f32 = storm_fbm(vec2(lp.x * 1.45, lp.z * 0.85 - time * 2.6));
    let boil: f32 = exp(-hull_d * 0.88) * smoothstep(0.24, 0.72, foam_n + 0.25 * exp(-hull_d * 1.8));

    // Heavy bow-slam whitewater spray bursting off the flared cutwater!
    let bow_dz: f32 = lp.z + 8.1;
    let bow_dx: f32 = abs(lp.x) - 1.15;
    let bow_d2: f32 = bow_dz * bow_dz * 0.18 + bow_dx * bow_dx * 0.42;
    let bow_wash: f32 = exp(-bow_d2) * smoothstep(0.20, 0.76, foam_n + 0.22) * 0.95;

    // Turbulent stern wake churn trailing aft of the transom
    let mut wake: f32 = 0.0;
    if lp.z > 7.5 {
        let aft: f32 = lp.z - 7.5;
        let wake_w: f32 = 2.6 + aft * 0.28;
        let in_wake: f32 = exp(-(lp.x * lp.x) / (wake_w * wake_w));
        wake = in_wake * exp(-aft * 0.16) * smoothstep(0.32, 0.78, foam_n) * 0.72;
    }

    (boil * 0.92 + bow_wash + wake).clamp(0.0, 0.96)
}

/// Warm shimmering vertical amber-tungsten lantern reflection trail dancing across the dark storm
/// waves beside the vessel!
#[gpu::helper]
pub fn eval_lantern_ocean_glint(p: Vec3, n: Vec3, view_d: Vec3, lantern: Vec4) -> Vec3 {
    let to_l: Vec3 = lantern.xyz() - p;
    let d2: f32 = dot(to_l, to_l);
    if d2 > 1450.0 || lantern.w <= 0.01 {
        return Vec3::splat(0.0);
    }
    let dist: f32 = sqrt(d2 + 0.04);
    let l_dir: Vec3 = to_l / dist;
    let ndl: f32 = dot(n, l_dir).max(0.0);
    if ndl <= 0.001 {
        return Vec3::splat(0.0);
    }
    let atten: f32 = lantern.w / (1.0 + d2 * 0.032);
    let spec_sharp: Vec3 = ggx_spec(n, view_d, l_dir, 0.065, Vec3::splat(0.04));
    let spec_trail: Vec3 = ggx_spec(n, view_d, l_dir, 0.24, Vec3::splat(0.03));
    let warm: Vec3 = vec3(1.05, 0.56, 0.18);
    warm * (spec_sharp * 2.4 + spec_trail * 0.72) * (ndl * atten)
}

/// Photorealistic North Atlantic Storm Ocean Shader:
/// - Abyssal cold petrol-slate troughs + restrained Nordic sea-green backlit crest SSS
/// - Physical Fresnel (`F0 = 0.02`, Schlick 5th) reflecting real hardware-RT ship + storm clouds
/// - Multi-octave lacy wind-whipped foam, downwind foam windrows & boiling hull waterline whitewater!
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
    let vy: f32 = wave_meta.y;
    let slope_w: f32 = wave_meta.z;
    let hull_foam: f32 = wave_meta.w;

    let view_d: Vec3 = -rd;
    let ndv: f32 = dot(n, view_d).clamp(0.001, 1.0);
    let break_d: Vec3 = storm_sky.xyz();
    let l_dir: Vec3 = l_dir_int.xyz();
    let l_int: f32 = l_dir_int.w;

    // 1. Deep cold abyssal petrol-slate North Atlantic water body (NEVER cartoon turquoise!)
    let deep_slate: Vec3 = vec3(0.005, 0.014, 0.022);
    let shallow_crest: Vec3 = vec3(0.010, 0.034, 0.042);
    let crest_h: f32 = smoothstep(-0.35, 2.05, p.y);
    let mut water_body: Vec3 = mix(deep_slate, shallow_crest, crest_h * 0.65);

    // 2. Subtle dark Nordic emerald SSS ONLY where towering crests thin against storm-break or lightning!
    let break_fwd: f32 = pow(dot(rd, break_d).max(0.0), 2.5);
    let grazing: f32 = pow(1.0 - ndv, 2.2);
    let crest_thin: f32 = smoothstep(0.35, 2.10, p.y) * smoothstep(0.10, 0.58, slope_w);
    let sss_energy: f32 = crest_thin * (0.22 + 0.90 * break_fwd + 0.65 * l_int) * (0.35 + 0.65 * grazing);
    water_body += vec3(0.024, 0.185, 0.165) * (sss_energy * 0.42);

    // 3. True physical water Fresnel (`F0 = 0.02`) -> liquid dark mirror at grazing angles!
    let fres: Vec3 = fresnel_schlick(ndv, Vec3::splat(0.02));
    let mut col: Vec3 = mix(water_body, refl_col, fres.x.clamp(0.02, 0.96));

    // 4. Crisp silver storm-break specular glints + blazing blue-white lightning glints on capillary ripples!
    let ndl_b: f32 = dot(n, break_d).max(0.0);
    let spec_b1: Vec3 = ggx_spec(n, view_d, break_d, 0.042, Vec3::splat(0.03));
    let spec_b2: Vec3 = ggx_spec(n, view_d, break_d, 0.16, Vec3::splat(0.025));
    col += (spec_b1 * 1.15 + spec_b2 * 0.34) * vec3(0.36, 0.48, 0.64) * (ndl_b + 0.12);

    if l_int > 0.005 {
        let ndl_l: f32 = dot(n, l_dir).max(0.0);
        let spec_l1: Vec3 = ggx_spec(n, view_d, l_dir, 0.045, Vec3::splat(0.04));
        let spec_l2: Vec3 = ggx_spec(n, view_d, l_dir, 0.20, Vec3::splat(0.03));
        col += (spec_l1 * 2.2 + spec_l2 * 0.65) * vec3(0.65, 0.82, 1.38) * (l_int * (ndl_l + 0.08));
    }

    // 5. Layered wind-whipped lacy sea foam + downwind North Atlantic foam windrows + hull whitewater!
    let xz: Vec2 = vec2(p.x, p.z);
    // Stretch UV along wind vector `(0.76, -0.65)` for realistic windrows streaming off crests!
    let w_along: f32 = xz.x * 0.76 - xz.y * 0.65;
    let w_across: f32 = xz.x * 0.65 + xz.y * 0.76;
    let lace_n: f32 = storm_fbm(vec2(w_along * 0.55 - time * 0.48, w_across * 1.25 + time * 0.12));
    let streak_n: f32 = storm_fbm(vec2(w_along * 0.16 - time * 0.25, w_across * 1.55));
    let crest_break: f32 =
        smoothstep(0.30, 0.88, slope_w * 1.15 + vy * 0.48 + crest_h * 0.32 + (lace_n - 0.5) * 0.34);
    let windrow: f32 = smoothstep(0.58, 0.84, streak_n) * smoothstep(0.12, 0.55, lace_n) * 0.36;
    let total_foam: f32 = (crest_break * 0.76 + windrow + hull_foam * 0.94).clamp(0.0, 0.95);

    // Physically lit sea foam (cold brooding slate-silver in darkness, electric bright under lightning!)
    let mut foam_lit: Vec3 = vec3(0.11, 0.15, 0.19) * (0.65 + 0.35 * n.y.max(0.0));
    foam_lit += vec3(0.18, 0.24, 0.30) * (ndl_b * 0.75);
    if l_int > 0.005 {
        let ndl_fl: f32 = dot(n, l_dir).max(0.15);
        foam_lit += vec3(0.52, 0.66, 1.05) * (l_int * ndl_fl * 0.52);
    }
    mix(col, foam_lit, total_foam)
}

/// Adaptive raymarcher for the infinite towering North Atlantic storm ocean (`y <= 3.15 m`).
/// Stops cleanly at `max_t` (hardware-RT vessel distance `t_rt`) and extends seamlessly to the
/// horizon via analytic sea-plane catch when distant grazing rays exceed step count.
/// Returns `vec4(hit_p.x, hit_p.y, hit_p.z, hit_flag)`.
#[gpu::helper]
pub fn march_storm_ocean(ro: Vec3, rd: Vec3, max_t: f32, time: f32) -> Vec4 {
    let ceiling_y: f32 = 3.15;
    if ro.y > ceiling_y && rd.y >= 0.005 {
        return vec4(0.0, 0.0, 0.0, 0.0);
    }

    let mut dist: f32 = 0.22;
    if ro.y > ceiling_y && rd.y < -0.002 {
        let t_enter: f32 = (ceiling_y - ro.y) / rd.y;
        if t_enter >= max_t {
            return vec4(0.0, 0.0, 0.0, 0.0);
        }
        if t_enter > dist {
            dist = t_enter;
        }
    }

    let limit_t: f32 = max_t.min(340.0);
    let mut p: Vec3 = ro + rd * dist;
    let mut prev_p: Vec3 = p;
    let mut prev_w: f32 = p.y - storm_ocean(vec3(p.x, p.z, time));
    let mut hit: f32 = 0.0;

    for _step in 0u32..70u32 {
        if dist >= limit_t {
            break;
        }
        let wy: f32 = storm_ocean(vec3(p.x, p.z, time));
        let cur_w: f32 = p.y - wy;
        if cur_w <= 0.0 {
            if prev_w > 0.0 {
                // 5-step binary bisection for razor-sharp steep wave crest silhouettes!
                let mut lo: Vec3 = prev_p;
                let mut hi: Vec3 = p;
                for _b in 0u32..5u32 {
                    let mid: Vec3 = (lo + hi) * 0.5;
                    if mid.y - storm_ocean(vec3(mid.x, mid.z, time)) > 0.0 {
                        lo = mid;
                    } else {
                        hi = mid;
                    }
                }
                p = (lo + hi) * 0.5;
            }
            hit = 1.0;
            break;
        }
        let mut dt: f32 = (cur_w * 0.44).clamp(0.15 + dist * 0.013, 5.2);
        if dist + dt > limit_t {
            dt = limit_t - dist + 0.02;
        }
        prev_p = p;
        prev_w = cur_w;
        p += rd * dt;
        dist += dt;
    }

    // Horizon plane catch so the stormy North Sea reaches the misty horizon with zero gap!
    if hit < 0.5 && rd.y < -0.0012 {
        let t_hor: f32 = (-ro.y) / rd.y;
        if t_hor > dist && t_hor < max_t && t_hor < 420.0 {
            let hp: Vec3 = ro + rd * t_hor;
            let hwy: f32 = storm_ocean(vec3(hp.x, hp.z, time));
            p = vec3(hp.x, hwy, hp.z);
            hit = 1.0;
        }
    }

    vec4(p.x, p.y, p.z, hit)
}

/// Single spatial layer of animated concentric raindrop impact ripples inside wet deck puddles!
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

/// Evaluates ship-local wet planked oak deck seams, plank variation, organic rain puddles &
/// live concentric raindrop ripples (`returns vec4(puddle_mask, ripple_dx, ripple_dz, plank_shade)`).
#[gpu::helper]
pub fn eval_deck_surface(obj_p: Vec3, obj_n: Vec3, time: f32) -> Vec4 {
    if obj_n.y < 0.65 || obj_p.y < 1.05 || obj_p.y > 1.85 {
        return vec4(0.0, 0.0, 0.0, 1.0);
    }
    let plank_id: f32 = floor(obj_p.x * 4.8);
    let plank_u: f32 = fract(obj_p.x * 4.8);
    let seam_x: f32 = smoothstep(0.0, 0.075, plank_u) * (1.0 - smoothstep(0.925, 1.0, plank_u));
    let butt_off: f32 = hash21(vec2(plank_id, 5.2)) * 3.0;
    let butt_u: f32 = fract((obj_p.z + butt_off) * 0.34);
    let seam_z: f32 = smoothstep(0.0, 0.014, butt_u) * (1.0 - smoothstep(0.986, 1.0, butt_u));
    let seam: f32 = seam_x * seam_z;
    let plank_var: f32 = 0.76 + 0.38 * hash21(vec2(plank_id, floor((obj_p.z + butt_off) * 0.34)));

    // Smooth organic rain puddles pooling across the weathered deck planks
    let p_uv: Vec2 = vec2(obj_p.x * 0.62, obj_p.z * 0.42);
    let pn: f32 = storm_fbm(p_uv + vec2(1.4, -2.2));
    let raw_puddle: f32 = smoothstep(0.45, 0.64, pn);
    let puddle: f32 = (raw_puddle * (0.35 + 0.65 * seam)).clamp(0.0, 1.0);

    let mut rip: Vec2 = Vec2::splat(0.0);
    if puddle > 0.12 {
        let r1: Vec2 = eval_rain_ripple_cell(vec2(obj_p.x * 2.1, obj_p.z * 2.1), time, 1.0);
        let r2: Vec2 = eval_rain_ripple_cell(vec2(obj_p.x * 3.1 + 4.3, obj_p.z * 3.1 - 2.7), time * 1.12, 2.0);
        rip = (r1 + r2 * 0.72) * (0.14 * puddle);
    }

    vec4(puddle, rip.x, rip.y, plank_var * (0.34 + 0.66 * seam))
}

/// Computes weathered maritime PBR `vec4(albedo.r, albedo.g, albedo.b, roughness)` for all 8 meshes.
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
        // Heavy rain-soaked North Atlantic oak hull, bulwarks & wet planked deck!
        let grain: f32 = 0.5 + 0.5 * sin(obj_p.z * 11.0 + obj_p.x * 19.0 + value_noise_2d(vec2(obj_p.x * 3.0, obj_p.z * 2.5)) * 4.0);
        let is_deck: f32 = smoothstep(0.65, 0.85, obj_n.y) * smoothstep(1.05, 1.15, obj_p.y) * (1.0 - smoothstep(1.70, 1.92, obj_p.y));
        let hull_seam: f32 = smoothstep(-0.92, -0.76, sin(obj_p.y * 15.0 + sin(obj_p.z * 0.9) * 0.6));
        let wet_oak: Vec3 = mix(vec3(0.032, 0.025, 0.020), vec3(0.064, 0.048, 0.036), grain) * (0.68 + 0.32 * hull_seam);
        let deck_oak: Vec3 = mix(vec3(0.058, 0.044, 0.031), vec3(0.105, 0.078, 0.054), grain) * deck_info.w;
        albedo = mix(wet_oak, deck_oak, is_deck);
        // Darkened rain-soaked wood roughness, dropping to mirror-slick 0.04 inside deck puddles!
        let base_r: f32 = mix(0.28, 0.24, is_deck);
        let puddle: f32 = deck_info.x;
        albedo = mix(albedo, albedo * 0.56, puddle);
        rough = mix(base_r, 0.04, puddle);
    } else if mat_kind == 1u32 {
        // Weathered Aft Pilot Cabin (dark tarred timber walls, wet slate-oak roof, brass window frames!)
        let plank: f32 = smoothstep(-0.90, -0.72, sin(obj_p.x * 16.0 + obj_p.z * 16.0));
        let wood: Vec3 = mix(vec3(0.045, 0.034, 0.026), vec3(0.088, 0.064, 0.046), plank);
        // Brass binnacle hood & porthole trim near cabin front (`z < 4.55`)
        let is_binnacle_brass: f32 = smoothstep(2.05, 2.25, obj_p.y) * (1.0 - smoothstep(3.95, 4.15, obj_p.z));
        albedo = mix(wood, vec3(0.58, 0.40, 0.16), is_binnacle_brass);
        rough = mix(0.26, 0.18, is_binnacle_brass);
    } else if mat_kind == 2u32 {
        // Tall Rigged Timber Mainmast & Taut Wet Hemp Shroud Stays
        let bark_g: f32 = 0.5 + 0.5 * sin(obj_p.y * 14.0 + obj_p.x * 18.0);
        albedo = mix(vec3(0.050, 0.038, 0.028), vec3(0.092, 0.068, 0.048), bark_g);
        rough = 0.34;
    } else if mat_kind == 3u32 {
        // Storm-Reefed Heavy Rain-Soaked Canvas Sail (darkened wet linen folds)
        let fold: f32 = 0.5 + 0.5 * sin(obj_p.x * 9.5 + obj_p.y * 6.0);
        albedo = mix(vec3(0.11, 0.105, 0.098), vec3(0.20, 0.19, 0.175), fold);
        rough = 0.62;
    } else if mat_kind == 4u32 {
        // Detailed Brass & Mahogany Helm Wheel
        let r_hub: f32 = length(vec2(obj_p.x, obj_p.y));
        let is_brass: f32 = (1.0 - smoothstep(0.12, 0.16, r_hub))
            + smoothstep(0.36, 0.38, r_hub) * (1.0 - smoothstep(0.41, 0.43, r_hub));
        let brass_m: f32 = is_brass.clamp(0.0, 1.0);
        albedo = mix(vec3(0.16, 0.072, 0.036), vec3(0.72, 0.50, 0.20), brass_m);
        rough = mix(0.20, 0.16, brass_m);
    } else if mat_kind == 5u32 {
        // Ornate Hanging Brass Storm Lantern Cage
        albedo = vec3(0.58, 0.40, 0.16);
        rough = 0.20;
    } else if mat_kind == 6u32 {
        // Deck Clutter: Iron Capstan / Bollards (`z < -4.5` or `abs(x) > 2.65`), Cargo Crates & Barrels
        let is_iron: f32 = (1.0 - smoothstep(-5.0, -4.4, obj_p.z))
            + smoothstep(2.55, 2.75, abs(obj_p.x));
        let iron_m: f32 = is_iron.clamp(0.0, 1.0);
        let plank_c: f32 = 0.5 + 0.5 * sin(obj_p.y * 18.0 + obj_p.z * 12.0);
        let crate_wood: Vec3 = mix(vec3(0.068, 0.048, 0.032), vec3(0.115, 0.082, 0.052), plank_c);
        albedo = mix(crate_wood, vec3(0.10, 0.11, 0.125), iron_m);
        rough = mix(0.32, 0.22, iron_m);
    }

    vec4(albedo.x, albedo.y, albedo.z, rough)
}

/// Computes `vec4(emissive.r, emissive.g, emissive.b, metalness)` — including the glowing warm
/// 2600K amber aft pilot cabin windows & brass portholes with mullion frame silhouettes!
#[gpu::helper]
pub fn eval_ship_metal_emit(
    obj_p: Vec3,
    obj_n: Vec3,
    meta_em: Vec4,
    mat_kind: u32,
    time: f32,
) -> Vec4 {
    let mut emit: Vec3 = meta_em.xyz();
    let mut metal: f32 = 0.0;

    if mat_kind == 1u32 {
        // Warm glowing amber cabin windows on forward bulkhead (`z ~ 4.6`, `n.z < -0.5`)
        let flicker: f32 = 0.94 + 0.06 * sin(time * 7.3 + obj_p.x * 2.1);
        if obj_n.z < -0.5 && obj_p.z > 4.42 && obj_p.z < 4.78 {
            // Left & right cabin windows (`abs(x) in 0.62..1.34`, `y in 2.18..2.84`) + door pane (`abs(x) < 0.28`, `y in 2.25..2.80`)
            let in_side_win: bool = abs(obj_p.x) > 0.62 && abs(obj_p.x) < 1.34 && obj_p.y > 2.18 && obj_p.y < 2.84;
            let in_door_win: bool = abs(obj_p.x) < 0.28 && obj_p.y > 2.26 && obj_p.y < 2.80;
            if in_side_win || in_door_win {
                let mullion_x: f32 = smoothstep(0.018, 0.036, abs(fract(obj_p.x * 2.8) - 0.5));
                let mullion_y: f32 = smoothstep(0.022, 0.044, abs(obj_p.y - 2.52));
                let pane: f32 = mullion_x * mullion_y;
                let warm_grad: f32 = 0.72 + 0.38 * (1.0 - smoothstep(2.18, 2.84, obj_p.y));
                emit += vec3(3.45, 1.65, 0.42) * (pane * warm_grad * flicker);
            }
        }
        // Glowing round brass portholes on port & starboard cabin walls (`abs(x) ~ 1.65`)
        if abs(obj_n.x) > 0.5 && abs(obj_p.x) > 1.50 && abs(obj_p.x) < 1.80 {
            let d_p1: f32 = length(vec2(obj_p.z - 5.65, obj_p.y - 2.48));
            let d_p2: f32 = length(vec2(obj_p.z - 7.10, obj_p.y - 2.48));
            let d_port: f32 = d_p1.min(d_p2);
            if d_port < 0.25 {
                let glass: f32 = 1.0 - smoothstep(0.18, 0.24, d_port);
                emit += vec3(3.15, 1.48, 0.36) * (glass * flicker);
            } else if d_port < 0.31 {
                metal = 0.88;
            }
        }
        // Brass binnacle hood in front of cabin
        if obj_p.z < 4.15 && obj_p.y > 2.05 {
            metal = 0.86;
        }
    } else if mat_kind == 4u32 {
        let r_hub: f32 = length(vec2(obj_p.x, obj_p.y));
        let is_brass: f32 = (1.0 - smoothstep(0.12, 0.16, r_hub))
            + smoothstep(0.36, 0.38, r_hub) * (1.0 - smoothstep(0.41, 0.43, r_hub));
        metal = is_brass.clamp(0.0, 1.0) * 0.90;
    } else if mat_kind == 5u32 {
        metal = 0.88;
    } else if mat_kind == 6u32 {
        let is_iron: f32 = (1.0 - smoothstep(-5.0, -4.4, obj_p.z))
            + smoothstep(2.55, 2.75, abs(obj_p.x));
        metal = is_iron.clamp(0.0, 1.0) * 0.82;
    }

    vec4(emit.x, emit.y, emit.z, metal)
}

/// Evaluates one warm dynamic point light (GGX specular + energy-conserving Lambert) with
/// hardware-RT shadow visibility `rm_vis.z` (`rm_vis = vec3(rough, metal, vis)`).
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

/// Fast, rich direct shading for 1-bounce hardware-RT reflection hits (in wet deck puddles and on
/// the dark rolling North Atlantic ocean waves!).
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
    let sky_amb: Vec3 = mix(vec3(0.015, 0.025, 0.038), vec3(0.068, 0.098, 0.138), hemi);
    let mut col: Vec3 = albedo * sky_amb * 0.95;

    // Warm ship-deck bounce so hull & mast reflect warm lantern-lit silhouettes cleanly
    let warm_fill: f32 = (1.0 - smoothstep(0.0, 9.5, abs(obj_p.z))) * (1.0 - smoothstep(0.5, 7.5, obj_p.y));
    col += albedo * vec3(0.32, 0.16, 0.05) * (warm_fill * 0.65);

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

/// 3D wind-driven slanted North Atlantic rain streaks crossing the storm air!
/// Catches warm golden backlight near the swaying deck lanterns and flashes crisp electric silver
/// during sheet-lightning strikes.
#[gpu::helper]
pub fn eval_storm_rain(
    ro: Vec3,
    rd: Vec3,
    max_t: f32,
    time: f32,
    lightning_i: f32,
    l0: Vec4,
    l1: Vec4,
) -> Vec3 {
    let horiz_len: f32 = length(vec2(rd.x, rd.z));
    if horiz_len < 0.22 {
        return Vec3::splat(0.0);
    }
    let pitch_fade: f32 = 1.0 - smoothstep(0.68, 0.95, abs(rd.y));
    let mut accum: Vec3 = Vec3::splat(0.0);

    for layer in 0u32..3u32 {
        let lf: f32 = to_f32(layer);
        let shell_r: f32 = 2.4 + lf * 3.1;
        let t_s: f32 = shell_r / horiz_len;
        if t_s < max_t && t_s > 0.4 {
            let sp: Vec3 = ro + rd * t_s;
            // Gale-slanted rain coordinates (~20 deg slant in the howling North Sea wind)
            let u: f32 = sp.x * 0.84 + sp.z * 0.54 + sp.y * 0.34 + lf * 3.7;
            let v: f32 = sp.y + time * (17.5 + lf * 2.8) + lf * 5.3;
            let gx: f32 = u * (7.5 + lf * 2.2);
            let gy: f32 = v * (0.58 + lf * 0.10);
            let ix: f32 = floor(gx);
            let iy: f32 = floor(gy);
            let fx: f32 = fract(gx) - 0.5;
            let fy: f32 = fract(gy);
            let rnd: f32 = hash21(vec2(ix + lf * 17.0, iy));
            if rnd > 0.81 {
                let streak_x: f32 = exp(-fx * fx * 88.0);
                let streak_y: f32 = smoothstep(0.0, 0.22, fy) * (1.0 - smoothstep(0.52, 1.0, fy));
                let drop_a: f32 = streak_x * streak_y * (0.55 + 0.45 * fract(rnd * 19.3));

                let d0: f32 = dot(sp - l0.xyz(), sp - l0.xyz());
                let d1: f32 = dot(sp - l1.xyz(), sp - l1.xyz());
                let warm_l: f32 = (l0.w / (1.0 + d0 * 0.24)) + (l1.w / (1.0 + d1 * 0.24));
                let rain_col: Vec3 = vec3(0.085, 0.125, 0.175)
                    + vec3(0.55, 0.72, 1.25) * (lightning_i * 0.48)
                    + vec3(1.15, 0.62, 0.22) * (warm_l * 0.24);
                let depth_w: f32 = 0.30 / (1.0 + lf * 0.45);
                accum += rain_col * (drop_a * depth_w * pitch_fade);
            }
        }
    }
    accum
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

/// Subtle Nordic storm cinematic split-tone grade: cold steel-blue deep shadows, warm amber
/// tungsten midtones & clean crisp filmic contrast.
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

#[allow(dead_code)]
fn grad_storm_ocean_p(p: Vec3) -> Vec3 {
    eval_symbolic_grad_fn(&storm_ocean::IR, "p", &[("p", EvalVal::Vec3(p))])
        .ok()
        .and_then(EvalVal::as_vec3)
        .unwrap_or(Vec3::splat(0.0))
}

// =============================================================================
// 5. Two-Pass Pipelined 120 Hz Hybrid Hardware-RT + Symbolic Compute Kernels
// =============================================================================

/// Pass 1: Hybrid Hardware BVH Ray Tracing (8 compacted weathered maritime BLASes, live 3-slot
/// TLAS ring) + Symbolically Differentiated North Atlantic Storm Ocean + 3 Swinging Tungsten
/// Lantern Point Lights & Sheet Lightning with Hardware-RT Shadows + 1-Bounce Wet Deck Puddle
/// & Ocean Reflections + Volumetric Storm Clouds & Slanted 3D Rain!
#[gpu::kernel(threads = (8, 8), ir)]
pub fn storm_world_pass(
    t: Thread,
    root: &StormFrameRoot,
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
    let l_int: f32 = root.lightning_dir.w;

    let ro: Vec3 = root.cam_pos.xyz();
    let rd: Vec3 = normalize(
        root.cam_fwd.xyz()
            + root.cam_right.xyz() * (ndc_x * aspect * fov_tan)
            + root.cam_up.xyz() * (ndc_y * fov_tan),
    );

    // 1. Primary Hardware BVH Ray Trace against our weathered North Atlantic vessel & swinging lanterns!
    let rt_hit: RtHit = scene.trace_closest(ro, rd, 0.04, 140.0, 0xFFu32);
    let mut t_rt: f32 = 420.0;
    if rt_hit.hit != 0u32 {
        t_rt = rt_hit.t;
    }

    // 2. March the towering symbolic North Atlantic Storm Ocean up to `t_rt`!
    let oc_res: Vec4 = march_storm_ocean(ro, rd, t_rt, time);
    let oc_hit: bool = oc_res.w > 0.5;
    let mut col: Vec3 = Vec3::splat(0.0);
    let mut final_dist: f32 = 340.0;

    if oc_hit {
        let mp: Vec3 = oc_res.xyz();
        let dist_w: f32 = length(mp - ro);
        final_dist = dist_w;

        // Exact symbolic ocean gradient + 3-octave distance-faded capillary micro-ripples!
        let xz: Vec2 = vec2(mp.x, mp.z);
        let gw: Vec3 = grad_storm_ocean_p(vec3(xz.x, xz.y, time));
        let cap: Vec2 = ocean_capillary_grad(xz, dist_w, time);
        let gx: f32 = gw.x + cap.x;
        let gz: f32 = gw.y + cap.y;
        let nw: Vec3 = normalize(vec3(-gx, 1.0, -gz));

        // Real 1-bounce Hardware-RT reflection of the ship hull, tall mast & glowing lanterns!
        let raw_r: Vec3 = reflect(rd, nw);
        let refl_d: Vec3 = normalize(vec3(raw_r.x, raw_r.y.max(0.015), raw_r.z));
        let mut refl_col: Vec3 = eval_storm_sky(refl_d, root.storm_sky, root.lightning_dir, time);
        let r_hit: RtHit = scene.trace_closest(mp + nw * 0.06, refl_d, 0.06, 68.0, 0xFFu32);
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
            let r_ar: Vec4 = eval_ship_albedo_rough(robj_p, robj_n, rmeta.albedo_rough, rmeta.flags.y, vec4(0.0, 0.0, 0.0, 1.0));
            let r_em: Vec4 = eval_ship_metal_emit(robj_p, robj_n, rmeta.emissive_meta, rmeta.flags.y, time);
            let rc: Vec3 = shade_refl_surface(robj_p, rwn, -refl_d, r_ar, r_em, root.storm_sky, root.lightning_dir);
            refl_col = storm_fog_apply(rc, r_hit.t, refl_d, root.storm_sky, root.lightning_dir);
        }

        let hull_f: f32 = hull_waterline_foam(mp, root.ship_pos_yaw.xyz(), root.ship_inv_q, time);
        col = shade_storm_ocean(
            mp,
            nw,
            vec4(time, gw.z, length(vec2(gw.x, gw.y)), hull_f),
            rd,
            refl_col,
            root.lightning_dir,
            root.storm_sky,
        );

        // Warm shimmering vertical tungsten reflection columns from all 3 swaying deck lanterns + cabin!
        let vd: Vec3 = -rd;
        col += eval_lantern_ocean_glint(mp, nw, vd, root.lantern0);
        col += eval_lantern_ocean_glint(mp, nw, vd, root.lantern1);
        col += eval_lantern_ocean_glint(mp, nw, vd, root.lantern2);
        col += eval_lantern_ocean_glint(mp, nw, vd, root.cabin_glow) * 0.72;

        // Warm lantern bounce illuminating the boiling whitewater right along the hull!
        if hull_f > 0.04 {
            let d0: f32 = dot(mp - root.lantern0.xyz(), mp - root.lantern0.xyz());
            let d1: f32 = dot(mp - root.lantern1.xyz(), mp - root.lantern1.xyz());
            let d2: f32 = dot(mp - root.lantern2.xyz(), mp - root.lantern2.xyz());
            let glow_w: f32 = (root.lantern0.w / (1.0 + d0 * 0.09))
                + (root.lantern1.w / (1.0 + d1 * 0.09))
                + (root.lantern2.w / (1.0 + d2 * 0.09));
            col += vec3(0.45, 0.22, 0.07) * (hull_f * glow_w * 0.14);
        }

        col = storm_fog_apply(col, dist_w, rd, root.storm_sky, root.lightning_dir);
    } else if rt_hit.hit != 0u32 {
        // Primary Hardware-RT Vessel Hit: Wet Planked Oak Deck, Cabin, Mast, Sail, Helm, Lanterns & Props!
        final_dist = t_rt;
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
        let mat_kind: u32 = meta.flags.y;
        let vd: Vec3 = -rd;

        if mat_kind == 7u32 {
            // Incandescent glowing 2600K tungsten lantern glass core or binnacle compass dial!
            let mut wn_e: Vec3 = normalize(quat_rotate(meta.quat, obj_n));
            if dot(wn_e, rd) > 0.0 {
                wn_e = -wn_e;
            }
            let ndv_e: f32 = dot(wn_e, vd).clamp(0.0, 1.0);
            let core: f32 = 0.65 + 1.15 * pow(ndv_e, 1.3);
            col = meta.emissive_meta.xyz() * core;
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
            if dot(wn, rd) > 0.0 {
                wn = -wn;
            }

            let ar: Vec4 = eval_ship_albedo_rough(obj_p, obj_n, meta.albedo_rough, mat_kind, deck_info);
            let em_m: Vec4 = eval_ship_metal_emit(obj_p, obj_n, meta.emissive_meta, mat_kind, time);
            let albedo: Vec3 = ar.xyz();
            let rough: f32 = ar.w;
            let emit: Vec3 = em_m.xyz();
            let metal: f32 = em_m.w;

            // Cold brooding storm-sky hemisphere ambient + sea bounce
            let hemi: f32 = wn.y * 0.5 + 0.5;
            let amb_sky: Vec3 = mix(vec3(0.014, 0.024, 0.036), vec3(0.064, 0.095, 0.136), hemi);
            col = albedo * amb_sky * (0.95 - 0.35 * metal);

            // Subtle pale storm-break directional rim light
            let break_d: Vec3 = root.storm_sky.xyz();
            let ndl_b: f32 = dot(wn, break_d).max(0.0);
            let f0: Vec3 = mix(Vec3::splat(0.04), albedo, metal);
            let spec_b: Vec3 = ggx_spec(wn, vd, break_d, rough, f0);
            col += vec3(0.14, 0.21, 0.30) * (albedo * ((1.0 - metal) * 0.3183) + spec_b) * ndl_b;

            // 3 Swinging Dynamic 2600K Warm Tungsten Deck Lanterns WITH Hardware-RT Shadows!
            let tungsten: Vec3 = vec3(1.08, 0.56, 0.17);
            let s_orig: Vec3 = p_rt + wn * 0.032;

            let to0: Vec3 = root.lantern0.xyz() - p_rt;
            let d0: f32 = length(to0);
            if d0 < 18.0 && dot(wn, to0) > 0.0 {
                let mut vis0: f32 = 1.0;
                if d0 > 0.42 && scene.trace_occluded(s_orig, to0 / d0, 0.03, d0 - 0.34, 0xFFu32) {
                    vis0 = 0.08;
                }
                col += eval_point_light(p_rt, wn, vd, albedo, vec3(rough, metal, vis0), root.lantern0, tungsten);
            }

            let to1: Vec3 = root.lantern1.xyz() - p_rt;
            let d1: f32 = length(to1);
            if d1 < 18.0 && dot(wn, to1) > 0.0 {
                let mut vis1: f32 = 1.0;
                if d1 > 0.42 && scene.trace_occluded(s_orig, to1 / d1, 0.03, d1 - 0.34, 0xFFu32) {
                    vis1 = 0.08;
                }
                col += eval_point_light(p_rt, wn, vd, albedo, vec3(rough, metal, vis1), root.lantern1, tungsten);
            }

            let to2: Vec3 = root.lantern2.xyz() - p_rt;
            let d2: f32 = length(to2);
            if d2 < 18.0 && dot(wn, to2) > 0.0 {
                let mut vis2: f32 = 1.0;
                if d2 > 0.42 && scene.trace_occluded(s_orig, to2 / d2, 0.03, d2 - 0.34, 0xFFu32) {
                    vis2 = 0.08;
                }
                col += eval_point_light(p_rt, wn, vd, albedo, vec3(rough, metal, vis2), root.lantern2, tungsten);
            }

            // Warm glowing Aft Cabin window light spilling across the aft deck & helm wheel!
            let to_c: Vec3 = root.cabin_glow.xyz() - p_rt;
            let dc: f32 = length(to_c);
            if dc < 11.5 && dot(wn, to_c) > 0.0 {
                let mut visc: f32 = 1.0;
                if dc > 0.55 && scene.trace_occluded(s_orig, to_c / dc, 0.03, dc - 0.45, 0xFFu32) {
                    visc = 0.14;
                }
                col += eval_point_light(
                    p_rt,
                    wn,
                    vd,
                    albedo,
                    vec3(rough, metal, visc),
                    root.cabin_glow,
                    vec3(1.10, 0.52, 0.14),
                );
            }

            // Dramatic Electric Blue-White Sheet-Lightning Key Light WITH Hardware-RT Shadows!
            if l_int > 0.015 {
                let l_dir: Vec3 = root.lightning_dir.xyz();
                let ndl_l: f32 = dot(wn, l_dir).max(0.0);
                if ndl_l > 0.005 {
                    let mut sh_l: f32 = 1.0;
                    if scene.trace_occluded(s_orig, l_dir, 0.04, 42.0, 0xFFu32) {
                        sh_l = 0.10;
                    }
                    let spec_l: Vec3 = ggx_spec(wn, vd, l_dir, rough, f0);
                    let diff_l: Vec3 = albedo * ((1.0 - metal) * (1.0 / 3.14159265));
                    col += vec3(0.68, 0.84, 1.42) * (diff_l + spec_l) * (ndl_l * l_int * sh_l * 1.15);
                }
                // Omnidirectional storm-cloud lightning sky bounce
                col += albedo * vec3(0.18, 0.25, 0.42) * (l_int * (0.28 + 0.42 * hemi) * (1.0 - metal * 0.5));
            }

            // REAL 1-BOUNCE HARDWARE-RT WET DECK PUDDLE & METALLIC REFLECTIONS!
            let puddle_m: f32 = deck_info.x;
            if puddle_m > 0.16 || metal > 0.45 {
                let refl_d: Vec3 = normalize(reflect(rd, wn));
                let mut env_r: Vec3 = eval_storm_sky(refl_d, root.storm_sky, root.lightning_dir, time);
                if puddle_m > 0.16 {
                    let pr_hit: RtHit = scene.trace_closest(s_orig, refl_d, 0.04, 52.0, 0xFFu32);
                    if pr_hit.hit != 0u32 {
                        let pmeta: InstanceMeta = at(instances, pr_hit.instance_id);
                        let pmr: MeshRange = at(meshes, pmeta.flags.x);
                        let pbi: u32 = pmr.offsets.y + pr_hit.primitive_id * 3u32;
                        let pv0: Vec4 = at(vertices, pmr.offsets.x + at(indices, pbi)).pos_oct;
                        let pv1: Vec4 = at(vertices, pmr.offsets.x + at(indices, pbi + 1u32)).pos_oct;
                        let pv2: Vec4 = at(vertices, pmr.offsets.x + at(indices, pbi + 2u32)).pos_oct;
                        let pbu: f32 = pr_hit.bary.x;
                        let pbv: f32 = pr_hit.bary.y;
                        let pbw: f32 = 1.0 - pbu - pbv;
                        let pobj_p: Vec3 = pv0.xyz() * pbw + pv1.xyz() * pbu + pv2.xyz() * pbv;
                        let pobj_n: Vec3 =
                            normalize(oct_decode(pv0.w) * pbw + oct_decode(pv1.w) * pbu + oct_decode(pv2.w) * pbv);
                        let mut pwn: Vec3 = normalize(quat_rotate(pmeta.quat, pobj_n));
                        if dot(pwn, refl_d) > 0.0 {
                            pwn = -pwn;
                        }
                        if pmeta.flags.y == 7u32 {
                            env_r = pmeta.emissive_meta.xyz() * 1.45;
                        } else {
                            let par: Vec4 = eval_ship_albedo_rough(
                                pobj_p,
                                pobj_n,
                                pmeta.albedo_rough,
                                pmeta.flags.y,
                                vec4(0.0, 0.0, 0.0, 1.0),
                            );
                            let pem: Vec4 = eval_ship_metal_emit(
                                pobj_p,
                                pobj_n,
                                pmeta.emissive_meta,
                                pmeta.flags.y,
                                time,
                            );
                            env_r = shade_refl_surface(
                                pobj_p,
                                pwn,
                                -refl_d,
                                par,
                                pem,
                                root.storm_sky,
                                root.lightning_dir,
                            );
                        }
                    }
                    let ndv_p: f32 = dot(wn, vd).clamp(0.001, 1.0);
                    let fres_p: Vec3 = fresnel_schlick(ndv_p, Vec3::splat(0.032));
                    let refl_w: f32 = (fres_p.x * 1.35 * puddle_m).clamp(0.0, 0.90);
                    col = mix(col, env_r, refl_w);
                } else {
                    let ndv_m: f32 = dot(wn, vd).clamp(0.001, 1.0);
                    let fres_m: Vec3 = fresnel_schlick(ndv_m, f0);
                    col += env_r * fres_m * (metal * 0.65);
                }
            }

            col += emit;
            col = storm_fog_apply(col, t_rt, rd, root.storm_sky, root.lightning_dir);
        }
    } else {
        col = eval_storm_sky(rd, root.storm_sky, root.lightning_dir, time);
    }

    // 3. 3D Wind-Slanted Storm Rain Streaks illuminated by deck lanterns & lightning!
    col += eval_storm_rain(ro, rd, final_dist, time, l_int, root.lantern0, root.lantern1);

    hdr_tex.store(uvec2(px, py), vec4(col.x, col.y, col.z, 1.0));
}

/// Pass 2: Pure AAA Cinema Post-Processing (ZERO HUD!) —
/// Dual-radius anamorphic HDR bloom around the 3 swinging lanterns, cabin windows & lightning
/// breaks, subtle edge lens rain wetness, Nordic Filmic ACES XDR HDR grade & subtle film grain.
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

    // Dual-radius anamorphic HDR bloom (wider horizontal streak + tight vertical glow!)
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

    // Restrained cinema edge vignette + very subtle peripheral rain-mist lens sheen (ZERO clutter!)
    let px_f: f32 = to_f32(px);
    let py_f: f32 = to_f32(py);
    let w_f: f32 = to_f32(w);
    let h_f: f32 = to_f32(h);
    let vx: f32 = (px_f / w_f) * 2.0 - 1.0;
    let vy: f32 = (py_f / h_f) * 2.0 - 1.0;
    let r2: f32 = vx * vx * 0.62 + vy * vy;

    let edge_wet: f32 = smoothstep(0.58, 1.38, r2);
    if edge_wet > 0.01 {
        let time: f32 = root.cam_fwd.w;
        let streak: f32 = value_noise_2d(vec2(vx * 24.0, vy * 4.5 - time * 1.15));
        let drop_glint: f32 = smoothstep(0.68, 0.90, streak) * edge_wet;
        hdr = mix(hdr, hdr * 1.06 + bloom * 0.18, drop_glint * 0.32);
    }

    let vig: f32 = (1.0 - 0.24 * r2).clamp(0.46, 1.0);
    hdr *= vig;

    // Subtle organic cinema film grain (prevents dark storm sky banding!)
    let f_seed: f32 = to_f32(root.dims.z & 1023u32) * 0.173;
    let grain: f32 = (hash21(vec2(px_f * 0.73 + f_seed, py_f * 0.73 - f_seed)) - 0.5) * 0.014;

    let peak: f32 = root.cam_up.w.clamp(1.0, 4.0);
    let mapped: Vec3 = cinema_grade(aces_hdr_tonemap(hdr * 1.18, peak) + Vec3::splat(grain));
    let p3: Vec3 = linear_srgb_to_p3(mapped).max(Vec3::splat(0.0));
    out_tex.store(uvec2(px, py), vec4(p3.x, p3.y, p3.z, 1.0));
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
        storm_ocean::IR,
        oct_decode::IR,
        quat_rotate::IR,
        hash21::IR,
        value_noise_2d::IR,
        storm_fbm::IR,
        fresnel_schlick::IR,
        ggx_spec::IR,
        luma_hdr::IR,
        bloom_tap::IR,
        hull_half_beam_gpu::IR,
        eval_storm_clouds::IR,
        eval_storm_sky::IR,
        storm_fog_apply::IR,
        ocean_capillary_grad::IR,
        hull_waterline_foam::IR,
        eval_lantern_ocean_glint::IR,
        shade_storm_ocean::IR,
        march_storm_ocean::IR,
        eval_rain_ripple_cell::IR,
        eval_deck_surface::IR,
        eval_ship_albedo_rough::IR,
        eval_ship_metal_emit::IR,
        eval_point_light::IR,
        shade_refl_surface::IR,
        eval_storm_rain::IR,
        aces_hdr_tonemap::IR,
        linear_srgb_to_p3::IR,
        cinema_grade::IR,
    ],
    entries: &[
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
    ],
};

// =============================================================================
// 6. Host Octahedral Packing, Quaternion Math & 8 Detailed Maritime 3D Meshes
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
    let qx = ((ox.clamp(-1.0, 1.0) * 16000.0).round() as i32 + 16384) as u32 & 0xFFFF;
    let qy = ((oy.clamp(-1.0, 1.0) * 16000.0).round() as i32 + 16384) as u32 & 0xFFFF;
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
    let lb = (verts.len() as u32) - base_v;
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
        let lb = (verts.len() as u32) - base_v;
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
    segs: usize,
) {
    let axis = p1 - p0;
    let axis_n = normalize(axis);
    let up_ref = if axis_n.y.abs() < 0.92 { vec3(0.0, 1.0, 0.0) } else { vec3(1.0, 0.0, 0.0) };
    let u = normalize(cross(axis_n, up_ref));
    let v = normalize(cross(axis_n, u));
    let lb = (verts.len() as u32) - base_v;
    for k in 0..=segs {
        let a = TAU * (k as f32) / (segs as f32);
        let dir = u * a.cos() + v * a.sin();
        let q0 = p0 + dir * r0;
        let q1 = p1 + dir * r1;
        verts.push(make_vertex([q0.x, q0.y, q0.z], [dir.x, dir.y, dir.z]));
        verts.push(make_vertex([q1.x, q1.y, q1.z], [dir.x, dir.y, dir.z]));
    }
    for k in 0..segs as u32 {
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
    segs: usize,
) {
    let nn = normalize(normal);
    let up_ref = if nn.y.abs() < 0.92 { vec3(0.0, 1.0, 0.0) } else { vec3(1.0, 0.0, 0.0) };
    let u = normalize(cross(nn, up_ref));
    let v = normalize(cross(nn, u));
    let c_idx = (verts.len() as u32) - base_v;
    verts.push(make_vertex([center.x, center.y, center.z], [nn.x, nn.y, nn.z]));
    for k in 0..=segs {
        let a = TAU * (k as f32) / (segs as f32);
        let q = center + (u * a.cos() + v * a.sin()) * radius;
        verts.push(make_vertex([q.x, q.y, q.z], [nn.x, nn.y, nn.z]));
    }
    for k in 0..segs as u32 {
        idxs.extend_from_slice(&[c_idx, c_idx + 1 + k, c_idx + 2 + k]);
    }
}

/// Shared curved hull half-beam (`z in -9.6..9.0`) matching `hull_half_beam_gpu` identically!
fn hull_half_beam_cpu(z: f32) -> f32 {
    let t_bow = ((z + 9.6) / 8.0).clamp(0.0, 1.0);
    let bow_w = t_bow.sqrt() * (0.72 + 0.28 * t_bow);
    let t_st = ((z - 4.0) / 5.0).clamp(0.0, 1.0);
    let stern_w = 1.0 - 0.26 * t_st * t_st;
    3.40 * bow_w * stern_w
}

/// Deck elevation in ship-local Y: waist at `1.24 m`, rising cleanly onto the forecastle (`1.58 m`).
fn deck_elevation_cpu(x: f32, z: f32) -> f32 {
    let fore_ramp = 1.0 - smoothstep(-4.3, -3.7, z);
    let camber = -0.010 * x * x;
    1.24 + 0.34 * fore_ramp + camber
}

/// Bulwark cap-rail sheer elevation (rises majestically at the flared North Atlantic storm bow!).
fn bulwark_top_cpu(z: f32) -> f32 {
    let bow_sheer = ((-z - 2.0).max(0.0) / 7.6).powi(2) * 0.62;
    let stern_sheer = ((z - 4.0).max(0.0) / 5.0).powi(2) * 0.24;
    let fore_ramp = 1.0 - smoothstep(-4.3, -3.7, z);
    1.24 + 0.34 * fore_ramp + 1.04 + bow_sheer + stern_sheer
}

/// Mesh 0: Heavy Timber North Atlantic Vessel Hull, Wet Planked Deck, Heavy Bulwarks, Turned
/// Railing Balusters, Bow Timber Arch, Foredeck Cargo Hatch & Projecting Storm Bowsprit!
fn build_storm_vessel_hull(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) -> (MeshRange, usize) {
    let base_v = verts.len() as u32;
    let base_i = idxs.len() as u32;

    let stations: usize = 30;
    let z_min = -9.6_f32;
    let z_max = 9.0_f32;

    // 1. Lofted Outer Oak Hull, Inner Bulwark Walls, Wide Cap Rail & Walkable Planked Deck!
    for s in 0..stations {
        let z0 = z_min + (z_max - z_min) * (s as f32) / (stations as f32);
        let z1 = z_min + (z_max - z_min) * ((s + 1) as f32) / (stations as f32);
        let w0 = hull_half_beam_cpu(z0);
        let w1 = hull_half_beam_cpu(z1);
        let d0 = deck_elevation_cpu(0.0, z0);
        let d1 = deck_elevation_cpu(0.0, z1);
        let t0 = bulwark_top_cpu(z0);
        let t1 = bulwark_top_cpu(z1);
        let keel0 = -2.35 + ((-z0 - 5.5).max(0.0) / 4.1).powi(2) * 2.15;
        let keel1 = -2.35 + ((-z1 - 5.5).max(0.0) / 4.1).powi(2) * 2.15;

        // Walkable planked deck strips across the beam (4 strips for smooth camber!)
        let x_fracs = [-1.0_f32, -0.5, 0.0, 0.5, 1.0];
        for xi in 0..4 {
            let f0 = x_fracs[xi];
            let f1 = x_fracs[xi + 1];
            let x00 = (w0 - 0.14).max(0.0) * f0;
            let x01 = (w0 - 0.14).max(0.0) * f1;
            let x10 = (w1 - 0.14).max(0.0) * f0;
            let x11 = (w1 - 0.14).max(0.0) * f1;
            let y00 = deck_elevation_cpu(x00, z0);
            let y01 = deck_elevation_cpu(x01, z0);
            let y10 = deck_elevation_cpu(x10, z1);
            let y11 = deck_elevation_cpu(x11, z1);
            push_quad(verts, idxs, base_v, [x00, y00, z0], [x10, y10, z1], [x11, y11, z1], [x01, y01, z0]);
        }

        // Port & Starboard curved outer hull (keel -> bilge -> waterline -> sheer flare -> cap rail)
        for side in [-1.0_f32, 1.0] {
            let flare0 = if z0 < -4.0 { 0.24 * ((-z0 - 4.0) / 5.6) } else { 0.0 };
            let flare1 = if z1 < -4.0 { 0.24 * ((-z1 - 4.0) / 5.6) } else { 0.0 };
            let prof0: [[f32; 2]; 5] = [
                [0.0, keel0],
                [side * w0 * 0.78, -1.15],
                [side * w0 * 1.03, 0.25],
                [side * (w0 + flare0 * 0.55), d0],
                [side * (w0 + flare0), t0],
            ];
            let prof1: [[f32; 2]; 5] = [
                [0.0, keel1],
                [side * w1 * 0.78, -1.15],
                [side * w1 * 1.03, 0.25],
                [side * (w1 + flare1 * 0.55), d1],
                [side * (w1 + flare1), t1],
            ];
            for k in 0..4 {
                let p00 = [prof0[k][0], prof0[k][1], z0];
                let p01 = [prof0[k + 1][0], prof0[k + 1][1], z0];
                let p11 = [prof1[k + 1][0], prof1[k + 1][1], z1];
                let p10 = [prof1[k][0], prof1[k][1], z1];
                if side > 0.0 {
                    push_quad(verts, idxs, base_v, p00, p10, p11, p01);
                } else {
                    push_quad(verts, idxs, base_v, p00, p01, p11, p10);
                }
            }

            // Inner solid lower bulwark wall (up to 68% height) + open top railing gap with turned balusters!
            let in0 = (w0 - 0.16).max(0.0);
            let in1 = (w1 - 0.16).max(0.0);
            let mid0 = d0 + (t0 - d0) * 0.68;
            let mid1 = d1 + (t1 - d1) * 0.68;
            let iw00 = [side * in0, d0 - 0.05, z0];
            let iw01 = [side * in0, mid0, z0];
            let iw11 = [side * in1, mid1, z1];
            let iw10 = [side * in1, d1 - 0.05, z1];
            if side > 0.0 {
                push_quad(verts, idxs, base_v, iw00, iw01, iw11, iw10);
            } else {
                push_quad(verts, idxs, base_v, iw00, iw10, iw11, iw01);
            }

            // Broad heavy oak top cap rail running continuously along the entire gunwale!
            let rail_in0 = (w0 + flare0 - 0.24).max(0.0);
            let rail_in1 = (w1 + flare1 - 0.24).max(0.0);
            let rail_out0 = w0 + flare0 + 0.05;
            let rail_out1 = w1 + flare1 + 0.05;
            let r_lo0 = t0 - 0.09;
            let r_lo1 = t1 - 0.09;
            // Top cap surface
            let rt0 = [side * rail_in0, t0, z0];
            let rt1 = [side * rail_out0, t0, z0];
            let rt2 = [side * rail_out1, t1, z1];
            let rt3 = [side * rail_in1, t1, z1];
            if side > 0.0 {
                push_quad(verts, idxs, base_v, rt0, rt3, rt2, rt1);
            } else {
                push_quad(verts, idxs, base_v, rt0, rt1, rt2, rt3);
            }
            // Inner cap rail lip
            let ri0 = [side * rail_in0, r_lo0, z0];
            let ri1 = [side * rail_in0, t0, z0];
            let ri2 = [side * rail_in1, t1, z1];
            let ri3 = [side * rail_in1, r_lo1, z1];
            if side > 0.0 {
                push_quad(verts, idxs, base_v, ri0, ri1, ri2, ri3);
            } else {
                push_quad(verts, idxs, base_v, ri0, ri3, ri2, ri1);
            }
        }
    }

    // 2. Sturdy Stern Transom Bulkhead + Stern Cap Rail (`z = 9.0`)
    let w_st = hull_half_beam_cpu(z_max);
    let d_st = deck_elevation_cpu(0.0, z_max);
    let t_st = bulwark_top_cpu(z_max);
    push_quad(verts, idxs, base_v, [-w_st, -1.2, z_max], [w_st, -1.2, z_max], [w_st, t_st, z_max], [-w_st, t_st, z_max]);
    push_quad(verts, idxs, base_v, [w_st - 0.16, d_st, z_max - 0.16], [-w_st + 0.16, d_st, z_max - 0.16], [-w_st + 0.16, t_st, z_max - 0.16], [w_st - 0.16, t_st, z_max - 0.16]);
    push_box(verts, idxs, base_v, [0.0, t_st - 0.045, z_max - 0.08], [w_st + 0.04, 0.05, 0.14]);

    // 3. Interior Timber Bulwark Stanchion Knees & Turned Railing Balusters along both sides!
    for i in 0..17 {
        let z = -8.4 + (i as f32) * 1.06;
        let wb = hull_half_beam_cpu(z);
        let dy = deck_elevation_cpu(wb - 0.25, z);
        let ty = bulwark_top_cpu(z);
        for side in [-1.0_f32, 1.0] {
            let bx = side * (wb - 0.18).max(0.25);
            // Turned cylindrical wooden railing baluster bridging the lower bulwark to the top rail!
            push_tapered_cyl(
                verts,
                idxs,
                base_v,
                vec3(bx, dy + (ty - dy) * 0.55, z),
                vec3(bx, ty - 0.04, z),
                0.048,
                0.042,
                8,
            );
            // Heavy vertical oak frame knee timber every second station!
            if i % 2 == 0 {
                push_box(verts, idxs, base_v, [side * (wb - 0.24).max(0.22), dy + 0.36, z], [0.08, 0.38, 0.07]);
            }
        }
    }

    // 4. Bow Timber Arch / Storm Lantern Gallows at Foredeck (`z = -7.25`) + Projecting Bowsprit!
    let arch_w = hull_half_beam_cpu(-7.25) - 0.22;
    let arch_base = deck_elevation_cpu(arch_w, -7.25);
    push_tapered_cyl(verts, idxs, base_v, vec3(-arch_w, arch_base, -7.25), vec3(-arch_w * 0.55, 3.85, -7.25), 0.095, 0.085, 8);
    push_tapered_cyl(verts, idxs, base_v, vec3(arch_w, arch_base, -7.25), vec3(arch_w * 0.55, 3.85, -7.25), 0.095, 0.085, 8);
    push_box(verts, idxs, base_v, [0.0, 3.88, -7.25], [arch_w * 0.62, 0.085, 0.095]);

    // Heavy projecting Bowsprit Spar angling boldly out over the crashing bow swells!
    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, 2.08, -7.6), vec3(0.0, 3.55, -13.4), 0.17, 0.085, 10);

    // 5. Raised Mid-Foredeck Cargo Coaming Hatch (`z = -3.1 .. -1.7`, low 0.24 m oak frame + grating slats)
    push_box(verts, idxs, base_v, [0.0, 1.36, -2.40], [0.92, 0.13, 0.72]);
    for sl in -3..=3 {
        let sx = (sl as f32) * 0.23;
        push_box(verts, idxs, base_v, [sx, 1.50, -2.40], [0.055, 0.025, 0.62]);
    }

    // 6. Foredeck 2-Step Timber Companionway Stairs (`z = -3.75 .. -4.25`)
    push_box(verts, idxs, base_v, [0.0, 1.32, -3.78], [1.65, 0.09, 0.22]);
    push_box(verts, idxs, base_v, [0.0, 1.48, -4.08], [1.58, 0.09, 0.22]);

    let tris = (idxs.len() as u32 - base_i) / 3;
    (MeshRange { offsets: uvec4(base_v, base_i, tris, 0) }, tris as usize)
}

/// Mesh 1: Weathered Aft Pilot Cabin / Companionway Deckhouse (with warm glowing amber windows &
/// brass portholes shaded in `eval_ship_metal_emit`) + Aft Binnacle Compass Pedestal!
fn build_aft_pilot_cabin(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) -> (MeshRange, usize) {
    let base_v = verts.len() as u32;
    let base_i = idxs.len() as u32;

    // Main weathered cabin house (`x in -1.62..1.62`, `z in 4.6..8.1`, `y in 1.18..3.36`)
    push_box(verts, idxs, base_v, [0.0, 2.27, 6.35], [1.62, 1.09, 1.75]);

    // Overhanging crowned storm timber roof with heavy eaves & drip rails
    push_box(verts, idxs, base_v, [0.0, 3.42, 6.35], [1.80, 0.08, 1.96]);
    push_box(verts, idxs, base_v, [0.0, 3.52, 6.35], [1.32, 0.07, 1.82]);

    // Corner vertical timber posts & forward bulkhead door frame trim
    for sx in [-1.62_f32, 1.62] {
        for sz in [4.62_f32, 8.08] {
            push_box(verts, idxs, base_v, [sx, 2.28, sz], [0.10, 1.12, 0.10]);
        }
    }
    // Companionway door frame + storm sill + brass handle
    push_box(verts, idxs, base_v, [-0.46, 2.15, 4.56], [0.06, 0.96, 0.06]);
    push_box(verts, idxs, base_v, [0.46, 2.15, 4.56], [0.06, 0.96, 0.06]);
    push_box(verts, idxs, base_v, [0.0, 3.06, 4.56], [0.54, 0.06, 0.07]);
    push_box(verts, idxs, base_v, [0.0, 1.30, 4.54], [0.54, 0.12, 0.10]);

    // Forward window sill ledges (port & starboard of companionway door)
    for sx in [-0.98_f32, 0.98] {
        push_box(verts, idxs, base_v, [sx, 2.12, 4.54], [0.42, 0.05, 0.08]);
        push_box(verts, idxs, base_v, [sx, 2.88, 4.54], [0.42, 0.05, 0.08]);
    }

    // Iron Cabin Stove Flue Chimney Pipe + Storm Cap on roof
    push_tapered_cyl(verts, idxs, base_v, vec3(0.95, 3.50, 7.15), vec3(0.95, 4.48, 7.15), 0.10, 0.09, 10);
    push_tapered_cyl(verts, idxs, base_v, vec3(0.95, 4.54, 7.15), vec3(0.95, 4.68, 7.15), 0.19, 0.04, 10);

    // Aft Cabin Lantern Iron Wall Bracket Hook (`(-1.05, 3.18, 4.28)`)
    push_box(verts, idxs, base_v, [-1.05, 3.22, 4.42], [0.04, 0.04, 0.22]);

    // Mahogany & Brass Binnacle Compass Pedestal cleanly mounted in front of cabin (`z = 3.55`)
    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, 1.20, 3.52), vec3(0.0, 2.26, 3.52), 0.22, 0.15, 12);
    push_box(verts, idxs, base_v, [0.0, 1.24, 3.52], [0.28, 0.06, 0.28]);
    // Brass binnacle hood & horizontal helm wheel axle shaft
    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, 2.24, 3.52), vec3(0.0, 2.52, 3.52), 0.16, 0.12, 12);
    push_disc_cap(verts, idxs, base_v, vec3(0.0, 2.52, 3.52), vec3(0.0, 1.0, 0.0), 0.12, 12);
    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, 2.22, 3.52), vec3(0.0, 2.22, 3.24), 0.055, 0.05, 10);

    let tris = (idxs.len() as u32 - base_i) / 3;
    (MeshRange { offsets: uvec4(base_v, base_i, tris, 0) }, tris as usize)
}

/// Mesh 2: Tall Rigged Timber Mainmast (14 m), Heavy Cross-Yard, Lower Gaff Boom, Octagonal
/// Crow's Nest Lookout Bucket & Taut Diagonal Shroud/Forestay/Backstay Rigging!
fn build_rigged_mainmast(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) -> (MeshRange, usize) {
    let base_v = verts.len() as u32;
    let base_i = idxs.len() as u32;

    let mz = -0.80_f32;
    // Tall thick weathered spruce mainmast rising 14 m into the dark storm sky!
    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, 1.18, mz), vec3(0.0, 15.2, mz), 0.26, 0.10, 14);
    push_disc_cap(verts, idxs, base_v, vec3(0.0, 15.2, mz), vec3(0.0, 1.0, 0.0), 0.10, 12);
    // Heavy oak mast partner collar at deck level
    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, 1.18, mz), vec3(0.0, 1.56, mz), 0.42, 0.32, 12);
    push_disc_cap(verts, idxs, base_v, vec3(0.0, 1.56, mz), vec3(0.0, 1.0, 0.0), 0.32, 12);

    // Heavy horizontal cross-yard spar at y = 10.6 m (`x = -4.6 .. +4.6`)
    push_tapered_cyl(verts, idxs, base_v, vec3(-4.6, 10.6, mz - 0.24), vec3(0.0, 10.6, mz - 0.24), 0.065, 0.145, 10);
    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, 10.6, mz - 0.24), vec3(4.6, 10.6, mz - 0.24), 0.145, 0.065, 10);

    // Upper topsail yard spar at y = 13.4 m (`x = -2.8 .. +2.8`)
    push_tapered_cyl(verts, idxs, base_v, vec3(-2.8, 13.4, mz - 0.18), vec3(2.8, 13.4, mz - 0.18), 0.055, 0.055, 8);

    // Sturdy Timber Crow's Nest Lookout Bucket at y = 11.4 m
    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, 11.2, mz), vec3(0.0, 12.15, mz), 0.68, 0.82, 10);
    push_disc_cap(verts, idxs, base_v, vec3(0.0, 11.2, mz), vec3(0.0, -1.0, 0.0), 0.68, 10);

    // Midship Mast Iron Lantern Davit Arm (`(0.78, 4.35, -0.55)`)
    push_tapered_cyl(verts, idxs, base_v, vec3(0.18, 4.42, mz + 0.10), vec3(0.84, 4.42, -0.55), 0.045, 0.032, 8);
    push_tapered_cyl(verts, idxs, base_v, vec3(0.18, 3.85, mz + 0.10), vec3(0.68, 4.42, -0.55), 0.032, 0.028, 6);

    // Taut Diagonal Port & Starboard Shroud Stays + Ratline Cross-Rungs!
    let stay_zs = [-1.65_f32, -0.80, 0.05, 0.90];
    for side in [-1.0_f32, 1.0] {
        for &sz in &stay_zs {
            let bx = side * (hull_half_beam_cpu(sz) - 0.12);
            let by = bulwark_top_cpu(sz) - 0.06;
            push_tapered_cyl(
                verts,
                idxs,
                base_v,
                vec3(bx, by, sz),
                vec3(side * 0.18, 11.3, mz),
                0.024,
                0.018,
                6,
            );
        }
        // Horizontal shroud ratline rungs climbing up the shrouds!
        for r in 0..8 {
            let f = 0.08 + (r as f32) * 0.11;
            let ry = 2.35 + f * 8.8;
            let rx = side * (3.25 * (1.0 - f) + 0.22 * f);
            let z_lo = -1.65 * (1.0 - f) + mz * f;
            let z_hi = 0.90 * (1.0 - f) + mz * f;
            push_tapered_cyl(verts, idxs, base_v, vec3(rx, ry, z_lo), vec3(rx, ry, z_hi), 0.014, 0.014, 5);
        }
    }

    // Heavy Forestay (masthead -> bowsprit tip) & Aft Backstays (masthead -> stern quarters)
    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, 14.2, mz), vec3(0.0, 3.45, -13.1), 0.030, 0.028, 6);
    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, 11.4, mz), vec3(0.0, 2.95, -9.3), 0.028, 0.026, 6);
    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, 14.0, mz), vec3(-2.35, 2.45, 8.6), 0.024, 0.022, 6);
    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, 14.0, mz), vec3(2.35, 2.45, 8.6), 0.024, 0.022, 6);

    let tris = (idxs.len() as u32 - base_i) / 3;
    (MeshRange { offsets: uvec4(base_v, base_i, tris, 0) }, tris as usize)
}

/// Mesh 3: Storm-Reefed Heavy Wet Canvas Sail furled & straining against the cross-yard (`x = -4.2..4.2`)!
fn build_reefed_storm_sail(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) -> (MeshRange, usize) {
    let base_v = verts.len() as u32;
    let base_i = idxs.len() as u32;

    let nx: usize = 22;
    let ny: usize = 10;
    let half_w = 4.25_f32;
    for iy in 0..=ny {
        let v = (iy as f32) / (ny as f32);
        let theta = v * TAU;
        for ix in 0..=nx {
            let u = (ix as f32) / (nx as f32);
            let x = (u * 2.0 - 1.0) * half_w;
            // Thick lashed sail bundle cinched tightly by 7 gasket bands along the yard!
            let cinch = 0.72 + 0.28 * (u * 7.0 * PI).sin().abs();
            let taper = 1.0 - 0.35 * (u * 2.0 - 1.0).powi(2);
            let rad_y = 0.36 * cinch * taper;
            let rad_z = 0.30 * cinch * taper;
            let sag = -0.18 * (1.0 - (u * 2.0 - 1.0).powi(2));
            let wrinkle = 0.045 * (x * 4.2 + theta * 2.0).sin();
            let py = sag + (rad_y + wrinkle) * theta.sin() - 0.22;
            let pz = (rad_z + wrinkle) * theta.cos();
            let ny_n = theta.sin();
            let nz_n = theta.cos();
            verts.push(make_vertex([x, py, pz], [0.0, ny_n, nz_n]));
        }
    }
    let stride = (nx + 1) as u32;
    for iy in 0..ny as u32 {
        for ix in 0..nx as u32 {
            let a = iy * stride + ix;
            let b = a + 1;
            let c = a + stride;
            let d = c + 1;
            idxs.extend_from_slice(&[a, c, b, b, c, d]);
        }
    }

    // Short storm-reefed upper canvas strip billowing slightly below the bundle!
    let b2 = (verts.len() as u32) - base_v;
    for iy in 0..=6 {
        let v = (iy as f32) / 6.0;
        for ix in 0..=16 {
            let u = (ix as f32) / 16.0;
            let x = (u * 2.0 - 1.0) * 3.95;
            let y = -0.35 - v * 1.45;
            let billow = (v * PI).sin() * (1.0 - (u * 2.0 - 1.0).powi(2) * 0.4) * 0.65;
            let flutter = 0.06 * (x * 2.8 + v * 5.0).sin() * v;
            verts.push(make_vertex([x, y, billow + flutter], [0.0, -0.15, 1.0]));
        }
    }
    for iy in 0..6u32 {
        for ix in 0..16u32 {
            let a = b2 + iy * 17 + ix;
            idxs.extend_from_slice(&[a, a + 17, a + 1, a + 1, a + 17, a + 18]);
        }
    }

    let tris = (idxs.len() as u32 - base_i) / 3;
    (MeshRange { offsets: uvec4(base_v, base_i, tris, 0) }, tris as usize)
}

/// Mesh 4: Detailed 8-Spoke Brass & Mahogany Helm Wheel (centered at origin in XY plane, spins around Z).
fn build_helm_wheel(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) -> (MeshRange, usize) {
    let base_v = verts.len() as u32;
    let base_i = idxs.len() as u32;

    // Turned brass center hub
    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, 0.0, -0.09), vec3(0.0, 0.0, 0.09), 0.125, 0.115, 14);
    push_disc_cap(verts, idxs, base_v, vec3(0.0, 0.0, 0.09), vec3(0.0, 0.0, 1.0), 0.115, 14);
    push_disc_cap(verts, idxs, base_v, vec3(0.0, 0.0, -0.09), vec3(0.0, 0.0, -1.0), 0.125, 14);

    // Outer mahogany torus rim (`R = 0.48 m`) + inner brass strengthening ring (`R = 0.39 m`)
    let segs: usize = 24;
    for k in 0..segs {
        let a0 = TAU * (k as f32) / (segs as f32);
        let a1 = TAU * ((k + 1) as f32) / (segs as f32);
        push_tapered_cyl(
            verts,
            idxs,
            base_v,
            vec3(a0.cos() * 0.48, a0.sin() * 0.48, 0.0),
            vec3(a1.cos() * 0.48, a1.sin() * 0.48, 0.0),
            0.038,
            0.038,
            8,
        );
        push_tapered_cyl(
            verts,
            idxs,
            base_v,
            vec3(a0.cos() * 0.39, a0.sin() * 0.39, 0.0),
            vec3(a1.cos() * 0.39, a1.sin() * 0.39, 0.0),
            0.016,
            0.016,
            6,
        );
    }

    // 8 Turned Mahogany Spokes with sculpted protruding grip handles!
    for s in 0..8 {
        let a = TAU * (s as f32) / 8.0;
        let dir = vec3(a.cos(), a.sin(), 0.0);
        push_tapered_cyl(verts, idxs, base_v, dir * 0.10, dir * 0.65, 0.022, 0.028, 8);
        push_tapered_cyl(verts, idxs, base_v, dir * 0.65, dir * 0.72, 0.028, 0.014, 8);
    }

    let tris = (idxs.len() as u32 - base_i) / 3;
    (MeshRange { offsets: uvec4(base_v, base_i, tris, 0) }, tris as usize)
}

/// Mesh 5: Ornate Hanging Brass Storm Lantern Cage (origin = top suspension hook, hangs down `-Y`).
fn build_brass_lantern_cage(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) -> (MeshRange, usize) {
    let base_v = verts.len() as u32;
    let base_i = idxs.len() as u32;

    // Top suspension rod & bail ring
    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, 0.0, 0.0), vec3(0.0, -0.14, 0.0), 0.018, 0.018, 8);
    // Vented brass storm chimney cap & flared weather hood
    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, -0.13, 0.0), vec3(0.0, -0.22, 0.0), 0.055, 0.165, 12);
    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, -0.22, 0.0), vec3(0.0, -0.26, 0.0), 0.195, 0.145, 12);
    push_disc_cap(verts, idxs, base_v, vec3(0.0, -0.13, 0.0), vec3(0.0, 1.0, 0.0), 0.055, 10);

    // 4 protective brass cage ribs framing the glowing glass bulb (`y = -0.26 .. -0.54`)
    for k in 0..4 {
        let a = (k as f32) * (PI * 0.5) + PI * 0.25;
        let dx = a.cos();
        let dz = a.sin();
        push_tapered_cyl(
            verts,
            idxs,
            base_v,
            vec3(dx * 0.135, -0.25, dz * 0.135),
            vec3(dx * 0.155, -0.40, dz * 0.155),
            0.013,
            0.013,
            6,
        );
        push_tapered_cyl(
            verts,
            idxs,
            base_v,
            vec3(dx * 0.155, -0.40, dz * 0.155),
            vec3(dx * 0.135, -0.55, dz * 0.135),
            0.013,
            0.013,
            6,
        );
    }

    // Heavy brass oil reservoir base
    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, -0.54, 0.0), vec3(0.0, -0.64, 0.0), 0.145, 0.165, 12);
    push_disc_cap(verts, idxs, base_v, vec3(0.0, -0.64, 0.0), vec3(0.0, -1.0, 0.0), 0.165, 12);

    let tris = (idxs.len() as u32 - base_i) / 3;
    (MeshRange { offsets: uvec4(base_v, base_i, tris, 0) }, tris as usize)
}

/// Mesh 6: Weathered Deck Clutter Props — Heavy Iron Anchor Capstan at Bow, Lashed Cargo Crates,
/// Iron-Bound Provision Barrels, Coiled Hemp Rope Drums & Iron Mooring Bollards!
fn build_deck_props(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) -> (MeshRange, usize) {
    let base_v = verts.len() as u32;
    let base_i = idxs.len() as u32;

    // 1. Heavy Iron Anchor Capstan / Winch on the raised foredeck (`(0.0, 1.56, -6.15)`)
    let cap_y = deck_elevation_cpu(0.0, -6.15);
    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, cap_y, -6.15), vec3(0.0, cap_y + 0.14, -6.15), 0.52, 0.44, 14);
    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, cap_y + 0.14, -6.15), vec3(0.0, cap_y + 0.72, -6.15), 0.34, 0.28, 14);
    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, cap_y + 0.72, -6.15), vec3(0.0, cap_y + 0.96, -6.15), 0.40, 0.38, 14);
    push_disc_cap(verts, idxs, base_v, vec3(0.0, cap_y + 0.96, -6.15), vec3(0.0, 1.0, 0.0), 0.38, 14);
    // 2 crossed wooden capstan windlass bars projecting out of the capstan head
    push_tapered_cyl(verts, idxs, base_v, vec3(-0.78, cap_y + 0.85, -6.15), vec3(0.78, cap_y + 0.85, -6.15), 0.045, 0.045, 8);
    push_tapered_cyl(verts, idxs, base_v, vec3(0.0, cap_y + 0.85, -6.93), vec3(0.0, cap_y + 0.85, -5.37), 0.045, 0.045, 8);

    // 2. Stacked Weathered Timber Cargo Crates tucked along Port Waist Bulwark (`x ~ -2.30`)
    let cr1_y = deck_elevation_cpu(-2.30, -1.85);
    push_box(verts, idxs, base_v, [-2.30, cr1_y + 0.42, -1.85], [0.44, 0.42, 0.46]);
    push_box(verts, idxs, base_v, [-2.26, cr1_y + 1.12, -1.78], [0.32, 0.30, 0.34]);
    let cr2_y = deck_elevation_cpu(-2.38, 1.55);
    push_box(verts, idxs, base_v, [-2.38, cr2_y + 0.38, 1.55], [0.42, 0.38, 0.52]);

    // 3. Iron-Bound Oak Provision Barrels lashed along Starboard Waist Bulwark (`x ~ +2.36`)
    let barrel_pos = [[2.38_f32, -1.70], [2.46, -0.82], [2.36, 1.85]];
    for [bx, bz] in barrel_pos {
        let by = deck_elevation_cpu(bx, bz);
        push_tapered_cyl(verts, idxs, base_v, vec3(bx, by, bz), vec3(bx, by + 0.44, bz), 0.30, 0.36, 12);
        push_tapered_cyl(verts, idxs, base_v, vec3(bx, by + 0.44, bz), vec3(bx, by + 0.88, bz), 0.36, 0.30, 12);
        push_disc_cap(verts, idxs, base_v, vec3(bx, by + 0.88, bz), vec3(0.0, 1.0, 0.0), 0.30, 12);
    }

    // 4. Coiled Hemp Rope Drums beside the mainmast & fore-bulwark
    let coils = [[1.15_f32, -0.65], [-1.25, -3.10], [1.95, 3.15]];
    for [rx, rz] in coils {
        let ry = deck_elevation_cpu(rx, rz);
        push_tapered_cyl(verts, idxs, base_v, vec3(rx, ry, rz), vec3(rx, ry + 0.24, rz), 0.34, 0.30, 12);
        push_disc_cap(verts, idxs, base_v, vec3(rx, ry + 0.24, rz), vec3(0.0, 1.0, 0.0), 0.30, 12);
    }

    // 5. Heavy Twin Iron Mooring Bollards along Port & Starboard Railings!
    let bollard_zs = [-5.2_f32, 0.4, 5.2];
    for &bz in &bollard_zs {
        let wb = hull_half_beam_cpu(bz) - 0.42;
        for side in [-1.0_f32, 1.0] {
            let bx = side * wb;
            let by = deck_elevation_cpu(bx, bz);
            push_box(verts, idxs, base_v, [bx, by + 0.06, bz], [0.14, 0.06, 0.30]);
            push_tapered_cyl(verts, idxs, base_v, vec3(bx, by + 0.10, bz - 0.14), vec3(bx, by + 0.46, bz - 0.14), 0.085, 0.095, 10);
            push_tapered_cyl(verts, idxs, base_v, vec3(bx, by + 0.10, bz + 0.14), vec3(bx, by + 0.46, bz + 0.14), 0.085, 0.095, 10);
            push_disc_cap(verts, idxs, base_v, vec3(bx, by + 0.46, bz - 0.14), vec3(0.0, 1.0, 0.0), 0.095, 10);
            push_disc_cap(verts, idxs, base_v, vec3(bx, by + 0.46, bz + 0.14), vec3(0.0, 1.0, 0.0), 0.095, 10);
        }
    }

    let tris = (idxs.len() as u32 - base_i) / 3;
    (MeshRange { offsets: uvec4(base_v, base_i, tris, 0) }, tris as usize)
}

/// Mesh 7: Smooth UV Sphere for the 3 glowing incandescent 2600K lantern glass bulbs + binnacle dial!
fn build_uv_sphere(
    verts: &mut Vec<RtVertex>,
    idxs: &mut Vec<u32>,
    segs: usize,
    rings: usize,
) -> (MeshRange, usize) {
    let base_v = verts.len() as u32;
    let base_i = idxs.len() as u32;
    for r in 0..=rings {
        let v = (r as f32) / (rings as f32);
        let phi = v * PI;
        let sp = phi.sin();
        let cp = phi.cos();
        for s in 0..=segs {
            let u = (s as f32) / (segs as f32);
            let th = u * TAU;
            let nx = sp * th.cos();
            let ny = cp;
            let nz = sp * th.sin();
            verts.push(make_vertex([nx, ny, nz], [nx, ny, nz]));
        }
    }
    let stride = (segs + 1) as u32;
    for r in 0..rings as u32 {
        for s in 0..segs as u32 {
            let a = r * stride + s;
            let b = a + 1;
            let c = a + stride;
            let d = c + 1;
            idxs.extend_from_slice(&[a, c, b, b, c, d]);
        }
    }
    let tris = (idxs.len() as u32 - base_i) / 3;
    (MeshRange { offsets: uvec4(base_v, base_i, tris, 0) }, tris as usize)
}

// =============================================================================
// 7. True 4-Point Symbolic Buoyancy, Pendulum Lanterns, Deck Collision & Lightning
// =============================================================================

struct BuoyancyTarget {
    y: f32,
    pitch: f32,
    roll: f32,
}

fn eval_storm_buoyancy(ship_xz: Vec2, yaw: f32, time: f32) -> BuoyancyTarget {
    let fwd = vec2(yaw.sin(), -yaw.cos());
    let right = vec2(yaw.cos(), yaw.sin());
    let half_len = 7.4_f32;
    let half_beam = 2.9_f32;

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

    let y = h_mid * 0.36 + (h_bow + h_stern + h_stbd + h_port) * 0.16 - 0.14;
    let pitch = ((h_bow - h_stern) / (2.0 * half_len)).atan() * 0.78;
    let roll = ((h_port - h_stbd) / (2.0 * half_beam)).atan() * 0.72;
    BuoyancyTarget {
        y,
        pitch: pitch.clamp(-0.26, 0.26),
        roll: roll.clamp(-0.28, 0.28),
    }
}

/// Damped 2D physical pendulum simulating each hanging brass storm lantern swaying with the
/// vessel's roll, pitch & North Sea gale gusts!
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
        // Gravity pulls lantern toward true vertical (-ship_roll, -ship_pitch in ship-local frame!)
        let wind_x = gust * (0.38 + 0.28 * (time * 3.1 + self.phase).sin());
        let wind_z = gust * (0.22 + 0.18 * (time * 2.5 + self.phase * 1.4).cos());
        let acc_x = -g_over_l * (self.ax - ship_pitch) - 2.35 * self.vx + wind_z;
        let acc_z = -g_over_l * (self.az - ship_roll) - 2.25 * self.vz - roll_acc * 1.8 + wind_x;
        self.vx += acc_x * dt;
        self.vz += acc_z * dt;
        self.ax = (self.ax + self.vx * dt).clamp(-0.62, 0.62);
        self.az = (self.az + self.vz * dt).clamp(-0.68, 0.68);
    }

    fn world_pose(&self, ship_pos: Vec3, ship_q: Vec4) -> (Vec3, Vec4, Vec3) {
        let anchor_w = ship_pos + quat_rotate(ship_q, self.anchor_local);
        let q_swing = normalize(quat_mul(
            quat_axis_angle(vec3(1.0, 0.0, 0.0), -self.ax),
            quat_axis_angle(vec3(0.0, 0.0, 1.0), self.az),
        ));
        let q_w = normalize(quat_mul(ship_q, q_swing));
        // Bulb sits centered inside the brass cage at local y = -0.40 m
        let bulb_w = anchor_w + quat_rotate(q_w, vec3(0.0, -0.40, 0.0));
        (anchor_w, q_w, bulb_w)
    }
}

/// Smoothly clamps player ship-local `(x, z)` inside the curved bulwarks and around the mainmast,
/// aft pilot cabin, helm binnacle, bow anchor capstan, and cargo crates/barrels so you can lean
/// right up to the wet railing without ever clipping or falling off!
fn clamp_player_on_deck(mut p: Vec2) -> Vec2 {
    p.y = p.y.clamp(-8.25, 8.45);
    let max_x = (hull_half_beam_cpu(p.y) - 0.56).max(0.32);
    p.x = p.x.clamp(-max_x, max_x);

    // Push out of Aft Pilot Cabin (`x in [-1.62, 1.62]`, `z in [4.55, 8.15]`, padded by 0.38 m)
    let cab_hx = 2.00_f32;
    let cab_z0 = 4.18_f32;
    let cab_z1 = 8.48_f32;
    if p.x.abs() < cab_hx && p.y > cab_z0 && p.y < cab_z1 {
        let dx_out = cab_hx - p.x.abs();
        let dz_fwd = p.y - cab_z0;
        let dz_aft = cab_z1 - p.y;
        if dx_out < dz_fwd && dx_out < dz_aft {
            p.x = if p.x >= 0.0 { cab_hx } else { -cab_hx };
        } else if dz_fwd <= dz_aft {
            p.y = cab_z0;
        } else {
            p.y = cab_z1;
        }
    }

    // Circular obstacles: Mainmast, Binnacle/Helm Wheel, Bow Anchor Capstan, Cargo Crates & Barrels
    let obstacles: [(f32, f32, f32); 7] = [
        (0.0, -0.80, 0.64),   // Mainmast
        (0.0, 3.45, 0.72),    // Helm wheel & binnacle pedestal
        (0.0, -6.15, 0.84),   // Iron anchor capstan
        (-2.30, -1.85, 0.76), // Port fore cargo crates
        (-2.38, 1.55, 0.74),  // Port aft crate
        (2.42, -1.26, 0.78),  // Starboard provision barrels
        (2.36, 1.85, 0.64),   // Starboard aft barrel
    ];
    for (ox, oz, rad) in obstacles {
        let d = vec2(p.x - ox, p.y - oz);
        let len = length(d);
        if len < rad {
            let dir = if len > 0.001 { d / len } else { vec2(1.0, 0.0) };
            p = vec2(ox, oz) + dir * rad;
        }
    }

    // Re-clamp against curved bulwark after obstacle push-out
    p.y = p.y.clamp(-8.25, 8.45);
    let max_x2 = (hull_half_beam_cpu(p.y) - 0.56).max(0.32);
    p.x = p.x.clamp(-max_x2, max_x2);
    p
}

/// Natural stochastic double-flicker North Atlantic sheet-lightning engine!
/// Fires first dramatic flash ~3.2 s after launch, then every ~6.4-10.6 s from randomized azimuths.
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
            countdown: 3.2,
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
        ((x & 0x00FF_FFFF) as f32) / 16_777_216.0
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
            // Razor-sharp initial bolt flash!
            (a / 0.045) * 3.8
        } else if a < 0.135 {
            // Brief dip between double-flicker strokes
            let u = (a - 0.045) / 0.090;
            3.8 * (-u * 2.1).exp() + 0.35
        } else if a < 0.205 {
            // Violent secondary re-strike!
            let u = (a - 0.135) / 0.070;
            0.85 + 3.65 * (u * PI).sin().max(0.0)
        } else if a < 0.88 {
            // Exponential thunderhead cloud-cavity afterglow decay
            let u = (a - 0.205) / 0.675;
            1.65 * (-u * 4.4).exp()
        } else {
            self.active = false;
            self.countdown = 6.2 + self.next_rand() * 4.6;
            0.0
        };
        (self.dir, intensity)
    }
}

fn alloc_hdr_texture(metal: &MetalDevice, w: u32, h: u32) -> Result<MetalTexture2d, String> {
    metal
        .new_texture_2d(w, h, MetalTexFormat::Rgba16Float)
        .map_err(|e| format!("hdr_tex alloc ({w}x{h}) failed: {e}"))
}

// =============================================================================
// 8. Main 120 Hz Metal 3.2 Hybrid Hardware-RT + Symbolic Loop
// =============================================================================

const MAX_INSTANCES: usize = 16;

fn run() -> Result<(), String> {
    let mut smoke_frames: u64 = 0;
    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        if arg == "--smoke-frames" {
            if let Some(v) = args.next() {
                smoke_frames =
                    v.parse::<u64>().map_err(|_| format!("invalid --smoke-frames: {v}"))?;
            }
        }
    }

    let metal = MetalDevice::system_default().map_err(|e| format!("Metal init failed: {e}"))?;
    if !metal.supports_raytracing() {
        return Err("GPU reports supportsRaytracing == false (refusing CPU fallback)".into());
    }
    let gpu_name = metal.info().name.as_str().to_owned();

    // 1. Emit Pure-Rust Shader IR -> Metal 3.2 MSL + synthesize exact symbolic storm ocean gradient!
    let mut msl_src = String::with_capacity(64 * 1024);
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

    let kernel_world = metal
        .compile_msl_with_version(&msl_src, storm_world_pass::ENTRY.name, MetalLanguageVersion::V3_2)
        .map_err(|e| {
            format!("Metal 3.2 storm_world_pass compile failed: {e}\n--- emitted MSL ---\n{msl_src}")
        })?;
    let kernel_present = metal
        .compile_msl_with_version(
            &msl_src,
            storm_cinema_present_pass::ENTRY.name,
            MetalLanguageVersion::V3_2,
        )
        .map_err(|e| format!("Metal 3.2 storm_cinema_present_pass compile failed: {e}"))?;

    // 2. Build all 8 Weathered Maritime Hardware-RT Triangle Meshes & Compacted BLASes!
    let mut vertices: Vec<RtVertex> = Vec::with_capacity(10_000);
    let mut indices: Vec<u32> = Vec::with_capacity(28_000);

    let (m_hull, t_hull) = build_storm_vessel_hull(&mut vertices, &mut indices);
    let (m_cabin, t_cabin) = build_aft_pilot_cabin(&mut vertices, &mut indices);
    let (m_mast, t_mast) = build_rigged_mainmast(&mut vertices, &mut indices);
    let (m_sail, t_sail) = build_reefed_storm_sail(&mut vertices, &mut indices);
    let (m_wheel, t_wheel) = build_helm_wheel(&mut vertices, &mut indices);
    let (m_cage, t_cage) = build_brass_lantern_cage(&mut vertices, &mut indices);
    let (m_props, t_props) = build_deck_props(&mut vertices, &mut indices);
    let (m_sphere, t_sphere) = build_uv_sphere(&mut vertices, &mut indices, 18, 10);
    let meshes = [m_hull, m_cabin, m_mast, m_sail, m_wheel, m_cage, m_props, m_sphere];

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
        let i_start = mr.offsets.y as usize;
        let i_end = i_start + tris * 3;
        let v_start = mr.offsets.x as usize;
        let max_v = indices[i_start..i_end].iter().copied().max().unwrap_or(0) as usize + 1;
        let vb = metal
            .new_typed_buffer_from_slice(&vertices[v_start..v_start + max_v])
            .map_err(|e| format!("BLAS vb alloc failed: {e}"))?;
        let ib = metal
            .new_typed_buffer_from_slice(&indices[i_start..i_end])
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
    let blas_refs = [
        &blas_hull,
        &blas_cabin,
        &blas_mast,
        &blas_sail,
        &blas_wheel,
        &blas_cage,
        &blas_props,
        &blas_sphere,
    ];
    let total_raw = raw_0 + raw_1 + raw_2 + raw_3 + raw_4 + raw_5 + raw_6 + raw_7;
    let total_comp = blas_hull.size_bytes()
        + blas_cabin.size_bytes()
        + blas_mast.size_bytes()
        + blas_sail.size_bytes()
        + blas_wheel.size_bytes()
        + blas_cage.size_bytes()
        + blas_props.size_bytes()
        + blas_sphere.size_bytes();

    // 3. Allocate triple-buffered zero-bubble 16-instance TLAS & uniform rings!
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
        mask: 0xFF,
        intersection_function_table_offset: 0,
        acceleration_structure_index: 7,
    };
    for slot in 0..FRAME_RING_LEN {
        for d in inst_desc_ring[slot].as_mut_slice().iter_mut() {
            *d = hidden_desc;
        }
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

    // 4. Open 1440x900 120 Hz ProMotion XDR HDR Window ("NORTH SEA")!
    let mut window = LiveMetalWindow::open_hdr(&metal, "NORTH SEA", 1440, 900)
        .map_err(|e| format!("LiveMetalWindow::open_hdr failed: {e}"))?;
    if smoke_frames == 0 {
        window.enable_fps_mouse_capture();
    }

    let mut tex_w = window.width_px().max(1);
    let mut tex_h = window.height_px().max(1);
    let mut hdr_tex = alloc_hdr_texture(&metal, tex_w, tex_h)?;

    println!(
        "NORTH SEA | {gpu_name} | {msl_bytes}B Metal 3.2 MSL ({diff_bytes}B gpu::diff) | \
         8 Compacted BLASes {:.1}KB -> {:.1}KB",
        (total_raw as f64) / 1024.0,
        (total_comp as f64) / 1024.0,
    );

    // 5. Vessel, Player Deck Walk, Pendulum Lanterns & Storm State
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

    // Player standing in first person on the rain-slicked waist deck facing the bow & towering swells!
    let mut deck_pos = vec2(0.0, 1.55);
    let mut deck_vel = vec2(0.0, 0.0);
    let mut step_phase = 0.0_f32;
    let mut sway_x = 0.0_f32;
    let mut cam_yaw = ship_yaw;
    let mut cam_pitch = -0.05_f32;

    let mut lantern0 = LanternPendulum::new(vec3(0.0, 3.84, -7.25), 0.54, 0.2);
    let mut lantern1 = LanternPendulum::new(vec3(0.80, 4.38, -0.55), 0.62, 1.9);
    let mut lantern2 = LanternPendulum::new(vec3(-1.05, 3.18, 4.32), 0.48, 3.7);
    let mut lightning = StormLightning::new();

    let mut sim_time = 0.0_f32;
    let mut frame_idx: u32 = 0;
    let mut total_frames: u64 = 0;
    let mut last_tick = Instant::now();
    let mut title_timer = Instant::now();
    let mut title_frames: u32 = 0;

    loop {
        let now = Instant::now();
        let dt = (now - last_tick).as_secs_f32().clamp(0.0005, 0.05);
        last_tick = now;

        let input = window.poll_events();
        if input.should_close {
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

        // Vessel pushes steadily forward through the heavy North Atlantic storm swells!
        let ship_fwd_xz = vec2(ship_yaw.sin(), -ship_yaw.cos());
        ship_xz += ship_fwd_xz * (2.35 * dt);

        // Critically-damped heavy 100-ton vessel 4-point symbolic buoyancy!
        let target_b = eval_storm_buoyancy(ship_xz, ship_yaw, sim_time);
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

        // Storm gale gust envelope & double-flicker sheet lightning engine
        let storm_gust = 0.65 + 0.35 * (sim_time * 0.62).sin() + 0.22 * (sim_time * 1.48 + 0.8).cos();
        let (l_dir, l_int) = lightning.update(dt);

        // Step all 3 physical pendulum-swinging brass storm lanterns!
        lantern0.step(dt, ship_roll, ship_pitch, r_acc, storm_gust, sim_time);
        lantern1.step(dt, ship_roll, ship_pitch, r_acc, storm_gust, sim_time);
        lantern2.step(dt, ship_roll, ship_pitch, r_acc, storm_gust, sim_time);

        let (l0_anchor, l0_q, l0_bulb) = lantern0.world_pose(ship_pos, ship_q);
        let (l1_anchor, l1_q, l1_bulb) = lantern1.world_pose(ship_pos, ship_q);
        let (l2_anchor, l2_q, l2_bulb) = lantern2.world_pose(ship_pos, ship_q);

        // First-Person Deck Walking (`W`/`A`/`S`/`D`) anchored cleanly to the pitching/rolling ship!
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
        deck_vel += (target_vel - deck_vel) * (dt * 9.5).min(1.0);
        deck_pos = clamp_player_on_deck(deck_pos + deck_vel * dt);

        // Subtle natural footstep head-bob + inertial roll-sway!
        let cur_spd = length(deck_vel);
        let spd_norm = (cur_spd / 3.15).clamp(0.0, 1.0);
        step_phase += dt * (8.6 * spd_norm);
        let foot_bob_y = step_phase.sin().abs() * 0.036 * spd_norm;
        let foot_sway_x = (step_phase * 0.5).sin() * 0.020 * spd_norm;
        sway_x += (-ship_roll_vel * 0.14 - sway_x) * (dt * 4.5).min(1.0);

        let floor_y = deck_elevation_cpu(deck_pos.x, deck_pos.y);
        let eye_local = vec3(
            deck_pos.x + sway_x + foot_sway_x,
            floor_y + 1.66 + foot_bob_y,
            deck_pos.y,
        );
        let cam_pos = ship_pos + quat_rotate(ship_q, eye_local);

        // Subtle horizon lean with the rolling ship so you viscerally feel the heavy swells!
        let roll_lean = (ship_roll * 0.14 + ship_roll_vel * 0.04).clamp(-0.075, 0.075);
        let (sl, cl) = roll_lean.sin_cos();
        let cam_fwd = raw_cam_fwd;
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

        let slot = window.ring_slot();
        let edr_headroom = window.max_edr_headroom();

        // Populate all 16 Hardware-RT TLAS Instance Descriptors + Material Metadata for this ring slot!
        {
            let descs = inst_desc_ring[slot].as_mut_slice();
            let metas = inst_meta_ring[slot].as_mut_slice();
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

            let sp_arr = [ship_pos.x, ship_pos.y, ship_pos.z];
            // 0: Heavy Timber Hull & Wet Planked Deck
            put_inst(0, 0, sp_arr, ship_q, [1.0, 1.0, 1.0], [0.07, 0.052, 0.036], 0.25, [0.0; 3], 0.0, 0);
            // 1: Aft Pilot Cabin & Glowing Amber Windows + Binnacle Pedestal
            put_inst(1, 1, sp_arr, ship_q, [1.0, 1.0, 1.0], [0.06, 0.045, 0.032], 0.26, [0.0; 3], 0.0, 1);
            // 2: Tall Rigged Timber Mainmast, Yards, Crow's Nest & Shroud Stays
            put_inst(2, 2, sp_arr, ship_q, [1.0, 1.0, 1.0], [0.065, 0.048, 0.035], 0.34, [0.0; 3], 0.0, 2);

            // 3: Storm-Reefed Heavy Wet Canvas Sail shuddering violently in the gale!
            let sail_shudder = 0.04 * (sim_time * 11.5).sin() * storm_gust;
            let sail_p = ship_pos + quat_rotate(ship_q, vec3(0.0, 10.55, -1.04));
            let sail_q = normalize(quat_mul(ship_q, quat_axis_angle(vec3(1.0, 0.0, 0.0), sail_shudder)));
            put_inst(3, 3, [sail_p.x, sail_p.y, sail_p.z], sail_q, [1.0, 1.0, 1.0 + sail_shudder * 1.6], [0.15, 0.14, 0.13], 0.62, [0.0; 3], 0.0, 3);

            // 4: 8-Spoke Mahogany & Brass Helm Wheel gently fighting wave torque!
            let wheel_ang = ship_roll * 1.45 + 0.28 * (sim_time * 0.95).sin();
            let wheel_p = ship_pos + quat_rotate(ship_q, vec3(0.0, 2.22, 3.24));
            let wheel_q = normalize(quat_mul(ship_q, quat_axis_angle(vec3(0.0, 0.0, 1.0), wheel_ang)));
            put_inst(4, 4, [wheel_p.x, wheel_p.y, wheel_p.z], wheel_q, [1.0, 1.0, 1.0], [0.16, 0.075, 0.038], 0.20, [0.0; 3], 0.0, 4);

            // 5: Deck Clutter Props (Iron Anchor Capstan, Cargo Crates, Barrels, Rope Coils & Bollards)
            put_inst(5, 6, sp_arr, ship_q, [1.0, 1.0, 1.0], [0.09, 0.068, 0.046], 0.30, [0.0; 3], 0.0, 6);

            // 6..8: 3 Live Physically Pendulum-Swinging Brass Storm Lantern Cages!
            put_inst(6, 5, [l0_anchor.x, l0_anchor.y, l0_anchor.z], l0_q, [1.0, 1.0, 1.0], [0.58, 0.40, 0.16], 0.20, [0.0; 3], 0.0, 5);
            put_inst(7, 5, [l1_anchor.x, l1_anchor.y, l1_anchor.z], l1_q, [1.0, 1.0, 1.0], [0.58, 0.40, 0.16], 0.20, [0.0; 3], 0.0, 5);
            put_inst(8, 5, [l2_anchor.x, l2_anchor.y, l2_anchor.z], l2_q, [1.0, 1.0, 1.0], [0.58, 0.40, 0.16], 0.20, [0.0; 3], 0.0, 5);

            // 9..11: 3 Incandescent 2600K Warm Tungsten Lantern Glass Bulbs swinging inside each cage!
            let fl0 = 0.93 + 0.07 * (sim_time * 9.3 + 0.5).sin();
            let fl1 = 0.93 + 0.07 * (sim_time * 8.7 + 2.1).sin();
            let fl2 = 0.94 + 0.06 * (sim_time * 10.1 + 4.0).sin();
            put_inst(9, 7, [l0_bulb.x, l0_bulb.y, l0_bulb.z], l0_q, [0.088, 0.115, 0.088], [1.0, 0.82, 0.45], 0.08, [7.8 * fl0, 3.8 * fl0, 1.05 * fl0], 0.0, 7);
            put_inst(10, 7, [l1_bulb.x, l1_bulb.y, l1_bulb.z], l1_q, [0.092, 0.120, 0.092], [1.0, 0.82, 0.45], 0.08, [8.4 * fl1, 4.1 * fl1, 1.15 * fl1], 0.0, 7);
            put_inst(11, 7, [l2_bulb.x, l2_bulb.y, l2_bulb.z], l2_q, [0.085, 0.110, 0.085], [1.0, 0.82, 0.45], 0.08, [7.4 * fl2, 3.6 * fl2, 0.98 * fl2], 0.0, 7);

            // 12: Warm glowing brass binnacle compass dial facing the helmsman!
            let dial_p = ship_pos + quat_rotate(ship_q, vec3(0.0, 2.38, 3.39));
            put_inst(12, 7, [dial_p.x, dial_p.y, dial_p.z], ship_q, [0.062, 0.048, 0.025], [1.0, 0.78, 0.40], 0.10, [3.2, 1.65, 0.48], 0.0, 7);
        }

        let cabin_glow_w = ship_pos + quat_rotate(ship_q, vec3(0.45, 2.52, 4.15));
        let fl_a = 0.94 + 0.06 * (sim_time * 9.3).sin();
        let fl_b = 0.94 + 0.06 * (sim_time * 8.7 + 1.8).sin();
        let fl_c = 0.94 + 0.06 * (sim_time * 10.1 + 3.4).sin();
        let aspect = (w as f32) / (h as f32);

        root_ring[slot].as_mut_slice()[0] = StormFrameRoot {
            cam_pos: vec4(cam_pos.x, cam_pos.y, cam_pos.z, 0.60),
            cam_right: vec4(cam_right.x, cam_right.y, cam_right.z, aspect),
            cam_up: vec4(cam_up.x, cam_up.y, cam_up.z, edr_headroom),
            cam_fwd: vec4(cam_fwd.x, cam_fwd.y, cam_fwd.z, sim_time),
            dims: uvec4(w, h, frame_idx, 0),
            ship_pos_yaw: vec4(ship_pos.x, ship_pos.y, ship_pos.z, ship_yaw),
            ship_inv_q,
            storm_sky: vec4(storm_break_dir.x, storm_break_dir.y, storm_break_dir.z, storm_gust),
            lightning_dir: vec4(l_dir.x, l_dir.y, l_dir.z, l_int),
            lantern0: vec4(l0_bulb.x, l0_bulb.y, l0_bulb.z, 15.5 * fl_a),
            lantern1: vec4(l1_bulb.x, l1_bulb.y, l1_bulb.z, 18.0 * fl_b),
            lantern2: vec4(l2_bulb.x, l2_bulb.y, l2_bulb.z, 14.5 * fl_c),
            cabin_glow: vec4(cabin_glow_w.x, cabin_glow_w.y, cabin_glow_w.z, 8.8),
        };

        let tg = [((w as usize) + 7) / 8, ((h as usize) + 7) / 8, 1];
        let p1_bufs = [
            (storm_world_pass::typed::root.index(), root_ring[slot].raw_buffer_ref()),
            (storm_world_pass::typed::vertices.index(), vtx_buf.raw_buffer_ref()),
            (storm_world_pass::typed::indices.index(), idx_buf.raw_buffer_ref()),
            (storm_world_pass::typed::meshes.index(), mesh_buf.raw_buffer_ref()),
            (storm_world_pass::typed::instances.index(), inst_meta_ring[slot].raw_buffer_ref()),
        ];
        let p1_write_tex = [(storm_world_pass::typed::hdr_tex.index(), &hdr_tex)];

        let p2_bufs = [(storm_cinema_present_pass::typed::root.index(), root_ring[slot].raw_buffer_ref())];
        let p2_read_tex = [(storm_cinema_present_pass::typed::hdr_tex.index(), &hdr_tex)];

        let passes = [
            RtComputePass {
                kernel: &kernel_world,
                buffers: &p1_bufs,
                read_textures: &[],
                write_textures: &p1_write_tex,
                bind_drawable_slot: None,
                tlas: Some((storm_world_pass::typed::scene.index(), &tlas_ring[slot])),
                threadgroups: tg,
                threads_per_tg: [8, 8, 1],
            },
            RtComputePass {
                kernel: &kernel_present,
                buffers: &p2_bufs,
                read_textures: &p2_read_tex,
                write_textures: &[],
                bind_drawable_slot: Some(storm_cinema_present_pass::typed::out_tex.index()),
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
            title_frames += 1;
            total_frames += 1;
        }

        // Minimal, clutter-free window title updated at most once per second!
        let title_dt = title_timer.elapsed().as_secs_f64();
        if title_dt >= 1.0 && title_frames > 0 {
            let fps = (title_frames as f64) / title_dt;
            let title = format!("NORTH SEA | {fps:.0} FPS");
            window.set_title(&title);
            if smoke_frames > 0 {
                println!("{title}");
            }
            title_timer = Instant::now();
            title_frames = 0;
        }

        if smoke_frames > 0 && total_frames >= smoke_frames {
            println!("NORTH SEA smoke test complete ({total_frames} frames rendered).");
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
