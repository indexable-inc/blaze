//! **BLAZE ABYSS** — Live 120 Hz ProMotion XDR HDR First-Person Cliff-Dive, Wave-Surf & Deep-Dive
//! Relic Rush Game (**100% Pure Rust** — zero handwritten MSL strings, zero finite-difference normals!).
//!
//! Four pure-Rust `#[gpu::helper]` scalar fields are written ONCE and symbolically differentiated
//! for Metal 3.2 at startup via `gpu::diff::emit_msl_symbolic_grad` (and evaluated identically on
//! CPU via `gpu::diff::eval_symbolic_grad_fn` for slope-carving physics & gravitational slingshot!):
//! 1. `terrain_height(xz: Vec2) -> f32`     -> `grad_terrain_height_xz(xz) -> Vec2`
//!    Exact analytic Alpine mountain normals, cliffside diving ledge, deep caldera coral/basalt
//!    reefs, stratified granite cliffs, alpenglow snowfields, and CPU tangent-plane carving physics!
//! 2. `ocean_wave(p: Vec3) -> f32`          -> `grad_ocean_wave_p(p) -> Vec3` $= (\partial\eta/\partial x, \partial\eta/\partial z, \partial\eta/\partial t)$
//!    7-component rolling ocean swell + cross-chop + wind ripples with exact analytic normals,
//!    backlit emerald wave-crest SSS, live expanding splash ripple rings, Beer-Lambert depth
//!    absorption, multi-scale refracted caustics, underwater Snell's Window + Total Internal
//!    Reflection, and volumetric underwater crepuscular god-rays!
//! 3. `monolith_sdf(p: Vec3) -> f32`        -> `grad_monolith_sdf_p(p) -> Vec3`
//!    Hovering ancient obsidian-and-gold double torus sanctuary rings + levitating faceted
//!    crystal spire with exact analytic 3D SDF normals!
//! 4. `gravity_potential(p: Vec3) -> f32`   -> `grad_gravity_potential_p(p) -> Vec3`
//!    Interstellar Gargantua symbolic geodesic gravitational lensing (Einstein Ring + Doppler-beamed
//!    accretion disk + emerald-gold Portal Finale) AND real CPU gravitational slingshot pull!
//!
//! Controls (Clean FPS):
//! - Mouse Move: Smooth 360° no-drag FPS look (`Tab` unlocks/relocks cursor, click window relocks)
//! - `W A S D` / Arrow keys: Run / Downhill Slope-Carve / 3D Underwater Swim
//! - `Space`: Cliff-Jump (stronger launch off steep slopes!) / Dolphin-Breach upward out of water
//! - `Shift`: Hydro-Boost / Glider Jet-Dash (recharges 2.5x faster while carving downhill!)
//! - `R`: Instant restart run
//! - `Esc` / `Q`: Unlock cursor / Quit

#[path = "support/numeric.rs"]
pub mod numeric;

use blaze_silicon::{
    FRAME_RING_LEN, LiveMetalWindow, MetalBuf, MetalDevice, MetalLanguageVersion, MetalTexFormat,
    MetalTexture2d, RtComputePass,
};
use gpu::diff::{EvalVal, emit_msl_symbolic_grad, eval_symbolic_grad_fn};
use gpu::emit::{IrEntry, IrFn, IrTy, ShaderModule, emit_msl};
use gpu::prelude::{
    Texture2d, Texture2dWrite, Thread, UVec3, UVec4, Vec2, Vec3, Vec4, abs, atan2, cos, cross,
    dot, exp, floor, fract, length, mix, normalize, pow, reflect, refract, sin, smoothstep, sqrt,
    to_f32, uvec2, uvec4, vec2, vec3, vec4,
};
use std::env;
use std::process::ExitCode;
use std::sync::Once;
use std::time::Instant;

// =============================================================================
// 1. 16-Byte Aligned GPU Uniform Struct (ONLY Vec4 / UVec4 / [Vec4; 8] — Zero Padding)
// =============================================================================

/// Per-frame uniform state streamed via a triple-buffered zero-bubble ring (`FRAME_RING_LEN == 3`).
/// - `cam_pos`   = `(eye.x, eye.y, eye.z, fov_tan)`
/// - `cam_right` = `(right.x, right.y, right.z, aspect)`
/// - `cam_up`    = `(up.x, up.y, up.z, edr_headroom)`
/// - `cam_fwd`   = `(fwd.x, fwd.y, fwd.z, sim_time)`
/// - `dims`      = `(width, height, frame_idx, collected_mask)`
/// - `sun_dir`   = `(sun.x, sun.y, sun.z, portal_active)`
/// - `sanctuary` = `(center.x, center.y, center.z, victory_flash)`
/// - `splash`    = `(splash_x, splash_z, splash_age, splash_strength)`
/// - `hud_state` = `(oxygen, boost, speed_norm, collect_flash)`
/// - `compass`   = `(target_angle_rad, target_aligned, underwater, visor_drip)`
/// - `relics`    = 8 entries `(x, y, z, collected: 0.0 = active, 1.0 = collected)`
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, gpu::Pod, gpu::ShaderStruct)]
pub struct GenesisRoot {
    pub cam_pos: Vec4,
    pub cam_right: Vec4,
    pub cam_up: Vec4,
    pub cam_fwd: Vec4,
    pub dims: UVec4,
    pub sun_dir: Vec4,
    pub sanctuary: Vec4,
    pub splash: Vec4,
    pub hud_state: Vec4,
    pub compass: Vec4,
    pub relics: [Vec4; 8],
}

const _: () = {
    assert!(core::mem::size_of::<GenesisRoot>() == 288);
    assert!(FRAME_RING_LEN == 3);
};

// =============================================================================
// 2. Four Pure-Rust Symbolically-Differentiated Scalar Fields (`gpu::diff`)
//    Zero finite differences! Every gradient is synthesized analytically at startup.
// =============================================================================

/// Field 1: Multi-octave $C^\infty$ domain-warped Alpine cathedral peaks + sunlit cliffside diving
/// ledge at `(0.0, 32.0)` (~9m directly over a deep turquoise plunge pool) + deep sculpted coral
/// & volcanic basalt caldera lakebed (`y = -11.5 .. -1.0`).
/// Differentiated symbolically w.r.t. `xz` -> `grad_terrain_height_xz(float2 xz) -> float2`.
#[gpu::helper]
pub fn terrain_height(xz: Vec2) -> f32 {
    // Domain warp breaks axis symmetry into sweeping tectonic Alpine folds.
    let wx: f32 =
        xz.x + 7.2 * sin(xz.y * 0.024 + 0.4) + 3.1 * cos(xz.x * 0.031 - xz.y * 0.019);
    let wz: f32 =
        xz.y + 7.2 * cos(xz.x * 0.022 - 0.7) + 3.1 * sin(xz.x * 0.018 + xz.y * 0.029);

    // Octave 1: Primary Alpine massifs (smooth C-infinity ridge folding via sqrt(s^2 + eps)).
    let s1: f32 = sin(wx * 0.035 + 0.35) * cos(wz * 0.033 - 0.55)
        + 0.45 * sin((wx * 0.78 - wz * 0.62) * 0.041 + 1.1);
    let r1: f32 = 1.0 - sqrt(s1 * s1 + 0.0025);

    // Octave 2: Golden-angle rotated secondary ridges.
    let u2: f32 = wx * 0.80 - wz * 0.60;
    let v2: f32 = wx * 0.60 + wz * 0.80;
    let s2: f32 =
        sin(u2 * 0.078 + 1.4) * cos(v2 * 0.074 - 0.8) + 0.34 * cos((u2 + v2) * 0.062);
    let r2: f32 = 1.0 - sqrt(s2 * s2 + 0.0025);

    // Octave 3: Glacial cirques & sharp alpine arêtes.
    let u3: f32 = wx * 0.54 + wz * 0.84;
    let v3: f32 = -wx * 0.84 + wz * 0.54;
    let s3: f32 = sin(u3 * 0.165 - 0.9) * cos(v3 * 0.158 + 1.7);
    let r3: f32 = 1.0 - sqrt(s3 * s3 + 0.0025);

    // Octave 4: Craggy rock spurs & valley ribs.
    let u4: f32 = wx * 0.92 - wz * 0.39;
    let v4: f32 = wx * 0.39 + wz * 0.92;
    let s4: f32 = sin(u4 * 0.34 + 2.3) * sin(v4 * 0.32 - 1.1);
    let r4: f32 = 1.0 - sqrt(s4 * s4 + 0.0025);

    // Octave 5: Fine alpine strata micro-relief.
    let s5: f32 = sin((wx * 0.67 + wz * 0.74) * 0.68 + 0.6)
        * cos((-wx * 0.74 + wz * 0.67) * 0.64 - 1.5);
    let r5: f32 = 1.0 - sqrt(s5 * s5 + 0.0025);

    let ridge_sum: f32 =
        r1 * r1 * 21.5 + r2 * r2 * 10.2 + r3 * r3 * 4.6 + r4 * 1.85 + r5 * 0.68;
    let macro_swell: f32 = 5.4 * sin(wx * 0.017 - 0.6) * cos(wz * 0.019 + 0.4) + 3.6;

    // Deep volcanic/glacial caldera ocean basin around (0, 0) + surrounding cathedral peaks.
    let r2_c: f32 = dot(xz, xz);
    let dist: f32 = sqrt(r2_c + 1.0);
    let basin_mask: f32 = smoothstep(21.0, 43.0, dist);
    let rim_boost: f32 = exp(-((dist - 62.0) * (dist - 62.0)) * 0.00048) * 16.0;

    // Sculpted deep caldera floor (-10.8 m central abyss + dramatic coral/basalt reef terraces).
    let reef: f32 = 2.05 * sin(xz.x * 0.21) * cos(xz.y * 0.23) + 1.15 * cos((xz.x - xz.y) * 0.31);
    let lakebed: f32 = (-10.8 + reef * smoothstep(5.5, 19.0, dist)) * exp(-r2_c * 0.00145);
    let base_h: f32 = (ridge_sum + macro_swell + rim_boost) * basin_mask + lakebed;

    // Sunlit cliffside diving ledge at (0.0, 32.0) (~9m above sea) overlooking deep plunge pool at (0.0, 22.0)!
    let ledge_d2: f32 = xz.x * xz.x * 0.032 + (xz.y - 32.0) * (xz.y - 32.0) * 0.048;
    let ledge_w: f32 = exp(-ledge_d2);
    let plunge_d2: f32 = xz.x * xz.x + (xz.y - 22.0) * (xz.y - 22.0);
    let plunge_cut: f32 = exp(-plunge_d2 * 0.020);
    base_h + (9.4 - base_h) * (ledge_w * 0.86) - plunge_cut * 7.6
}

/// Field 2: Lush 7-component directional ocean swell + cross-chop + capillary wind ripples
/// (`p = vec3(x, z, time)`), yielding ~0.55–0.92 m rolling waves to dive through and bob on!
/// Differentiated symbolically w.r.t. `p` -> `grad_ocean_wave_p(float3 p) -> float3`
/// yielding exact $(\partial\eta/\partial x, \partial\eta/\partial z, \partial\eta/\partial t)$ in one call!
#[gpu::helper]
pub fn ocean_wave(p: Vec3) -> f32 {
    let x: f32 = p.x;
    let z: f32 = p.y;
    let t: f32 = p.z;
    let w1: f32 = 0.32 * sin(x * 0.16 + z * 0.24 + t * 1.28);
    let w2: f32 = 0.24 * sin(x * -0.22 + z * 0.19 + t * 1.56 + 1.3);
    let w3: f32 = 0.14 * sin(x * 0.38 - z * 0.31 + t * 2.18 + 2.4);
    let w4: f32 = 0.095 * cos(x * -0.46 - z * 0.41 + t * 2.64 + 0.5);
    let w5: f32 = 0.062 * sin(x * 0.78 + z * 0.62 - t * 3.25 + 1.9);
    let w6: f32 = 0.036 * cos(x * 1.28 - z * 0.94 + t * 4.10 + 0.8);
    let w7: f32 = 0.022 * sin(x * -1.75 + z * 1.48 - t * 4.95 + 2.7);
    w1 + w2 + w3 + w4 + w5 + w6 + w7
}

/// Field 3: Hovering ancient obsidian-and-gold double torus sanctuary rings + levitating faceted
/// crystal spire & upper crown centered at `(0.0, 14.0, 0.0)` over the ocean caldera.
/// Differentiated symbolically w.r.t. `p` -> `grad_monolith_sdf_p(float3 p) -> float3`.
#[gpu::helper]
pub fn monolith_sdf(p: Vec3) -> f32 {
    let q: Vec3 = p - vec3(0.0, 14.0, 0.0);

    // Outer tilted golden sanctuary ring (R = 6.5, tube = 0.34, tilted 26 deg around X).
    let r1y: f32 = q.y * 0.8988 - q.z * 0.4384;
    let r1z: f32 = q.y * 0.4384 + q.z * 0.8988;
    let t1_rad: f32 = sqrt(q.x * q.x + r1z * r1z + 0.0001) - 6.5;
    let d_ring1: f32 = sqrt(t1_rad * t1_rad + r1y * r1y + 0.0001) - 0.34;

    // Inner counter-tilted obsidian-gold ring (R = 4.9, tube = 0.25, tilted -34 deg around Z).
    let r2x: f32 = q.x * 0.8290 + q.y * 0.5592;
    let r2y: f32 = -q.x * 0.5592 + q.y * 0.8290;
    let t2_rad: f32 = sqrt(r2x * r2x + q.z * q.z + 0.0001) - 4.9;
    let d_ring2: f32 = sqrt(t2_rad * t2_rad + r2y * r2y + 0.0001) - 0.25;

    // Levitating faceted lower crystal spire hovering over the ocean caldera.
    let sy: f32 = q.y + 5.2;
    let ax: f32 = sqrt(q.x * q.x + 0.004);
    let ay: f32 = sqrt(sy * sy + 0.004);
    let az: f32 = sqrt(q.z * q.z + 0.004);
    let d_spire: f32 = (ax * 0.80 + az * 0.80 + ay * 0.27 - 1.48) * 0.84;

    // Levitating upper crystal crown above the sanctuary rings.
    let cy: f32 = q.y - 5.6;
    let acy: f32 = sqrt(cy * cy + 0.004);
    let d_crown: f32 = (ax * 0.84 + az * 0.84 + acy * 0.44 - 1.12) * 0.84;

    let d_rings: f32 = d_ring1.min(d_ring2);
    let d_crystals: f32 = d_spire.min(d_crown);
    d_rings.min(d_crystals)
}

/// Field 4: Smooth relativistic gravitational singularity potential $\Phi(p)$ centered inside the
/// sanctuary rings at `(0.0, 14.0, 0.0)`.
/// Differentiated symbolically w.r.t. `p` -> `grad_gravity_potential_p(float3 p) -> float3`
/// driving BOTH live 120 FPS geodesic Einstein Ring bending AND real CPU gravitational slingshot!
#[gpu::helper]
pub fn gravity_potential(p: Vec3) -> f32 {
    let q: Vec3 = p - vec3(0.0, 14.0, 0.0);
    let r2: f32 = dot(q, q) + 1.8;
    -6.8 / sqrt(r2)
}

// =============================================================================
// 3. Live Splash Ripples, Sunken Ancient Ruins (Closed-Form Normals) & Math Helpers
// =============================================================================

/// Live expanding concentric player splash wave elevation (`splash = (sx, sz, age, strength)`).
#[gpu::helper]
pub fn splash_wave_height(xz: Vec2, splash: Vec4) -> f32 {
    if splash.w <= 0.001 || splash.z > 5.5 {
        return 0.0;
    }
    let dx: f32 = xz.x - splash.x;
    let dz: f32 = xz.y - splash.y;
    let r: f32 = sqrt(dx * dx + dz * dz + 0.05);
    let dr: f32 = r - splash.z * 6.4;
    let env: f32 = exp(-dr * dr * 0.22) * exp(-splash.z * 0.68) * (splash.w / (1.0 + r * 0.13));
    env * cos(dr * 3.4) * 0.52
}

/// Exact analytic radial gradient `(dh/dx, dh/dz)` + foam intensity `.z` of the live splash ring!
#[gpu::helper]
pub fn splash_wave_grad(xz: Vec2, splash: Vec4) -> Vec3 {
    if splash.w <= 0.001 || splash.z > 5.5 {
        return Vec3::splat(0.0);
    }
    let dx: f32 = xz.x - splash.x;
    let dz: f32 = xz.y - splash.y;
    let r: f32 = sqrt(dx * dx + dz * dz + 0.05);
    let dr: f32 = r - splash.z * 6.4;
    let env: f32 = exp(-dr * dr * 0.22) * exp(-splash.z * 0.68) * (splash.w / (1.0 + r * 0.13));
    let ph: f32 = dr * 3.4;
    let c: f32 = cos(ph);
    let s: f32 = sin(ph);
    let dh_dr: f32 = env * (-3.4 * s - 0.44 * dr * c) * 0.52;
    let inv_r: f32 = 1.0 / r;
    let foam: f32 = (env * (0.55 + 0.45 * c) * 1.65).clamp(0.0, 1.0);
    vec3(dx * inv_r * dh_dr, dz * inv_r * dh_dr, foam)
}

/// Underwater Sunken Ancient Bioluminescent Sanctuary Ring + 4 Crystal Pillars centered at `(0, -9.2, 0)`
/// directly beneath the hovering Gargantua monument!
#[gpu::helper]
pub fn sunken_ruins_sdf(p: Vec3) -> f32 {
    let q: Vec3 = p - vec3(0.0, -9.2, 0.0);
    // Sunken carved obsidian altar ring (R = 5.6 m, tube = 0.58 m).
    let r_xz: f32 = sqrt(q.x * q.x + q.z * q.z + 0.0001);
    let tr: f32 = r_xz - 5.6;
    let d_ring: f32 = sqrt(tr * tr + q.y * q.y + 0.0001) - 0.58;

    // 4 symmetric ancient glowing crystal pillars around the sunken ring (`(|x|, |z|)` fold).
    let px: f32 = abs(q.x) - 4.0;
    let pz: f32 = abs(q.z) - 4.0;
    let py: f32 = q.y - 1.6;
    let d_cyl: f32 = sqrt(px * px + pz * pz + 0.001) - (0.52 - (py * 0.06).clamp(-0.18, 0.24));
    let d_cap: f32 = abs(py) - 2.9;
    let d_pillar: f32 = d_cyl.max(d_cap);

    d_ring.min(d_pillar)
}

/// Exact closed-form analytic normal for `sunken_ruins_sdf` (zero finite differences!).
#[gpu::helper]
pub fn sunken_ruins_normal(p: Vec3) -> Vec3 {
    let q: Vec3 = p - vec3(0.0, -9.2, 0.0);
    let r_xz: f32 = sqrt(q.x * q.x + q.z * q.z + 0.0001);
    let tr: f32 = r_xz - 5.6;
    let d_ring: f32 = sqrt(tr * tr + q.y * q.y + 0.0001) - 0.58;

    let sx: f32 = if q.x >= 0.0 { 1.0 } else { -1.0 };
    let sz: f32 = if q.z >= 0.0 { 1.0 } else { -1.0 };
    let px: f32 = abs(q.x) - 4.0;
    let pz: f32 = abs(q.z) - 4.0;
    let py: f32 = q.y - 1.6;
    let d_cyl: f32 = sqrt(px * px + pz * pz + 0.001) - (0.52 - (py * 0.06).clamp(-0.18, 0.24));
    let d_cap: f32 = abs(py) - 2.9;
    let d_pillar: f32 = d_cyl.max(d_cap);

    if d_ring <= d_pillar {
        let nx: f32 = tr * (q.x / r_xz);
        let nz: f32 = tr * (q.z / r_xz);
        return normalize(vec3(nx, q.y, nz));
    }
    if d_cap > d_cyl {
        let sy: f32 = if py >= 0.0 { 1.0 } else { -1.0 };
        return vec3(0.0, sy, 0.0);
    }
    normalize(vec3(px * sx, 0.06, pz * sz))
}

#[gpu::helper]
pub fn luma_hdr(c: Vec3) -> f32 {
    dot(c, vec3(0.2126, 0.7152, 0.0722))
}

/// Chromaticity-preserving HDR luminance bloom threshold tap.
#[gpu::helper]
pub fn bloom_tap(c: Vec3, th: f32) -> Vec3 {
    let l: f32 = luma_hdr(c);
    let knee: f32 = (l - th).max(0.0) / (l + 0.001);
    c * knee.clamp(0.0, 1.0)
}

#[gpu::helper]
pub fn hash21(p: Vec2) -> f32 {
    let h: f32 = dot(p, vec2(127.1, 311.7));
    fract(sin(h) * 43758.5453)
}

/// Smooth 2D value noise for organic clouds, foam, rock strata, and coral sand.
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

/// Fast 4-octave drifted cloud density FBM.
#[gpu::helper]
pub fn cloud_fbm(p: Vec2) -> f32 {
    let n1: f32 = value_noise_2d(p);
    let p2: Vec2 = vec2(p.x * 1.62 - p.y * 1.24, p.x * 1.24 + p.y * 1.62) + vec2(3.7, 1.9);
    let n2: f32 = value_noise_2d(p2);
    let p3: Vec2 = vec2(p2.x * 1.68 + p2.y * 1.18, -p2.x * 1.18 + p2.y * 1.68) + vec2(7.1, 4.3);
    let n3: f32 = value_noise_2d(p3);
    let p4: Vec2 = p3 * 2.05 + vec2(11.3, 8.7);
    let n4: f32 = value_noise_2d(p4);
    n1 * 0.52 + n2 * 0.26 + n3 * 0.14 + n4 * 0.08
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
    let r: f32 = rough.max(0.03);
    let a: f32 = r * r;
    let a2: f32 = a * a;
    let denom: f32 = ndh * ndh * (a2 - 1.0) + 1.0;
    let d: f32 = a2 / (3.14159265 * denom * denom + 0.0001);
    let k: f32 = (r + 1.0) * (r + 1.0) * 0.125;
    let g: f32 = (ndv / (ndv * (1.0 - k) + k)) * (ndl / (ndl * (1.0 - k) + k));
    let f: Vec3 = fresnel_schlick(vdh, f0);
    f * (d * g / (4.0 * ndv * ndl + 0.0001))
}

// =============================================================================
// 4. Atmosphere, Clouds, Terrain, Seabed, Sunken Ruins, Ocean & Underwater Shaders
//    (All <= 7 params; `diff_msl` is injected BEFORE all helpers so every helper
//     can call `grad_terrain_height_xz`, `grad_ocean_wave_p`, `grad_monolith_sdf_p`!)
// =============================================================================

/// Backlit wispy cirrus & golden-hour cumulus cloud deck (reflected in ocean & Snell's Window!).
#[gpu::helper]
pub fn eval_clouds(rd: Vec3, sun_dir: Vec3, time: f32) -> Vec4 {
    if rd.y <= 0.012 {
        return vec4(0.0, 0.0, 0.0, 0.0);
    }
    let t_dome: f32 = 8.5 / (rd.y + 0.13);
    let wind: Vec2 = vec2(time * 0.032, -time * 0.018);
    let uv: Vec2 = vec2(rd.x * t_dome, rd.z * t_dome) * 0.055 + wind;
    let warp: f32 = value_noise_2d(uv * 1.4 + vec2(2.1, -1.3));
    let raw_d: f32 = cloud_fbm(uv + vec2(warp * 0.45, -warp * 0.35));
    let density: f32 = smoothstep(0.45, 0.77, raw_d) * smoothstep(0.015, 0.22, rd.y);
    if density <= 0.001 {
        return vec4(0.0, 0.0, 0.0, 0.0);
    }

    let sun_uv: Vec2 = uv + vec2(sun_dir.x, sun_dir.z) * 0.18;
    let d_sun: f32 = smoothstep(0.43, 0.79, cloud_fbm(sun_uv));
    let transmittance: f32 = exp(-d_sun * 2.05);
    let sun_dot: f32 = dot(rd, sun_dir).max(0.0);
    let silver_lining: f32 = pow(sun_dot, 7.0) * 1.45 + pow(sun_dot, 36.0) * 2.4;

    let base_c: Vec3 = vec3(0.28, 0.25, 0.38);
    let lit_c: Vec3 = vec3(1.65, 0.84, 0.40);
    let col: Vec3 = mix(base_c, lit_c, (transmittance * 0.76 + 0.24).clamp(0.0, 1.0))
        + lit_c * (silver_lining * 0.45);
    vec4(col.x, col.y, col.z, (density * 0.78).clamp(0.0, 0.88))
}

/// Golden-Hour Alpine Sunset Rayleigh + Mie sky with incandescent sun disk & backlit clouds!
#[gpu::helper]
pub fn eval_sky(rd: Vec3, sun_dir: Vec3, time: f32) -> Vec3 {
    let y: f32 = rd.y.max(0.0);
    let sun_dot: f32 = dot(rd, sun_dir).max(0.0);

    let zenith: Vec3 = vec3(0.045, 0.105, 0.285);
    let mid_sky: Vec3 = vec3(0.36, 0.27, 0.45);
    let horizon: Vec3 = vec3(1.25, 0.58, 0.25);
    let h_blend: f32 = pow(1.0 - y, 3.1);
    let z_blend: f32 = pow(y, 0.52);
    let mut sky: Vec3 = mix(mid_sky, zenith, z_blend);
    sky = mix(sky, horizon, h_blend);

    let mie_wide: f32 = pow(sun_dot, 5.0) * 0.62;
    let mie_tight: f32 = pow(sun_dot, 44.0) * 2.15;
    let sun_disk: f32 = smoothstep(0.9985, 0.9996, sun_dot) * 20.0;
    sky += vec3(1.0, 0.65, 0.30) * mie_wide
        + vec3(1.0, 0.86, 0.58) * mie_tight
        + vec3(1.0, 0.95, 0.80) * sun_disk;

    let clouds: Vec4 = eval_clouds(rd, sun_dir, time);
    mix(sky, clouds.xyz(), clouds.w)
}

/// Layered golden-hour aerial perspective & distance haze.
#[gpu::helper]
pub fn fog_apply(col: Vec3, dist: f32, rd: Vec3, sun_dir: Vec3) -> Vec3 {
    let sun_dot: f32 = dot(rd, sun_dir).max(0.0);
    let fog_cool: Vec3 = vec3(0.24, 0.30, 0.48);
    let fog_warm: Vec3 = vec3(1.16, 0.62, 0.30);
    let fog_col: Vec3 = mix(fog_cool, fog_warm, pow(sun_dot, 4.0) * 0.78);
    let fog_f: f32 = 1.0 - exp(-dist * 0.0046);
    mix(col, fog_col, fog_f.clamp(0.0, 0.90))
}

/// Fast 16-step soft terrain self-shadow raymarch toward the sun.
#[gpu::helper]
pub fn terrain_shadow(p: Vec3, sun_dir: Vec3) -> f32 {
    let mut res: f32 = 1.0;
    let mut t: f32 = 0.65;
    for _i in 0u32..16u32 {
        let q: Vec3 = p + sun_dir * t;
        let h_diff: f32 = q.y - terrain_height(vec2(q.x, q.z));
        if h_diff < 0.02 {
            return 0.0;
        }
        res = res.min((6.5 * h_diff / t).clamp(0.0, 1.0));
        t += (h_diff * 0.55).clamp(0.65, 5.5);
        if t > 58.0 {
            break;
        }
    }
    res.clamp(0.0, 1.0)
}

/// Razor-sharp multi-scale dancing underwater caustic filaments driven by exact symbolic
/// `grad_ocean_wave_p` wave focusing + crisp wave-interference caustic web!
#[gpu::helper]
pub fn eval_caustics(bed_p: Vec3, sun_dir: Vec3, time: f32) -> f32 {
    let depth: f32 = (-bed_p.y).max(0.05);
    let proj_scale: f32 = depth / sun_dir.y.max(0.28);
    let s_xz: Vec2 = vec2(bed_p.x + sun_dir.x * proj_scale, bed_p.z + sun_dir.z * proj_scale);

    // Primary symbolic wave-slope convergence via exact grad_ocean_wave_p!
    let gw: Vec3 = grad_ocean_wave_p(vec3(s_xz.x, s_xz.y, time));
    let slope: f32 = length(vec2(gw.x, gw.y));
    let sym_focus: f32 = (1.0 - slope * 1.45 + abs(gw.z) * 0.95).clamp(0.0, 1.0);

    // Secondary razor-sharp caustic interference web warped by symbolic wave gradient!
    let w_uv: Vec2 = s_xz * 0.82 + vec2(gw.x, gw.y) * 1.65;
    let c1: f32 = abs(sin(w_uv.x * 1.6 + sin(w_uv.y * 1.4 + time * 1.7) * 1.5 + time * 1.1));
    let c2: f32 = abs(cos(w_uv.y * 1.8 - sin(w_uv.x * 1.5 - time * 1.4) * 1.4 - time * 0.9));
    let web1: f32 = pow((1.0 - c1.min(c2)).clamp(0.0, 1.0), 4.5);

    let w_uv2: Vec2 = vec2(w_uv.x * 1.35 - w_uv.y * 1.15, w_uv.x * 1.15 + w_uv.y * 1.35);
    let c3: f32 = abs(sin(w_uv2.x * 1.45 - time * 1.9 + cos(w_uv2.y * 1.35 + time * 1.3)));
    let web2: f32 = pow((1.0 - c3).clamp(0.0, 1.0), 5.0);

    let atten: f32 = exp(-depth * 0.085);
    ((web1 * 1.45 + web2 * 0.95) * (0.45 + 0.85 * sym_focus) + pow(sym_focus, 3.0) * 0.35) * atten
}

/// Photorealistic Alpine terrain shader driven by exact symbolic `grad_h = grad_terrain_height_xz(xz)`:
/// sunlit cliffside granite, wet glossy shoreline, meadow, pine slopes, and alpenglow snow peaks!
#[gpu::helper]
pub fn shade_terrain(
    p: Vec3,
    grad_h: Vec2,
    view_d: Vec3,
    sun_dir: Vec3,
    time: f32,
    shadow: f32,
) -> Vec3 {
    let slope: f32 = length(grad_h);
    let n: Vec3 = normalize(vec3(-grad_h.x, 1.0, -grad_h.y));

    let xz: Vec2 = vec2(p.x, p.z);
    let macro_n: f32 = value_noise_2d(xz * 0.14);
    let detail_n: f32 = value_noise_2d(xz * 0.85);
    let strata: f32 = 0.5 + 0.5 * sin(p.y * 2.45 + sin(p.x * 0.16 + p.z * 0.14) * 1.9 + macro_n * 2.4);

    let sand_col: Vec3 = mix(vec3(0.54, 0.45, 0.32), vec3(0.34, 0.29, 0.22), detail_n);
    let meadow_col: Vec3 = mix(vec3(0.11, 0.24, 0.085), vec3(0.21, 0.34, 0.11), macro_n);
    let pine_col: Vec3 = mix(vec3(0.045, 0.115, 0.055), vec3(0.085, 0.17, 0.078), detail_n);

    let mut albedo: Vec3 = mix(sand_col, meadow_col, smoothstep(0.65, 2.8, p.y));
    albedo = mix(albedo, pine_col, smoothstep(4.5, 11.5, p.y));
    let mut rough: f32 = 0.78;
    let mut f0: Vec3 = Vec3::splat(0.035);

    // Stratified granite & dark volcanic cliffs wherever symbolic slope |grad_h| is steep.
    let rock_mask: f32 = smoothstep(0.54, 0.92, slope + (macro_n - 0.5) * 0.16);
    let basalt: Vec3 = vec3(0.125, 0.13, 0.155);
    let granite_vein: Vec3 = vec3(0.33, 0.28, 0.24);
    let rock_col: Vec3 = mix(basalt, granite_vein, strata * 0.72 + detail_n * 0.22);
    albedo = mix(albedo, rock_col, rock_mask);
    rough = mix(rough, 0.60, rock_mask);

    // Glistening snowfields & glaciers at high elevation.
    let snow_line: f32 = 14.0 - slope * 5.2 + (macro_n - 0.5) * 3.4;
    let snow_mask: f32 = smoothstep(snow_line, snow_line + 3.8, p.y) * (1.0 - smoothstep(1.18, 1.75, slope));
    let snow_col: Vec3 = mix(vec3(0.84, 0.90, 0.98), vec3(0.98, 0.97, 0.96), detail_n * 0.5 + 0.5);
    albedo = mix(albedo, snow_col, snow_mask);
    rough = mix(rough, 0.28, snow_mask);

    // Wet darkened glossy splash zone right along the ocean rim (0.0 .. 1.05 m)!
    let wet_mask: f32 = 1.0 - smoothstep(-0.2, 1.05, p.y);
    albedo = mix(albedo, albedo * 0.44, wet_mask);
    rough = mix(rough, 0.08, wet_mask);
    f0 = mix(f0, Vec3::splat(0.055), wet_mask);

    let sun_col: Vec3 = vec3(2.95, 1.46, 0.72);
    let sky_amb: Vec3 = vec3(0.14, 0.22, 0.39);
    let gnd_amb: Vec3 = vec3(0.10, 0.08, 0.06);

    let ndl: f32 = dot(n, sun_dir).max(0.0);
    let spec: Vec3 = ggx_spec(n, view_d, sun_dir, rough, f0);
    let mut col: Vec3 = sun_col * (albedo * (1.0 / 3.14159265) + spec) * (ndl * shadow);

    if snow_mask > 0.15 && ndl > 0.05 {
        let glint_seed: f32 = hash21(vec2(floor(p.x * 14.0), floor(p.z * 14.0)));
        let glint: f32 = pow(glint_seed.max(0.0), 22.0) * snow_mask * ndl * shadow;
        col += sun_col * (glint * 1.45);
    }

    let hemi: f32 = n.y * 0.5 + 0.5;
    col += albedo * mix(gnd_amb, sky_amb, hemi) * (0.48 + 0.28 * snow_mask);

    // Warm sunset alpenglow kissing high ridges & snow peaks!
    let alpen: f32 = smoothstep(11.0, 26.0, p.y) * (0.35 + 0.65 * snow_mask) * (0.25 + 0.75 * ndl);
    col += vec3(1.18, 0.38, 0.16) * (alpen * (0.22 + 0.38 * shadow));

    // Turquoise bounce light cast upward from the glowing ocean onto sea cliffs!
    let sea_bounce: f32 = exp(-p.y.max(0.0) * 0.14) * (0.5 - 0.5 * n.y).clamp(0.0, 1.0);
    col += albedo * vec3(0.08, 0.52, 0.58) * (sea_bounce * 0.42);

    // Warm golden glow cast by the levitating Gargantua Sanctuary onto surrounding crater slopes.
    let to_sanc: Vec3 = vec3(0.0, 14.0, 0.0) - p;
    let d_sanc2: f32 = dot(to_sanc, to_sanc) + 28.0;
    let sanc_ndl: f32 = dot(n, normalize(to_sanc)).max(0.0);
    col += albedo * vec3(1.35, 0.85, 0.38) * (sanc_ndl * 14.0 / d_sanc2);

    // Subtle shimmering waterfall / meltwater veins on mid-altitude cliffs.
    let stream_pat: f32 = abs(sin(p.x * 0.095 - p.z * 0.075 + macro_n * 2.2));
    let stream_mask: f32 = (1.0 - smoothstep(0.0, 0.07, stream_pat))
        * smoothstep(1.5, 5.5, p.y)
        * (1.0 - smoothstep(13.0, 19.0, p.y))
        * smoothstep(0.18, 0.55, slope);
    if stream_mask > 0.01 {
        let flow: f32 = 0.65 + 0.35 * sin(p.y * 2.5 + time * 4.5);
        col += vec3(0.24, 0.84, 1.08) * (stream_mask * flow * 0.58);
    }

    col
}

/// Sculpted underwater seabed shader: sunlit turquoise coral sand, volcanic basalt reefs,
/// blazing multi-scale moving caustic networks, sunken sanctuary glow & volcanic hydrothermal vents!
#[gpu::helper]
pub fn shade_seabed(p: Vec3, sun_dir: Vec3, time: f32) -> Vec3 {
    let xz: Vec2 = vec2(p.x, p.z);
    let gh: Vec2 = grad_terrain_height_xz(xz);
    let slope: f32 = length(gh);
    let n: Vec3 = normalize(vec3(-gh.x, 1.0, -gh.y));

    let macro_n: f32 = value_noise_2d(xz * 0.18);
    let detail_n: f32 = value_noise_2d(xz * 0.95);
    let ripple_sand: f32 = 0.5 + 0.5 * sin(p.x * 3.4 + p.z * 2.6 + macro_n * 3.5);

    // Bright tropical coral sand flats -> colorful turquoise/amber reef shelves -> dark volcanic basalt.
    let sand_col: Vec3 = mix(vec3(0.68, 0.64, 0.48), vec3(0.50, 0.54, 0.46), ripple_sand * 0.5 + detail_n * 0.3);
    let coral_reef: Vec3 = mix(vec3(0.14, 0.46, 0.42), vec3(0.62, 0.34, 0.24), macro_n);
    let basalt: Vec3 = mix(vec3(0.08, 0.11, 0.15), vec3(0.16, 0.20, 0.24), detail_n);

    let reef_mask: f32 = smoothstep(0.28, 0.62, slope) * smoothstep(-9.5, -2.5, p.y);
    let cliff_mask: f32 = smoothstep(0.58, 1.05, slope);
    let mut albedo: Vec3 = mix(sand_col, coral_reef, reef_mask * 0.65);
    albedo = mix(albedo, basalt, cliff_mask);

    // Blazing multi-scale dancing caustic network driven by symbolic grad_ocean_wave_p!
    let caustic: f32 = eval_caustics(p, sun_dir, time);
    let depth: f32 = (-p.y).max(0.05);
    let beer_down: Vec3 = vec3(exp(-depth * 0.22), exp(-depth * 0.068), exp(-depth * 0.042));

    let ndl: f32 = dot(n, normalize(vec3(sun_dir.x * 0.55, 0.92, sun_dir.z * 0.55))).max(0.0);
    let sun_u: Vec3 = vec3(1.85, 1.55, 1.18) * beer_down;
    let amb_u: Vec3 = vec3(0.05, 0.24, 0.34) * (0.45 + 0.55 * n.y.max(0.0));
    let mut col: Vec3 = albedo * (amb_u + sun_u * (ndl * 0.62 + caustic * 2.45 * (0.35 + 0.65 * n.y.max(0.0))));

    // Bioluminescent cyan-gold illumination cast by the sunken ancient sanctuary at (0, -9.2, 0)!
    let to_ruin: Vec3 = vec3(0.0, -8.2, 0.0) - p;
    let d_ruin2: f32 = dot(to_ruin, to_ruin) + 10.0;
    let ruin_ndl: f32 = dot(n, normalize(to_ruin)).max(0.0) * 0.65 + 0.35;
    col += albedo * vec3(0.24, 1.55, 1.65) * (ruin_ndl * 16.0 / d_ruin2);

    // Volcanic hydrothermal vents pulsing molten amber-gold in deep abyss crevices (y < -7.6 m)!
    if p.y < -7.2 {
        let vent_p: f32 = sin(p.x * 0.58 + macro_n * 3.0) * cos(p.z * 0.54 - macro_n * 2.5);
        let vent_mask: f32 = smoothstep(0.76, 0.96, vent_p) * smoothstep(-7.2, -9.6, p.y);
        if vent_mask > 0.01 {
            let pulse: f32 = 0.72 + 0.28 * sin(time * 3.4 + p.x * 0.7);
            col += vec3(2.4, 0.72, 0.14) * (vent_mask * pulse * 1.85);
        }
    }

    col
}

/// Glowing Ancient Sunken Bioluminescent Sanctuary Ring & Crystal Pillars on the deep caldera floor!
#[gpu::helper]
pub fn shade_sunken_ruins(p: Vec3, view_d: Vec3, sun_dir: Vec3, time: f32) -> Vec3 {
    let n: Vec3 = sunken_ruins_normal(p);
    let q: Vec3 = p - vec3(0.0, -9.2, 0.0);
    let ndv: f32 = dot(n, view_d).clamp(0.001, 1.0);
    let caustic: f32 = eval_caustics(p, sun_dir, time);

    let ang: f32 = atan2(q.z, q.x);
    let rune: f32 = sin(ang * 10.0 - time * 1.1) * cos(q.y * 3.2 + time * 0.8);
    let glow_band: f32 = smoothstep(0.48, 0.86, abs(rune));
    let is_pillar: bool = q.y > 0.65;

    let obsidian: Vec3 = vec3(0.05, 0.09, 0.13);
    let gold_inlay: Vec3 = vec3(0.95, 0.76, 0.32);
    let albedo: Vec3 = mix(obsidian, gold_inlay, glow_band * 0.55);

    let fres: Vec3 = fresnel_schlick(ndv, vec3(0.08, 0.18, 0.24));
    let mut col: Vec3 = albedo * (vec3(0.08, 0.34, 0.44) + vec3(0.32, 0.85, 0.95) * (caustic * 1.45))
        + vec3(0.14, 0.65, 0.78) * fres * 0.55;

    // Pulsing bioluminescent cyan-gold runes & crystal tips!
    let pulse: f32 = 0.75 + 0.25 * sin(time * 2.4 + q.y * 1.6);
    let rune_col: Vec3 = if is_pillar {
        mix(vec3(0.12, 1.45, 1.75), vec3(1.75, 1.15, 0.35), smoothstep(1.2, 3.8, q.y))
    } else {
        vec3(0.14, 1.35, 1.55)
    };
    col += rune_col * ((glow_band * 1.35 + (if is_pillar { 0.45 } else { 0.15 })) * pulse);
    col
}

/// SOTA Above-Water Ocean Shader powered by exact symbolic `grad_w = grad_ocean_wave_p(x, z, t)` +
/// live splash ripple rings:
/// - Backlit electric emerald-jade wave-crest Subsurface Scattering (SSS)
/// - 10-step refracted underwater seabed raymarch + multi-scale dancing caustics + sunken ruins
/// - Rich Beer-Lambert aquamarine -> Mediterranean turquoise -> deep sapphire-cobalt gradient
/// - Crisp reflections of alpenglow peaks, sunset clouds & Gargantua Einstein Ring + GGX sun glitter
/// - Lapping shoreline foam, vertical-velocity whitecaps (`gw.z`) & radial splash ring foam!
#[gpu::helper]
pub fn shade_ocean(
    p: Vec3,
    grad_w: Vec3,
    rd: Vec3,
    sun_dir: Vec3,
    splash: Vec4,
    env_t: Vec4,
) -> Vec3 {
    let time: f32 = env_t.x;
    let portal_active: f32 = env_t.y;
    let xz: Vec2 = vec2(p.x, p.z);
    let sg: Vec3 = splash_wave_grad(xz, splash);

    // Analytic capillary wind micro-ripples so close-up waves look razor-sharp and wet!
    let cap_x: f32 = 0.024 * cos(p.x * 3.1 + p.z * 2.4 + time * 4.8)
        + 0.014 * sin(p.x * -5.4 + p.z * 4.2 - time * 6.2);
    let cap_z: f32 = 0.022 * sin(p.x * 2.6 - p.z * 3.5 + time * 5.1)
        + 0.014 * cos(p.x * 4.7 + p.z * 5.3 + time * 6.5);

    let gx: f32 = grad_w.x + sg.x;
    let gz: f32 = grad_w.y + sg.y;
    let n: Vec3 = normalize(vec3(-gx + cap_x, 1.0, -gz + cap_z));
    let vy: f32 = grad_w.z;
    let slope_w: f32 = length(vec2(gx, gz));
    let view_d: Vec3 = -rd;
    let ndv: f32 = dot(n, view_d).clamp(0.001, 1.0);

    // 1. Trace true refracted underwater ray (`eta = 1.0 / 1.333 = 0.75`) to sculpted seabed & sunken ruins!
    let mut refr_d: Vec3 = refract(rd, n, 0.75);
    if dot(refr_d, refr_d) < 0.001 {
        refr_d = normalize(vec3(rd.x * 0.45, -0.88, rd.z * 0.45));
    } else {
        refr_d = normalize(refr_d);
    }

    let mut u_t: f32 = 0.15;
    let mut hit_bed: u32 = 0u32;
    let mut bed_p: Vec3 = p + refr_d * 14.0;
    for _step in 0u32..11u32 {
        let q: Vec3 = p + refr_d * u_t;
        let dr: f32 = if length(vec2(q.x, q.z)) < 9.5 && q.y < -4.5 {
            sunken_ruins_sdf(q)
        } else {
            6.0
        };
        if dr < 0.08 {
            bed_p = q;
            hit_bed = 2u32;
            break;
        }
        let fh: f32 = terrain_height(vec2(q.x, q.z));
        let diff: f32 = q.y - fh;
        if diff <= 0.04 {
            bed_p = q;
            hit_bed = 1u32;
            break;
        }
        u_t += (diff * 0.58).min(dr * 0.8).clamp(0.28, 2.4);
        if u_t > 20.0 {
            break;
        }
    }

    let v_depth: f32 = (p.y - terrain_height(xz)).max(0.02);
    let path_len: f32 = if hit_bed != 0u32 { u_t } else { 18.0 };

    // Rich Beer-Lambert depth absorption: pale aquamarine (0..2m) -> Mediterranean turquoise (2..6m) -> deep sapphire (6..16m)!
    let beer: Vec3 = vec3(
        exp(-path_len * 0.42),
        exp(-path_len * 0.115),
        exp(-path_len * 0.068),
    );
    let shallow_c: Vec3 = vec3(0.07, 0.56, 0.58);
    let mid_turq: Vec3 = vec3(0.015, 0.30, 0.40);
    let abyss_c: Vec3 = vec3(0.005, 0.045, 0.125);
    let water_body: Vec3 = mix(
        mix(shallow_c, mid_turq, smoothstep(0.8, 5.2, path_len)),
        abyss_c,
        smoothstep(5.0, 14.0, path_len),
    );

    let bed_col: Vec3 = if hit_bed == 2u32 {
        shade_sunken_ruins(bed_p, -refr_d, sun_dir, time)
    } else if hit_bed == 1u32 {
        shade_seabed(bed_p, sun_dir, time)
    } else {
        abyss_c * 0.5
    };
    let mut refracted: Vec3 = mix(water_body, bed_col * beer, (beer.y * 0.94).clamp(0.0, 1.0));

    // 2. Backlit Wave-Crest Subsurface Scattering (vivid translucent electric emerald-jade glow!)
    let crest_h: f32 = (p.y + 0.18).clamp(0.0, 1.3);
    let sun_fwd: f32 = pow(dot(rd, sun_dir).max(0.0), 2.8);
    let grazing: f32 = pow(1.0 - ndv, 2.2);
    let sss_i: f32 = smoothstep(0.08, 0.72, crest_h)
        * (0.48 + 1.55 * sun_fwd)
        * (0.42 + 0.85 * grazing)
        * (0.55 + 0.72 * slope_w);
    refracted += vec3(0.04, 0.78, 0.62) * (sss_i * 0.82);

    // 3. Crisp Reflections: golden sky, backlit clouds, snow-capped alpenglow peaks & Gargantua Einstein Ring!
    let raw_r: Vec3 = reflect(rd, n);
    let refl_d: Vec3 = normalize(vec3(raw_r.x, raw_r.y.max(0.022), raw_r.z));
    let mut refl_col: Vec3 = eval_sky(refl_d, sun_dir, time);

    let mut rt: f32 = 3.0;
    for _k in 0u32..10u32 {
        let rp: Vec3 = p + refl_d * rt;
        let rh: f32 = terrain_height(vec2(rp.x, rp.z));
        if rp.y < rh {
            let snow_r: f32 = smoothstep(13.5, 19.5, rp.y);
            let peak_c: Vec3 = mix(vec3(0.09, 0.10, 0.15), vec3(0.98, 0.56, 0.34), snow_r);
            refl_col = fog_apply(peak_c, rt, refl_d, sun_dir);
            break;
        }
        rt += ((rp.y - rh) * 0.58).clamp(2.2, 12.5);
        if rt > 110.0 {
            break;
        }
    }

    // Mirror the glowing Gargantua accretion ring onto the rolling ocean waves!
    let to_g: Vec3 = vec3(0.0, 14.0, 0.0) - p;
    let proj_g: f32 = dot(to_g, refl_d);
    if proj_g > 0.0 {
        let closest: Vec3 = p + refl_d * proj_g;
        let d_g: f32 = length(closest - vec3(0.0, 14.0, 0.0));
        let ring_ref: f32 = exp(-((d_g - 2.6) * (d_g - 2.6)) * 0.36) * 1.65;
        let ring_tint: Vec3 = mix(vec3(1.65, 0.96, 0.38), vec3(0.32, 1.95, 1.15), portal_active);
        refl_col += ring_tint * ring_ref;
    }

    // 4. Fresnel blend + razor-sharp dual-lobe GGX sun glitter path!
    let fres: Vec3 = fresnel_schlick(ndv, Vec3::splat(0.022));
    let mut col: Vec3 = mix(refracted, refl_col, fres.x.clamp(0.035, 0.95));

    let spec_sharp: Vec3 = ggx_spec(n, view_d, sun_dir, 0.034, Vec3::splat(0.045));
    let spec_wide: Vec3 = ggx_spec(n, view_d, sun_dir, 0.14, Vec3::splat(0.035));
    let ndl_w: f32 = dot(n, sun_dir).max(0.0);
    col += (spec_sharp * 1.45 + spec_wide * 0.42) * vec3(3.6, 1.85, 0.85) * (ndl_w * 1.25 + 0.18);

    // 5. Crisp lapping shoreline foam + dynamic wave-crest whitecaps (`gw.z`) + live splash ring foam!
    let foam_n: f32 = value_noise_2d(xz * 1.35 + vec2(time * 0.42, -time * 0.32));
    let shore_wave: f32 = 0.5 + 0.5 * sin(v_depth * 14.5 - time * 3.8 + foam_n * 4.2);
    let shore_foam: f32 = (1.0 - smoothstep(0.04, 0.58, v_depth))
        * smoothstep(0.24, 0.76, shore_wave * 0.65 + foam_n * 0.55);
    let crest_foam: f32 = smoothstep(0.42, 0.78, vy * 0.85 + slope_w * 0.68 + (foam_n - 0.5) * 0.22);
    let splash_foam: f32 = sg.z * (0.55 + 0.45 * foam_n);
    let foam: f32 = (shore_foam * 0.88 + crest_foam * 0.48 + splash_foam * 0.92).clamp(0.0, 0.95);
    let foam_col: Vec3 = vec3(1.06, 0.90, 0.80);
    col = mix(col, foam_col, foam);

    col
}

/// Ancient obsidian-and-gold Sanctuary double torus rings & floating faceted crystal spire shader.
#[gpu::helper]
pub fn shade_monolith(
    p: Vec3,
    grad_m: Vec3,
    view_d: Vec3,
    sun_dir: Vec3,
    time: f32,
    portal_active: f32,
) -> Vec3 {
    let n: Vec3 = normalize(grad_m);
    let q: Vec3 = p - vec3(0.0, 14.0, 0.0);
    let r_xz: f32 = length(vec2(q.x, q.z));
    let is_crystal: bool = r_xz < 2.35;

    let ndv: f32 = dot(n, view_d).clamp(0.001, 1.0);
    let ndl: f32 = dot(n, sun_dir).max(0.0);
    let refl_d: Vec3 = reflect(-view_d, n);
    let env_c: Vec3 = eval_sky(refl_d, sun_dir, time);

    let mut col: Vec3 = Vec3::splat(0.0);
    if is_crystal {
        let fres: Vec3 = fresnel_schlick(ndv, vec3(0.14, 0.24, 0.34));
        let core_pulse: f32 = 0.72 + 0.28 * sin(q.y * 2.4 - time * 2.8);
        let c_base: Vec3 = mix(vec3(0.10, 0.90, 1.50), vec3(0.18, 1.85, 1.15), portal_active);
        let inner_glow: Vec3 = mix(c_base, vec3(1.65, 1.05, 0.38), pow(ndv, 2.0));
        let spec: Vec3 = ggx_spec(n, view_d, sun_dir, 0.05, Vec3::splat(0.18));
        col = inner_glow * (core_pulse * 0.98) + env_c * fres * 1.15 + spec * vec3(2.4, 2.1, 1.8) * (ndl + 0.2);
    } else {
        let rune: f32 = sin(atan2(q.z, q.x) * 12.0 + time * 0.65) * cos(q.y * 2.8);
        let gold_mask: f32 = smoothstep(0.32, 0.62, abs(rune));
        let albedo: Vec3 = mix(vec3(0.055, 0.062, 0.090), vec3(0.96, 0.74, 0.30), gold_mask);
        let rough: f32 = mix(0.16, 0.085, gold_mask);
        let f0: Vec3 = mix(vec3(0.14, 0.16, 0.22), vec3(0.98, 0.78, 0.34), gold_mask);
        let fres: Vec3 = fresnel_schlick(ndv, f0);
        let spec: Vec3 = ggx_spec(n, view_d, sun_dir, rough, f0);
        let sun_c: Vec3 = vec3(2.85, 1.52, 0.78);
        col = albedo * (ndl * 0.45 + 0.16) * sun_c + spec * sun_c * (ndl + 0.15) + env_c * fres * 0.82;

        let to_core: Vec3 = normalize(-q);
        let core_face: f32 = dot(n, to_core).max(0.0);
        let rune_emit: f32 = smoothstep(0.84, 0.96, abs(rune));
        let emit_tint: Vec3 = mix(vec3(1.65, 0.88, 0.32), vec3(0.30, 1.95, 1.10), portal_active);
        col += emit_tint * (core_face * 0.68 + rune_emit * 0.95);
    }
    col
}

/// Evaluates one volumetric step of the **Interstellar Gargantua** Doppler-beamed relativistic
/// accretion disk + photon ring (shifts to blazing emerald-gold Portal Finale at 8/8 relics!).
#[gpu::helper]
pub fn eval_gargantua_step(
    to_c: Vec3,
    sing_r: f32,
    dt: f32,
    time: f32,
    portal_active: f32,
) -> Vec3 {
    let mut emit: Vec3 = Vec3::splat(0.0);

    let ph_d: f32 = sing_r - 1.94;
    let photon_ring: f32 = exp(-(ph_d * ph_d) * 34.0);
    let halo_d: f32 = sing_r - 2.35;
    let outer_halo: f32 = exp(-(halo_d * halo_d) * 1.65);
    let ph_col: Vec3 = mix(vec3(2.85, 2.08, 1.24), vec3(0.75, 3.10, 1.85), portal_active);
    let halo_col: Vec3 = mix(vec3(0.28, 0.60, 1.28), vec3(0.18, 1.65, 0.95), portal_active);
    emit += (ph_col * photon_ring + halo_col * (outer_halo * (0.24 + 0.32 * portal_active)))
        * (dt * 1.38);

    let dy: f32 = to_c.y * 0.9659 + to_c.z * 0.2588;
    let dz: f32 = -to_c.y * 0.2588 + to_c.z * 0.9659;
    let dx: f32 = to_c.x;
    let r_disk: f32 = sqrt(dx * dx + dz * dz + 0.001);
    if r_disk > 1.85 && r_disk < 5.75 && abs(dy) < 1.05 {
        let radial_env: f32 =
            smoothstep(1.92, 2.52, r_disk) * (1.0 - smoothstep(3.85, 5.70, r_disk));
        let slab: f32 = exp(-abs(dy) * (6.2 + (r_disk - 2.0) * 0.75));
        let ang: f32 = atan2(dz, dx);
        let kepler: f32 = ang + time * (2.45 / sqrt(r_disk)) + r_disk * 2.55;
        let fil1: f32 = 0.54 + 0.46 * sin(kepler * 3.0 + sin(r_disk * 4.8 - time * 1.3) * 2.1);
        let fil2: f32 = 0.58 + 0.42 * cos(r_disk * 8.2 - kepler * 2.0 + time * 0.8);
        let plasma: f32 = radial_env * slab * (0.28 + 0.72 * fil1 * fil2);

        let beta_los: f32 = dx / (r_disk + 0.35);
        let doppler: f32 = (1.0 - beta_los * 0.55).clamp(0.32, 1.75);
        let heat: f32 = ((4.6 - r_disk) * 0.38 + (doppler - 0.85) * 0.42).clamp(0.0, 1.0);
        let disk_cool: Vec3 = mix(vec3(1.15, 0.26, 0.06), vec3(0.08, 1.18, 0.65), portal_active);
        let disk_mid: Vec3 = mix(vec3(1.88, 0.94, 0.28), vec3(0.65, 2.05, 1.05), portal_active);
        let disk_hot: Vec3 = mix(vec3(2.48, 2.15, 1.50), vec3(2.25, 2.55, 1.45), portal_active);
        let base_disk: Vec3 = mix(disk_cool, disk_mid, smoothstep(0.0, 0.55, heat));
        let disk_col: Vec3 = mix(base_disk, disk_hot, smoothstep(0.50, 1.0, heat));
        emit += disk_col * (plasma * doppler * doppler * dt * (2.55 + 0.55 * portal_active));
    }
    emit
}

/// Analytically renders one glowing spinning Golden-Cyan Energy Relic Orb + Orbital Halo Ring +
/// Subtle Vertical Light Beacon Beam along ray `(ro, rd)` up to `max_t` (zero extra raymarch steps!).
#[gpu::helper]
pub fn eval_relic_beam(
    ro: Vec3,
    rd: Vec3,
    max_t: f32,
    relic: Vec4,
    time: f32,
    underwater: f32,
) -> Vec3 {
    if relic.w > 0.5 {
        return Vec3::splat(0.0);
    }
    let bob: f32 = sin(time * 2.6 + relic.x * 0.45 + relic.z * 0.35) * 0.26;
    let rc: Vec3 = vec3(relic.x, relic.y + bob, relic.z);
    let mut glow: Vec3 = Vec3::splat(0.0);

    // 1. Incandescent spinning Golden-Cyan Relic Orb + tilted orbital halo ring.
    let tc: f32 = dot(rc - ro, rd);
    if tc > 0.15 && tc < max_t {
        let d_vec: Vec3 = (ro + rd * tc) - rc;
        let d_orb: f32 = length(d_vec);
        if d_orb < 4.5 {
            let core: f32 = exp(-d_orb * d_orb * 4.2);
            let aura: f32 = exp(-d_orb * 0.92) * 0.52;

            // Spinning tilted halo ring around the orb!
            let spin: f32 = time * 2.2 + relic.x * 0.3;
            let cs: f32 = cos(spin);
            let sn: f32 = sin(spin);
            let rx: f32 = d_vec.x * cs - d_vec.z * sn;
            let rz: f32 = d_vec.x * sn + d_vec.z * cs;
            let ry: f32 = d_vec.y * 0.866 - rz * 0.5;
            let r_plane: f32 = sqrt(rx * rx + (d_vec.y * 0.5 + rz * 0.866) * (d_vec.y * 0.5 + rz * 0.866) + 0.0001);
            let d_ring: f32 = sqrt((r_plane - 1.12) * (r_plane - 1.12) + ry * ry + 0.0001);
            let ring_glow: f32 = exp(-d_ring * d_ring * 24.0);

            let atten_s: f32 = exp(-tc * 0.004);
            let mut atten: Vec3 = Vec3::splat(atten_s);
            if underwater > 0.5 {
                atten = vec3(exp(-tc * 0.065), exp(-tc * 0.022), exp(-tc * 0.015));
            }
            glow += (vec3(3.4, 2.7, 1.35) * core
                + vec3(0.32, 2.15, 2.45) * (ring_glow * 1.65)
                + vec3(1.95, 1.35, 0.38) * aura)
                * atten;
        }
    }

    // 2. Subtle vertical beacon pillar rising from the relic so you can spot targets from anywhere!
    let ro2: Vec2 = vec2(ro.x, ro.z);
    let rd2: Vec2 = vec2(rd.x, rd.z);
    let rc2: Vec2 = vec2(rc.x, rc.z);
    let rd2_len2: f32 = dot(rd2, rd2);
    if rd2_len2 > 0.0004 {
        let t_beam: f32 = dot(rc2 - ro2, rd2) / rd2_len2;
        if t_beam > 0.4 && t_beam < max_t {
            let bp: Vec3 = ro + rd * t_beam;
            let xz_d: f32 = length(vec2(bp.x - rc.x, bp.z - rc.z));
            let dy: f32 = bp.y - rc.y;
            if xz_d < 1.8 && dy > -1.2 && dy < 24.0 {
                let v_env: f32 = smoothstep(-1.2, 0.6, dy) * (1.0 - smoothstep(4.0, 24.0, dy));
                let shimmer: f32 = 0.78 + 0.22 * sin(dy * 1.4 - time * 4.2);
                let pillar: f32 = exp(-xz_d * xz_d * 6.5) * v_env * shimmer * 0.34;
                let atten_bs: f32 = exp(-t_beam * 0.0045);
                let mut atten_b: Vec3 = Vec3::splat(atten_bs);
                if underwater > 0.5 {
                    atten_b = vec3(exp(-t_beam * 0.075), exp(-t_beam * 0.028), exp(-t_beam * 0.018));
                }
                let b_col: Vec3 = mix(vec3(0.28, 1.65, 1.85), vec3(1.95, 1.45, 0.45), smoothstep(0.0, 6.0, dy));
                glow += b_col * (pillar * 0.85) * atten_b;
            }
        }
    }

    glow
}

/// Volumetric underwater crepuscular sun shafts (god-rays) slicing diagonally down through the ocean,
/// driven directly by overhead symbolic `grad_ocean_wave_p` wave focusing!
#[gpu::helper]
pub fn eval_underwater_godrays(
    ro: Vec3,
    rd: Vec3,
    max_t: f32,
    sun_dir: Vec3,
    time: f32,
) -> Vec3 {
    let march_len: f32 = max_t.min(44.0);
    if march_len < 0.8 {
        return Vec3::splat(0.0);
    }
    let step_t: f32 = march_len / 14.0;
    let sun_fwd: f32 = 0.35 + 0.95 * pow(dot(rd, sun_dir).max(0.0), 2.2);
    let mut accum: Vec3 = Vec3::splat(0.0);
    let mut t: f32 = step_t * 0.5;
    for _i in 0u32..14u32 {
        let sp: Vec3 = ro + rd * t;
        let depth: f32 = (-sp.y).max(0.0);
        let proj: f32 = depth / sun_dir.y.max(0.28);
        let surf_xz: Vec2 = vec2(sp.x + sun_dir.x * proj, sp.z + sun_dir.z * proj);
        let gw: Vec3 = grad_ocean_wave_p(vec3(surf_xz.x, surf_xz.y, time));
        let slope: f32 = length(vec2(gw.x, gw.y));
        let shaft: f32 = pow((1.0 - slope * 1.45 + abs(gw.z) * 0.72).clamp(0.0, 1.0), 3.4);
        let atten: f32 = exp(-depth * 0.145) * exp(-t * 0.042);
        let shaft_col: Vec3 = mix(vec3(0.18, 0.82, 0.88), vec3(1.15, 0.98, 0.62), exp(-depth * 0.25));
        accum += shaft_col * (shaft * atten * step_t * 0.048 * sun_fwd);
        t += step_t;
    }
    accum
}

/// Fast procedural drifting sunlit underwater plankton motes & rising dive bubbles right after splash!
#[gpu::helper]
pub fn eval_underwater_particles(
    ro: Vec3,
    rd: Vec3,
    max_t: f32,
    time: f32,
    splash_age: f32,
) -> Vec3 {
    let bubble_boost: f32 = (1.0 - smoothstep(0.0, 2.8, splash_age)).clamp(0.0, 1.0);
    let mut glow: Vec3 = Vec3::splat(0.0);

    // 4 layered depth shells of drifting luminous plankton & rising dive bubbles.
    for layer in 0u32..4u32 {
        let d_shell: f32 = 1.8 + to_f32(layer) * 2.4;
        if d_shell >= max_t {
            break;
        }
        let sp: Vec3 = ro + rd * d_shell;
        let scale: f32 = 1.65 + to_f32(layer) * 0.45;
        let drift_y: f32 = time * (0.45 + bubble_boost * 2.6);
        let gp: Vec3 = vec3(
            sp.x * scale + sin(time * 0.6 + sp.y) * 0.3,
            sp.y * scale - drift_y,
            sp.z * scale + cos(time * 0.5 + sp.x) * 0.3,
        );
        let cell: Vec2 = vec2(floor(gp.x) + floor(gp.z) * 19.3, floor(gp.y) * 7.1 + to_f32(layer) * 13.7);
        let rnd: f32 = hash21(cell);
        let thresh: f32 = 0.84 - bubble_boost * 0.22;
        if rnd > thresh {
            let fx: f32 = fract(gp.x) - 0.5;
            let fy: f32 = fract(gp.y) - 0.5;
            let fz: f32 = fract(gp.z) - 0.5;
            let d2: f32 = fx * fx + fy * fy + fz * fz;
            let rad: f32 = if bubble_boost > 0.2 && rnd > 0.90 { 62.0 } else { 110.0 };
            let mote: f32 = exp(-d2 * rad) * exp(-d_shell * 0.14);
            let mote_c: Vec3 = if bubble_boost > 0.2 && rnd > 0.88 {
                vec3(0.85, 1.15, 1.25) * (1.2 + bubble_boost * 1.4)
            } else {
                mix(vec3(0.24, 0.95, 1.05), vec3(1.15, 0.98, 0.55), fract(rnd * 23.0)) * 0.72
            };
            glow += mote_c * mote;
        }
    }
    glow
}

/// Fast above-water sky + hovering Sanctuary + Gargantua Einstein Ring + alpenglow mountain trace
/// used when looking UP from underwater right through **Snell's Window**!
#[gpu::helper]
pub fn trace_snell_air(
    ro: Vec3,
    air_rd: Vec3,
    sun_dir: Vec3,
    time: f32,
    portal_active: f32,
) -> Vec3 {
    let center: Vec3 = vec3(0.0, 14.0, 0.0);
    let mut rd: Vec3 = air_rd;
    let mut p: Vec3 = ro + rd * 0.4;
    let mut dist: f32 = 0.4;
    let mut lens_glow: Vec3 = Vec3::splat(0.0);
    let mut col: Vec3 = Vec3::splat(0.0);
    let mut hit: u32 = 0u32;

    for _s in 0u32..22u32 {
        if dist > 140.0 {
            break;
        }
        let to_c: Vec3 = p - center;
        let sing_r: f32 = length(to_c);
        if sing_r < 1.8 {
            hit = 3u32;
            break;
        }
        let d_mono: f32 = if sing_r < 11.5 { monolith_sdf(p) } else { sing_r - 10.0 };
        if d_mono < 0.08 {
            hit = 2u32;
            break;
        }
        let h_t: f32 = terrain_height(vec2(p.x, p.z));
        let h_above: f32 = p.y - h_t;
        if h_above <= 0.0 && p.y > 0.4 {
            hit = 1u32;
            break;
        }
        let mut dt: f32 = (h_above.max(0.5) * 0.58).min(d_mono * 0.85);
        if sing_r < 22.0 {
            dt = dt.min(((sing_r - 1.6).max(0.15)) * 0.38);
            let acc: Vec3 = -grad_gravity_potential_p(p);
            rd = normalize(rd + acc * (dt * 0.148));
            if sing_r < 11.5 {
                lens_glow += eval_gargantua_step(to_c, sing_r, dt, time, portal_active);
            }
        }
        dt = dt.clamp(0.35, 8.5);
        p += rd * dt;
        dist += dt;
    }

    if hit == 0u32 {
        col = eval_sky(rd, sun_dir, time);
    } else if hit == 1u32 {
        let snow_r: f32 = smoothstep(13.0, 20.0, p.y);
        let peak_c: Vec3 = mix(vec3(0.14, 0.16, 0.22), vec3(1.05, 0.62, 0.36), snow_r);
        col = fog_apply(peak_c, dist, rd, sun_dir);
    } else if hit == 2u32 {
        let gm: Vec3 = grad_monolith_sdf_p(p);
        col = shade_monolith(p, gm, -rd, sun_dir, time, portal_active);
    } else {
        col = vec3(0.002, 0.004, 0.008);
    }
    col + lens_glow
}

/// Complete Subnautica-Caliber Underwater Raymarcher (returns `vec4(r, g, b, hit_dist)`):
/// - Looking UP: True **Snell's Window** (refracted sunset sky + rippling Gargantua Einstein Ring!)
///   and **Total Internal Reflection** (`> 48.6°` liquid-mercury seabed mirror!)
/// - Looking DOWN / AROUND: Deep sculpted coral-sand & volcanic reefs, blazing caustic networks,
///   glowing ancient sunken sanctuary ruins, hydrothermal vents, volumetric god-rays, plankton & dive bubbles!
#[gpu::helper]
pub fn trace_underwater(
    ro: Vec3,
    rd: Vec3,
    sun_dir: Vec3,
    splash: Vec4,
    env_t: Vec4,
) -> Vec4 {
    let time: f32 = env_t.x;
    let portal_active: f32 = env_t.y;

    let mut dist: f32 = 0.15;
    let mut p: Vec3 = ro + rd * dist;
    let mut prev_p: Vec3 = p;
    let mut hit_kind: u32 = 0u32;

    for _step in 0u32..62u32 {
        if dist > 92.0 {
            break;
        }
        let xz: Vec2 = vec2(p.x, p.z);
        let wy: f32 = ocean_wave(vec3(xz.x, xz.y, time)) + splash_wave_height(xz, splash);
        let under_surf: f32 = wy - p.y;

        // 1. Hit underside of animated ocean surface (Snell's Window / Total Internal Reflection!).
        if under_surf <= 0.0 {
            let mut lo: Vec3 = prev_p;
            let mut hi: Vec3 = p;
            for _b in 0u32..4u32 {
                let mid: Vec3 = (lo + hi) * 0.5;
                let mxz: Vec2 = vec2(mid.x, mid.z);
                let mw: f32 = ocean_wave(vec3(mxz.x, mxz.y, time)) + splash_wave_height(mxz, splash);
                if mw - mid.y > 0.0 {
                    lo = mid;
                } else {
                    hi = mid;
                }
            }
            p = (lo + hi) * 0.5;
            hit_kind = 2u32;
            break;
        }

        // 2. Hit sunken ancient bioluminescent sanctuary ruins on the deep caldera floor!
        let r_center: f32 = length(xz);
        let d_ruin: f32 = if r_center < 11.0 && p.y < -3.5 {
            sunken_ruins_sdf(p)
        } else {
            (r_center - 9.0).max(2.0)
        };
        if d_ruin < 0.03 {
            hit_kind = 3u32;
            break;
        }

        // 3. Hit sculpted underwater seabed terrain!
        let fh: f32 = terrain_height(xz);
        let above_bed: f32 = p.y - fh;
        if above_bed <= 0.0 {
            let mut lo: Vec3 = prev_p;
            let mut hi: Vec3 = p;
            for _b in 0u32..4u32 {
                let mid: Vec3 = (lo + hi) * 0.5;
                if mid.y - terrain_height(vec2(mid.x, mid.z)) > 0.0 {
                    lo = mid;
                } else {
                    hi = mid;
                }
            }
            p = (lo + hi) * 0.5;
            hit_kind = 1u32;
            break;
        }

        let mut dt: f32 = (above_bed * 0.52).min(d_ruin * 0.82);
        if rd.y > 0.015 {
            dt = dt.min((under_surf / rd.y).max(0.08));
        }
        dt = dt.clamp(0.08 + dist * 0.008, 3.2);
        prev_p = p;
        p += rd * dt;
        dist += dt;
    }

    let mut surf_col: Vec3 = vec3(0.006, 0.068, 0.145);
    if hit_kind == 1u32 {
        surf_col = shade_seabed(p, sun_dir, time);
    } else if hit_kind == 3u32 {
        surf_col = shade_sunken_ruins(p, -rd, sun_dir, time);
    } else if hit_kind == 2u32 {
        // Looking UP at the underside of the rolling ocean waves -> SNELL'S WINDOW + TIR!
        let xz: Vec2 = vec2(p.x, p.z);
        let gw: Vec3 = grad_ocean_wave_p(vec3(xz.x, xz.y, time));
        let sg: Vec3 = splash_wave_grad(xz, splash);
        let cap_x: f32 = 0.022 * cos(p.x * 3.1 + p.z * 2.4 + time * 4.8);
        let cap_z: f32 = 0.022 * sin(p.x * 2.6 - p.z * 3.5 + time * 5.1);
        let n_down: Vec3 = -normalize(vec3(-(gw.x + sg.x) + cap_x, 1.0, -(gw.y + sg.y) + cap_z));

        // Total Internal Reflection mirror of the glowing turquoise seabed & sunlit caustics!
        let tir_rd: Vec3 = normalize(reflect(rd, n_down));
        let mut tir_col: Vec3 = mix(vec3(0.012, 0.16, 0.28), vec3(0.04, 0.44, 0.54), (-tir_rd.y).clamp(0.0, 1.0));
        let mut rt: f32 = 0.6;
        for _k in 0u32..7u32 {
            let rp: Vec3 = p + tir_rd * rt;
            let rh: f32 = terrain_height(vec2(rp.x, rp.z));
            if rp.y <= rh {
                let b_col: Vec3 = shade_seabed(rp, sun_dir, time);
                let b_atten: Vec3 = vec3(exp(-rt * 0.14), exp(-rt * 0.055), exp(-rt * 0.035));
                tir_col = mix(tir_col, b_col * b_atten, 0.78);
                break;
            }
            rt += ((rp.y - rh) * 0.62).clamp(0.6, 3.2);
            if rt > 24.0 {
                break;
            }
        }
        // Subtle liquid-mercury crest highlights along the underside of waves!
        let foam_under: f32 = sg.z * 0.65;
        tir_col += vec3(0.28, 0.68, 0.78) * (pow(abs(gw.z), 1.4) * 0.35 + foam_under);

        // Snell's Law water -> air (`eta = 1.333`): inside 48.6° critical cone -> crystal window to sky & Gargantua!
        let refr: Vec3 = refract(rd, n_down, 1.333);
        if dot(refr, refr) > 0.001 {
            let air_rd: Vec3 = normalize(refr);
            let air_col: Vec3 = trace_snell_air(p, air_rd, sun_dir, time, portal_active);
            // Smooth Fresnel transition right along Snell's critical ring (`cos_crit = 0.661`)!
            let cos_i: f32 = (-dot(rd, n_down)).clamp(0.0, 1.0);
            let snell_edge: f32 = smoothstep(0.64, 0.84, cos_i);
            let fres_u: f32 = mix(0.96, 0.04, snell_edge);
            let sun_glint: Vec3 = ggx_spec(n_down, -rd, -sun_dir, 0.08, Vec3::splat(0.06)) * vec3(2.4, 1.5, 0.75);
            surf_col = mix(air_col * vec3(0.88, 0.98, 1.02) + sun_glint, tir_col, fres_u);
        } else {
            // Outside Snell's Window: pure Total Internal Reflection!
            surf_col = tir_col;
        }
    }

    // Depth-accurate underwater Beer-Lambert fog + volumetric crepuscular god-rays + drifting plankton/bubbles!
    let cam_depth: f32 = (-ro.y).max(0.0);
    let fog_tint: Vec3 = mix(
        vec3(0.024, 0.30, 0.39),
        vec3(0.006, 0.085, 0.175),
        smoothstep(0.5, 11.0, cam_depth),
    );
    let trans: Vec3 = vec3(
        exp(-dist * 0.082),
        exp(-dist * 0.032),
        exp(-dist * 0.020),
    );
    let mut col: Vec3 = surf_col * trans + fog_tint * (Vec3::splat(1.0) - trans);
    col += eval_underwater_godrays(ro, rd, dist, sun_dir, time);
    col += eval_underwater_particles(ro, rd, dist, time, splash.z);
    vec4(col.x, col.y, col.z, dist)
}

// =============================================================================
// 5. Tone Mapping, Color Space & Sleek Minimal In-Screen AAA Glass HUD
// =============================================================================

/// Extended-range ACES Filmic tone mapping preserving Apple XDR EDR specular headroom.
#[gpu::helper]
pub fn aces_hdr_tonemap(x: Vec3, peak: f32) -> Vec3 {
    let p: f32 = peak.max(1.0);
    let s: Vec3 = x * (1.0 / p);
    let a: f32 = 2.51;
    let b: f32 = 0.03;
    let c: f32 = 2.43;
    let d: f32 = 0.59;
    let e: f32 = 0.14;
    let num: Vec3 = s * (s * a + Vec3::splat(b));
    let den: Vec3 = s * (s * c + Vec3::splat(d)) + Vec3::splat(e);
    (num / den).clamp(Vec3::splat(0.0), Vec3::splat(1.0)) * p
}

/// Converts linear Rec.709/sRGB primaries into Extended Linear Display P3 for Apple XDR panels.
#[gpu::helper]
pub fn linear_srgb_to_p3(c: Vec3) -> Vec3 {
    vec3(
        c.x * 0.822462 + c.y * 0.177538,
        c.x * 0.033194 + c.y * 0.966806,
        c.x * 0.017083 + c.y * 0.072397 + c.z * 0.910520,
    )
}

/// Signed distance to an axis-aligned rounded box centered at origin (`half_b = (hw, hh)`, corner `r`).
#[gpu::helper]
pub fn sd_round_box(p: Vec2, half_b: Vec2, r: f32) -> f32 {
    let q: Vec2 = vec2(abs(p.x) - half_b.x + r, abs(p.y) - half_b.y + r);
    let q_pos: Vec2 = vec2(q.x.max(0.0), q.y.max(0.0));
    length(q_pos) + q.x.max(q.y).min(0.0) - r
}

/// Sleek minimal AAA Glass HUD composited directly in Pass 2 (zero font dependencies!):
/// 1. Center Reticle (glowing translucent ring -> bright molten gold when aimed near a relic!)
/// 2. Top-Center 8 Relic Pips (frosted glass -> blazing gold as collected)
/// 3. Top-Edge Compass Line & Glowing Cyan-Gold Caret pointing to nearest relic / Gargantua Portal
/// 4. Bottom-Left Cyan Oxygen Bar (pulses coral-red below 25%)
/// 5. Bottom-Right Gold Hydro-Boost Bar
#[gpu::helper]
pub fn overlay_hud(
    base_col: Vec3,
    px_wh: Vec4,
    hud_state: Vec4,
    compass: Vec4,
    meta: Vec4,
    collected_mask: u32,
) -> Vec3 {
    let px: f32 = px_wh.x;
    let py: f32 = px_wh.y;
    let w: f32 = px_wh.z;
    let h: f32 = px_wh.w;
    let oxygen: f32 = hud_state.x.clamp(0.0, 1.0);
    let boost: f32 = hud_state.y.clamp(0.0, 1.0);
    let time: f32 = meta.x;
    let portal_active: f32 = meta.y;
    let scale: f32 = (h / 900.0).clamp(0.85, 2.2);

    let mut col: Vec3 = base_col;

    // 1. Center Reticle (radius ~7px, shifts to bright molten gold when aligned within 30 deg of target!).
    let d_ret: f32 = length(vec2(px - w * 0.5, py - h * 0.5)) / scale;
    if d_ret < 18.0 {
        let ring: f32 = exp(-abs(d_ret - 7.0) * 1.35);
        let dot_c: f32 = exp(-d_ret * d_ret * 0.72);
        let aligned: f32 = compass.y.clamp(0.0, 1.0);
        let ret_col: Vec3 = mix(vec3(0.82, 0.96, 1.0), vec3(2.25, 1.62, 0.36), aligned);
        let alpha: f32 = ((ring * (0.42 + 0.45 * aligned) + dot_c * 0.55)).clamp(0.0, 0.92);
        col = mix(col, ret_col, alpha);
    }

    // 2. Top-Edge Compass Horizon Line & Glowing Caret pointing toward nearest uncollected relic / Portal!
    let comp_y: f32 = 22.0 * scale;
    let dy_comp: f32 = (py - comp_y) / scale;
    let dx_mid: f32 = (px - w * 0.5) / scale;
    if abs(dy_comp) < 12.0 && abs(dx_mid) < 165.0 {
        // Hairline translucent compass track.
        let line_a: f32 = exp(-abs(dy_comp) * 2.2) * (1.0 - smoothstep(125.0, 155.0, abs(dx_mid))) * 0.30;
        col = mix(col, vec3(0.70, 0.92, 1.0), line_a);

        // Glowing diamond caret mapped smoothly from signed angle (-1.15..+1.15 rad).
        let clamped_ang: f32 = (compass.x / 1.15).clamp(-1.0, 1.0);
        let caret_dx: f32 = dx_mid - clamped_ang * 138.0;
        let d_diamond: f32 = abs(caret_dx) + abs(dy_comp);
        let caret_fill: f32 = 1.0 - smoothstep(4.2, 5.4, d_diamond);
        let caret_halo: f32 = exp(-d_diamond * 0.36) * 0.55;
        let caret_col: Vec3 = mix(vec3(0.28, 1.65, 1.85), vec3(0.35, 2.25, 1.15), portal_active);
        let caret_core: Vec3 = mix(vec3(2.2, 1.65, 0.48), vec3(1.5, 2.5, 1.2), portal_active);
        col += caret_col * caret_halo;
        col = mix(col, caret_core, caret_fill * 0.95);
    }

    // 3. Top-Center 8 Sleek Relic Pips!
    let pips_y: f32 = 44.0 * scale;
    let dy_pips: f32 = (py - pips_y) / scale;
    if abs(dy_pips) < 14.0 && abs(dx_mid) < 140.0 {
        for i in 0u32..8u32 {
            let pip_x: f32 = (to_f32(i) - 3.5) * 28.0;
            let p_loc: Vec2 = vec2(dx_mid - pip_x, dy_pips);
            let d_pip: f32 = sd_round_box(p_loc, vec2(10.5, 3.2), 2.8);
            let collected: bool = ((collected_mask >> i) & 1u32) != 0u32;
            if d_pip < 6.0 {
                let inside: f32 = 1.0 - smoothstep(-0.6, 0.6, d_pip);
                let rim: f32 = exp(-abs(d_pip) * 1.9);
                if collected {
                    let gold: Vec3 = vec3(2.25, 1.48, 0.28);
                    col += gold * (exp(-d_pip.max(0.0) * 0.55) * 0.35);
                    col = mix(col, gold, inside * 0.95);
                } else {
                    col = mix(col, col * 0.35 + vec3(0.06, 0.14, 0.20), inside * 0.55);
                    col = mix(col, vec3(0.45, 0.78, 0.90), rim * 0.42);
                }
            }
        }
    }

    // 4. Bottom-Left Cyan Oxygen Bar & Bottom-Right Gold Hydro-Boost Bar!
    let bar_y: f32 = h - 42.0 * scale;
    let dy_bar: f32 = (py - bar_y) / scale;
    if abs(dy_bar) < 18.0 {
        let bar_hw: f32 = 96.0;
        let bar_hh: f32 = 5.8;

        // Bottom-left Oxygen bar (x centered at 136 * scale).
        let ox_cx: f32 = 136.0 * scale;
        let ox_loc: Vec2 = vec2((px - ox_cx) / scale, dy_bar);
        let d_ox: f32 = sd_round_box(ox_loc, vec2(bar_hw, bar_hh), 5.2);
        if d_ox < 8.0 {
            let inside: f32 = 1.0 - smoothstep(-0.7, 0.7, d_ox);
            let rim: f32 = exp(-abs(d_ox) * 1.7);
            let fill_u: f32 = ((ox_loc.x + bar_hw) / (bar_hw * 2.0)).clamp(0.0, 1.0);
            let filled: f32 = 1.0 - smoothstep(oxygen - 0.008, oxygen + 0.008, fill_u);
            let low_o2: f32 = 1.0 - smoothstep(0.18, 0.26, oxygen);
            let warn_pulse: f32 = 0.5 + 0.5 * sin(time * 12.0);
            let ox_col: Vec3 = mix(
                vec3(0.10, 1.38, 1.62),
                vec3(2.35, 0.28, 0.18) * (0.65 + 0.65 * warn_pulse),
                low_o2,
            );
            col = mix(col, col * 0.30 + vec3(0.03, 0.08, 0.12), inside * 0.65);
            col = mix(col, ox_col, inside * filled * 0.92);
            col += ox_col * (exp(-d_ox.max(0.0) * 0.45) * filled * 0.18);
            col = mix(col, vec3(0.65, 0.92, 1.0), rim * 0.45);
        }

        // Bottom-right Hydro-Boost bar (x centered at w - 136 * scale).
        let bs_cx: f32 = w - 136.0 * scale;
        let bs_loc: Vec2 = vec2((px - bs_cx) / scale, dy_bar);
        let d_bs: f32 = sd_round_box(bs_loc, vec2(bar_hw, bar_hh), 5.2);
        if d_bs < 8.0 {
            let inside: f32 = 1.0 - smoothstep(-0.7, 0.7, d_bs);
            let rim: f32 = exp(-abs(d_bs) * 1.7);
            // Fill right-to-left or left-to-right symmetrically outward from edge (left-to-right reads naturally!).
            let fill_u: f32 = ((bs_loc.x + bar_hw) / (bar_hw * 2.0)).clamp(0.0, 1.0);
            let filled: f32 = 1.0 - smoothstep(boost - 0.008, boost + 0.008, fill_u);
            let bs_col: Vec3 = vec3(2.05, 1.38, 0.26);
            col = mix(col, col * 0.30 + vec3(0.10, 0.07, 0.03), inside * 0.65);
            col = mix(col, bs_col, inside * filled * 0.92);
            col += bs_col * (exp(-d_bs.max(0.0) * 0.45) * filled * 0.18);
            col = mix(col, vec3(1.0, 0.88, 0.58), rim * 0.45);
        }
    }

    col
}

// =============================================================================
// 5b. CPU-Side Symbolic Gradient Wrappers (GPU side synthesized via emit_msl_symbolic_grad!)
// =============================================================================

fn cpu_gradient<T: Default>(
    field: &IrFn<'_>,
    param: &str,
    input: EvalVal,
    extract: impl FnOnce(EvalVal) -> Option<T>,
    warn: &Once,
) -> T {
    let name = field.name;
    match eval_symbolic_grad_fn(field, param, &[(param, input)]) {
        Ok(value) => match extract(value) {
            Some(grad) => return grad,
            None => warn.call_once(|| {
                let expected = std::any::type_name::<T>();
                eprintln!("{name} gradient expected {expected}, got {value:?}. Using zero.");
            }),
        },
        Err(e) => warn.call_once(|| {
            eprintln!("{name} gradient failed at {input:?}: {e}. Using zero.");
        }),
    }
    T::default()
}

fn grad_terrain_height_xz(xz: Vec2) -> Vec2 {
    static WARN: Once = Once::new();
    cpu_gradient(&terrain_height::IR, "xz", EvalVal::Vec2(xz), EvalVal::as_vec2, &WARN)
}

fn grad_ocean_wave_p(p: Vec3) -> Vec3 {
    static WARN: Once = Once::new();
    cpu_gradient(&ocean_wave::IR, "p", EvalVal::Vec3(p), EvalVal::as_vec3, &WARN)
}

fn grad_monolith_sdf_p(p: Vec3) -> Vec3 {
    static WARN: Once = Once::new();
    cpu_gradient(&monolith_sdf::IR, "p", EvalVal::Vec3(p), EvalVal::as_vec3, &WARN)
}

fn grad_gravity_potential_p(p: Vec3) -> Vec3 {
    static WARN: Once = Once::new();
    cpu_gradient(&gravity_potential::IR, "p", EvalVal::Vec3(p), EvalVal::as_vec3, &WARN)
}

// =============================================================================
// 6. Two-Pass Pipelined 120 Hz Compute Kernels (#[gpu::kernel(threads = (8, 8), ir)])
// =============================================================================

/// Pass 1: Dual-Regime 120 Hz World Raymarcher:
/// - **Underwater (`ro.y < water_h`)**: Full Subnautica underwater tracer (Snell's Window + TIR,
///   volumetric crepuscular god-rays, coral/basalt seabed + caustics, glowing sunken ruins, bubbles).
/// - **Above-Water**: Adaptive curved-geodesic raymarcher (Alpine peaks, 7-component rolling ocean
///   with SSS + refracted seabed + splash ripples, floating Sanctuary & Gargantua Einstein Ring).
/// - **Both Regimes**: All 8 live analytical Golden-Cyan Relic Orbs, Halo Rings & Light Beacons!
#[gpu::kernel(threads = (8, 8), ir)]
pub fn genesis_world_pass(
    t: Thread,
    root: &GenesisRoot,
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
    let portal_active: f32 = root.sun_dir.w;
    let center: Vec3 = root.sanctuary.xyz();
    let splash: Vec4 = root.splash;
    let env_t: Vec4 = vec4(time, portal_active, 0.0, 0.0);

    let ro: Vec3 = root.cam_pos.xyz();
    let mut rd: Vec3 = normalize(
        root.cam_fwd.xyz()
            + root.cam_right.xyz() * (ndc_x * aspect * fov_tan)
            + root.cam_up.xyz() * (ndc_y * fov_tan),
    );
    let init_rd: Vec3 = rd;

    // Detect underwater camera right against the exact animated ocean + live splash elevation!
    let cam_wy: f32 = ocean_wave(vec3(ro.x, ro.z, time)) + splash_wave_height(vec2(ro.x, ro.z), splash);
    let under_water: bool = ro.y < cam_wy;

    let mut col: Vec3 = Vec3::splat(0.0);
    let mut hit_dist: f32 = 195.0;

    if under_water {
        let uw: Vec4 = trace_underwater(ro, init_rd, sun_dir, splash, env_t);
        col = uw.xyz();
        hit_dist = uw.w;
    } else {
        let mut dist: f32 = 0.25;
        let mut p: Vec3 = ro + rd * dist;
        let mut prev_p: Vec3 = p;
        let mut prev_w: f32 =
            p.y - (ocean_wave(vec3(p.x, p.z, time)) + splash_wave_height(vec2(p.x, p.z), splash));
        let mut hit_kind: u32 = 0u32;
        let mut lens_glow: Vec3 = Vec3::splat(0.0);
        let mut god_ray: f32 = 0.0;
        let sun_align: f32 = pow(dot(init_rd, sun_dir).max(0.0), 6.0);

        for _step in 0u32..76u32 {
            if dist > 195.0 {
                break;
            }
            let to_c: Vec3 = p - center;
            let sing_r: f32 = length(to_c);

            if sing_r < 1.75 {
                hit_kind = 4u32;
                break;
            }

            let d_mono: f32 = if sing_r < 13.0 {
                monolith_sdf(p)
            } else {
                sing_r - 11.5
            };
            if d_mono < 0.025 {
                hit_kind = 3u32;
                break;
            }

            let xz: Vec2 = vec2(p.x, p.z);
            let h_t: f32 = terrain_height(xz);
            let h_above: f32 = p.y - h_t;

            // Check rolling ocean + live splash intersection when near sea level (`y < 1.85 m`)!
            let mut cur_w: f32 = p.y;
            if p.y < 1.85 {
                let wy: f32 = ocean_wave(vec3(xz.x, xz.y, time)) + splash_wave_height(xz, splash);
                cur_w = p.y - wy;
                if cur_w <= 0.0 && prev_w > 0.0 {
                    let frac_w: f32 = (prev_w / (prev_w - cur_w + 0.0001)).clamp(0.0, 1.0);
                    let wp: Vec3 = mix(prev_p, p, frac_w);
                    if wp.y > terrain_height(vec2(wp.x, wp.z)) {
                        p = wp;
                        hit_kind = 2u32;
                        break;
                    }
                }
            }

            // Terrain crossing with 5-step binary bisection for crisp cliff & peak silhouettes.
            if h_above <= 0.0 {
                let mut lo: Vec3 = prev_p;
                let mut hi: Vec3 = p;
                for _b in 0u32..5u32 {
                    let mid: Vec3 = (lo + hi) * 0.5;
                    if mid.y - terrain_height(vec2(mid.x, mid.z)) > 0.0 {
                        lo = mid;
                    } else {
                        hi = mid;
                    }
                }
                p = (lo + hi) * 0.5;
                hit_kind = 1u32;
                break;
            }

            let mut dt: f32 = (h_above * 0.46).min(d_mono * 0.82);
            if p.y > 1.85 && rd.y < -0.015 {
                dt = dt.min(((p.y - 1.35) / (-rd.y)).max(0.18));
            }
            if sing_r < 26.0 {
                dt = dt.min(((sing_r - 1.65).max(0.06)) * 0.28);
            }
            dt = dt.clamp(0.065 + dist * 0.006, 4.4);

            // Symbolic Geodesic Ray Bending (Hamilton's equation via exact grad_gravity_potential_p!)
            if sing_r < 26.0 {
                let acc: Vec3 = -grad_gravity_potential_p(p);
                rd = normalize(rd + acc * (dt * 0.148));
                if sing_r < 12.0 {
                    lens_glow += eval_gargantua_step(to_c, sing_r, dt, time, portal_active);
                }
            }

            if sun_align > 0.08 && dist < 110.0 && h_above > 0.6 {
                god_ray += dt * sun_align * exp(-dist * 0.022) * 0.0055;
            }

            prev_p = p;
            prev_w = cur_w;
            p += rd * dt;
            dist += dt;
        }

        hit_dist = dist;
        if hit_kind == 0u32 {
            col = eval_sky(rd, sun_dir, time);
        } else if hit_kind == 1u32 {
            let gh: Vec2 = grad_terrain_height_xz(vec2(p.x, p.z));
            let sh: f32 = terrain_shadow(p, sun_dir);
            col = shade_terrain(p, gh, -rd, sun_dir, time, sh);
            col = fog_apply(col, dist, rd, sun_dir);
        } else if hit_kind == 2u32 {
            let gw: Vec3 = grad_ocean_wave_p(vec3(p.x, p.z, time));
            col = shade_ocean(p, gw, rd, sun_dir, splash, env_t);
            col = fog_apply(col, dist, rd, sun_dir);
        } else if hit_kind == 3u32 {
            let gm: Vec3 = grad_monolith_sdf_p(p);
            col = shade_monolith(p, gm, -rd, sun_dir, time, portal_active);
            col = fog_apply(col, dist, rd, sun_dir);
        } else {
            // Event horizon core (shifts to luminous emerald-gold vortex once 8/8 relics unlock the Portal!).
            col = mix(vec3(0.001, 0.002, 0.005), vec3(0.22, 1.45, 0.92), portal_active);
        }
        col += vec3(1.45, 0.72, 0.30) * god_ray + lens_glow;
    }

    // Render all 8 live glowing spinning Golden-Cyan Energy Relics & vertical light beacons!
    let uw_flag: f32 = if under_water { 1.0 } else { 0.0 };
    for i in 0..8 {
        let rel: Vec4 = root.relics[i];
        col += eval_relic_beam(ro, init_rd, hit_dist, rel, time, uw_flag);
    }

    hdr_tex.store(uvec2(px, py), vec4(col.x, col.y, col.z, 1.0));
}

/// Pass 2: Dual-Radius + Anamorphic XDR HDR Bloom + Speed-Streak & Collect/O2 Visor FX +
/// Extended-Range ACES XDR Tone Mapping + Display P3 + Sleek Minimal AAA Glass HUD!
#[gpu::kernel(threads = (8, 8), ir)]
pub fn genesis_bloom_present_pass(
    t: Thread,
    root: &GenesisRoot,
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

    // Tight cross taps (+/- 2 px).
    let xl2: u32 = px.max(2u32) - 2u32;
    let xr2: u32 = px + (wm1 - px).min(2u32);
    let yu2: u32 = py.max(2u32) - 2u32;
    let yd2: u32 = py + (hm1 - py).min(2u32);
    let t_l: Vec3 = hdr_tex.load_texel(uvec2(xl2, py)).xyz();
    let t_r: Vec3 = hdr_tex.load_texel(uvec2(xr2, py)).xyz();
    let t_u: Vec3 = hdr_tex.load_texel(uvec2(px, yu2)).xyz();
    let t_d: Vec3 = hdr_tex.load_texel(uvec2(px, yd2)).xyz();

    // Wide diagonal taps (+/- 5 px).
    let xl5: u32 = px.max(5u32) - 5u32;
    let xr5: u32 = px + (wm1 - px).min(5u32);
    let yu5: u32 = py.max(5u32) - 5u32;
    let yd5: u32 = py + (hm1 - py).min(5u32);
    let d_ul: Vec3 = hdr_tex.load_texel(uvec2(xl5, yu5)).xyz();
    let d_ur: Vec3 = hdr_tex.load_texel(uvec2(xr5, yu5)).xyz();
    let d_dl: Vec3 = hdr_tex.load_texel(uvec2(xl5, yd5)).xyz();
    let d_dr: Vec3 = hdr_tex.load_texel(uvec2(xr5, yd5)).xyz();

    // Horizontal anamorphic cinema flare taps (+/- 10 px).
    let xl10: u32 = px.max(10u32) - 10u32;
    let xr10: u32 = px + (wm1 - px).min(10u32);
    let a_l: Vec3 = hdr_tex.load_texel(uvec2(xl10, py)).xyz();
    let a_r: Vec3 = hdr_tex.load_texel(uvec2(xr10, py)).xyz();

    let mut bloom: Vec3 = Vec3::splat(0.0);
    let th: f32 = 0.88;
    bloom += bloom_tap(t_l, th) * 0.14;
    bloom += bloom_tap(t_r, th) * 0.14;
    bloom += bloom_tap(t_u, th) * 0.14;
    bloom += bloom_tap(t_d, th) * 0.14;
    bloom += bloom_tap(d_ul, th) * 0.085;
    bloom += bloom_tap(d_ur, th) * 0.085;
    bloom += bloom_tap(d_dl, th) * 0.085;
    bloom += bloom_tap(d_dr, th) * 0.085;
    bloom += bloom_tap(a_l, 1.22) * 0.08;
    bloom += bloom_tap(a_r, 1.22) * 0.08;

    let mut hdr: Vec3 = c0 + bloom * 0.62;

    // Screen-space radial coordinates for cinema vignette, speed streaks, visor caustics & feedback!
    let px_f: f32 = to_f32(px);
    let py_f: f32 = to_f32(py);
    let w_f: f32 = to_f32(w);
    let h_f: f32 = to_f32(h);
    let vx: f32 = (px_f / w_f) * 2.0 - 1.0;
    let vy: f32 = (py_f / h_f) * 2.0 - 1.0;
    let r2: f32 = vx * vx * 0.65 + vy * vy;
    let edge: f32 = smoothstep(0.38, 1.38, r2);
    let time: f32 = root.cam_fwd.w;

    let oxygen: f32 = root.hud_state.x;
    let speed_norm: f32 = root.hud_state.z;
    let collect_flash: f32 = root.hud_state.w;
    let victory_flash: f32 = root.sanctuary.w;
    let underwater: f32 = root.compass.z;
    let visor_drip: f32 = root.compass.w;

    // 1. Subtle kinetic speed-streak edge glow when cliff-diving, hydro-boosting, or slingshotting!
    if speed_norm > 0.08 {
        let ang: f32 = atan2(vy, vx);
        let streak: f32 = pow((0.5 + 0.5 * sin(ang * 26.0 + time * 14.0)).max(0.0), 6.0);
        hdr += vec3(0.28, 0.85, 1.15) * (edge * streak * speed_norm * 0.24);
    }

    // 2. Subtle refractive underwater visor caustics + breach drip sheen!
    if underwater > 0.5 || visor_drip > 0.02 {
        let c_visor: f32 = sin(vx * 9.0 + time * 3.2) * cos(vy * 8.0 - time * 2.6);
        let shimmer: f32 = smoothstep(0.55, 0.98, c_visor) * edge;
        hdr += vec3(0.12, 0.72, 0.88) * (shimmer * (underwater * 0.14 + visor_drip * 0.34));
    }

    // 3. Low-oxygen pulsing deep-blue / amber warning vignette underwater!
    let low_o2: f32 = (1.0 - smoothstep(0.12, 0.34, oxygen)) * underwater;
    let o2_pulse: f32 = 0.55 + 0.45 * sin(time * 9.5);
    let vig: f32 = (1.0 - (0.15 + low_o2 * 0.38 * o2_pulse) * r2).clamp(0.45, 1.0);
    hdr *= vig;
    if low_o2 > 0.01 {
        hdr += vec3(0.85, 0.22, 0.08) * (edge * low_o2 * o2_pulse * 0.32);
    }

    // 4. Golden Relic Collect Flash & Emerald-Gold Lap Victory Flash!
    if collect_flash > 0.005 {
        hdr += vec3(1.85, 1.25, 0.28) * (edge * collect_flash * 0.72 + collect_flash * 0.12);
    }
    if victory_flash > 0.005 {
        hdr += vec3(0.45, 2.05, 1.15) * (edge * victory_flash * 0.85 + victory_flash * 0.22);
    }

    // Extended-Range ACES XDR HDR Tone Mapping + Sleek AAA Glass HUD overlay!
    let peak: f32 = root.cam_up.w.clamp(1.0, 4.0);
    let mut mapped: Vec3 = aces_hdr_tonemap(hdr * 1.12, peak);
    let px_wh: Vec4 = vec4(px_f, py_f, w_f, h_f);
    let meta: Vec4 = vec4(time, root.sun_dir.w, 0.0, 0.0);
    mapped = overlay_hud(mapped, px_wh, root.hud_state, root.compass, meta, root.dims.w);

    let p3: Vec3 = linear_srgb_to_p3(mapped).max(Vec3::splat(0.0));
    out_tex.store(uvec2(px, py), vec4(p3.x, p3.y, p3.z, 1.0));
}

/// Complete pure-Rust ShaderModule compiled to Metal 3.2 MSL via `gpu::emit::emit_msl`
/// (+ all 4 exact symbolic gradients injected right before the first helper!).
const GENESIS_SHADER_MODULE: ShaderModule<'static> = ShaderModule {
    structs: &[GenesisRoot::IR],
    helpers: &[
        terrain_height::IR,
        ocean_wave::IR,
        monolith_sdf::IR,
        gravity_potential::IR,
        splash_wave_height::IR,
        splash_wave_grad::IR,
        sunken_ruins_sdf::IR,
        sunken_ruins_normal::IR,
        luma_hdr::IR,
        bloom_tap::IR,
        hash21::IR,
        value_noise_2d::IR,
        cloud_fbm::IR,
        fresnel_schlick::IR,
        ggx_spec::IR,
        eval_clouds::IR,
        eval_sky::IR,
        fog_apply::IR,
        terrain_shadow::IR,
        eval_caustics::IR,
        shade_terrain::IR,
        shade_seabed::IR,
        shade_sunken_ruins::IR,
        shade_ocean::IR,
        shade_monolith::IR,
        eval_gargantua_step::IR,
        eval_relic_beam::IR,
        eval_underwater_godrays::IR,
        eval_underwater_particles::IR,
        trace_snell_air::IR,
        trace_underwater::IR,
        aces_hdr_tonemap::IR,
        linear_srgb_to_p3::IR,
        sd_round_box::IR,
        overlay_hud::IR,
    ],
    entries: &[
        IrEntry {
            desc: &genesis_world_pass::ENTRY,
            param_types: &[
                IrTy::Void,                  // t: Thread
                IrTy::Struct("GenesisRoot"), // root: &GenesisRoot
                IrTy::Void,                  // hdr_tex: &Texture2dWrite
            ],
            body: genesis_world_pass::IR_BODY,
        },
        IrEntry {
            desc: &genesis_bloom_present_pass::ENTRY,
            param_types: &[
                IrTy::Void,                  // t: Thread
                IrTy::Struct("GenesisRoot"), // root: &GenesisRoot
                IrTy::Void,                  // hdr_tex: &Texture2d
                IrTy::Void,                  // out_tex: &Texture2dWrite
            ],
            body: genesis_bloom_present_pass::IR_BODY,
        },
    ],
};

// =============================================================================
// 7. BLAZE ABYSS Gameplay Course, Cliff-Dive / Swim / Slingshot Physics & 120 Hz Loop
// =============================================================================

/// Spawns player perched on the sunlit cliffside diving ledge (~9-10 m directly above the sparkling
/// crystal-clear turquoise plunge pool, facing Relic 0, the ocean, Sanctuary & Gargantua Ring!).
fn initial_spawn() -> (Vec3, f32, f32) {
    let spawn_xz = vec2(0.0, 32.0);
    let ground_y = terrain_height(spawn_xz);
    let eye = vec3(spawn_xz.x, ground_y + 2.0, spawn_xz.y);
    let target = vec3(0.0, 6.2, 0.0);
    let to_t = normalize(target - eye);
    let yaw = to_t.x.atan2(-to_t.z);
    let pitch = to_t.y.clamp(-0.98, 0.98).asin();
    (eye, yaw, pitch)
}

/// Builds the 8 thrilling Golden-Cyan Relic positions (rotates gently around the caldera on Lap 2+):
/// - 2 Cliff-Dive & Sea-Skim Relics
/// - 4 Deep-Sea Abyssal Reef & Sunken Sanctuary Relics
/// - 2 Sky-Sanctuary & Gargantua Slingshot Relics
fn build_relic_course(lap: u32) -> [Vec4; 8] {
    let angle = to_f32(lap) * 0.48;
    let (sa, ca) = angle.sin_cos();
    let rot_xz = |x: f32, z: f32| -> Vec2 { vec2(x * ca - z * sa, x * sa + z * ca) };
    let safe_underwater = |x: f32, z: f32, desired_y: f32| -> Vec4 {
        let p2 = rot_xz(x, z);
        let floor_y = terrain_height(p2);
        let y = desired_y.max(floor_y + 2.2).min(-2.4);
        vec4(p2.x, y, p2.y, 0.0)
    };
    let safe_air = |x: f32, z: f32, y: f32| -> Vec4 {
        let p2 = rot_xz(x, z);
        let floor_y = terrain_height(p2).max(0.0);
        vec4(p2.x, y.max(floor_y + 2.2), p2.y, 0.0)
    };

    // Relic 0 stays right off the cliff diving lip on Lap 0 so W + Space plunges straight through it!
    let r0 = if lap == 0 {
        vec4(0.0, 4.4, 23.6, 0.0)
    } else {
        safe_air(0.0, 22.0, 4.4)
    };

    [
        r0,                                     // 0: Cliff-Dive Plunge Gate!
        safe_air(-12.5, 12.5, 2.0),             // 1: Sea-Skim Wave Runner!
        safe_underwater(-10.8, -2.5, -6.2),     // 2: Deep Coral Canyon Reef!
        vec4(0.0, -7.0, 0.0, 0.0),              // 3: Sunken Bioluminescent Sanctuary Heart!
        safe_underwater(11.5, 6.5, -5.8),       // 4: Eastern Hydrothermal Reef!
        safe_underwater(6.8, -12.5, -6.6),      // 5: Northern Abyssal God-Ray Trench!
        safe_air(12.2, -3.5, 7.2),              // 6: Dolphin-Breach Sky Ring!
        safe_air(-6.8, -4.5, 13.8),             // 7: Gargantua Slingshot Crown!
    ]
}

fn format_mm_ss(secs: f32) -> String {
    let tenths = numeric::u64_from_f64(f64::from((secs.max(0.0) * 10.0).round()));
    format!("{:02}:{:02}.{}", tenths / 600, tenths / 10 % 60, tenths % 10)
}

fn alloc_hdr_texture(metal: &MetalDevice, w: u32, h: u32) -> Result<MetalTexture2d, String> {
    metal
        .new_texture_2d(w, h, MetalTexFormat::Rgba16Float)
        .map_err(|e| format!("hdr_tex alloc ({w}x{h}) failed: {e}"))
}

fn run() -> Result<(), String> {
    let mut smoke_frames: u64 = 0;
    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        if arg != "--smoke-frames" {
            return Err(format!("unknown argument '{arg}' (expected --smoke-frames N)"));
        }
        let v = args.next().ok_or("missing value for --smoke-frames")?;
        smoke_frames = v.parse::<u64>().map_err(|e| format!("invalid --smoke-frames {v}: {e}"))?;
        if smoke_frames == 0 {
            return Err("--smoke-frames must be positive".to_owned());
        }
    }

    let metal = MetalDevice::system_default().map_err(|e| format!("Metal init failed: {e}"))?;
    let gpu_name = metal.info().name.as_str().to_owned();

    // 1. Emit pure-Rust Shader IR -> Metal 3.2 MSL + synthesize ALL 4 exact symbolic gradients!
    let mut msl_src = String::with_capacity(64 * 1024);
    emit_msl(&GENESIS_SHADER_MODULE, &mut msl_src)
        .map_err(|e| format!("Rust -> MSL emission failed: {e}"))?;

    let mut diff_msl = String::with_capacity(16 * 1024);
    emit_msl_symbolic_grad(&terrain_height::IR, "xz", &mut diff_msl)
        .map_err(|e| format!("emit_msl_symbolic_grad(terrain_height) failed: {e}"))?;
    diff_msl.push('\n');
    emit_msl_symbolic_grad(&ocean_wave::IR, "p", &mut diff_msl)
        .map_err(|e| format!("emit_msl_symbolic_grad(ocean_wave) failed: {e}"))?;
    diff_msl.push('\n');
    emit_msl_symbolic_grad(&monolith_sdf::IR, "p", &mut diff_msl)
        .map_err(|e| format!("emit_msl_symbolic_grad(monolith_sdf) failed: {e}"))?;
    diff_msl.push('\n');
    emit_msl_symbolic_grad(&gravity_potential::IR, "p", &mut diff_msl)
        .map_err(|e| format!("emit_msl_symbolic_grad(gravity_potential) failed: {e}"))?;
    diff_msl.push('\n');

    // Inject symbolic gradients right before the first helper so ALL helpers & kernels can call them!
    let insert_at = msl_src
        .find("float terrain_height(")
        .ok_or_else(|| "emitted MSL missing terrain_height helper marker".to_owned())?;
    msl_src.insert_str(insert_at, &diff_msl);
    let msl_bytes = msl_src.len();
    let diff_bytes = diff_msl.len();

    let kernel_world = metal
        .compile_msl_with_version(
            &msl_src,
            genesis_world_pass::ENTRY.name,
            MetalLanguageVersion::V3_2,
        )
        .map_err(|e| {
            format!("Metal 3.2 genesis_world_pass compile failed: {e}\n--- emitted MSL ---\n{msl_src}")
        })?;
    let kernel_present = metal
        .compile_msl_with_version(
            &msl_src,
            genesis_bloom_present_pass::ENTRY.name,
            MetalLanguageVersion::V3_2,
        )
        .map_err(|e| format!("Metal 3.2 genesis_bloom_present_pass compile failed: {e}"))?;

    // 2. Allocate triple-buffered zero-bubble uniform ring (`[MetalBuf<GenesisRoot>; 3]`).
    let mut root_ring: [MetalBuf<GenesisRoot>; FRAME_RING_LEN] = [
        metal.new_typed_buffer(1).map_err(|e| format!("root_ring[0] alloc failed: {e}"))?,
        metal.new_typed_buffer(1).map_err(|e| format!("root_ring[1] alloc failed: {e}"))?,
        metal.new_typed_buffer(1).map_err(|e| format!("root_ring[2] alloc failed: {e}"))?,
    ];

    // 3. Open crisp 1440x900 live 120 Hz ProMotion XDR HDR macOS NSWindow!
    let mut window = LiveMetalWindow::open_hdr(&metal, "BLAZE ABYSS", 1440, 900)
        .map_err(|e| format!("LiveMetalWindow::open_hdr failed: {e}"))?;
    if smoke_frames == 0 {
        window.enable_fps_mouse_capture();
    }

    let mut tex_w = window.width_px().max(1);
    let mut tex_h = window.height_px().max(1);
    let mut hdr_tex = alloc_hdr_texture(&metal, tex_w, tex_h)?;

    let init_edr = window.max_edr_headroom();
    println!(
        "BLAZE ABYSS opened on {gpu_name} | {msl_bytes}B Metal 3.2 MSL \
         ({diff_bytes}B synthesized via gpu::diff across 4 exact analytic fields) | \
         EDR {init_edr:.2}x | Mouse=360° look, WASD/Arrows=run/carve/swim, Space=jump/breach, \
         Shift=Hydro-Boost, Tab=cursor lock, R=restart, Esc/Q=quit"
    );

    let (mut cam_pos, mut cam_yaw, mut cam_pitch) = initial_spawn();
    let mut cam_vel = Vec3::splat(0.0);
    let mut cam_roll = 0.0_f32;
    let mut fov_tan = 0.56_f32;

    let mut sim_time = 0.0_f32;
    let mut run_time = 0.0_f32;
    let mut best_time: Option<f32> = None;
    let mut lap: u32 = 0;
    let mut relics = build_relic_course(0);
    let mut collected_count: u32 = 0;
    let mut collected_mask: u32 = 0;
    let mut score: u32 = 0;
    let mut combo: u32 = 0;
    let mut combo_timer = 0.0_f32;

    let mut oxygen = 1.0_f32;
    let mut boost_energy = 1.0_f32;
    let mut collect_flash = 0.0_f32;
    let mut victory_flash = 0.0_f32;
    let mut visor_drip = 0.0_f32;
    let mut splash = vec4(0.0, 0.0, 9.0, 0.0);
    let mut was_underwater = false;

    let mut frame_idx: u32 = 0;
    let mut total_frames: u64 = 0;
    let mut last_tick = Instant::now();
    let mut hud_timer = Instant::now();
    let mut hud_frames: u32 = 0;

    let sun_v = normalize(vec3(-0.30, 0.175, -0.938));
    let gargantua_center = vec3(0.0, 14.0, 0.0);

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

        // Instant zero-drag 360° FPS mouse-look (falls back to drag deltas if cursor is unlocked).
        let look_x = if input.look_dx != 0.0 { input.look_dx } else { input.drag_dx };
        let look_y = if input.look_dy != 0.0 { input.look_dy } else { input.drag_dy };
        let mut turn_rate = 0.0_f32;
        if look_x != 0.0 || look_y != 0.0 {
            let dyaw = look_x * 0.0028;
            cam_yaw += dyaw;
            cam_pitch = (cam_pitch - look_y * 0.0026).clamp(-1.42, 1.42);
            turn_rate = dyaw / dt.max(0.004);
        }

        // Instant Run Restart (`R`).
        if input.reset_camera {
            let (p0, y0, pt0) = initial_spawn();
            cam_pos = p0;
            cam_yaw = y0;
            cam_pitch = pt0;
            cam_vel = Vec3::splat(0.0);
            cam_roll = 0.0;
            fov_tan = 0.56;
            run_time = 0.0;
            lap = 0;
            relics = build_relic_course(0);
            collected_count = 0;
            collected_mask = 0;
            score = 0;
            combo = 0;
            combo_timer = 0.0;
            oxygen = 1.0;
            boost_energy = 1.0;
            collect_flash = 0.0;
            victory_flash = 0.0;
            visor_drip = 0.0;
            splash = vec4(0.0, 0.0, 9.0, 0.0);
            was_underwater = false;
        }

        sim_time += dt;
        run_time += dt;
        if splash.w > 0.001 {
            splash.z += dt;
            if splash.z > 5.6 {
                splash.w = 0.0;
            }
        }
        collect_flash = (collect_flash - dt * 2.25).max(0.0);
        victory_flash = (victory_flash - dt * 1.15).max(0.0);
        visor_drip = (visor_drip - dt * 0.72).max(0.0);
        if combo_timer > 0.0 {
            combo_timer = (combo_timer - dt).max(0.0);
            if combo_timer <= 0.0 {
                combo = 0;
            }
        }

        // Build horizontal & 3D look basis.
        let (sy, cy) = cam_yaw.sin_cos();
        let (sp, cp) = cam_pitch.sin_cos();
        let fwd = normalize(vec3(sy * cp, sp, -cy * cp));
        let flat_fwd = vec3(sy, 0.0, -cy);
        let flat_right = vec3(cy, 0.0, sy);

        let move_f = (if input.move_fwd { 1.0_f32 } else { 0.0 })
            - (if input.move_back { 1.0_f32 } else { 0.0 });
        let move_r = (if input.move_right { 1.0_f32 } else { 0.0 })
            - (if input.move_left { 1.0_f32 } else { 0.0 });
        let wish_len = (move_f * move_f + move_r * move_r).sqrt().max(1.0);
        let mf = move_f / wish_len;
        let mr = move_r / wish_len;

        // Exact CPU symbolic terrain height, slope gradient & animated ocean surface!
        let cur_xz = vec2(cam_pos.x, cam_pos.z);
        let ground_h = terrain_height(cur_xz);
        let grad_h = grad_terrain_height_xz(cur_xz);
        let slope_mag = length(grad_h);
        let water_h = ocean_wave(vec3(cam_pos.x, cam_pos.z, sim_time))
            + splash_wave_height(cur_xz, splash);
        let is_underwater = cam_pos.y < water_h;

        // Water Surface Crossing: Plunge In (cliff-dive splash!) OR Dolphin Breach Out!
        if is_underwater && !was_underwater {
            let impact = (-cam_vel.y).max(0.0);
            let strength = (0.45 + impact * 0.095).clamp(0.45, 1.85);
            splash = vec4(cam_pos.x, cam_pos.z, 0.0, strength);
            if cam_vel.y < -2.0 {
                cam_vel = vec3(cam_vel.x * 0.68, cam_vel.y * 0.44, cam_vel.z * 0.68);
            }
        } else if !is_underwater && was_underwater {
            let breach = cam_vel.y.max(0.0);
            let strength = (0.42 + breach * 0.085).clamp(0.42, 1.65);
            splash = vec4(cam_pos.x, cam_pos.z, 0.0, strength);
            visor_drip = 1.0;
            if cam_vel.y > 4.2 {
                // Exhilarating dolphin-breach launch pop out of the waves!
                cam_vel.y += 4.6;
            }
        }
        was_underwater = is_underwater;

        // Hydro-Boost energy management (drains 0.38/s when Shift held; recharges 2.5x faster downhill!).
        let boosting = input.boost_held && boost_energy > 0.015;
        if boosting {
            boost_energy = (boost_energy - 0.38 * dt).max(0.0);
        } else {
            let downhill_bonus = if !is_underwater
                && cam_pos.y <= ground_h + 2.35
                && slope_mag > 0.50
                && length(cam_vel) > 4.5
            {
                2.5
            } else {
                1.0
            };
            boost_energy = (boost_energy + 0.22 * downhill_bonus * dt).min(1.0);
        }

        // Core Movement Physics: 3D Underwater Swimming vs Cliff-Dive / Alpine Slope-Carving / Glider Jet!
        const EYE_H: f32 = 2.0;
        if is_underwater {
            // Oxygen drains (~15 s breath); emergency buoyant updraft rockets you up if empty!
            oxygen = (oxygen - 0.065 * dt).max(0.0);
            if oxygen <= 0.001 {
                cam_vel.y = cam_vel.y.max(16.0);
            }

            // Full 3D Underwater Swimming: W/S swims directly along your 3D look ray!
            let swim_thrust = if boosting { 48.0 } else { 23.0 };
            let swim_wish = fwd * mf + flat_right * mr;
            cam_vel += swim_wish * (swim_thrust * dt);

            // Space surges straight upward to dolphin-breach out of the ocean!
            if input.move_up {
                let breach_up = if boosting { 38.0 } else { 20.5 };
                cam_vel.y += breach_up * dt;
            }

            // Gentle natural buoyancy near the wave surface so you bob smoothly on the exact swells!
            let sub_depth = water_h - cam_pos.y;
            if sub_depth < 1.35 && move_f.abs() < 0.01 && !input.move_up {
                cam_vel.y += (1.35 - sub_depth) * 4.8 * dt;
            }

            // Hydrodynamic water drag & speed cap.
            let water_drag = if boosting { 1.35 } else { 2.35 };
            cam_vel *= (-dt * water_drag).exp();
            let spd = length(cam_vel);
            let max_swim = if boosting { 26.0 } else { 13.5 };
            if spd > max_swim {
                cam_vel *= max_swim / spd;
            }
        } else {
            // Above water: rapid oxygen recovery!
            oxygen = (oxygen + 0.80 * dt).min(1.0);

            let surf_n = normalize(vec3(-grad_h.x, 1.0, -grad_h.y));
            let grounded = cam_pos.y <= ground_h + EYE_H + 0.24 && cam_vel.y <= 1.5;

            if grounded {
                // Exact symbolic tangent-plane downhill carving & crisp FPS cliff running!
                let gravity = vec3(0.0, -22.0, 0.0);
                let g_tan = gravity - surf_n * dot(gravity, surf_n);
                cam_vel += g_tan * (dt * 0.85);

                let wish = flat_fwd * mf + flat_right * mr;
                let wish_tan = wish - surf_n * dot(wish, surf_n);
                let thrust = if boosting { 54.0 } else { 28.0 };
                cam_vel += wish_tan * (thrust * dt);

                cam_vel -= surf_n * dot(cam_vel, surf_n);
                let drag = if boosting { 0.52 } else if slope_mag > 0.45 { 0.85 } else { 2.6 };
                cam_vel *= (-dt * drag).exp();

                let spd = length(cam_vel);
                if spd > 42.0 {
                    cam_vel *= 42.0 / spd;
                }

                // Strong cliff-jump impulse (bigger launch when leaping off steep downhill slopes!)
                if input.jump_pressed {
                    let slope_boost = (slope_mag * 5.2).min(5.5);
                    cam_vel += surf_n * 4.5 + vec3(0.0, 12.2 + slope_boost, 0.0) + flat_fwd * 3.8;
                }
            } else {
                // Cinematic ballistic cliff-dive arc + Hydro-Boost Glider Jet!
                cam_vel.y -= 20.5 * dt;
                cam_vel += (flat_fwd * mf + flat_right * mr) * (12.5 * dt);
                if boosting {
                    cam_vel += (fwd * 32.0 + vec3(0.0, 13.5, 0.0)) * dt;
                    let spd = length(cam_vel);
                    if spd > 38.0 {
                        cam_vel *= 38.0 / spd;
                    }
                }
                cam_vel *= (-dt * 0.18).exp();
            }
        }

        // Genuine Symbolic Gravitational Slingshot Pull near the Gargantua Einstein Ring!
        let to_g = cam_pos - gargantua_center;
        let g_dist = length(to_g);
        if g_dist < 13.5 && g_dist > 2.2 {
            let acc_g = -grad_gravity_potential_p(cam_pos);
            let radial = to_g / g_dist;
            let tang = normalize(cross(vec3(0.0, 1.0, 0.0), radial) + vec3(0.001, 0.0, 0.0));
            let pull_env = smoothstep(13.5, 4.5, g_dist);
            // Smooth orbital slingshot: pulls inward + whips you tangentially at blazing speed!
            cam_vel += (acc_g * 5.2 + tang * (16.5 * pull_env)) * dt;
        }

        cam_pos += cam_vel * dt;

        // Soft seabed / cliff terrain collision cushion (never clips through ground or ocean floor!).
        let new_xz = vec2(cam_pos.x, cam_pos.z);
        let new_ground = terrain_height(new_xz);
        let min_clear = if is_underwater { 1.15 } else { EYE_H };
        if cam_pos.y < new_ground + min_clear {
            cam_pos.y = new_ground + min_clear;
            let ng = grad_terrain_height_xz(new_xz);
            let nn = normalize(vec3(-ng.x, 1.0, -ng.y));
            let vn = dot(cam_vel, nn);
            if vn < 0.0 {
                cam_vel -= nn * vn;
            }
        }

        // Relic Collection Check (distance < 2.65 m)!
        for (i, relic) in relics.iter_mut().enumerate() {
            if relic.w < 0.5 {
                let d_rel = length(cam_pos - relic.xyz());
                if d_rel < 2.65 {
                    relic.w = 1.0;
                    collected_count += 1;
                    collected_mask |= 1u32 << i;
                    combo = if combo_timer > 0.0 { combo.saturating_add(1) } else { 1 };
                    combo_timer = 8.0;
                    score = score.saturating_add(combo.saturating_mul(100));
                    oxygen = (oxygen + 0.45).min(1.0);
                    boost_energy = (boost_energy + 0.60).min(1.0);
                    collect_flash = 1.0;
                    // Instant exhilarating forward velocity surge!
                    cam_vel += fwd * 7.5;
                    if (cam_pos.y - water_h).abs() < 3.5 {
                        splash = vec4(cam_pos.x, cam_pos.z, 0.0, 1.35);
                    }
                }
            }
        }

        // Gargantua Portal Finale: once 8/8 relics collected, fly/dive through the center (r < 4.8 m)!
        let portal_active = collected_count >= 8;
        if portal_active && length(cam_pos - gargantua_center) < 4.8 {
            let completed_time = run_time;
            best_time = Some(match best_time {
                Some(prev) => prev.min(completed_time),
                None => completed_time,
            });
            score = score.saturating_add(1000);
            victory_flash = 1.0;
            lap = lap.saturating_add(1);
            run_time = 0.0;
            relics = build_relic_course(lap);
            collected_count = 0;
            collected_mask = 0;
            oxygen = 1.0;
            boost_energy = 1.0;
            cam_vel += fwd * 14.0;
        }

        // Compute Nearest Target Compass Angle & 30-deg Reticle Alignment!
        let mut target_pos = gargantua_center;
        if !portal_active {
            let mut best_d2 = f32::MAX;
            for r in relics {
                if r.w < 0.5 {
                    let diff = r.xyz() - cam_pos;
                    let d2 = dot(diff, diff);
                    if d2 < best_d2 {
                        best_d2 = d2;
                        target_pos = r.xyz();
                    }
                }
            }
        }
        let to_target = target_pos - cam_pos;
        let to_target_dir = normalize(to_target + vec3(0.0, 0.0001, 0.0));
        let fwd_dot = dot(flat_fwd, vec3(to_target.x, 0.0, to_target.z));
        let right_dot = dot(flat_right, vec3(to_target.x, 0.0, to_target.z));
        let target_angle = right_dot.atan2(fwd_dot);
        let target_aligned = smoothstep(0.84, 0.94, dot(fwd, to_target_dir));

        // Dynamic Speed FOV (56 deg -> 73 deg) + subtle kinetic banking roll!
        let cur_speed = length(cam_vel);
        let speed_norm = ((cur_speed - 8.0) / 26.0).clamp(0.0, 1.0);
        let target_fov = mix(0.54, 0.74, speed_norm);
        fov_tan += (target_fov - fov_tan) * (dt * 6.5).min(1.0);

        let lat_speed = dot(cam_vel, flat_right);
        let target_roll = (-lat_speed * 0.0065 - turn_rate * 0.022).clamp(-0.15, 0.15);
        cam_roll += (target_roll - cam_roll) * (dt * 7.5).min(1.0);

        let base_right = normalize(cross(fwd, vec3(0.0, 1.0, 0.0)));
        let base_up = normalize(cross(base_right, fwd));
        let (sr, cr) = cam_roll.sin_cos();
        let right = normalize(base_right * cr + base_up * sr);
        let up = normalize(base_up * cr - base_right * sr);

        let w = input.drawable_width.max(1);
        let h = input.drawable_height.max(1);
        if w != tex_w || h != tex_h {
            hdr_tex = alloc_hdr_texture(&metal, w, h)?;
            tex_w = w;
            tex_h = h;
        }

        let slot = window.ring_slot();
        let edr_headroom = window.max_edr_headroom();
        let aspect = to_f32(w) / to_f32(h);

        let root_buf = root_ring
            .get_mut(slot)
            .ok_or_else(|| format!("invalid root ring slot {slot}"))?;
        let root = root_buf
            .try_as_mut_slice()
            .map_err(|e| format!("root_ring[{slot}] mapping failed: {e}"))?
            .first_mut()
            .ok_or_else(|| format!("root_ring[{slot}] is empty"))?;
        *root = GenesisRoot {
            cam_pos: vec4(cam_pos.x, cam_pos.y, cam_pos.z, fov_tan),
            cam_right: vec4(right.x, right.y, right.z, aspect),
            cam_up: vec4(up.x, up.y, up.z, edr_headroom),
            cam_fwd: vec4(fwd.x, fwd.y, fwd.z, sim_time),
            dims: uvec4(w, h, frame_idx, collected_mask),
            sun_dir: vec4(sun_v.x, sun_v.y, sun_v.z, if portal_active { 1.0 } else { 0.0 }),
            sanctuary: vec4(gargantua_center.x, gargantua_center.y, gargantua_center.z, victory_flash),
            splash,
            hud_state: vec4(oxygen, boost_energy, speed_norm, collect_flash),
            compass: vec4(
                target_angle,
                target_aligned,
                if is_underwater { 1.0 } else { 0.0 },
                visor_drip,
            ),
            relics,
        };

        let tg = [
            usize::try_from(w.div_ceil(8)).map_err(|e| format!("threadgroup width: {e}"))?,
            usize::try_from(h.div_ceil(8)).map_err(|e| format!("threadgroup height: {e}"))?,
            1,
        ];
        let p1_bufs = [(genesis_world_pass::typed::root.index(), root_buf.raw_buffer_ref())];
        let p1_write_tex = [(genesis_world_pass::typed::hdr_tex.index(), &hdr_tex)];

        let p2_bufs =
            [(genesis_bloom_present_pass::typed::root.index(), root_buf.raw_buffer_ref())];
        let p2_read_tex = [(genesis_bloom_present_pass::typed::hdr_tex.index(), &hdr_tex)];

        let passes = [
            RtComputePass {
                kernel: &kernel_world,
                buffers: &p1_bufs,
                read_textures: &[],
                write_textures: &p1_write_tex,
                bind_drawable_slot: None,
                tlas: None,
                threadgroups: tg,
                threads_per_tg: [8, 8, 1],
            },
            RtComputePass {
                kernel: &kernel_present,
                buffers: &p2_bufs,
                read_textures: &p2_read_tex,
                write_textures: &[],
                bind_drawable_slot: Some(genesis_bloom_present_pass::typed::out_tex.index()),
                tlas: None,
                threadgroups: tg,
                threads_per_tg: [8, 8, 1],
            },
        ];

        let timing = window
            .present_rt_passes(&metal, &passes, &[], None)
            .map_err(|e| format!("present_rt_passes failed: {e}"))?;

        if timing.presented {
            frame_idx = frame_idx.wrapping_add(1);
            hud_frames += 1;
            total_frames += 1;
        }

        let hud_dt = hud_timer.elapsed().as_secs_f64();
        if hud_dt >= 0.25 && hud_frames > 0 {
            let fps = f64::from(hud_frames) / hud_dt;
            let time_str = format_mm_ss(run_time);
            let combo_str = if combo > 1 { format!(" | Combo x{combo}") } else { String::new() };
            let portal_str = if portal_active { " | ENTER GARGANTUA PORTAL!" } else { "" };
            let best_str = match best_time {
                Some(b) => format!(" | Best {}", format_mm_ss(b)),
                None => String::new(),
            };
            let lock_str = if !input.cursor_locked && smoke_frames == 0 {
                " | Click/Tab=lock mouse"
            } else {
                ""
            };
            let title = format!(
                "BLAZE ABYSS | {collected_count}/8 Relics{portal_str}{combo_str} | \
                 Score {score} | {time_str}{best_str} | {fps:.0} FPS{lock_str}"
            );
            window.set_title(&title);
            if smoke_frames > 0 {
                println!("{title}");
            }
            hud_timer = Instant::now();
            hud_frames = 0;
        }

        if smoke_frames > 0 && total_frames >= smoke_frames {
            println!("BLAZE ABYSS smoke test complete ({total_frames} live 2-pass XDR HDR frames rendered).");
            break;
        }
    }

    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("genesis_120hz error: {err}");
            ExitCode::FAILURE
        }
    }
}
