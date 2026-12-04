//! **Blaze Genesis** — Live 120 Hz ProMotion XDR HDR Symbolically-Differentiated Living Alpine World
//! (**100% Pure Rust** — zero handwritten MSL strings, zero finite-difference normals!).
//!
//! Four pure-Rust `#[gpu::helper]` scalar fields are written ONCE and symbolically differentiated
//! for Metal 3.2 at startup via `gpu::diff::emit_msl_symbolic_grad` (and evaluated identically on
//! CPU via `gpu::diff::eval_symbolic_grad_fn` for Alpine Ski/Walk Physics!):
//! 1. `terrain_height(xz: Vec2) -> f32`     -> `grad_terrain_height_xz(xz) -> Vec2`
//!    Exact analytic Alpine mountain normals, stratified granite cliffs, alpenglow snowfields,
//!    wet darkened shorelines, glacial meltwater streams, and CPU tangent-plane ski physics!
//! 2. `ocean_wave(p: Vec3) -> f32`          -> `grad_ocean_wave_p(p) -> Vec3` $= (\partial\eta/\partial x, \partial\eta/\partial z, \partial\eta/\partial t)$
//!    Exact animated lake normals, vertical wave-velocity whitecap foam, shoreline foam, Beer-Lambert
//!    turquoise depth absorption, dancing refracted caustics, and 1-bounce reflections!
//! 3. `monolith_sdf(p: Vec3) -> f32`        -> `grad_monolith_sdf_p(p) -> Vec3`
//!    Hovering ancient obsidian-and-gold double torus sanctuary rings + faceted crystal spire with
//!    exact analytic 3D SDF normals!
//! 4. `gravity_potential(p: Vec3) -> f32`   -> `grad_gravity_potential_p(p) -> Vec3`
//!    Interstellar Gargantua-caliber symbolic geodesic gravitational lensing (Hamilton's equation
//!    bending rays around a Doppler-beamed relativistic accretion disk & photon ring at 120 FPS)!
//!
//! Controls:
//! - `W A S D` / Arrow keys: Move / Carve
//! - `Space` / `E`: Ascend (Free Flight) / Jump off ridges (Alpine Ski Physics)
//! - `C`: Descend (Free Flight)
//! - `Shift`: Turbo Boost / Ski Tuck
//! - Mouse Drag: Look around
//! - Scroll Wheel / Trackpad: FOV zoom
//! - `G`: Toggle Alpine Ski/Walk Physics ($\nabla h$ tangent-plane gravity) vs Free Flight
//! - `L`: Toggle Symbolic Geodesic Gravitational Lens (Gargantua Einstein Ring, ON by default)
//! - `T`: Cycle Time of Day (Golden Alpine Sunset -> Crisp Alpine Noon -> Arctic Aurora Night)
//! - `X`: Toggle Symbolic Calculus X-Ray Overlay ($\nabla h$, $\partial\eta/\partial t$, $\nabla\Phi$)
//! - `H`: Toggle XDR EDR HDR headroom vs SDR tone mapping
//! - `R`: Reset camera to iconic lakeside overlook vista
//! - `Esc` / `Q` or close button: Quit

use blaze_silicon::{
    FRAME_RING_LEN, LiveMetalWindow, MetalBuf, MetalDevice, MetalLanguageVersion, MetalTexFormat,
    MetalTexture2d, RtComputePass,
};
use gpu::diff::{EvalVal, emit_msl_symbolic_grad, eval_symbolic_grad_fn};
use gpu::emit::{IrEntry, IrTy, ShaderModule, emit_msl};
use gpu::prelude::*;
use std::env;
use std::process::ExitCode;
use std::time::Instant;

// =============================================================================
// 1. 16-Byte Aligned GPU Uniform Struct (ONLY Vec4 / UVec4 — Zero Padding)
// =============================================================================

/// Per-frame uniform state streamed via a triple-buffered zero-bubble ring (`FRAME_RING_LEN == 3`).
/// - `cam_pos`   = `(eye.x, eye.y, eye.z, fov_tan)`
/// - `cam_right` = `(right.x, right.y, right.z, aspect)`
/// - `cam_up`    = `(up.x, up.y, up.z, edr_headroom)`
/// - `cam_fwd`   = `(fwd.x, fwd.y, fwd.z, time_secs)`
/// - `dims`      = `(width, height, frame_idx, time_of_day)`
/// - `flags`     = `(lens_on, xray_on, hdr_on, ground_mode)`
/// - `sun_dir`   = `(sun.x, sun.y, sun.z, sun_intensity)`
/// - `sanctuary` = `(center.x, center.y, center.z, phase)`
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, gpu::Pod, gpu::ShaderStruct)]
pub struct GenesisRoot {
    pub cam_pos: Vec4,
    pub cam_right: Vec4,
    pub cam_up: Vec4,
    pub cam_fwd: Vec4,
    pub dims: UVec4,
    pub flags: UVec4,
    pub sun_dir: Vec4,
    pub sanctuary: Vec4,
}

const _: () = {
    assert!(core::mem::size_of::<GenesisRoot>() == 128);
    assert!(FRAME_RING_LEN == 3);
};

// =============================================================================
// 2. Four Pure-Rust Symbolically-Differentiated Scalar Fields (`gpu::diff`)
//    Zero finite differences! Every gradient is synthesized analytically at startup.
// =============================================================================

/// Field 1: Multi-octave unrolled $C^\infty$ domain-warped ridged Alpine terrain + central glacial
/// caldera lake basin (`y = -6.0` at center, surrounding cathedral peaks rising to `y = 32..48`).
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

    // Sculpted mountain ridges + harmonic glacial valley floor.
    let ridge_sum: f32 =
        r1 * r1 * 21.5 + r2 * r2 * 10.2 + r3 * r3 * 4.6 + r4 * 1.85 + r5 * 0.68;
    let macro_swell: f32 = 5.4 * sin(wx * 0.017 - 0.6) * cos(wz * 0.019 + 0.4) + 3.6;

    // Central volcanic/glacial caldera lake basin around (0, 0) + surrounding cathedral peaks.
    let r2_c: f32 = dot(xz, xz);
    let dist: f32 = sqrt(r2_c + 1.0);
    let basin_mask: f32 = smoothstep(18.0, 44.0, dist);
    let rim_boost: f32 = exp(-((dist - 62.0) * (dist - 62.0)) * 0.00048) * 15.5;

    // Carve an iconic scenic lakeside overlook promontory on the +Z shore around (6.5, 36.5).
    let vista_d2: f32 = (xz.x - 6.5) * (xz.x - 6.5) + (xz.y - 36.5) * (xz.y - 36.5);
    let vista_dip: f32 = exp(-vista_d2 * 0.0032) * 11.5;

    let mountain_h: f32 = (ridge_sum + macro_swell + rim_boost - vista_dip) * basin_mask;
    let lakebed: f32 = -6.2 * exp(-r2_c * 0.0018);
    mountain_h + lakebed
}

/// Field 2: Animated directional alpine lake swell & capillary waves (`p = vec3(x, z, time)`).
/// Differentiated symbolically w.r.t. `p` -> `grad_ocean_wave_p(float3 p) -> float3`
/// yielding exact $(\partial\eta/\partial x, \partial\eta/\partial z, \partial\eta/\partial t)$ in one call!
#[gpu::helper]
pub fn ocean_wave(p: Vec3) -> f32 {
    let x: f32 = p.x;
    let z: f32 = p.y;
    let t: f32 = p.z;
    let w1: f32 = 0.19 * sin(x * 0.30 + z * 0.21 + t * 1.48);
    let w2: f32 = 0.13 * sin(x * -0.23 + z * 0.44 + t * 1.94 + 1.1);
    let w3: f32 = 0.072 * sin(x * 0.68 - z * 0.54 + t * 2.76 + 2.3);
    let w4: f32 = 0.036 * cos(x * 1.24 + z * 0.96 - t * 3.65 + 0.7);
    let w5: f32 = 0.052 * cos(x * -0.49 - z * 0.75 + t * 2.22);
    w1 + w2 + w3 + w4 + w5
}

/// Field 3: Hovering ancient obsidian-and-gold double torus sanctuary rings + levitating faceted
/// crystal spire & upper crown centered at `(0.0, 14.0, 0.0)` over the alpine caldera lake.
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

    // Levitating faceted lower crystal spire hovering over the crater lake.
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
/// driving live 120 FPS geodesic ray bending (`rd = normalize(rd - grad_Phi(p) * dt * k)`).
#[gpu::helper]
pub fn gravity_potential(p: Vec3) -> f32 {
    let q: Vec3 = p - vec3(0.0, 14.0, 0.0);
    let r2: f32 = dot(q, q) + 1.8;
    -6.8 / sqrt(r2)
}

// =============================================================================
// 3. Pure-Rust GPU Atmospheric, Cloud, Aurora, Geology, Water & Gargantua Helpers
//    (All <= 7 params; zero calls to `grad_*` so MSL declaration order is exact!)
// =============================================================================

#[gpu::helper]
pub fn luma_hdr(c: Vec3) -> f32 {
    dot(c, vec3(0.2126, 0.7152, 0.0722))
}

/// Chromaticity-preserving HDR luminance bloom threshold tap (keeps crimson/gold/cyan hues rich!).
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

/// Smooth 2D value noise for organic cirrus/cumulus clouds, pine foliage, foam, and strata.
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

/// Fast 4-octave drifted cloud density FBM (`value_noise_2d` rotated per octave).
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
    let r: f32 = rough.max(0.04);
    let a: f32 = r * r;
    let a2: f32 = a * a;
    let denom: f32 = ndh * ndh * (a2 - 1.0) + 1.0;
    let d: f32 = a2 / (3.14159265 * denom * denom + 0.0001);
    let k: f32 = (r + 1.0) * (r + 1.0) * 0.125;
    let g: f32 = (ndv / (ndv * (1.0 - k) + k)) * (ndl / (ndl * (1.0 - k) + k));
    let f: Vec3 = fresnel_schlick(vdh, f0);
    f * (d * g / (4.0 * ndv * ndl + 0.0001))
}

/// High-altitude backlit wispy cirrus & sunlit cumulus cloud deck (reflected in the lake & lensed!).
#[gpu::helper]
pub fn eval_clouds(rd: Vec3, sun_dir: Vec3, tod: u32, time: f32) -> Vec4 {
    if rd.y <= 0.012 {
        return vec4(0.0, 0.0, 0.0, 0.0);
    }
    let t_dome: f32 = 8.5 / (rd.y + 0.13);
    let wind: Vec2 = vec2(time * 0.032, -time * 0.018);
    let uv: Vec2 = vec2(rd.x * t_dome, rd.z * t_dome) * 0.055 + wind;
    let warp: f32 = value_noise_2d(uv * 1.4 + vec2(2.1, -1.3));
    let raw_d: f32 = cloud_fbm(uv + vec2(warp * 0.45, -warp * 0.35));
    let density: f32 = smoothstep(0.46, 0.78, raw_d) * smoothstep(0.015, 0.22, rd.y);
    if density <= 0.001 {
        return vec4(0.0, 0.0, 0.0, 0.0);
    }

    // 1-tap directional optical depth sample toward sun for glowing silver-gold backlit cloud rims!
    let sun_uv: Vec2 = uv + vec2(sun_dir.x, sun_dir.z) * 0.18;
    let d_sun: f32 = smoothstep(0.44, 0.80, cloud_fbm(sun_uv));
    let transmittance: f32 = exp(-d_sun * 2.1);
    let sun_dot: f32 = dot(rd, sun_dir).max(0.0);
    let silver_lining: f32 = pow(sun_dot, 7.0) * 1.35 + pow(sun_dot, 36.0) * 2.2;

    let mut base_c: Vec3 = vec3(0.28, 0.24, 0.34);
    let mut lit_c: Vec3 = vec3(1.55, 0.78, 0.38);
    if tod == 1u32 {
        base_c = vec3(0.62, 0.72, 0.86);
        lit_c = vec3(1.28, 1.24, 1.18);
    } else if tod == 2u32 {
        base_c = vec3(0.035, 0.055, 0.095);
        lit_c = vec3(0.16, 0.34, 0.42);
    }

    let lit_term: f32 = (transmittance * 0.82 + 0.18) + silver_lining * (1.0 - density * 0.55);
    let col: Vec3 = mix(base_c, lit_c, (transmittance * 0.75 + 0.25).clamp(0.0, 1.0))
        + lit_c * (silver_lining * 0.42)
        + Vec3::splat(lit_term * 0.02);
    vec4(col.x, col.y, col.z, (density * 0.78).clamp(0.0, 0.88))
}

/// Dancing emerald-cyan-violet Arctic Aurora curtains for Time-of-Day `2` (reflected & lensed!).
#[gpu::helper]
pub fn eval_aurora(rd: Vec3, time: f32) -> Vec3 {
    if rd.y <= 0.03 {
        return Vec3::splat(0.0);
    }
    let inv_y: f32 = 1.0 / (rd.y + 0.18);
    let px: f32 = rd.x * inv_y;
    let pz: f32 = rd.z * inv_y;
    let w1: f32 = sin(px * 1.15 + time * 0.35 + sin(pz * 0.65 - time * 0.22) * 1.6);
    let w2: f32 = cos(px * 1.85 - pz * 0.92 - time * 0.42 + sin(px * 0.8) * 1.3);
    let ribbon1: f32 = exp(-abs(pz * 0.48 + w1 * 0.85 + 0.9) * 3.4);
    let ribbon2: f32 = exp(-abs(pz * 0.62 - w2 * 0.72 + 1.8) * 3.8);
    let rays: f32 = 0.55 + 0.45 * sin(px * 9.5 + w1 * 4.2 + time * 1.1);
    let elev: f32 = smoothstep(0.04, 0.28, rd.y) * (1.0 - smoothstep(0.55, 0.94, rd.y));
    let green_band: Vec3 = vec3(0.08, 1.45, 0.72) * (ribbon1 * rays);
    let violet_band: Vec3 = vec3(0.58, 0.24, 1.38) * (ribbon2 * (0.6 + 0.4 * w2));
    (green_band + violet_band) * (elev * 0.85)
}

/// Physical Rayleigh + Mie atmospheric sky with solar corona, backlit clouds, stars & aurora.
#[gpu::helper]
pub fn eval_sky(rd: Vec3, sun_dir: Vec3, tod: u32, time: f32) -> Vec3 {
    let y: f32 = rd.y.max(0.0);
    let sun_dot: f32 = dot(rd, sun_dir).max(0.0);

    let mut sky: Vec3 = Vec3::splat(0.0);
    if tod == 0u32 {
        // Golden-Hour Alpine Sunset: royal indigo zenith -> rose-amber mid-sky -> molten peach horizon.
        let zenith: Vec3 = vec3(0.048, 0.085, 0.245);
        let mid_sky: Vec3 = vec3(0.36, 0.25, 0.42);
        let horizon: Vec3 = vec3(1.18, 0.54, 0.24);
        let h_blend: f32 = pow(1.0 - y, 3.2);
        let z_blend: f32 = pow(y, 0.52);
        sky = mix(mid_sky, zenith, z_blend);
        sky = mix(sky, horizon, h_blend);
        // Mie forward-scattering golden glow + crisp incandescent solar disk.
        let mie_wide: f32 = pow(sun_dot, 5.0) * 0.58;
        let mie_tight: f32 = pow(sun_dot, 42.0) * 1.95;
        let sun_disk: f32 = smoothstep(0.9985, 0.9996, sun_dot) * 18.0;
        sky += vec3(1.0, 0.62, 0.28) * mie_wide
            + vec3(1.0, 0.84, 0.56) * mie_tight
            + vec3(1.0, 0.93, 0.78) * sun_disk;
    } else if tod == 1u32 {
        // Crisp Alpine Noon: deep cobalt zenith -> vivid azure -> luminous glacial horizon.
        let zenith: Vec3 = vec3(0.085, 0.28, 0.76);
        let horizon: Vec3 = vec3(0.64, 0.84, 0.98);
        sky = mix(horizon, zenith, pow(y, 0.55));
        let mie_w: f32 = pow(sun_dot, 8.0) * 0.34;
        let mie_t: f32 = pow(sun_dot, 96.0) * 2.4;
        let sun_disk: f32 = smoothstep(0.9988, 0.9997, sun_dot) * 22.0;
        sky += vec3(1.0, 0.96, 0.88) * (mie_w + mie_t + sun_disk);
    } else {
        // Arctic Aurora Starlight: obsidian-midnight zenith + crisp twinkling stars + aurora curtains!
        let zenith: Vec3 = vec3(0.008, 0.015, 0.042);
        let horizon: Vec3 = vec3(0.032, 0.068, 0.125);
        sky = mix(horizon, zenith, pow(y, 0.48));
        // Crisp multi-magnitude starfield (automatically bends into Einstein Rings!).
        let st_uv: Vec2 = vec2(atan2(rd.z, rd.x) * 44.0, rd.y * 88.0);
        let cell: Vec2 = vec2(floor(st_uv.x), floor(st_uv.y));
        let rnd: f32 = hash21(cell);
        if rnd > 0.968 && rd.y > 0.02 {
            let f_x: f32 = fract(st_uv.x) - 0.5;
            let f_y: f32 = fract(st_uv.y) - 0.5;
            let dist2: f32 = f_x * f_x + f_y * f_y;
            let twinkle: f32 = 0.65 + 0.35 * sin(time * 3.2 + rnd * 90.0);
            let star_b: f32 = exp(-dist2 * 48.0) * twinkle * ((rnd - 0.968) * 65.0);
            let star_tint: Vec3 = mix(vec3(0.75, 0.88, 1.0), vec3(1.0, 0.88, 0.72), fract(rnd * 37.0));
            sky += star_tint * star_b;
        }
        // Silver-blue moon halo + aurora curtains!
        let moon_glow: f32 = pow(sun_dot, 24.0) * 0.45 + smoothstep(0.9986, 0.9996, sun_dot) * 6.5;
        sky += vec3(0.68, 0.82, 1.0) * moon_glow;
        sky += eval_aurora(rd, time);
    }

    let clouds: Vec4 = eval_clouds(rd, sun_dir, tod, time);
    mix(sky, clouds.xyz(), clouds.w)
}

/// Layered Rayleigh + Mie aerial perspective & distance haze blending distant alpine peaks smoothly.
#[gpu::helper]
pub fn fog_apply(col: Vec3, dist: f32, rd: Vec3, sun_dir: Vec3, tod: u32) -> Vec3 {
    let sun_dot: f32 = dot(rd, sun_dir).max(0.0);
    let mut haze_density: f32 = 0.0052;
    let mut fog_cool: Vec3 = vec3(0.24, 0.28, 0.44);
    let mut fog_warm: Vec3 = vec3(1.12, 0.58, 0.28);
    if tod == 1u32 {
        haze_density = 0.0042;
        fog_cool = vec3(0.52, 0.72, 0.92);
        fog_warm = vec3(0.96, 0.94, 0.86);
    } else if tod == 2u32 {
        haze_density = 0.0058;
        fog_cool = vec3(0.024, 0.052, 0.095);
        fog_warm = vec3(0.09, 0.24, 0.26);
    }
    let fog_col: Vec3 = mix(fog_cool, fog_warm, pow(sun_dot, 4.0) * 0.78);
    let fog_f: f32 = 1.0 - exp(-dist * haze_density);
    mix(col, fog_col, fog_f.clamp(0.0, 0.92))
}

/// Fast 16-step soft terrain self-shadow raymarch toward the sun for dramatic valley contrast.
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

/// Photorealistic Alpine terrain shader driven by exact symbolic `grad_h = grad_terrain_height_xz(xz)`:
/// stratified granite cliffs, wet darkened shore pebbles, emerald meadow, pine foothills,
/// sparkling alpenglow snowfields, glacial meltwater veins, and Symbolic X-Ray flow contours!
#[gpu::helper]
pub fn shade_terrain(
    p: Vec3,
    grad_h: Vec2,
    view_d: Vec3,
    sun_dir: Vec3,
    tod_time: Vec2,
    shadow: f32,
    xray: u32,
) -> Vec3 {
    let tod_f: f32 = tod_time.x;
    let time: f32 = tod_time.y;
    let slope: f32 = length(grad_h);
    let n: Vec3 = normalize(vec3(-grad_h.x, 1.0, -grad_h.y));

    let xz: Vec2 = vec2(p.x, p.z);
    let macro_n: f32 = value_noise_2d(xz * 0.14);
    let detail_n: f32 = value_noise_2d(xz * 0.85);
    let strata: f32 = 0.5 + 0.5 * sin(p.y * 2.45 + sin(p.x * 0.16 + p.z * 0.14) * 1.9 + macro_n * 2.4);

    // 1. Base geology by elevation: submerged gravel -> shore pebbles -> meadow -> pine foothills.
    let sand_col: Vec3 = mix(vec3(0.46, 0.39, 0.28), vec3(0.30, 0.26, 0.20), detail_n);
    let meadow_col: Vec3 = mix(vec3(0.11, 0.23, 0.085), vec3(0.20, 0.32, 0.11), macro_n);
    let pine_col: Vec3 = mix(vec3(0.045, 0.11, 0.055), vec3(0.085, 0.165, 0.075), detail_n);

    let mut albedo: Vec3 = mix(sand_col, meadow_col, smoothstep(0.65, 2.8, p.y));
    albedo = mix(albedo, pine_col, smoothstep(4.2, 11.5, p.y));
    let mut rough: f32 = 0.78;
    let mut f0: Vec3 = Vec3::splat(0.035);

    // 2. Stratified granite/basalt cliffs wherever exact symbolic slope |grad_h| is steep!
    let rock_mask: f32 = smoothstep(0.58, 0.96, slope + (macro_n - 0.5) * 0.16);
    let basalt: Vec3 = vec3(0.12, 0.125, 0.145);
    let granite_vein: Vec3 = vec3(0.31, 0.27, 0.24);
    let rock_col: Vec3 = mix(basalt, granite_vein, strata * 0.72 + detail_n * 0.22);
    albedo = mix(albedo, rock_col, rock_mask);
    rough = mix(rough, 0.62, rock_mask);

    // 3. Glistening snowfields & glaciers at high elevation (modulated by slope & micro-strata).
    let snow_line: f32 = 13.8 - slope * 5.2 + (macro_n - 0.5) * 3.4;
    let snow_mask: f32 = smoothstep(snow_line, snow_line + 3.8, p.y) * (1.0 - smoothstep(1.18, 1.75, slope));
    let snow_col: Vec3 = mix(vec3(0.84, 0.90, 0.98), vec3(0.98, 0.97, 0.96), detail_n * 0.5 + 0.5);
    albedo = mix(albedo, snow_col, snow_mask);
    rough = mix(rough, 0.30, snow_mask);

    // 4. Wet darkened glossy shoreline zone right above lake level (0.0 .. 0.68 m)!
    let wet_mask: f32 = 1.0 - smoothstep(-0.2, 0.68, p.y);
    albedo = mix(albedo, albedo * 0.42, wet_mask);
    rough = mix(rough, 0.085, wet_mask);
    f0 = mix(f0, Vec3::splat(0.055), wet_mask);

    // 5. Time-of-day sun color, sky-blue shadow bounce, and sunset alpenglow!
    let mut sun_col: Vec3 = vec3(2.85, 1.38, 0.68);
    let mut sky_amb: Vec3 = vec3(0.14, 0.20, 0.36);
    let mut gnd_amb: Vec3 = vec3(0.11, 0.075, 0.055);
    if tod_f > 0.5 && tod_f < 1.5 {
        sun_col = vec3(2.65, 2.52, 2.34);
        sky_amb = vec3(0.24, 0.40, 0.68);
        gnd_amb = vec3(0.14, 0.16, 0.13);
    } else if tod_f > 1.5 {
        sun_col = vec3(0.32, 0.46, 0.72);
        sky_amb = vec3(0.035, 0.095, 0.135);
        gnd_amb = vec3(0.015, 0.025, 0.038);
    }

    let ndl: f32 = dot(n, sun_dir).max(0.0);
    let spec: Vec3 = ggx_spec(n, view_d, sun_dir, rough, f0);
    let mut col: Vec3 = sun_col * (albedo * (1.0 / 3.14159265) + spec) * (ndl * shadow);

    // Sparkling micro-glint diamond crystals on sunlit snowfields!
    if snow_mask > 0.15 && ndl > 0.05 {
        let glint_seed: f32 = hash21(vec2(floor(p.x * 14.0), floor(p.z * 14.0)));
        let glint: f32 = pow(glint_seed.max(0.0), 22.0) * snow_mask * ndl * shadow;
        col += sun_col * (glint * 1.45);
    }

    // Hemisphere sky-blue bounce light (keeps mountain shadows luminous & alpine-crisp!).
    let hemi: f32 = n.y * 0.5 + 0.5;
    let amb_light: Vec3 = mix(gnd_amb, sky_amb, hemi);
    col += albedo * amb_light * (0.48 + 0.28 * snow_mask);

    // Warm sunset alpenglow kissing high ridges & snow peaks at Golden Hour!
    if tod_f < 0.5 {
        let alpen: f32 = smoothstep(11.0, 26.0, p.y) * (0.35 + 0.65 * snow_mask) * (0.25 + 0.75 * ndl);
        col += vec3(1.15, 0.36, 0.16) * (alpen * (0.22 + 0.38 * shadow));
    }

    // Subtle warm golden glow cast by the levitating Gargantua Sanctuary onto surrounding crater slopes.
    let to_sanc: Vec3 = vec3(0.0, 14.0, 0.0) - p;
    let d_sanc2: f32 = dot(to_sanc, to_sanc) + 28.0;
    let sanc_ndl: f32 = dot(n, normalize(to_sanc)).max(0.0);
    col += albedo * vec3(1.35, 0.82, 0.36) * (sanc_ndl * 14.0 / d_sanc2);

    // Glacial meltwater / geothermal streams flowing along moderate-slope valley channels.
    let stream_pat: f32 = abs(sin(p.x * 0.095 - p.z * 0.075 + macro_n * 2.2));
    let stream_mask: f32 = (1.0 - smoothstep(0.0, 0.075, stream_pat))
        * smoothstep(1.2, 5.0, p.y)
        * (1.0 - smoothstep(13.0, 19.0, p.y))
        * smoothstep(0.15, 0.55, slope);
    if stream_mask > 0.01 {
        let flow: f32 = 0.65 + 0.35 * sin(p.y * 2.5 + time * 4.5);
        let stream_c: Vec3 = if tod_f > 1.5 {
            vec3(0.12, 1.35, 1.65)
        } else {
            vec3(0.28, 0.78, 1.05)
        };
        col += stream_c * (stream_mask * flow * 0.62);
    }

    // Symbolic Calculus X-Ray Overlay (`X` key): iso-height contours + steepest-descent -grad(h) flow!
    if xray != 0u32 {
        let contour: f32 = exp(-abs(fract(p.y * 0.5) - 0.5) * 32.0);
        let major_contour: f32 = exp(-abs(fract(p.y * 0.1) - 0.5) * 42.0);
        let g_dir: Vec2 = grad_h / (slope + 0.001);
        let flow_phase: f32 = dot(xz, -g_dir) * 1.4 - time * 3.6;
        let flow_wave: f32 = pow((0.5 + 0.5 * sin(flow_phase)).max(0.0), 6.0) * (slope * 0.9).clamp(0.0, 1.4);
        let slope_col: Vec3 = mix(vec3(0.05, 0.92, 1.35), vec3(1.45, 0.25, 0.95), (slope * 0.85).clamp(0.0, 1.0));
        col = col * 0.38
            + vec3(0.18, 0.95, 1.25) * (contour * 0.42 + major_contour * 0.95)
            + slope_col * (flow_wave * 0.85);
    }

    col
}

/// Photorealistic Alpine crater lake shader driven by exact symbolic `grad_w = grad_ocean_wave_p(x, z, t)`:
/// Beer-Lambert turquoise-to-cobalt absorption, dancing underwater caustics, shoreline & whitecap foam,
/// 1-bounce reflections of the sky/clouds/mountains/Gargantua ring, and blazing GGX sun sparkle!
#[gpu::helper]
pub fn shade_ocean(
    p: Vec3,
    grad_w: Vec3,
    rd: Vec3,
    sun_dir: Vec3,
    tod_time: Vec2,
    xray: u32,
) -> Vec3 {
    let tod_f: f32 = tod_time.x;
    let time: f32 = tod_time.y;
    let tod: u32 = if tod_f < 0.5 {
        0u32
    } else if tod_f < 1.5 {
        1u32
    } else {
        2u32
    };

    // Exact analytic surface normal + vertical wave velocity (d eta / dt) from ONE symbolic call!
    let xz: Vec2 = vec2(p.x, p.z);
    let cap: f32 = (value_noise_2d(xz * 1.85 + vec2(time * 0.9, -time * 0.7)) - 0.5) * 0.035;
    let n: Vec3 = normalize(vec3(-grad_w.x + cap, 1.0, -grad_w.y - cap));
    let vy: f32 = grad_w.z;
    let slope_w: f32 = length(vec2(grad_w.x, grad_w.y));
    let view_d: Vec3 = -rd;

    // 1. Beer-Lambert turquoise depth absorption + live symbolic underwater dancing caustics!
    let floor_h: f32 = terrain_height(xz);
    let depth: f32 = (p.y - floor_h).max(0.02);
    let beer: Vec3 = vec3(exp(-depth * 0.48), exp(-depth * 0.145), exp(-depth * 0.095));
    let caustic_raw: f32 = (1.0 - slope_w * 2.4 + abs(vy) * 1.95).clamp(0.0, 1.0);
    let caustic: f32 = pow(caustic_raw, 3.2) * exp(-depth * 0.16);

    let bed_n: f32 = value_noise_2d(xz * 0.65);
    let bed_albedo: Vec3 = mix(vec3(0.32, 0.28, 0.21), vec3(0.18, 0.22, 0.20), bed_n);
    let mut sun_tint: Vec3 = vec3(1.65, 0.98, 0.55);
    let mut deep_water: Vec3 = vec3(0.014, 0.055, 0.095);
    if tod == 1u32 {
        sun_tint = vec3(1.65, 1.62, 1.52);
        deep_water = vec3(0.015, 0.115, 0.185);
    } else if tod == 2u32 {
        sun_tint = vec3(0.24, 0.52, 0.68);
        deep_water = vec3(0.006, 0.024, 0.052);
    }
    let bed_lit: Vec3 = bed_albedo * sun_tint * (0.45 + caustic * 2.15);
    let refracted: Vec3 = mix(deep_water, bed_lit * beer, (beer.y * 0.92).clamp(0.0, 1.0));

    // 2. 1-bounce crisp reflection: sky + clouds + aurora + mountain peaks + Gargantua lens glow!
    let raw_r: Vec3 = reflect(rd, n);
    let refl_d: Vec3 = normalize(vec3(raw_r.x, raw_r.y.max(0.025), raw_r.z));
    let mut refl_col: Vec3 = eval_sky(refl_d, sun_dir, tod, time);

    // Quick 10-step reflected mountain silhouette march so snow peaks reflect across the lake!
    let mut rt: f32 = 3.0;
    for _k in 0u32..10u32 {
        let rp: Vec3 = p + refl_d * rt;
        let rh: f32 = terrain_height(vec2(rp.x, rp.z));
        if rp.y < rh {
            let snow_r: f32 = smoothstep(13.0, 19.0, rp.y);
            let peak_c: Vec3 = if tod == 0u32 {
                mix(vec3(0.09, 0.10, 0.14), vec3(0.95, 0.52, 0.32), snow_r)
            } else if tod == 1u32 {
                mix(vec3(0.11, 0.16, 0.14), vec3(0.88, 0.92, 0.98), snow_r)
            } else {
                mix(vec3(0.015, 0.025, 0.045), vec3(0.16, 0.34, 0.44), snow_r)
            };
            refl_col = fog_apply(peak_c, rt, refl_d, sun_dir, tod);
            break;
        }
        rt += ((rp.y - rh) * 0.58).clamp(2.2, 12.5);
        if rt > 110.0 {
            break;
        }
    }

    // Mirror the glowing Gargantua accretion halo & sanctuary radiance onto the lake surface!
    let to_g: Vec3 = vec3(0.0, 14.0, 0.0) - p;
    let proj_g: f32 = dot(to_g, refl_d);
    if proj_g > 0.0 {
        let closest: Vec3 = p + refl_d * proj_g;
        let d_g: f32 = length(closest - vec3(0.0, 14.0, 0.0));
        let ring_ref: f32 = exp(-((d_g - 2.6) * (d_g - 2.6)) * 0.38) * 1.45;
        refl_col += vec3(1.55, 0.92, 0.38) * ring_ref;
    }

    // 3. Fresnel blend + blazing GGX solar glitter path!
    let ndv: f32 = dot(n, view_d).clamp(0.001, 1.0);
    let fres: Vec3 = fresnel_schlick(ndv, Vec3::splat(0.022));
    let mut col: Vec3 = mix(refracted, refl_col, fres.x.clamp(0.04, 0.96));

    let spec: Vec3 = ggx_spec(n, view_d, sun_dir, 0.048, Vec3::splat(0.04));
    let sun_spec_col: Vec3 = if tod == 0u32 {
        vec3(3.4, 1.75, 0.82)
    } else if tod == 1u32 {
        vec3(3.0, 2.9, 2.7)
    } else {
        vec3(0.75, 1.05, 1.45)
    };
    col += spec * sun_spec_col * (dot(n, sun_dir).max(0.0) * 1.35 + 0.15);

    // 4. Crisp lapping shoreline foam + wind-driven whitecap crests from symbolic `vy = d_eta/dt`!
    let foam_n: f32 = value_noise_2d(xz * 1.35 + vec2(time * 0.4, -time * 0.3));
    let shore_wave: f32 = 0.5 + 0.5 * sin(depth * 17.0 - time * 3.6 + foam_n * 4.0);
    let shore_foam: f32 = (1.0 - smoothstep(0.05, 0.44, depth)) * smoothstep(0.28, 0.78, shore_wave * 0.65 + foam_n * 0.55);
    let crest_foam: f32 = smoothstep(0.32, 0.56, vy + slope_w * 0.45 + (foam_n - 0.5) * 0.18);
    let foam: f32 = (shore_foam * 0.88 + crest_foam * 0.52).clamp(0.0, 0.92);
    let foam_col: Vec3 = if tod == 0u32 {
        vec3(1.05, 0.86, 0.74)
    } else if tod == 1u32 {
        vec3(0.98, 0.99, 1.0)
    } else {
        vec3(0.36, 0.62, 0.74)
    };
    col = mix(col, foam_col, foam);

    // 5. Symbolic Calculus X-Ray Overlay (`X` key): golden |d_eta/dt| velocity crests + cyan slope!
    if xray != 0u32 {
        let vel_glow: f32 = (abs(vy) * 2.2).clamp(0.0, 1.8);
        let grad_glow: f32 = (slope_w * 3.2).clamp(0.0, 1.5);
        col = col * 0.42 + vec3(1.55, 1.05, 0.18) * vel_glow + vec3(0.08, 0.92, 1.45) * grad_glow;
    }

    col
}

/// Ancient obsidian-and-gold Sanctuary double torus rings & floating faceted crystal spire shader,
/// using exact analytic 3D SDF normal `normalize(grad_monolith_sdf_p(p))`!
#[gpu::helper]
pub fn shade_monolith(
    p: Vec3,
    grad_m: Vec3,
    view_d: Vec3,
    sun_dir: Vec3,
    tod_time: Vec2,
    xray: u32,
) -> Vec3 {
    let tod_f: f32 = tod_time.x;
    let time: f32 = tod_time.y;
    let tod: u32 = if tod_f < 0.5 {
        0u32
    } else if tod_f < 1.5 {
        1u32
    } else {
        2u32
    };
    let n: Vec3 = normalize(grad_m);
    let q: Vec3 = p - vec3(0.0, 14.0, 0.0);
    let r_xz: f32 = length(vec2(q.x, q.z));
    let is_crystal: bool = r_xz < 2.35;

    let ndv: f32 = dot(n, view_d).clamp(0.001, 1.0);
    let ndl: f32 = dot(n, sun_dir).max(0.0);
    let refl_d: Vec3 = reflect(-view_d, n);
    let env_c: Vec3 = eval_sky(refl_d, sun_dir, tod, time);

    let mut col: Vec3 = Vec3::splat(0.0);
    if is_crystal {
        // Faceted levitating sapphire-cyan & gold-cored arcane crystal spire!
        let fres: Vec3 = fresnel_schlick(ndv, vec3(0.14, 0.24, 0.34));
        let core_pulse: f32 = 0.72 + 0.28 * sin(q.y * 2.4 - time * 2.6);
        let inner_glow: Vec3 = mix(vec3(0.10, 0.85, 1.45), vec3(1.55, 0.98, 0.38), pow(ndv, 2.0));
        let spec: Vec3 = ggx_spec(n, view_d, sun_dir, 0.055, Vec3::splat(0.18));
        col = inner_glow * (core_pulse * 0.95) + env_c * fres * 1.15 + spec * vec3(2.4, 2.1, 1.8) * (ndl + 0.2);
    } else {
        // Brushed obsidian & celestial burnished gold sanctuary rings with glowing runes!
        let rune: f32 = sin(atan2(q.z, q.x) * 12.0 + time * 0.55) * cos(q.y * 2.8);
        let gold_mask: f32 = smoothstep(0.32, 0.62, abs(rune));
        let albedo: Vec3 = mix(vec3(0.055, 0.062, 0.088), vec3(0.96, 0.74, 0.30), gold_mask);
        let rough: f32 = mix(0.16, 0.085, gold_mask);
        let f0: Vec3 = mix(vec3(0.14, 0.16, 0.22), vec3(0.98, 0.78, 0.34), gold_mask);
        let fres: Vec3 = fresnel_schlick(ndv, f0);
        let spec: Vec3 = ggx_spec(n, view_d, sun_dir, rough, f0);
        let sun_c: Vec3 = if tod == 0u32 {
            vec3(2.8, 1.5, 0.78)
        } else if tod == 1u32 {
            vec3(2.4, 2.35, 2.2)
        } else {
            vec3(0.55, 0.85, 1.25)
        };
        col = albedo * (ndl * 0.45 + 0.16) * sun_c + spec * sun_c * (ndl + 0.15) + env_c * fres * 0.82;
        // Inner warm rim glow illuminated by the enclosed Gargantua accretion disk!
        let to_core: Vec3 = normalize(-q);
        let core_face: f32 = dot(n, to_core).max(0.0);
        let rune_emit: f32 = smoothstep(0.84, 0.96, abs(rune));
        col += vec3(1.65, 0.88, 0.32) * (core_face * 0.65 + rune_emit * 0.85);
    }

    if xray != 0u32 {
        let n_vis: Vec3 = n * 0.5 + Vec3::splat(0.5);
        let wire: f32 = exp(-abs(fract(q.y * 1.5) - 0.5) * 28.0);
        col = col * 0.35 + n_vis * (0.45 + wire * 1.25);
    }
    col
}

/// Evaluates one volumetric step of the **Interstellar Gargantua** Doppler-beamed relativistic
/// accretion disk + razor-sharp photon ring + optional Symbolic X-Ray potential shells!
#[gpu::helper]
pub fn eval_gargantua_step(
    to_c: Vec3,
    sing_r: f32,
    acc_mag: f32,
    dt: f32,
    time: f32,
    xray: u32,
) -> Vec3 {
    let mut emit: Vec3 = Vec3::splat(0.0);

    // 1. Razor-sharp incandescent photon ring hugging the black hole shadow (r ~ 1.92).
    let ph_d: f32 = sing_r - 1.94;
    let photon_ring: f32 = exp(-(ph_d * ph_d) * 34.0);
    let halo_d: f32 = sing_r - 2.35;
    let outer_halo: f32 = exp(-(halo_d * halo_d) * 1.65);
    emit += (vec3(2.8, 2.05, 1.22) * photon_ring + vec3(0.28, 0.58, 1.25) * (outer_halo * 0.22))
        * (dt * 1.35);

    // 2. Tilted 15-deg swirling Doppler-beamed relativistic accretion disk (naturally lensed ABOVE
    //    and BELOW the event horizon by our symbolic geodesic integrator!).
    let dy: f32 = to_c.y * 0.9659 + to_c.z * 0.2588;
    let dz: f32 = -to_c.y * 0.2588 + to_c.z * 0.9659;
    let dx: f32 = to_c.x;
    let r_disk: f32 = sqrt(dx * dx + dz * dz + 0.001);
    if r_disk > 1.85 && r_disk < 5.75 && abs(dy) < 1.05 {
        let radial_env: f32 =
            smoothstep(1.92, 2.52, r_disk) * (1.0 - smoothstep(3.85, 5.70, r_disk));
        let slab: f32 = exp(-abs(dy) * (6.2 + (r_disk - 2.0) * 0.75));
        let ang: f32 = atan2(dz, dx);
        let kepler: f32 = ang + time * (2.35 / sqrt(r_disk)) + r_disk * 2.55;
        let fil1: f32 = 0.54 + 0.46 * sin(kepler * 3.0 + sin(r_disk * 4.8 - time * 1.3) * 2.1);
        let fil2: f32 = 0.58 + 0.42 * cos(r_disk * 8.2 - kepler * 2.0 + time * 0.8);
        let plasma: f32 = radial_env * slab * (0.28 + 0.72 * fil1 * fil2);

        // Relativistic Doppler beaming: approaching left side (dx < 0) blazes white-gold,
        // receding right side (dx > 0) shifts to rich molten amber-crimson!
        let beta_los: f32 = dx / (r_disk + 0.35);
        let doppler: f32 = (1.0 - beta_los * 0.55).clamp(0.32, 1.75);
        let heat: f32 = ((4.6 - r_disk) * 0.38 + (doppler - 0.85) * 0.42).clamp(0.0, 1.0);
        let disk_cool: Vec3 = vec3(1.15, 0.26, 0.06);
        let disk_mid: Vec3 = vec3(1.85, 0.92, 0.28);
        let disk_hot: Vec3 = vec3(2.45, 2.12, 1.48);
        let base_disk: Vec3 = mix(disk_cool, disk_mid, smoothstep(0.0, 0.55, heat));
        let disk_col: Vec3 = mix(base_disk, disk_hot, smoothstep(0.50, 1.0, heat));
        emit += disk_col * (plasma * doppler * doppler * dt * 2.55);
    }

    // 3. Symbolic Calculus X-Ray Overlay (`X` key): pulsing |grad_Phi(p)| equipotential rings!
    if xray != 0u32 && sing_r < 12.0 {
        let eq_ring: f32 = exp(-abs(fract(acc_mag * 2.6 - time * 0.6) - 0.5) * 26.0);
        let field_c: Vec3 = mix(vec3(0.12, 0.88, 1.55), vec3(1.65, 0.28, 0.95), (acc_mag * 0.65).clamp(0.0, 1.0));
        emit += field_c * (eq_ring * dt * 0.42 * smoothstep(12.0, 3.0, sing_r));
    }

    emit
}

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

// =============================================================================
// 3b. CPU-Side Symbolic Gradient Wrappers (GPU side synthesized via emit_msl_symbolic_grad!)
// =============================================================================

fn grad_terrain_height_xz(xz: Vec2) -> Vec2 {
    eval_symbolic_grad_fn(&terrain_height::IR, "xz", &[("xz", EvalVal::Vec2(xz))])
        .ok()
        .and_then(EvalVal::as_vec2)
        .unwrap_or(Vec2::splat(0.0))
}

fn grad_ocean_wave_p(p: Vec3) -> Vec3 {
    eval_symbolic_grad_fn(&ocean_wave::IR, "p", &[("p", EvalVal::Vec3(p))])
        .ok()
        .and_then(EvalVal::as_vec3)
        .unwrap_or(Vec3::splat(0.0))
}

fn grad_monolith_sdf_p(p: Vec3) -> Vec3 {
    eval_symbolic_grad_fn(&monolith_sdf::IR, "p", &[("p", EvalVal::Vec3(p))])
        .ok()
        .and_then(EvalVal::as_vec3)
        .unwrap_or(Vec3::splat(0.0))
}

fn grad_gravity_potential_p(p: Vec3) -> Vec3 {
    eval_symbolic_grad_fn(&gravity_potential::IR, "p", &[("p", EvalVal::Vec3(p))])
        .ok()
        .and_then(EvalVal::as_vec3)
        .unwrap_or(Vec3::splat(0.0))
}

// =============================================================================
// 4. Two-Pass Pipelined 120 Hz Compute Kernels (#[gpu::kernel(threads = (8, 8), ir)])
// =============================================================================

/// Pass 1: Adaptive Curved-Geodesic World Raymarcher (Terrain + Ocean + Monolith + Gargantua Lens)
/// emitting full linear HDR radiance into `hdr_tex` (`Rgba16Float`).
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
    let tod: u32 = root.dims.w;
    let lens_on: u32 = root.flags.x;
    let xray_on: u32 = root.flags.y;
    let sun_dir: Vec3 = root.sun_dir.xyz();
    let center: Vec3 = root.sanctuary.xyz();

    let ro: Vec3 = root.cam_pos.xyz();
    let mut rd: Vec3 = normalize(
        root.cam_fwd.xyz()
            + root.cam_right.xyz() * (ndc_x * aspect * fov_tan)
            + root.cam_up.xyz() * (ndc_y * fov_tan),
    );
    let init_rd: Vec3 = rd;

    let mut dist: f32 = 0.25;
    let mut p: Vec3 = ro + rd * dist;
    let mut prev_p: Vec3 = p;
    let mut prev_w: f32 = p.y - ocean_wave(vec3(p.x, p.z, time));
    let mut hit_kind: u32 = 0u32;
    let mut lens_glow: Vec3 = Vec3::splat(0.0);
    let mut god_ray: f32 = 0.0;
    let sun_align: f32 = pow(dot(init_rd, sun_dir).max(0.0), 6.0);

    for _step in 0u32..78u32 {
        if dist > 195.0 {
            break;
        }
        let to_c: Vec3 = p - center;
        let sing_r: f32 = length(to_c);

        if lens_on != 0u32 && sing_r < 1.75 {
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

        let h_t: f32 = terrain_height(vec2(p.x, p.z));
        let h_above: f32 = p.y - h_t;

        // Check lake water intersection (only evaluate ocean_wave when near sea level!).
        let mut cur_w: f32 = p.y;
        if p.y < 0.78 {
            let wy: f32 = ocean_wave(vec3(p.x, p.z, time));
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

        // Check terrain crossing with 5-step binary bisection for razor-sharp silhouettes!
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

        // Adaptive step size bounded by terrain height, monolith SDF, lake plane, and lens curvature.
        let mut dt: f32 = (h_above * 0.46).min(d_mono * 0.82);
        if p.y > 0.78 && rd.y < -0.015 {
            dt = dt.min(((p.y - 0.55) / (-rd.y)).max(0.18));
        }
        if lens_on != 0u32 && sing_r < 26.0 {
            dt = dt.min(((sing_r - 1.65).max(0.06)) * 0.28);
        }
        dt = dt.clamp(0.065 + dist * 0.006, 4.4);

        // Symbolic Geodesic Ray Bending (Hamilton's equation via exact grad_gravity_potential_p!)
        if lens_on != 0u32 && sing_r < 26.0 {
            let acc: Vec3 = -grad_gravity_potential_p(p);
            let acc_mag: f32 = length(acc);
            rd = normalize(rd + acc * (dt * 0.148));
            if sing_r < 12.0 {
                lens_glow += eval_gargantua_step(to_c, sing_r, acc_mag, dt, time, xray_on);
            }
        }

        // Subtle volumetric sun-shaft god-ray accumulation along clear sky air near peaks.
        if sun_align > 0.08 && dist < 110.0 && h_above > 0.6 {
            god_ray += dt * sun_align * exp(-dist * 0.022) * 0.0055;
        }

        prev_p = p;
        prev_w = cur_w;
        p += rd * dt;
        dist += dt;
    }

    let tod_time: Vec2 = vec2(to_f32(tod), time);
    let mut col: Vec3 = Vec3::splat(0.0);
    if hit_kind == 0u32 {
        col = eval_sky(rd, sun_dir, tod, time);
    } else if hit_kind == 1u32 {
        let gh: Vec2 = grad_terrain_height_xz(vec2(p.x, p.z));
        let sh: f32 = terrain_shadow(p, sun_dir);
        col = shade_terrain(p, gh, -rd, sun_dir, tod_time, sh, xray_on);
        col = fog_apply(col, dist, rd, sun_dir, tod);
    } else if hit_kind == 2u32 {
        let gw: Vec3 = grad_ocean_wave_p(vec3(p.x, p.z, time));
        col = shade_ocean(p, gw, rd, sun_dir, tod_time, xray_on);
        col = fog_apply(col, dist, rd, sun_dir, tod);
    } else if hit_kind == 3u32 {
        let gm: Vec3 = grad_monolith_sdf_p(p);
        col = shade_monolith(p, gm, -rd, sun_dir, tod_time, xray_on);
        col = fog_apply(col, dist, rd, sun_dir, tod);
    } else {
        // Pitch-black relativistic event horizon core framed by the blazing Gargantua photon ring!
        col = vec3(0.001, 0.002, 0.005);
    }

    // Add volumetric god-ray sun shaft scatter & additive HDR Gargantua accretion glow!
    let ray_tint: Vec3 = if tod == 0u32 {
        vec3(1.45, 0.72, 0.30)
    } else if tod == 1u32 {
        vec3(0.95, 1.0, 1.08)
    } else {
        vec3(0.22, 0.45, 0.65)
    };
    col += ray_tint * god_ray + lens_glow;

    hdr_tex.store(uvec2(px, py), vec4(col.x, col.y, col.z, 1.0));
}

/// Pass 2: Dual-Radius Thresholded Cinematic HDR Bloom (tight 2px + wide 5px + anamorphic wings) +
/// Extended-Range ACES XDR Tone Mapping + Display P3 conversion directly to `CAMetalDrawable.texture`.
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

    // Tight cross taps (+/- 2 px) for razor-crisp photon ring & sparkle bloom core.
    let xl2: u32 = px.max(2u32) - 2u32;
    let xr2: u32 = (px + 2u32).min(wm1);
    let yu2: u32 = py.max(2u32) - 2u32;
    let yd2: u32 = (py + 2u32).min(hm1);
    let t_l: Vec3 = hdr_tex.load_texel(uvec2(xl2, py)).xyz();
    let t_r: Vec3 = hdr_tex.load_texel(uvec2(xr2, py)).xyz();
    let t_u: Vec3 = hdr_tex.load_texel(uvec2(px, yu2)).xyz();
    let t_d: Vec3 = hdr_tex.load_texel(uvec2(px, yd2)).xyz();

    // Wide diagonal taps (+/- 5 px) for lush cinematic halo around sun & Gargantua accretion disk.
    let xl5: u32 = px.max(5u32) - 5u32;
    let xr5: u32 = (px + 5u32).min(wm1);
    let yu5: u32 = py.max(5u32) - 5u32;
    let yd5: u32 = (py + 5u32).min(hm1);
    let d_ul: Vec3 = hdr_tex.load_texel(uvec2(xl5, yu5)).xyz();
    let d_ur: Vec3 = hdr_tex.load_texel(uvec2(xr5, yu5)).xyz();
    let d_dl: Vec3 = hdr_tex.load_texel(uvec2(xl5, yd5)).xyz();
    let d_dr: Vec3 = hdr_tex.load_texel(uvec2(xr5, yd5)).xyz();

    // Subtle horizontal anamorphic wing taps (+/- 10 px) for Interstellar cinema flare!
    let xl10: u32 = px.max(10u32) - 10u32;
    let xr10: u32 = (px + 10u32).min(wm1);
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

    // Gentle cinema vignette preserving edge drama while keeping center luminous.
    let vx: f32 = (to_f32(px) / to_f32(w)) * 2.0 - 1.0;
    let vy: f32 = (to_f32(py) / to_f32(h)) * 2.0 - 1.0;
    let vig: f32 = (1.0 - 0.16 * (vx * vx * 0.65 + vy * vy)).clamp(0.76, 1.0);
    hdr *= vig;

    let mut peak: f32 = 1.0;
    if root.flags.z != 0u32 {
        peak = root.cam_up.w.clamp(1.0, 4.0);
    }
    let mapped: Vec3 = aces_hdr_tonemap(hdr * 1.12, peak);
    let p3: Vec3 = linear_srgb_to_p3(mapped).max(Vec3::splat(0.0));
    out_tex.store(uvec2(px, py), vec4(p3.x, p3.y, p3.z, 1.0));
}

/// Complete pure-Rust ShaderModule compiled to Metal 3.2 MSL via `gpu::emit::emit_msl`
/// (+ all 4 exact symbolic gradients injected from `gpu::diff::emit_msl_symbolic_grad`).
const GENESIS_SHADER_MODULE: ShaderModule<'static> = ShaderModule {
    structs: &[GenesisRoot::IR],
    helpers: &[
        terrain_height::IR,
        ocean_wave::IR,
        monolith_sdf::IR,
        gravity_potential::IR,
        luma_hdr::IR,
        bloom_tap::IR,
        hash21::IR,
        value_noise_2d::IR,
        cloud_fbm::IR,
        fresnel_schlick::IR,
        ggx_spec::IR,
        eval_clouds::IR,
        eval_aurora::IR,
        eval_sky::IR,
        fog_apply::IR,
        terrain_shadow::IR,
        shade_terrain::IR,
        shade_ocean::IR,
        shade_monolith::IR,
        eval_gargantua_step::IR,
        aces_hdr_tonemap::IR,
        linear_srgb_to_p3::IR,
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
// 5. Camera Basis, Alpine Ski/Walk Physics & Live 120 Hz ProMotion XDR Loop
// =============================================================================

/// Computes the iconic opening vista overlooking the glistening crater lake shore, floating
/// obsidian-gold Sanctuary, Interstellar Gargantua Einstein Ring, and sunset snow peaks.
fn initial_vista() -> (Vec3, f32, f32) {
    let spawn_xz = vec2(6.5, 36.5);
    let ground_y = terrain_height(spawn_xz);
    let eye = vec3(spawn_xz.x, ground_y.max(0.0) + 4.2, spawn_xz.y);
    let target = vec3(0.0, 11.8, 0.0);
    let to_t = normalize(target - eye);
    // Forward convention: `fwd = (sin(yaw)*cos(pitch), sin(pitch), -cos(yaw)*cos(pitch))`
    let yaw = to_t.x.atan2(-to_t.z);
    let pitch = to_t.y.clamp(-0.98, 0.98).asin();
    (eye, yaw, pitch)
}

fn sun_for_tod(tod: u32) -> (Vec3, f32, &'static str) {
    match tod {
        0 => (normalize(vec3(-0.32, 0.165, -0.93)), 2.8, "Golden Sunset"),
        1 => (normalize(vec3(-0.38, 0.72, -0.58)), 2.6, "Alpine Noon"),
        _ => (normalize(vec3(0.35, 0.42, -0.84)), 0.65, "Aurora Night"),
    }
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
        if arg == "--smoke-frames" {
            if let Some(v) = args.next() {
                smoke_frames =
                    v.parse::<u64>().map_err(|_| format!("invalid --smoke-frames: {v}"))?;
            }
        }
    }

    let metal = MetalDevice::system_default().map_err(|e| format!("Metal init failed: {e}"))?;
    let gpu_name = metal.info().name.as_str().to_owned();

    // 1. Emit pure-Rust Shader IR -> Metal 3.2 MSL + synthesize ALL 4 exact symbolic gradients!
    let mut msl_src = String::with_capacity(48 * 1024);
    emit_msl(&GENESIS_SHADER_MODULE, &mut msl_src)
        .map_err(|e| format!("Rust -> MSL emission failed: {e}"))?;

    let mut diff_msl = String::with_capacity(12 * 1024);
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

    let insert_at = msl_src
        .find("// workgroup_size")
        .ok_or_else(|| "emitted MSL missing compute kernel marker".to_owned())?;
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

    // 3. Open live 120 Hz ProMotion XDR HDR macOS NSWindow (`RGBA16Float` + Display P3)!
    let mut window = LiveMetalWindow::open_hdr(
        &metal,
        "Blaze Genesis — 120 Hz XDR HDR Symbolically-Differentiated Living Alpine World",
        1280,
        800,
    )
    .map_err(|e| format!("LiveMetalWindow::open_hdr failed: {e}"))?;

    let mut tex_w = window.width_px().max(1);
    let mut tex_h = window.height_px().max(1);
    let mut hdr_tex = alloc_hdr_texture(&metal, tex_w, tex_h)?;

    let init_edr = window.max_edr_headroom();
    println!(
        "Blaze Genesis opened on {gpu_name} | compiled {msl_bytes}B Metal 3.2 MSL \
         ({diff_bytes}B synthesized from gpu::diff across 4 exact analytic fields) | \
         EDR headroom {init_edr:.2}x | \
         WASD/Arrows=move, Drag=look, Space/E=up/jump, C=down, Shift=boost, \
         G=Ski/Flight, L=Gargantua Lens, T=Time-of-Day, X=Calculus X-Ray, H=HDR, R=reset, Esc=quit"
    );

    let (mut cam_pos, mut cam_yaw, mut cam_pitch) = initial_vista();
    let mut cam_vel = Vec3::splat(0.0);
    let mut cam_roll = 0.0_f32;
    let mut fov_tan = 0.58_f32;
    let mut ground_mode = false;
    let mut lens_on = true;
    let mut xray_on = false;
    let mut hdr_on = true;
    let mut tod: u32 = 0; // 0 = Golden Sunset, 1 = Alpine Noon, 2 = Aurora Night
    let mut sim_time = 0.0_f32;
    let mut frame_idx: u32 = 0;
    let mut total_frames: u64 = 0;

    let mut last_tick = Instant::now();
    let mut hud_timer = Instant::now();
    let mut hud_frames: u32 = 0;
    let mut gpu_ns_ema: f64 = 0.0;

    loop {
        let now = Instant::now();
        let dt = (now - last_tick).as_secs_f32().clamp(0.0005, 0.05);
        last_tick = now;

        let input = window.poll_events();
        if input.should_close {
            break;
        }

        // Mouse look & FOV scroll zoom.
        let mut turn_rate = 0.0_f32;
        if input.drag_dx != 0.0 || input.drag_dy != 0.0 {
            let dyaw = input.drag_dx * 0.0052;
            cam_yaw += dyaw;
            cam_pitch = (cam_pitch - input.drag_dy * 0.0046).clamp(-1.35, 1.35);
            turn_rate = dyaw / dt.max(0.004);
        }
        if input.scroll_dy != 0.0 {
            fov_tan = (fov_tan * (1.0 - input.scroll_dy * 0.022)).clamp(0.36, 0.85);
        }

        // Mode & feature toggles.
        if input.reset_camera {
            let (p0, y0, pt0) = initial_vista();
            cam_pos = p0;
            cam_yaw = y0;
            cam_pitch = pt0;
            cam_vel = Vec3::splat(0.0);
            cam_roll = 0.0;
            fov_tan = 0.58;
        }
        if input.toggle_ground_mode {
            ground_mode = !ground_mode;
            if ground_mode {
                let gh = terrain_height(vec2(cam_pos.x, cam_pos.z));
                let wy = ocean_wave(vec3(cam_pos.x, cam_pos.z, sim_time));
                let floor_y = gh.max(wy) + 2.15;
                if cam_pos.y > floor_y + 8.0 {
                    cam_pos.y = floor_y + 1.5;
                    cam_vel = Vec3::splat(0.0);
                }
            }
        }
        if input.toggle_lens {
            lens_on = !lens_on;
        }
        if input.cycle_time_of_day {
            tod = (tod + 1) % 3;
        }
        if input.toggle_xray {
            xray_on = !xray_on;
        }
        if input.toggle_hdr_boost {
            hdr_on = !hdr_on;
        }

        sim_time += dt;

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
        let move_u = (if input.move_up { 1.0_f32 } else { 0.0 })
            - (if input.move_down { 1.0_f32 } else { 0.0 });
        let boost = if input.boost_held { 2.85_f32 } else { 1.0_f32 };

        // Exact CPU symbolic terrain height & gradient (shared 1:1 with Metal 3.2 GPU shader!).
        let cur_xz = vec2(cam_pos.x, cam_pos.z);
        let ground_h = terrain_height(cur_xz);
        let grad_h = grad_terrain_height_xz(cur_xz);
        let slope_mag = length(grad_h);
        let water_y = ocean_wave(vec3(cam_pos.x, cam_pos.z, sim_time));

        if ground_mode {
            // Alpine Ski / Walk Physics driven by exact CPU symbolic `grad_terrain_height_xz`!
            const EYE_H: f32 = 2.15;
            let surf_n = normalize(vec3(-grad_h.x, 1.0, -grad_h.y));
            let surface_y = ground_h.max(water_y - 0.15);
            let on_water = water_y - 0.15 > ground_h;
            let grounded = cam_pos.y <= surface_y + EYE_H + 0.18 && cam_vel.y <= 1.2;

            if grounded {
                let n_eff = if on_water { vec3(0.0, 1.0, 0.0) } else { surf_n };
                // Project gravity onto the exact tangent plane -> natural downhill skiing along -grad(h)!
                let gravity = vec3(0.0, -24.0, 0.0);
                let g_tan = gravity - n_eff * dot(gravity, n_eff);
                cam_vel += g_tan * dt;

                // Carve / skate thrust projected onto the exact mountain tangent plane.
                let wish = flat_fwd * move_f + flat_right * move_r;
                let wish_tan = wish - n_eff * dot(wish, n_eff);
                let thrust = if input.boost_held { 42.0 } else { 22.0 };
                cam_vel += wish_tan * (thrust * dt);

                // Project velocity onto tangent plane & apply silky alpine snow glide damping.
                cam_vel -= n_eff * dot(cam_vel, n_eff);
                let drag = if on_water { 2.6 } else if input.boost_held { 0.42 } else { 1.15 };
                cam_vel *= (-dt * drag).exp();

                // Clamp top ski speed for smooth control.
                let spd = length(cam_vel);
                if spd > 46.0 {
                    cam_vel *= 46.0 / spd;
                }

                // Jump cleanly off mountain ridges with Space!
                if input.jump_pressed {
                    cam_vel += n_eff * 5.2 + vec3(0.0, 12.8, 0.0);
                }
            } else {
                // Ballistic air arc with gentle air control.
                cam_vel.y -= 24.0 * dt;
                cam_vel += (flat_fwd * move_f + flat_right * move_r) * (8.5 * dt);
            }

            cam_pos += cam_vel * dt;
            let new_xz = vec2(cam_pos.x, cam_pos.z);
            let new_surf = terrain_height(new_xz).max(ocean_wave(vec3(new_xz.x, new_xz.y, sim_time)) - 0.15);
            if cam_pos.y < new_surf + EYE_H {
                cam_pos.y = new_surf + EYE_H;
                let new_g = grad_terrain_height_xz(new_xz);
                let new_n = normalize(vec3(-new_g.x, 1.0, -new_g.y));
                let vn = dot(cam_vel, new_n);
                if vn < 0.0 {
                    cam_vel -= new_n * vn;
                }
            }

            // Smooth horizon banking into ski turns & lateral carving!
            let lat_speed = dot(cam_vel, flat_right);
            let target_roll = (-lat_speed * 0.0085 - turn_rate * 0.032).clamp(-0.18, 0.18);
            cam_roll += (target_roll - cam_roll) * (dt * 7.5).min(1.0);
        } else {
            // Smooth 6-DOF Free Flight with silky momentum & soft terrain/lake floor cushion.
            let wish_vel =
                (fwd * move_f + flat_right * move_r + vec3(0.0, move_u, 0.0)) * (16.5 * boost);
            let accel = (dt * 7.5).min(1.0);
            cam_vel = mix(cam_vel, wish_vel, accel);
            cam_pos += cam_vel * dt;

            let min_y = ground_h.max(water_y) + 1.15;
            if cam_pos.y < min_y {
                cam_pos.y = min_y;
                if cam_vel.y < 0.0 {
                    cam_vel.y = 0.0;
                }
            }
            let target_roll = (-move_r * 0.045 - turn_rate * 0.022).clamp(-0.12, 0.12);
            cam_roll += (target_roll - cam_roll) * (dt * 8.0).min(1.0);
        }

        // Apply subtle roll banking to camera right & up basis vectors.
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
        let aspect = (w as f32) / (h as f32);
        let (sun_v, sun_int, tod_name) = sun_for_tod(tod);

        root_ring[slot].as_mut_slice()[0] = GenesisRoot {
            cam_pos: vec4(cam_pos.x, cam_pos.y, cam_pos.z, fov_tan),
            cam_right: vec4(right.x, right.y, right.z, aspect),
            cam_up: vec4(up.x, up.y, up.z, edr_headroom),
            cam_fwd: vec4(fwd.x, fwd.y, fwd.z, sim_time),
            dims: uvec4(w, h, frame_idx, tod),
            flags: uvec4(
                u32::from(lens_on),
                u32::from(xray_on),
                u32::from(hdr_on),
                u32::from(ground_mode),
            ),
            sun_dir: vec4(sun_v.x, sun_v.y, sun_v.z, sun_int),
            sanctuary: vec4(0.0, 14.0, 0.0, sim_time),
        };

        let tg = [((w as usize) + 7) / 8, ((h as usize) + 7) / 8, 1];
        let p1_bufs = [(genesis_world_pass::typed::root.index(), root_ring[slot].raw_buffer_ref())];
        let p1_write_tex = [(genesis_world_pass::typed::hdr_tex.index(), &hdr_tex)];

        let p2_bufs =
            [(genesis_bloom_present_pass::typed::root.index(), root_ring[slot].raw_buffer_ref())];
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

        if timing.last_gpu_elapsed_ns > 0 {
            let ns = timing.last_gpu_elapsed_ns as f64;
            gpu_ns_ema = if gpu_ns_ema == 0.0 { ns } else { gpu_ns_ema * 0.90 + ns * 0.10 };
        }
        if timing.presented {
            frame_idx = frame_idx.wrapping_add(1);
            hud_frames += 1;
            total_frames += 1;
        }

        let hud_dt = hud_timer.elapsed().as_secs_f64();
        if hud_dt >= 0.25 && hud_frames > 0 {
            let fps = (hud_frames as f64) / hud_dt;
            let gpu_ms = gpu_ns_ema / 1e6;
            let mode_tag = if ground_mode { "SKI (∇h)" } else { "FLIGHT" };
            let lens_tag = if lens_on { "GARGANTUA ON" } else { "LENS OFF" };
            let hdr_tag = if hdr_on { format!("HDR {edr_headroom:.1}x") } else { "SDR".into() };
            let xray_tag = if xray_on { " | X-RAY" } else { "" };
            let title = format!(
                "Blaze Genesis | {gpu_name} | {w}x{h} | {fps:.1} FPS | GPU {gpu_ms:.2} ms | \
                 {tod_name} | {mode_tag} | {lens_tag} | {hdr_tag}{xray_tag} | \
                 y={:.1}m |∇h|={slope_mag:.2}",
                cam_pos.y
            );
            window.set_title(&title);
            if smoke_frames > 0 {
                println!("{title}");
            }
            hud_timer = Instant::now();
            hud_frames = 0;
        }

        if smoke_frames > 0 && total_frames >= smoke_frames {
            println!("Blaze Genesis smoke test complete ({total_frames} live 2-pass XDR HDR frames rendered).");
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
