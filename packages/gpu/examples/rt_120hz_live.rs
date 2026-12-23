//! Live 120 Hz ProMotion XDR HDR Hardware Ray-Tracing + Symbolic Differentiation Showcase — **100% Pure Rust**.
//!
//! Zero handwritten MSL strings, zero external crates, zero PNG files, zero CPU fallback:
//! - Every GPU struct (`RtVertex`, `MeshRange`, `InstanceMeta`, `PointLight`, `RtFrameRoot`),
//!   shading helper, and all three pipelined compute kernels (`rt_trace_restir_pass`,
//!   `svgf_denoise_pass`, `xdr_present_pass`) are written ONCE in real, type-checked Rust
//!   (`#[derive(gpu::Pod, gpu::ShaderStruct)]`, `#[gpu::helper]`, `#[gpu::kernel(threads = (8, 8), ir)]`).
//! - `gpu::emit::emit_msl` compiles the Rust Shader IR directly to Metal 3.2 MSL,
//!   `gpu::diff::emit_msl_symbolic_grad` synthesizes exact forward-mode derivatives
//!   (`d_fresnel_scalar_d_cos_t`), and `gpu::diff::emit_msl_bwd_diff` synthesizes exact
//!   reverse-mode VJP functions (`bwd_fresnel_scalar`, `bwd_fresnel_schlick`, `bwd_ggx_ndf`,
//!   `bwd_torus_field_sdf`) automatically.
//! - Compacted hardware BLASes (`build_compacted_triangle_blas`), 16-byte octahedral-normal vertices,
//!   64-byte quaternion-rotated instances, triple-buffered zero-bubble per-frame rings, ReSTIR-style
//!   Weighted Reservoir Sampling over 16 dynamic orbiting area lights, Cauchy RGB diamond dispersion,
//!   À-Trous + temporal SVGF denoising, and Extended Linear Display P3 XDR HDR presentation.
//!
//! Controls:
//! - Drag mouse: orbit camera
//! - Scroll wheel / trackpad: zoom in/out
//! - `Space`: pause / resume animation
//! - `R`: reset camera
//! - `D`: toggle live GPU symbolic-derivative heatmap + analytic SDF gradient field
//! - `V`: toggle SVGF spatiotemporal denoiser (instant A/B comparison)
//! - `H`: toggle XDR EDR HDR headroom vs SDR tone mapping
//! - `O`: toggle live 120 Hz inverse-rendering gradient descent on hero gold torus roughness
//! - `1` / `2` / `4`: switch samples-per-pixel live (1, 2, or 4 SPP)
//! - `Esc` / `Q` or close button: quit

#[path = "support/numeric.rs"]
pub mod numeric;

use blaze_silicon::{
    FRAME_RING_LEN, LiveMetalWindow, MTL_INSTANCE_OPTION_OPAQUE, MetalAccelStruct, MetalBuf,
    MetalBuffer, MetalDevice, MetalLanguageVersion, MetalTexFormat, MetalTexture2d,
    MtlInstanceDescriptor, RtComputePass,
};
use core::f32::consts::{PI, TAU};
use gpu::diff::{
    EvalVal, emit_msl_bwd_diff, emit_msl_symbolic_grad, eval_bwd_diff_fn, eval_symbolic_grad_fn,
};
use gpu::emit::{IrEntry, IrTy, ShaderModule, emit_msl};
use gpu::math::to_usize;
use gpu::prelude::{
    RtHit, Texture2d, Texture2dWrite, Thread, Tlas, UVec3, UVec4, Vec2, Vec3, Vec4, abs, asfloat,
    asuint, at, cos, cross, dot, exp, floor, fract, length, mix, normalize, pow, reflect, refract,
    sin, to_f32, to_u32, uvec2, uvec4, vec2, vec3, vec4,
};
use numeric::{f32_from_usize, f64_from_u64, f64_from_usize};
use std::env;
use std::process::ExitCode;
use std::time::Instant;

// =============================================================================
// 1. Bandwidth-Optimal GPU Shader Structs (100% 16-byte aligned, zero padding)
// =============================================================================

/// 16-byte triangle vertex (2× smaller L2 footprint than 32-byte `pos + normal`):
/// `pos_oct.xyz` = 3D position read directly by `build_compacted_triangle_blas` (`vertex_stride = 16`);
/// `pos_oct.w` = `asfloat(oct_encode(n))`, unpacked on GPU via `oct_decode` (`asuint`).
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, gpu::Pod, gpu::ShaderStruct)]
pub struct RtVertex {
    pub pos_oct: Vec4,
}

/// Per-BLAS vertex/index offsets inside the unified scene geometry buffers.
/// `offsets = (vertex_offset, index_offset, tri_count, 0)`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, gpu::Pod, gpu::ShaderStruct)]
pub struct MeshRange {
    pub offsets: UVec4,
}

/// 64-byte per-instance orientation (unit quaternion) & PBR material descriptor.
/// `flags = (mesh_id, mat_kind, 0, 0)` where `mat_kind`:
/// `0 = satin dielectric`, `1 = brushed/mirror metal`, `2 = refractive glass/diamond`,
/// `3 = emissive area light`, `4 = checkered marble + gold inlay floor`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, gpu::Pod, gpu::ShaderStruct)]
pub struct InstanceMeta {
    pub quat: Vec4,
    pub albedo_rough: Vec4,
    pub emissive_ior: Vec4,
    pub flags: UVec4,
}

/// Dynamic orbiting emissive area light sampled via ReSTIR Weighted Reservoir Sampling (RIS).
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, gpu::Pod, gpu::ShaderStruct)]
pub struct PointLight {
    pub pos_radius: Vec4,
    pub color_intensity: Vec4,
}

/// Per-frame uniform camera basis, viewport, mode toggles, and tuning parameters.
/// - `dims = (width, height, frame_idx, spp)`
/// - `flags = (diff_mode, denoise_on, hdr_mode, opt_active)`
/// - `tuning = (time_secs, edr_headroom, hero_roughness, camera_moved_0_or_1)`
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, gpu::Pod, gpu::ShaderStruct)]
pub struct RtFrameRoot {
    pub cam_pos: Vec4,
    pub cam_right: Vec4,
    pub cam_up: Vec4,
    pub cam_fwd: Vec4,
    pub dims: UVec4,
    pub flags: UVec4,
    pub tuning: Vec4,
}

const _: () = {
    assert!(core::mem::size_of::<RtVertex>() == 16);
    assert!(core::mem::size_of::<MeshRange>() == 16);
    assert!(core::mem::size_of::<InstanceMeta>() == 64);
    assert!(core::mem::size_of::<PointLight>() == 32);
    assert!(core::mem::size_of::<RtFrameRoot>() == 112);
    assert!(FRAME_RING_LEN == 3);
};

// =============================================================================
// 2. Pure-Rust GPU Helpers + Symbolic-Differentiation Physics Primitives
// =============================================================================

#[gpu::helper]
pub fn hash_u32(v_in: u32) -> u32 {
    let mut v: u32 = v_in;
    v ^= v >> 16u32;
    v = v.wrapping_mul(0x7feb352du32);
    v ^= v >> 15u32;
    v = v.wrapping_mul(0x846ca68bu32);
    v ^= v >> 16u32;
    v
}

#[gpu::helper]
pub fn rand01(seed: u32) -> f32 {
    to_f32(hash_u32(seed) & 0x00FF_FFFFu32) * (1.0 / 16777216.0)
}

/// Spatiotemporal R2 quasi-random blue-noise pixel jitter using the plastic constant $\phi_2$.
#[gpu::helper]
pub fn r2_jitter(px: u32, py: u32, idx: u32) -> Vec2 {
    let sp_seed: u32 = px.wrapping_mul(1973u32) ^ py.wrapping_mul(9277u32) ^ 0x68bc21ebu32;
    let b0: f32 = rand01(sp_seed);
    let b1: f32 = rand01(sp_seed.wrapping_add(17u32));
    let fi: f32 = to_f32(idx & 1023u32) + 0.5;
    let jx: f32 = fract(b0 + fi * 0.75487767);
    let jy: f32 = fract(b1 + fi * 0.56984029);
    vec2(jx, jy)
}

/// Unpacks a 32-bit octahedral-encoded unit normal stored in `RtVertex::pos_oct.w` using `asuint`.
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
        let sx: f32 = if ex >= 0.0 { 1.0 } else { -1.0 };
        let sy: f32 = if ey >= 0.0 { 1.0 } else { -1.0 };
        rx = (1.0 - abs(ey)) * sx;
        ry = (1.0 - abs(ex)) * sy;
    }
    normalize(vec3(rx, ry, ez))
}

/// Octahedral normal encoder to `[-1, 1]^2` for full-precision `Rgba16Float` G-buffer storage.
#[gpu::helper]
pub fn oct_encode_vec2(n: Vec3) -> Vec2 {
    let l1: f32 = abs(n.x) + abs(n.y) + abs(n.z);
    let inv: f32 = 1.0 / l1.max(0.00001);
    let ox: f32 = n.x * inv;
    let oy: f32 = n.y * inv;
    let mut rx: f32 = ox;
    let mut ry: f32 = oy;
    if n.z < 0.0 {
        let sx: f32 = if ox >= 0.0 { 1.0 } else { -1.0 };
        let sy: f32 = if oy >= 0.0 { 1.0 } else { -1.0 };
        rx = (1.0 - abs(oy)) * sx;
        ry = (1.0 - abs(ox)) * sy;
    }
    vec2(rx, ry)
}

/// Octahedral normal decoder from `[-1, 1]^2` G-buffer channels.
#[gpu::helper]
pub fn oct_decode_vec2(e: Vec2) -> Vec3 {
    let ez: f32 = 1.0 - abs(e.x) - abs(e.y);
    let mut rx: f32 = e.x;
    let mut ry: f32 = e.y;
    if ez < 0.0 {
        let sx: f32 = if e.x >= 0.0 { 1.0 } else { -1.0 };
        let sy: f32 = if e.y >= 0.0 { 1.0 } else { -1.0 };
        rx = (1.0 - abs(e.y)) * sx;
        ry = (1.0 - abs(e.x)) * sy;
    }
    normalize(vec3(rx, ry, ez))
}

/// Rotates 3D vector `v` by unit quaternion `q = (qx, qy, qz, qw)`.
#[gpu::helper]
pub fn quat_rotate(q: Vec4, v: Vec3) -> Vec3 {
    let qv: Vec3 = q.xyz();
    let t: Vec3 = cross(qv, v) * 2.0;
    v + t * q.w + cross(qv, t)
}

/// Differentiable Schlick Fresnel scalar reflectance (differentiated on GPU w.r.t. `cos_t`).
#[gpu::helper]
pub fn fresnel_scalar(cos_t: f32, f0: f32) -> f32 {
    let m: f32 = (1.0 - cos_t).clamp(0.0, 1.0);
    let m2: f32 = m * m;
    let m5: f32 = m2 * m2 * m;
    f0 + (1.0 - f0) * m5
}

/// Differentiable GGX microfacet NDF $D(\mathbf{n}\cdot\mathbf{h}, \alpha)$ (differentiated w.r.t. `rough`).
#[gpu::helper]
pub fn ggx_ndf(ndh: f32, rough: f32) -> f32 {
    let r: f32 = rough.max(0.045);
    let a: f32 = r * r;
    let a2: f32 = a * a;
    let denom: f32 = ndh * ndh * (a2 - 1.0) + 1.0;
    a2 / (3.14159265 * denom * denom + 0.0001)
}

/// Analytic 3D torus signed distance field (differentiated on GPU w.r.t. `p` for exact $\nabla f(p)$).
#[gpu::helper]
pub fn torus_field_sdf(p: Vec3) -> f32 {
    let q: Vec2 = vec2(length(vec2(p.x, p.z)) - 1.65, p.y - 0.15);
    length(q) - 0.38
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
    let r: f32 = rough.max(0.045);
    let d: f32 = ggx_ndf(ndh, r);
    let k: f32 = (r + 1.0) * (r + 1.0) * 0.125;
    let g: f32 = (ndv / (ndv * (1.0 - k) + k)) * (ndl / (ndl * (1.0 - k) + k));
    let f: Vec3 = fresnel_schlick(vdh, f0);
    f * (d * g / (4.0 * ndv * ndl + 0.0001))
}

#[gpu::helper]
pub fn luma_hdr(c: Vec3) -> f32 {
    dot(c, vec3(0.2126, 0.7152, 0.0722))
}

/// Evaluates unshadowed direct lighting contribution from one area light sample (`<= 7` params).
#[gpu::helper]
pub fn eval_direct_light(
    n: Vec3,
    view_d: Vec3,
    l_dir: Vec3,
    dist: f32,
    albedo_rough: Vec4,
    f0_diff: Vec4,
    col_int: Vec4,
) -> Vec3 {
    let ndl: f32 = dot(n, l_dir).max(0.0);
    if ndl <= 0.0 {
        return Vec3::splat(0.0);
    }
    let att: f32 = col_int.w / (dist * dist + 0.42);
    let spec: Vec3 = ggx_spec(n, view_d, l_dir, albedo_rough.w, f0_diff.xyz());
    let diff: Vec3 = albedo_rough.xyz() * (f0_diff.w * (1.0 / 3.14159265));
    col_int.xyz() * (diff + spec) * (ndl * att)
}

/// Scalar target PDF $\hat{p}(x)$ for ReSTIR Weighted Reservoir Sampling over 16 area lights.
#[gpu::helper]
pub fn light_target_pdf(
    p: Vec3,
    n: Vec3,
    view_d: Vec3,
    albedo_rough: Vec4,
    f0_diff: Vec4,
    lt: PointLight,
) -> f32 {
    let to_l: Vec3 = lt.pos_radius.xyz() - p;
    let dist: f32 = length(to_l).max(0.05);
    let l_dir: Vec3 = to_l / dist;
    let contrib: Vec3 =
        eval_direct_light(n, view_d, l_dir, dist, albedo_rough, f0_diff, lt.color_intensity);
    luma_hdr(contrib)
}

/// Visualizes live GPU-synthesized symbolic derivatives (`D` key mode):
/// - warm gold/magenta = $|\partial D_{\text{GGX}} / \partial \text{roughness}|$
/// - electric cyan = $|\partial F / \partial \cos\theta|$
/// - floor field = normalized analytic $\nabla \text{torus\_field\_sdf}(p)$ contour bands.
#[gpu::helper]
pub fn diff_vis_color(
    df_dcost: f32,
    dd_drough: f32,
    sdf_grad: Vec3,
    sdf_val: f32,
    mat_kind: u32,
) -> Vec3 {
    let ggx_mag: f32 = (abs(dd_drough) * 0.18).clamp(0.0, 2.2);
    let fres_mag: f32 = (abs(df_dcost) * 0.65).clamp(0.0, 2.0);
    let mut glow: Vec3 =
        vec3(1.15, 0.35, 0.85) * ggx_mag + vec3(0.08, 0.92, 1.35) * fres_mag;
    if mat_kind == 4u32 {
        let g_dir: Vec3 = normalize(sdf_grad) * 0.5 + Vec3::splat(0.5);
        let ring: f32 = exp(-abs(fract(sdf_val * 2.2) - 0.5) * 16.0);
        let core: f32 = exp(-abs(sdf_val) * 3.5);
        glow += g_dir * (ring * 0.75 + core * 1.65);
    }
    glow
}

#[gpu::helper]
pub fn env_sky(d: Vec3) -> Vec3 {
    let t: f32 = (d.y * 0.5 + 0.5).clamp(0.0, 1.0);
    let zenith: Vec3 = vec3(0.022, 0.042, 0.105);
    let horizon: Vec3 = vec3(0.13, 0.18, 0.29);
    let ground: Vec3 = vec3(0.028, 0.033, 0.048);
    let mut sky: Vec3 = mix(horizon, zenith, pow(t, 0.65));
    if d.y < 0.0 {
        sky = mix(horizon * 0.65, ground, (-d.y).clamp(0.0, 1.0));
    }
    let key_dir: Vec3 = normalize(vec3(0.52, 0.68, 0.45));
    let key_d: f32 = dot(d, key_dir).max(0.0);
    sky += vec3(1.0, 0.90, 0.72) * (pow(key_d, 160.0) * 6.0 + pow(key_d, 14.0) * 0.45);
    let rim_dir: Vec3 = normalize(vec3(-0.72, 0.35, -0.58));
    let rim_d: f32 = dot(d, rim_dir).max(0.0);
    sky += vec3(0.28, 0.62, 1.0) * (pow(rim_d, 48.0) * 1.85 + pow(rim_d, 8.0) * 0.24);
    sky
}

#[gpu::helper]
pub fn checker_marble(p: Vec3) -> Vec4 {
    let tx: f32 = floor(p.x * 0.85);
    let tz: f32 = floor(p.z * 0.85);
    let fx: f32 = abs(p.x * 0.85 - tx - 0.5);
    let fz: f32 = abs(p.z * 0.85 - tz - 0.5);
    let sum_t: f32 = tx + tz;
    let parity: f32 = abs(sum_t - floor(sum_t * 0.5) * 2.0);
    let vein: f32 =
        0.5 + 0.5 * sin(p.x * 3.1 + sin(p.z * 2.4) * 1.7 + cos(p.x * 1.3 - p.z * 2.9));
    let dark_tile: Vec3 = mix(vec3(0.045, 0.052, 0.072), vec3(0.11, 0.13, 0.17), vein * 0.45);
    let light_tile: Vec3 = mix(vec3(0.20, 0.22, 0.27), vec3(0.32, 0.34, 0.39), vein * 0.35);
    let mut albedo: Vec3 = dark_tile;
    let mut rough: f32 = 0.06;
    if parity > 0.5 {
        albedo = light_tile;
        rough = 0.11;
    }
    if fx > 0.472 || fz > 0.472 {
        albedo = vec3(0.86, 0.68, 0.30);
        rough = 0.10;
    }
    vec4(albedo.x, albedo.y, albedo.z, rough)
}

#[gpu::helper]
pub fn beer_lambert(tint: Vec3, dist: f32) -> Vec3 {
    let absorb: Vec3 = (Vec3::splat(1.0) - tint) * 1.65;
    vec3(exp(-absorb.x * dist), exp(-absorb.y * dist), exp(-absorb.z * dist))
}

/// Extended-range ACES Filmic tone mapping preserving specular highlights up to `peak` (XDR EDR).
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
// 2b. CPU-Side Symbolic + Reverse-Mode AD Wrappers (GPU side synthesized via gpu::diff!)
// =============================================================================

#[derive(Copy, Clone, Debug)]
struct GgxNdfGrad {
    d_rough: f32,
}

#[derive(Copy, Clone, Debug)]
struct TorusFieldGrad {
    d_p: Vec3,
}

fn d_fresnel_scalar_d_cos_t(cos_t: f32, f0: f32) -> f32 {
    match eval_symbolic_grad_fn(
        &fresnel_scalar::IR,
        "cos_t",
        &[("cos_t", EvalVal::F32(cos_t)), ("f0", EvalVal::F32(f0))],
    ) {
        Ok(value) => value.as_f32().unwrap_or_else(|| {
            eprintln!("fresnel_scalar expected scalar cos_t gradient, got {value:?}");
            0.0
        }),
        Err(e) => {
            eprintln!("fresnel_scalar differentiation failed: {e}");
            0.0
        }
    }
}

fn bwd_ggx_ndf(ndh: f32, rough: f32, d_out: f32) -> GgxNdfGrad {
    let grads = eval_bwd_diff_fn(
        &ggx_ndf::IR,
        &[("ndh", EvalVal::F32(ndh)), ("rough", EvalVal::F32(rough))],
        EvalVal::F32(d_out),
    );
    let d_rough = match grads {
        Ok(g) => g.get("rough").and_then(EvalVal::as_f32).unwrap_or_else(|| {
            eprintln!("ggx_ndf expected scalar rough gradient, got {:?}", g.get("rough"));
            0.0
        }),
        Err(e) => {
            eprintln!("ggx_ndf differentiation failed: {e}");
            0.0
        }
    };
    GgxNdfGrad { d_rough }
}

fn bwd_torus_field_sdf(p: Vec3, d_out: f32) -> TorusFieldGrad {
    let grads =
        eval_bwd_diff_fn(&torus_field_sdf::IR, &[("p", EvalVal::Vec3(p))], EvalVal::F32(d_out));
    let d_p = match grads {
        Ok(g) => g.get("p").and_then(EvalVal::as_vec3).unwrap_or_else(|| {
            eprintln!("torus_field_sdf expected Vec3 p gradient, got {:?}", g.get("p"));
            Vec3::splat(0.0)
        }),
        Err(e) => {
            eprintln!("torus_field_sdf differentiation failed: {e}");
            Vec3::splat(0.0)
        }
    };
    TorusFieldGrad { d_p }
}

// =============================================================================
// 3. Three-Pass Pipelined Pure-Rust Compute Kernels (#[gpu::kernel(threads = (8, 8), ir)])
// =============================================================================

/// Pass 1: Hardware BVH Ray Tracing + ReSTIR RIS (16 area lights, 1 shadow ray) +
/// Cauchy RGB Spectral Diamond Dispersion + Russian Roulette + Symbolic Derivative Heatmap.
#[gpu::kernel(threads = (8, 8), ir)]
pub fn rt_trace_restir_pass(
    t: Thread,
    root: &RtFrameRoot,
    scene: &Tlas,
    vertices: &[RtVertex],
    indices: &[u32],
    meshes: &[MeshRange],
    instances: &[InstanceMeta],
    lights: &[PointLight],
    raw_tex: &Texture2dWrite,
    gbuf_tex: &Texture2dWrite,
) {
    let gid: UVec3 = t.global();
    let px: u32 = gid.x;
    let py: u32 = gid.y;
    let w: u32 = root.dims.x;
    let h: u32 = root.dims.y;
    if px >= w || py >= h {
        return;
    }

    let spp: u32 = root.dims.w.max(1u32);
    let frame_idx: u32 = root.dims.z;
    let diff_mode: u32 = root.flags.x;
    let aspect: f32 = to_f32(w) / to_f32(h);
    let mut accum: Vec3 = Vec3::splat(0.0);
    let mut gbuf_out: Vec4 = vec4(0.0, 0.0, 1000.0, 0.0);

    let mut s: u32 = 0u32;
    while s < spp {
        let sample_seed: u32 = frame_idx.wrapping_mul(17u32).wrapping_add(s.wrapping_mul(31u32));
        let seed_base: u32 =
            px.wrapping_mul(1973u32) ^ py.wrapping_mul(9277u32) ^ sample_seed.wrapping_mul(26699u32);
        let jit: Vec2 = r2_jitter(px, py, frame_idx.wrapping_mul(spp).wrapping_add(s));
        let ndc_x: f32 = ((to_f32(px) + jit.x) / to_f32(w)) * 2.0 - 1.0;
        let ndc_y: f32 = 1.0 - ((to_f32(py) + jit.y) / to_f32(h)) * 2.0;

        let mut ro: Vec3 = root.cam_pos.xyz();
        let mut rd: Vec3 = normalize(
            root.cam_fwd.xyz()
                + root.cam_right.xyz() * (ndc_x * aspect * 0.56)
                + root.cam_up.xyz() * (ndc_y * 0.56),
        );
        let mut throughput: Vec3 = Vec3::splat(1.0);
        let mut radiance: Vec3 = Vec3::splat(0.0);
        let mut spec_ch: u32 = 3u32;

        let mut bounce: u32 = 0u32;
        while bounce < 6u32 {
            let hit: RtHit = scene.trace_closest(ro, rd, 0.0015, 80.0, 0xFFu32);
            if hit.hit == 0u32 {
                radiance += throughput * env_sky(rd);
                break;
            }

            let meta: InstanceMeta = at(instances, hit.instance_id);
            let mr: MeshRange = at(meshes, meta.flags.x);
            let base_i: u32 = mr.offsets.y + hit.primitive_id * 3u32;
            let i0: u32 = mr.offsets.x + at(indices, base_i);
            let i1: u32 = mr.offsets.x + at(indices, base_i + 1u32);
            let i2: u32 = mr.offsets.x + at(indices, base_i + 2u32);

            let bu: f32 = hit.bary.x;
            let bv: f32 = hit.bary.y;
            let bw: f32 = 1.0 - bu - bv;
            let n0: Vec3 = oct_decode(at(vertices, i0).pos_oct.w);
            let n1: Vec3 = oct_decode(at(vertices, i1).pos_oct.w);
            let n2: Vec3 = oct_decode(at(vertices, i2).pos_oct.w);
            let obj_n: Vec3 = normalize(n0 * bw + n1 * bu + n2 * bv);
            let world_n: Vec3 = normalize(quat_rotate(meta.quat, obj_n));

            let p: Vec3 = ro + rd * hit.t;
            let front: bool = dot(world_n, rd) < 0.0;
            let mut n: Vec3 = world_n;
            if !front {
                n = -world_n;
            }
            let view_d: Vec3 = -rd;
            let mat_kind: u32 = meta.flags.y;

            let mut albedo: Vec3 = meta.albedo_rough.xyz();
            let mut rough: f32 = meta.albedo_rough.w;
            let mut f0: Vec3 = Vec3::splat(0.04);
            let mut diff_scale: f32 = 1.0;

            if bounce == 0u32 && s == 0u32 {
                let g_oct: Vec2 = oct_encode_vec2(n);
                gbuf_out = vec4(g_oct.x, g_oct.y, hit.t, rough + to_f32(mat_kind) * 2.0);
            }

            match mat_kind {
                3u32 => {
                    radiance += throughput * meta.emissive_ior.xyz();
                    break;
                }
                2u32 => {
                    let mut ior: f32 = meta.emissive_ior.w.max(0.0001);
                    if ior > 2.0 {
                        if spec_ch == 3u32 {
                            let pick_c: u32 = hash_u32(seed_base.wrapping_add(bounce * 53u32)) % 3u32;
                            spec_ch = pick_c;
                            if pick_c == 0u32 {
                                throughput *= vec3(3.0, 0.0, 0.0);
                            } else if pick_c == 1u32 {
                                throughput *= vec3(0.0, 3.0, 0.0);
                            } else {
                                throughput *= vec3(0.0, 0.0, 3.0);
                            }
                        }
                        if spec_ch == 0u32 {
                            ior = 2.38;
                        } else if spec_ch == 1u32 {
                            ior = 2.42;
                        } else {
                            ior = 2.48;
                        }
                    }
                    let mut eta: f32 = ior;
                    if front {
                        eta = 1.0 / ior;
                    } else {
                        throughput *= beer_lambert(albedo, hit.t);
                    }
                    let cos_i: f32 = dot(view_d, n).clamp(0.0, 1.0);
                    let r0_s: f32 = (1.0 - ior) / (1.0 + ior);
                    let fres: f32 = fresnel_scalar(cos_i, r0_s * r0_s);
                    let refr_d: Vec3 = refract(rd, n, eta);
                    let tir: bool = dot(refr_d, refr_d) < 0.0001;
                    let pick_f: f32 = rand01(seed_base.wrapping_add(bounce * 97u32));
                    if tir || pick_f < fres {
                        ro = p + n * 0.002;
                        rd = normalize(reflect(rd, n));
                    } else {
                        ro = p - n * 0.002;
                        rd = normalize(refr_d);
                    }
                    bounce += 1u32;
                    continue;
                }
                4u32 => {
                    let cm: Vec4 = checker_marble(p);
                    albedo = cm.xyz();
                    rough = cm.w;
                    f0 = Vec3::splat(0.04);
                    diff_scale = 1.0;
                }
                1u32 => {
                    f0 = albedo;
                    diff_scale = 0.0;
                }
                0u32 => {
                    f0 = Vec3::splat(0.04);
                    diff_scale = 1.0;
                }
                _ => {
                    f0 = Vec3::splat(0.04);
                    diff_scale = 1.0;
                }
            }

            let sun_l: Vec3 = normalize(vec3(0.52, 0.68, 0.45));
            if diff_mode != 0u32 && bounce == 0u32 {
                let ndv_d: f32 = dot(n, view_d).clamp(0.001, 0.999);
                let h_d: Vec3 = normalize(view_d + sun_l);
                let ndh_d: f32 = dot(n, h_d).clamp(0.0, 1.0);
                let f0_s: f32 = (f0.x + f0.y + f0.z) * 0.33333334;
                let df_dc: f32 = d_fresnel_scalar_d_cos_t(ndv_d, f0_s);
                let dd_dr: f32 = bwd_ggx_ndf(ndh_d, rough, 1.0).d_rough;
                let sdf_g: Vec3 = bwd_torus_field_sdf(p, 1.0).d_p;
                let sdf_v: f32 = torus_field_sdf(p);
                radiance += throughput * diff_vis_color(df_dc, dd_dr, sdf_g, sdf_v, mat_kind);
            }

            let p_off: Vec3 = p + n * 0.0025;
            let j_seed: u32 = seed_base.wrapping_add(bounce * 131u32);
            let ar_pack: Vec4 = vec4(albedo.x, albedo.y, albedo.z, rough);
            let f0_pack: Vec4 = vec4(f0.x, f0.y, f0.z, diff_scale);

            // ReSTIR-style Weighted Reservoir Sampling (RIS) across 6 random candidates of 16 lights -> 1 shadow ray!
            let mut w_sum: f32 = 0.0;
            let mut best_li: u32 = 0u32;
            let mut best_phat: f32 = 0.0;
            for cand in 0u32..6u32 {
                let li: u32 = hash_u32(j_seed.wrapping_add(cand * 73u32)) & 15u32;
                let lt: PointLight = at(lights, li);
                let phat: f32 = light_target_pdf(p_off, n, view_d, ar_pack, f0_pack, lt);
                let wi: f32 = phat * 16.0;
                w_sum += wi;
                if w_sum > 0.0 && rand01(j_seed.wrapping_add(cand * 97u32 + 5u32)) * w_sum < wi {
                    best_li = li;
                    best_phat = phat;
                }
            }
            if best_phat > 0.0001 {
                let w_res: f32 = (w_sum * (1.0 / 6.0)) / best_phat;
                let win_lt: PointLight = at(lights, best_li);
                let l_jit: Vec3 = vec3(
                    rand01(j_seed.wrapping_add(41u32)) - 0.5,
                    rand01(j_seed.wrapping_add(42u32)) - 0.5,
                    rand01(j_seed.wrapping_add(43u32)) - 0.5,
                ) * (win_lt.pos_radius.w * 0.85);
                let to_l: Vec3 = win_lt.pos_radius.xyz() + l_jit - p_off;
                let dist_l: f32 = length(to_l).max(0.05);
                let l_dir: Vec3 = to_l / dist_l;
                let tmax_s: f32 = (dist_l - win_lt.pos_radius.w - 0.04).max(0.01);
                if dot(n, l_dir) > 0.0 && !scene.trace_occluded(p_off, l_dir, 0.002, tmax_s, 0xFFu32) {
                    let dl: Vec3 = eval_direct_light(
                        n,
                        view_d,
                        l_dir,
                        dist_l,
                        ar_pack,
                        f0_pack,
                        win_lt.color_intensity,
                    );
                    radiance += throughput * dl * w_res;
                }
            }

            // Key studio sun light
            let ndls: f32 = dot(n, sun_l).max(0.0);
            if ndls > 0.0 && !scene.trace_occluded(p_off, sun_l, 0.002, 50.0, 0xFFu32) {
                let specs: Vec3 = ggx_spec(n, view_d, sun_l, rough, f0);
                let diffs: Vec3 = albedo * (diff_scale * (1.0 / 3.14159265));
                radiance += throughput * vec3(1.0, 0.94, 0.84) * (diffs + specs) * (ndls * 2.1);
            }

            if diff_scale > 0.0 {
                let amb_sky: Vec3 =
                    mix(vec3(0.025, 0.03, 0.045), vec3(0.10, 0.14, 0.22), n.y * 0.5 + 0.5);
                radiance += throughput * albedo * amb_sky * 0.32;
            }

            // Specular reflection bounce + unbiased Russian Roulette from bounce 2 onward
            let ndv: f32 = dot(n, view_d).max(0.0);
            let fres_refl: Vec3 = fresnel_schlick(ndv, f0);
            let mut refl_weight: Vec3 = fres_refl;
            if mat_kind == 4u32 {
                refl_weight = fres_refl * 0.85 + Vec3::splat(0.18);
            } else if mat_kind == 0u32 {
                refl_weight = fres_refl * 0.65;
            }
            throughput *= refl_weight;
            if bounce >= 2u32 {
                let p_surv: f32 =
                    throughput.x.max(throughput.y).max(throughput.z).clamp(0.05, 0.95);
                if rand01(j_seed.wrapping_add(29u32)) > p_surv {
                    break;
                }
                throughput *= 1.0 / p_surv;
            }

            let mut next_d: Vec3 = reflect(rd, n);
            if rough > 0.05 {
                let r_jit: Vec3 = vec3(
                    rand01(j_seed.wrapping_add(11u32)) - 0.5,
                    rand01(j_seed.wrapping_add(12u32)) - 0.5,
                    rand01(j_seed.wrapping_add(13u32)) - 0.5,
                ) * (rough * 0.24);
                next_d = normalize(next_d + r_jit);
                if dot(next_d, n) <= 0.0 {
                    next_d = reflect(rd, n);
                }
            }
            ro = p_off;
            rd = normalize(next_d);
            bounce += 1u32;
        }

        accum += radiance;
        s += 1u32;
    }

    let avg: Vec3 = accum * (1.0 / to_f32(spp));
    raw_tex.store(uvec2(px, py), vec4(avg.x, avg.y, avg.z, 1.0));
    gbuf_tex.store(uvec2(px, py), gbuf_out);
}

/// Pass 2: 3×3 Edge-Stopping À-Trous Spatial Filter + Neighborhood-Clamped Temporal SVGF EMA.
#[gpu::kernel(threads = (8, 8), ir)]
pub fn svgf_denoise_pass(
    t: Thread,
    root: &RtFrameRoot,
    raw_tex: &Texture2d,
    gbuf_tex: &Texture2d,
    hist_in: &Texture2d,
    hist_out: &Texture2dWrite,
) {
    let gid: UVec3 = t.global();
    let px: u32 = gid.x;
    let py: u32 = gid.y;
    let w: u32 = root.dims.x;
    let h: u32 = root.dims.y;
    if px >= w || py >= h {
        return;
    }

    let c_raw: Vec4 = raw_tex.load_texel(uvec2(px, py));
    if root.flags.y == 0u32 {
        hist_out.store(uvec2(px, py), vec4(c_raw.x, c_raw.y, c_raw.z, 1.0));
        return;
    }

    let c_col: Vec3 = c_raw.xyz();
    let c_gbuf: Vec4 = gbuf_tex.load_texel(uvec2(px, py));
    let c_n: Vec3 = oct_decode_vec2(c_gbuf.xy());
    let c_d: f32 = c_gbuf.z;
    let c_luma: f32 = luma_hdr(c_col);
    let is_sky: bool = c_d > 500.0;

    let mut filt_sum: Vec3 = Vec3::splat(0.0);
    let mut w_total: f32 = 0.0;
    let mut nb_min: Vec3 = c_col;
    let mut nb_max: Vec3 = c_col;

    for dy in 0u32..3u32 {
        let ny: u32 = ((py + dy).max(1u32) - 1u32).min(h - 1u32);
        for dx in 0u32..3u32 {
            let nx: u32 = ((px + dx).max(1u32) - 1u32).min(w - 1u32);
            let n_col: Vec3 = raw_tex.load_texel(uvec2(nx, ny)).xyz();
            let n_gbuf: Vec4 = gbuf_tex.load_texel(uvec2(nx, ny));
            nb_min = nb_min.min(n_col);
            nb_max = nb_max.max(n_col);

            let mut k_w: f32 = 0.0625;
            if dx == 1u32 && dy == 1u32 {
                k_w = 0.25;
            } else if dx == 1u32 || dy == 1u32 {
                k_w = 0.125;
            }

            let mut w_n: f32 = 1.0;
            if !is_sky {
                let n_n: Vec3 = oct_decode_vec2(n_gbuf.xy());
                w_n = pow(dot(c_n, n_n).max(0.0), 32.0);
            }
            let w_z: f32 = exp(-abs(c_d - n_gbuf.z) / (c_d * 0.06 + 0.05));
            let w_l: f32 = exp(-abs(c_luma - luma_hdr(n_col)) / (c_luma * 0.45 + 0.35));
            let w_i: f32 = k_w * w_n * w_z * w_l;
            filt_sum += n_col * w_i;
            w_total += w_i;
        }
    }

    let spatial: Vec3 = filt_sum * (1.0 / w_total.max(0.0001));
    let prev_raw: Vec4 = hist_in.load_texel(uvec2(px, py));
    let prev_clamped: Vec3 =
        prev_raw.xyz().clamp(nb_min * 0.85, nb_max * 1.15 + Vec3::splat(0.02));

    let mut alpha: f32 = 0.14;
    if root.tuning.w > 0.5 {
        alpha = 0.45;
    }
    if root.dims.z == 0u32 || prev_raw.w < 0.5 {
        alpha = 1.0;
    }
    let out_col: Vec3 = mix(prev_clamped, spatial, alpha);
    hist_out.store(uvec2(px, py), vec4(out_col.x, out_col.y, out_col.z, 1.0));
}

/// Pass 3: Extended-Range ACES XDR HDR Tone Mapping directly into `CAMetalDrawable.texture`.
#[gpu::kernel(threads = (8, 8), ir)]
pub fn xdr_present_pass(
    t: Thread,
    root: &RtFrameRoot,
    hist_tex: &Texture2d,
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

    let hdr: Vec3 = hist_tex.load_texel(uvec2(px, py)).xyz();
    let mut peak: f32 = 1.0;
    if root.flags.z != 0u32 {
        peak = root.tuning.y.clamp(1.0, 4.0);
    }
    let mapped: Vec3 = aces_hdr_tonemap(hdr * 1.15, peak);
    let p3: Vec3 = linear_srgb_to_p3(mapped).max(Vec3::splat(0.0));
    out_tex.store(uvec2(px, py), vec4(p3.x, p3.y, p3.z, 1.0));
}

/// Unified pure-Rust ShaderModule compiled directly to Metal 3.2 MSL via `gpu::emit::emit_msl`
/// (+ exact symbolic derivatives injected from `gpu::diff::emit_msl_symbolic_grad`).
const RT_SHADER_MODULE: ShaderModule<'static> = ShaderModule {
    structs: &[
        RtVertex::IR,
        MeshRange::IR,
        InstanceMeta::IR,
        PointLight::IR,
        RtFrameRoot::IR,
    ],
    helpers: &[
        hash_u32::IR,
        rand01::IR,
        r2_jitter::IR,
        oct_decode::IR,
        oct_encode_vec2::IR,
        oct_decode_vec2::IR,
        quat_rotate::IR,
        fresnel_scalar::IR,
        ggx_ndf::IR,
        torus_field_sdf::IR,
        fresnel_schlick::IR,
        ggx_spec::IR,
        luma_hdr::IR,
        eval_direct_light::IR,
        light_target_pdf::IR,
        diff_vis_color::IR,
        env_sky::IR,
        checker_marble::IR,
        beer_lambert::IR,
        aces_hdr_tonemap::IR,
        linear_srgb_to_p3::IR,
    ],
    entries: &[
        IrEntry {
            desc: &rt_trace_restir_pass::ENTRY,
            param_types: &[
                IrTy::Void,                   // t: Thread
                IrTy::Struct("RtFrameRoot"),  // root: &RtFrameRoot
                IrTy::Void,                   // scene: &Tlas
                IrTy::Struct("RtVertex"),     // vertices: &[RtVertex]
                IrTy::U32,                    // indices: &[u32]
                IrTy::Struct("MeshRange"),    // meshes: &[MeshRange]
                IrTy::Struct("InstanceMeta"), // instances: &[InstanceMeta]
                IrTy::Struct("PointLight"),   // lights: &[PointLight]
                IrTy::Void,                   // raw_tex: &Texture2dWrite
                IrTy::Void,                   // gbuf_tex: &Texture2dWrite
            ],
            body: rt_trace_restir_pass::IR_BODY,
        },
        IrEntry {
            desc: &svgf_denoise_pass::ENTRY,
            param_types: &[
                IrTy::Void,                  // t: Thread
                IrTy::Struct("RtFrameRoot"), // root: &RtFrameRoot
                IrTy::Void,                  // raw_tex: &Texture2d
                IrTy::Void,                  // gbuf_tex: &Texture2d
                IrTy::Void,                  // hist_in: &Texture2d
                IrTy::Void,                  // hist_out: &Texture2dWrite
            ],
            body: svgf_denoise_pass::IR_BODY,
        },
        IrEntry {
            desc: &xdr_present_pass::ENTRY,
            param_types: &[
                IrTy::Void,                  // t: Thread
                IrTy::Struct("RtFrameRoot"), // root: &RtFrameRoot
                IrTy::Void,                  // hist_tex: &Texture2d
                IrTy::Void,                  // out_tex: &Texture2dWrite
            ],
            body: xdr_present_pass::IR_BODY,
        },
    ],
};

// =============================================================================
// 4. Host Octahedral Packing, Quaternion Transforms & Procedural 3D Meshes
// =============================================================================

/// Packs a unit 3D normal into two 16-bit signed-centered halfwords whose 32-bit pattern is
/// guaranteed to be a finite normal IEEE-754 `f32` (never NaN/Inf/subnormal) when stored in
/// `RtVertex::pos_oct.w` via `asfloat`.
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
    // Round before biasing. Both lanes are exact integers in 384..=32384.
    let pack = |v: f32| to_u32((v.clamp(-1.0, 1.0) * 16000.0).round() + 16384.0);
    pack(ox) | (pack(oy) << 16)
}

#[inline]
fn make_vertex(pos: [f32; 3], n: [f32; 3]) -> RtVertex {
    let packed = oct_encode(normalize(vec3(n[0], n[1], n[2])));
    RtVertex { pos_oct: vec4(pos[0], pos[1], pos[2], asfloat(packed)) }
}

fn push_box(
    verts: &mut Vec<RtVertex>,
    idxs: &mut Vec<u32>,
    next_vertex: &mut u32,
    center: [f32; 3],
    half: [f32; 3],
) {
    let [cx, cy, cz] = center;
    let [hx, hy, hz] = half;
    let faces: [([f32; 3], [[f32; 3]; 4]); 6] = [
        (
            [0.0, 1.0, 0.0],
            [
                [cx - hx, cy + hy, cz - hz],
                [cx - hx, cy + hy, cz + hz],
                [cx + hx, cy + hy, cz + hz],
                [cx + hx, cy + hy, cz - hz],
            ],
        ),
        (
            [0.0, -1.0, 0.0],
            [
                [cx - hx, cy - hy, cz + hz],
                [cx - hx, cy - hy, cz - hz],
                [cx + hx, cy - hy, cz - hz],
                [cx + hx, cy - hy, cz + hz],
            ],
        ),
        (
            [0.0, 0.0, 1.0],
            [
                [cx - hx, cy - hy, cz + hz],
                [cx + hx, cy - hy, cz + hz],
                [cx + hx, cy + hy, cz + hz],
                [cx - hx, cy + hy, cz + hz],
            ],
        ),
        (
            [0.0, 0.0, -1.0],
            [
                [cx + hx, cy - hy, cz - hz],
                [cx - hx, cy - hy, cz - hz],
                [cx - hx, cy + hy, cz - hz],
                [cx + hx, cy + hy, cz - hz],
            ],
        ),
        (
            [1.0, 0.0, 0.0],
            [
                [cx + hx, cy - hy, cz + hz],
                [cx + hx, cy - hy, cz - hz],
                [cx + hx, cy + hy, cz - hz],
                [cx + hx, cy + hy, cz + hz],
            ],
        ),
        (
            [-1.0, 0.0, 0.0],
            [
                [cx - hx, cy - hy, cz - hz],
                [cx - hx, cy - hy, cz + hz],
                [cx - hx, cy + hy, cz + hz],
                [cx - hx, cy + hy, cz - hz],
            ],
        ),
    ];
    for (n, corners) in faces {
        let local_base = *next_vertex;
        *next_vertex += 4;
        for c in corners {
            verts.push(make_vertex(c, n));
        }
        idxs.extend_from_slice(&[
            local_base,
            local_base + 1,
            local_base + 2,
            local_base,
            local_base + 2,
            local_base + 3,
        ]);
    }
}

fn build_gallery_floor(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) {
    let y = -1.15;
    let s = 18.0;
    let corners = [[-s, y, -s], [-s, y, s], [s, y, s], [s, y, -s]];
    for c in corners {
        verts.push(make_vertex(c, [0.0, 1.0, 0.0]));
    }
    idxs.extend_from_slice(&[0, 1, 2, 0, 2, 3]);
}

fn build_gallery_pillars(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) {
    let mut next_vertex = 0;
    push_box(verts, idxs, &mut next_vertex, [0.0, -1.03, 0.0], [1.15, 0.12, 1.15]);
    push_box(verts, idxs, &mut next_vertex, [0.0, -0.86, 0.0], [0.85, 0.06, 0.85]);
    for k in 0u8..6 {
        let ang = f32::from(k) * (TAU / 6.0) + 0.35;
        let r = 5.4;
        let x = r * ang.cos();
        let z = r * ang.sin();
        push_box(verts, idxs, &mut next_vertex, [x, 0.95, z], [0.34, 2.1, 0.34]);
        push_box(verts, idxs, &mut next_vertex, [x, -1.02, z], [0.48, 0.13, 0.48]);
    }
}

fn build_uv_sphere(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) {
    let (seg_u, seg_v) = (64_u32, 32_u32);
    for iv in 0..=seg_v {
        let phi = PI * to_f32(iv) / to_f32(seg_v);
        let sin_p = phi.sin();
        let cos_p = phi.cos();
        for iu in 0..=seg_u {
            let theta = TAU * to_f32(iu) / to_f32(seg_u);
            let x = sin_p * theta.cos();
            let y = cos_p;
            let z = sin_p * theta.sin();
            verts.push(make_vertex([x, y, z], [x, y, z]));
        }
    }
    let row = seg_u + 1;
    for iv in 0..seg_v {
        for iu in 0..seg_u {
            let a = iv * row + iu;
            let b = a + row;
            idxs.extend_from_slice(&[a, b, a + 1, a + 1, b, b + 1]);
        }
    }
}

fn build_torus_knot(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) {
    let (seg_u, seg_v) = (160_u32, 32_u32);
    let knot_pos = |t: f32| -> Vec3 {
        let p = 2.0_f32;
        let q = 3.0_f32;
        let r = 0.68 + 0.24 * (q * t).cos();
        vec3(r * (p * t).cos(), 0.34 * (q * t).sin(), r * (p * t).sin())
    };
    let tube_r = 0.21_f32;

    for iu in 0..=seg_u {
        let t = TAU * to_f32(iu) / to_f32(seg_u);
        let c = knot_pos(t);
        let tangent = normalize(knot_pos(t + 0.002) - knot_pos(t - 0.002));
        let up = vec3(0.0, 1.0, 0.0);
        let mut n = cross(tangent, up);
        if length(n) < 1e-4 {
            n = cross(tangent, vec3(1.0, 0.0, 0.0));
        }
        n = normalize(n);
        let b = normalize(cross(tangent, n));

        for iv in 0..=seg_v {
            let a = TAU * to_f32(iv) / to_f32(seg_v);
            let dir = normalize(n * a.cos() + b * a.sin());
            let p = c + dir * tube_r;
            verts.push(make_vertex([p.x, p.y, p.z], [dir.x, dir.y, dir.z]));
        }
    }
    let row = seg_v + 1;
    for iu in 0..seg_u {
        for iv in 0..seg_v {
            let a = iu * row + iv;
            let b = a + row;
            idxs.extend_from_slice(&[a, b, a + 1, a + 1, b, b + 1]);
        }
    }
}

fn build_crystal_gem(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) {
    let top = vec3(0.0, 1.35, 0.0);
    let bot = vec3(0.0, -1.35, 0.0);
    let mut ring = [Vec3::splat(0.0); 6];
    for (k, slot) in ring.iter_mut().enumerate() {
        let a = f32_from_usize(k) * (TAU / 6.0);
        *slot = vec3(a.cos() * 0.72, 0.0, a.sin() * 0.72);
    }
    let mut next_vertex = 0;
    let mut push_tri = |a: Vec3, b: Vec3, c: Vec3| {
        let n = normalize(cross(b - a, c - a));
        let base = next_vertex;
        next_vertex += 3;
        for p in [a, b, c] {
            verts.push(make_vertex([p.x, p.y, p.z], [n.x, n.y, n.z]));
        }
        idxs.extend_from_slice(&[base, base + 1, base + 2]);
    };
    for k in 0..6 {
        let next = (k + 1) % 6;
        push_tri(top, ring[next], ring[k]);
        push_tri(bot, ring[k], ring[next]);
    }
}

/// Builds a Metal 4×3 column-major affine transform AND the exact matching unit quaternion `q = q_y * q_x`
/// so hardware BVH geometry and GPU `quat_rotate` normals agree to 1 ULP.
fn make_transform_quat(pos: [f32; 3], rot_y: f32, rot_x: f32, scale: f32) -> ([[f32; 3]; 4], Vec4) {
    let (sy, cy) = (rot_y * 0.5).sin_cos();
    let (sx, cx) = (rot_x * 0.5).sin_cos();
    // q = (0, sy, 0, cy) * (sx, 0, 0, cx)
    let q = normalize(vec4(cy * sx, sy * cx, -sy * sx, cy * cx));
    let (x, y, z, w) = (q.x, q.y, q.z, q.w);
    let c0 = [1.0 - 2.0 * (y * y + z * z), 2.0 * (x * y + w * z), 2.0 * (x * z - w * y)];
    let c1 = [2.0 * (x * y - w * z), 1.0 - 2.0 * (x * x + z * z), 2.0 * (y * z + w * x)];
    let c2 = [2.0 * (x * z + w * y), 2.0 * (y * z - w * x), 1.0 - 2.0 * (x * x + y * y)];
    let mat = [
        [c0[0] * scale, c0[1] * scale, c0[2] * scale],
        [c1[0] * scale, c1[1] * scale, c1[2] * scale],
        [c2[0] * scale, c2[1] * scale, c2[2] * scale],
        pos,
    ];
    (mat, q)
}

/// Allocates the 4 GPU-private `Rgba16Float` offscreen attachments for the 3-pass pipeline.
fn alloc_pipeline_textures(
    metal: &MetalDevice,
    w: u32,
    h: u32,
) -> Result<(MetalTexture2d, MetalTexture2d, [MetalTexture2d; 2]), String> {
    let raw = metal
        .new_texture_2d(w, h, MetalTexFormat::Rgba16Float)
        .map_err(|e| format!("raw_tex alloc ({w}x{h}) failed: {e}"))?;
    let gbuf = metal
        .new_texture_2d(w, h, MetalTexFormat::Rgba16Float)
        .map_err(|e| format!("gbuf_tex alloc ({w}x{h}) failed: {e}"))?;
    let h0 = metal
        .new_texture_2d(w, h, MetalTexFormat::Rgba16Float)
        .map_err(|e| format!("hist_tex[0] alloc ({w}x{h}) failed: {e}"))?;
    let h1 = metal
        .new_texture_2d(w, h, MetalTexFormat::Rgba16Float)
        .map_err(|e| format!("hist_tex[1] alloc ({w}x{h}) failed: {e}"))?;
    Ok((raw, gbuf, [h0, h1]))
}

// =============================================================================
// 5. Live 120 Hz ProMotion XDR HDR Hardware Ray-Tracing Main Loop
// =============================================================================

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
    if !metal.supports_raytracing() {
        return Err("GPU reports supportsRaytracing == false (refusing CPU fallback)".into());
    }
    let gpu_name = metal.info().name.as_str().to_owned();

    // 1. Emit pure-Rust Shader IR -> Metal 3.2 MSL + exact symbolic derivatives from `gpu::diff`!
    let mut msl_src = String::with_capacity(32 * 1024);
    emit_msl(&RT_SHADER_MODULE, &mut msl_src)
        .map_err(|e| format!("Rust -> MSL emission failed: {e}"))?;

    let mut diff_msl = String::with_capacity(8 * 1024);
    emit_msl_symbolic_grad(&fresnel_scalar::IR, "cos_t", &mut diff_msl)
        .map_err(|e| format!("emit_msl_symbolic_grad(fresnel_scalar) failed: {e}"))?;
    diff_msl.push('\n');
    emit_msl_bwd_diff(&fresnel_scalar::IR, &mut diff_msl)
        .map_err(|e| format!("emit_msl_bwd_diff(fresnel_scalar) failed: {e}"))?;
    diff_msl.push('\n');
    emit_msl_bwd_diff(&fresnel_schlick::IR, &mut diff_msl)
        .map_err(|e| format!("emit_msl_bwd_diff(fresnel_schlick) failed: {e}"))?;
    diff_msl.push('\n');
    emit_msl_bwd_diff(&ggx_ndf::IR, &mut diff_msl)
        .map_err(|e| format!("emit_msl_bwd_diff(ggx_ndf) failed: {e}"))?;
    diff_msl.push('\n');
    emit_msl_bwd_diff(&torus_field_sdf::IR, &mut diff_msl)
        .map_err(|e| format!("emit_msl_bwd_diff(torus_field_sdf) failed: {e}"))?;
    diff_msl.push('\n');

    // Verify CPU reverse-mode AD evaluator live against the multi-parameter PBR Fresnel shader IR.
    let _fresnel_bwd_probe = eval_bwd_diff_fn(
        &fresnel_schlick::IR,
        &[("cos_t", EvalVal::F32(0.5)), ("f0", EvalVal::Vec3(vec3(0.98, 0.76, 0.34)))],
        EvalVal::Vec3(vec3(0.2126, 0.7152, 0.0722)),
    )
    .map_err(|e| format!("eval_bwd_diff_fn(fresnel_schlick) failed: {e}"))?;

    let insert_at = msl_src
        .find("// workgroup_size")
        .ok_or_else(|| "emitted MSL missing compute kernel marker".to_owned())?;
    msl_src.insert_str(insert_at, &diff_msl);
    let msl_bytes = msl_src.len();
    let diff_bytes = diff_msl.len();

    let kernel_rt = metal
        .compile_msl_with_version(
            &msl_src,
            rt_trace_restir_pass::ENTRY.name,
            MetalLanguageVersion::V3_2,
        )
        .map_err(|e| {
            format!("Metal 3.2 RT kernel compile failed: {e}\n--- emitted MSL ---\n{msl_src}")
        })?;
    let kernel_svgf = metal
        .compile_msl_with_version(
            &msl_src,
            svgf_denoise_pass::ENTRY.name,
            MetalLanguageVersion::V3_2,
        )
        .map_err(|e| format!("Metal 3.2 SVGF kernel compile failed: {e}"))?;
    let kernel_xdr = metal
        .compile_msl_with_version(
            &msl_src,
            xdr_present_pass::ENTRY.name,
            MetalLanguageVersion::V3_2,
        )
        .map_err(|e| format!("Metal 3.2 XDR present kernel compile failed: {e}"))?;

    // 2. Build 5 smooth meshes (16-byte RtVertex) and hardware-compacted BLAS BVHs!
    let mut vertices: Vec<RtVertex> = Vec::with_capacity(20_000);
    let mut indices: Vec<u32> = Vec::with_capacity(80_000);

    let mut append_mesh = |build: fn(&mut Vec<RtVertex>, &mut Vec<u32>)| -> Result<_, String> {
        let v0 = u32::try_from(vertices.len()).map_err(|_| "vertex offset exceeds u32")?;
        let i0 = u32::try_from(indices.len()).map_err(|_| "index offset exceeds u32")?;
        build(&mut vertices, &mut indices);
        u32::try_from(vertices.len()).map_err(|_| "vertex count exceeds u32")?;
        let end = u32::try_from(indices.len()).map_err(|_| "index count exceeds u32")?;
        let count = end - i0;
        if count == 0 || count % 3 != 0 {
            return Err(format!("invalid triangle index count {count} at offset {i0}"));
        }
        let tris = count / 3;
        Ok((MeshRange { offsets: uvec4(v0, i0, tris, 0) }, to_usize(tris)))
    };
    let (m_floor, t_floor) = append_mesh(build_gallery_floor)?;
    let (m_pillars, t_pillars) = append_mesh(build_gallery_pillars)?;
    let (m_knot, t_knot) = append_mesh(build_torus_knot)?;
    let (m_sphere, t_sphere) = append_mesh(build_uv_sphere)?;
    let (m_gem, t_gem) = append_mesh(build_crystal_gem)?;
    let meshes = [m_floor, m_pillars, m_knot, m_sphere, m_gem];

    let vtx_stride = core::mem::size_of::<RtVertex>();
    let vtx_buf: MetalBuf<RtVertex> = metal
        .new_typed_buffer_from_slice(&vertices)
        .map_err(|e| format!("typed vertex buffer alloc failed: {e}"))?;
    let idx_buf: MetalBuf<u32> = metal
        .new_typed_buffer_from_slice(&indices)
        .map_err(|e| format!("typed index buffer alloc failed: {e}"))?;
    let mesh_buf: MetalBuf<MeshRange> = metal
        .new_typed_buffer_from_slice(&meshes)
        .map_err(|e| format!("typed mesh buffer alloc failed: {e}"))?;

    let build_compacted_blas =
        |mr: MeshRange, tris: usize| -> Result<(MetalAccelStruct, usize), String> {
            let mesh_indices = indices
                .get(to_usize(mr.offsets.y)..)
                .and_then(|tail| tail.get(..tris.checked_mul(3)?))
                .ok_or("BLAS index range exceeds the scene")?;
            let last = mesh_indices.iter().copied().max().ok_or("empty BLAS")?;
            let mesh_vertices = vertices
                .get(to_usize(mr.offsets.x)..)
                .and_then(|tail| tail.get(..=to_usize(last)))
                .ok_or("BLAS vertex range exceeds the scene")?;
            let vb = metal
                .new_typed_buffer_from_slice(mesh_vertices)
                .map_err(|e| format!("BLAS vertex buffer alloc failed: {e}"))?;
            let ib = metal
                .new_typed_buffer_from_slice(mesh_indices)
                .map_err(|e| format!("BLAS index buffer alloc failed: {e}"))?;
            metal
                .build_compacted_triangle_blas(vb.raw_buffer_ref(), vtx_stride, ib.raw_buffer_ref(), tris)
                .map_err(|e| format!("build_compacted_triangle_blas failed: {e}"))
        };

    let (blas_floor, raw_floor) = build_compacted_blas(m_floor, t_floor)?;
    let (blas_pillars, raw_pillars) = build_compacted_blas(m_pillars, t_pillars)?;
    let (blas_knot, raw_knot) = build_compacted_blas(m_knot, t_knot)?;
    let (blas_sphere, raw_sphere) = build_compacted_blas(m_sphere, t_sphere)?;
    let (blas_gem, raw_gem) = build_compacted_blas(m_gem, t_gem)?;
    let blas_refs = [&blas_floor, &blas_pillars, &blas_knot, &blas_sphere, &blas_gem];

    let total_uncompacted = [raw_floor, raw_pillars, raw_knot, raw_sphere, raw_gem]
        .into_iter()
        .try_fold(0usize, usize::checked_add)
        .ok_or("uncompacted BLAS byte count overflow")?;
    let total_compacted = blas_refs
        .iter()
        .map(|blas| blas.size_bytes())
        .try_fold(0usize, usize::checked_add)
        .ok_or("compacted BLAS byte count overflow")?;
    let knot_ratio = blas_knot.compacted_ratio(raw_knot);
    let saved_pct = if total_uncompacted > 0 {
        (1.0 - f64_from_usize(total_compacted) / f64_from_usize(total_uncompacted)) * 100.0
    } else {
        0.0
    };

    // 3. Allocate zero-bubble 3-slot triple-buffered frame rings (26 instances, 16 area lights).
    const NUM_LIGHTS: usize = 16;
    const NUM_INSTANCES: usize = 10 + NUM_LIGHTS;
    let total_instanced_tris =
        t_floor + t_pillars + t_knot + t_sphere * (5 + NUM_LIGHTS) + t_gem * 2;

    let mut inst_desc_ring: [MetalBuf<MtlInstanceDescriptor>; FRAME_RING_LEN] = [
        metal
            .new_typed_buffer(NUM_INSTANCES)
            .map_err(|e| format!("inst_desc_ring[0] alloc failed: {e}"))?,
        metal
            .new_typed_buffer(NUM_INSTANCES)
            .map_err(|e| format!("inst_desc_ring[1] alloc failed: {e}"))?,
        metal
            .new_typed_buffer(NUM_INSTANCES)
            .map_err(|e| format!("inst_desc_ring[2] alloc failed: {e}"))?,
    ];
    let mut inst_meta_ring: [MetalBuf<InstanceMeta>; FRAME_RING_LEN] = [
        metal
            .new_typed_buffer(NUM_INSTANCES)
            .map_err(|e| format!("inst_meta_ring[0] alloc failed: {e}"))?,
        metal
            .new_typed_buffer(NUM_INSTANCES)
            .map_err(|e| format!("inst_meta_ring[1] alloc failed: {e}"))?,
        metal
            .new_typed_buffer(NUM_INSTANCES)
            .map_err(|e| format!("inst_meta_ring[2] alloc failed: {e}"))?,
    ];
    let mut lights_ring: [MetalBuf<PointLight>; FRAME_RING_LEN] = [
        metal
            .new_typed_buffer(NUM_LIGHTS)
            .map_err(|e| format!("lights_ring[0] alloc failed: {e}"))?,
        metal
            .new_typed_buffer(NUM_LIGHTS)
            .map_err(|e| format!("lights_ring[1] alloc failed: {e}"))?,
        metal
            .new_typed_buffer(NUM_LIGHTS)
            .map_err(|e| format!("lights_ring[2] alloc failed: {e}"))?,
    ];
    let mut root_ring: [MetalBuf<RtFrameRoot>; FRAME_RING_LEN] = [
        metal.new_typed_buffer(1).map_err(|e| format!("root_ring[0] alloc failed: {e}"))?,
        metal.new_typed_buffer(1).map_err(|e| format!("root_ring[1] alloc failed: {e}"))?,
        metal.new_typed_buffer(1).map_err(|e| format!("root_ring[2] alloc failed: {e}"))?,
    ];

    let update_scene = |t: f32,
                        hero_rough: f32,
                        desc_buf: &mut MetalBuf<MtlInstanceDescriptor>,
                        meta_buf: &mut MetalBuf<InstanceMeta>,
                        light_buf: &mut MetalBuf<PointLight>| -> Result<(), String> {
        let descs = desc_buf.try_as_mut_slice().map_err(|e| format!("map descriptors: {e}"))?;
        let metas = meta_buf.try_as_mut_slice().map_err(|e| format!("map instance metadata: {e}"))?;
        let lights = light_buf.try_as_mut_slice().map_err(|e| format!("map lights: {e}"))?;
        let mut set_inst = |idx: usize,
                            blas_id: u32,
                            pos: [f32; 3],
                            ry: f32,
                            rx: f32,
                            scale: f32,
                            albedo: [f32; 3],
                            rough: f32,
                            emissive: [f32; 3],
                            ior: f32,
                            mat_kind: u32| {
            let (mat, q) = make_transform_quat(pos, ry, rx, scale);
            descs[idx] = MtlInstanceDescriptor {
                transformation_matrix: mat,
                options: MTL_INSTANCE_OPTION_OPAQUE,
                mask: 0xFF,
                intersection_function_table_offset: 0,
                acceleration_structure_index: blas_id,
            };
            metas[idx] = InstanceMeta {
                quat: q,
                albedo_rough: vec4(albedo[0], albedo[1], albedo[2], rough),
                emissive_ior: vec4(emissive[0], emissive[1], emissive[2], ior),
                flags: uvec4(blas_id, mat_kind, 0, 0),
            };
        };

        // 0: Checkered dark marble + gold inlay reflective gallery floor
        set_inst(0, 0, [0.0, 0.0, 0.0], 0.0, 0.0, 1.0, [0.12, 0.13, 0.16], 0.08, [0.0; 3], 1.5, 4);
        // 1: Dark satin obsidian plinth & colonnade pillars
        set_inst(1, 1, [0.0, 0.0, 0.0], 0.0, 0.0, 1.0, [0.08, 0.09, 0.12], 0.22, [0.0; 3], 1.5, 0);
        // 2: Hero rotating sculpted metallic gold (2,3) Torus Knot (live-optimizable roughness!)
        set_inst(
            2,
            2,
            [0.0, 0.44 + 0.08 * (t * 1.4).sin(), 0.0],
            t * 0.55,
            0.35 * (t * 0.37).sin(),
            1.0,
            [0.98, 0.76, 0.34],
            hero_rough,
            [0.0; 3],
            1.5,
            1,
        );

        let orbit_r = 2.15_f32;
        let a0 = t * 0.65;
        // 3: Pure Diamond Sphere (IOR 2.42 -> Cauchy RGB spectral dispersion!)
        set_inst(
            3,
            3,
            [orbit_r * a0.cos(), -0.18 + 0.18 * (t * 1.7).sin(), orbit_r * a0.sin()],
            0.0,
            0.0,
            0.46,
            [0.97, 0.99, 1.0],
            0.0,
            [0.0; 3],
            2.42,
            2,
        );
        // 4: Emerald Glass Sphere
        let a1 = a0 + TAU * 0.2;
        set_inst(
            4,
            3,
            [orbit_r * a1.cos(), -0.10 + 0.22 * (t * 1.3 + 1.2).sin(), orbit_r * a1.sin()],
            0.0,
            0.0,
            0.44,
            [0.32, 0.96, 0.68],
            0.0,
            [0.0; 3],
            1.56,
            2,
        );
        // 5: Mirror Chrome Sphere
        let a2 = a0 + TAU * 0.4;
        set_inst(
            5,
            3,
            [orbit_r * a2.cos(), -0.22 + 0.16 * (t * 1.9 + 2.4).sin(), orbit_r * a2.sin()],
            0.0,
            0.0,
            0.48,
            [0.96, 0.97, 0.99],
            0.02,
            [0.0; 3],
            1.5,
            1,
        );
        // 6: Sapphire Glass Sphere
        let a3 = a0 + TAU * 0.6;
        set_inst(
            6,
            3,
            [orbit_r * a3.cos(), -0.06 + 0.20 * (t * 1.5 + 3.6).sin(), orbit_r * a3.sin()],
            0.0,
            0.0,
            0.45,
            [0.35, 0.68, 0.99],
            0.0,
            [0.0; 3],
            1.77,
            2,
        );
        // 7: Brushed Rose-Copper Sphere
        let a4 = a0 + TAU * 0.8;
        set_inst(
            7,
            3,
            [orbit_r * a4.cos(), -0.20 + 0.19 * (t * 1.6 + 4.8).sin(), orbit_r * a4.sin()],
            0.0,
            0.0,
            0.46,
            [0.96, 0.56, 0.44],
            0.09,
            [0.0; 3],
            1.5,
            1,
        );

        // 8..9: Counter-orbiting faceted ruby & amethyst refractive crystal gems
        let ga0 = -t * 0.48 + 0.9;
        set_inst(
            8,
            4,
            [3.45 * ga0.cos(), 0.72 + 0.25 * (t * 2.1).sin(), 3.45 * ga0.sin()],
            t * 1.35,
            0.45 * (t * 0.9).cos(),
            0.42,
            [0.98, 0.28, 0.44],
            0.0,
            [0.0; 3],
            1.77,
            2,
        );
        let ga1 = ga0 + PI;
        set_inst(
            9,
            4,
            [3.45 * ga1.cos(), 0.72 + 0.25 * (t * 2.1 + PI).sin(), 3.45 * ga1.sin()],
            -t * 1.25,
            0.45 * (t * 0.9 + 1.0).sin(),
            0.42,
            [0.74, 0.36, 0.99],
            0.0,
            [0.0; 3],
            1.66,
            2,
        );

        // 10..25: 16 live orbiting emissive area lights (sampled by ReSTIR RIS in Pass 1!)
        let palette: [[f32; 3]; 8] = [
            [1.00, 0.70, 0.32], // warm amber
            [0.26, 0.78, 1.00], // electric cyan
            [1.00, 0.32, 0.68], // magenta rose
            [0.34, 1.00, 0.64], // emerald mint
            [0.64, 0.42, 1.00], // royal violet
            [1.00, 0.88, 0.42], // solar gold
            [0.28, 0.95, 0.92], // aqua prism
            [1.00, 0.48, 0.28], // sunset coral
        ];
        for k in 0..NUM_LIGHTS {
            let fk = f32_from_usize(k);
            let (pos, radius, color, intensity) = if k == 0 {
                let ang = -t * 0.95 + 0.4;
                (
                    [3.1 * ang.cos(), 1.85 + 0.38 * (t * 1.1).sin(), 3.1 * ang.sin()],
                    0.16,
                    palette[0],
                    16.0,
                )
            } else if k == 1 {
                let ang = -t * 0.95 + PI + 0.4;
                (
                    [3.1 * ang.cos(), 1.65 + 0.42 * (t * 1.3 + 1.4).cos(), 3.1 * ang.sin()],
                    0.16,
                    palette[1],
                    16.0,
                )
            } else {
                let idx = f32_from_usize(k - 2);
                let dir_sign = if k % 2 == 0 { 1.0 } else { -1.0 };
                let ang = dir_sign * t * (0.42 + 0.04 * (idx % 5.0)) + idx * (TAU / 14.0);
                let ring_r = 2.65 + 0.55 * (idx * 1.3 + t * 0.5).sin().abs() + 0.75 * (f32_from_usize(k % 3) * 0.5);
                let y = 0.25 + 1.85 * (0.5 + 0.5 * (t * 0.85 + fk * 0.9).sin());
                (
                    [ring_r * ang.cos(), y, ring_r * ang.sin()],
                    0.075,
                    palette[k % palette.len()],
                    5.2,
                )
            };
            lights[k] = PointLight {
                pos_radius: vec4(pos[0], pos[1], pos[2], radius),
                color_intensity: vec4(color[0], color[1], color[2], intensity),
            };
            let emissive = [color[0] * intensity * 1.35, color[1] * intensity * 1.35, color[2] * intensity * 1.35];
            set_inst(10 + k, 3, pos, 0.0, 0.0, radius, color, 0.0, emissive, 1.0, 3);
        }
        Ok(())
    };

    // Initialize all 3 TLAS slots + GPU scratch buffers in the triple-buffered ring.
    let mut hero_roughness = 0.065_f32;
    for slot in 0..FRAME_RING_LEN {
        update_scene(
            0.0,
            hero_roughness,
            &mut inst_desc_ring[slot],
            &mut inst_meta_ring[slot],
            &mut lights_ring[slot],
        )?;
    }
    let (tlas0, scratch0) = metal
        .build_instance_tlas(&blas_refs, inst_desc_ring[0].raw_buffer_ref(), NUM_INSTANCES)
        .map_err(|e| format!("build_instance_tlas[0] failed: {e}"))?;
    let (tlas1, scratch1) = metal
        .build_instance_tlas(&blas_refs, inst_desc_ring[1].raw_buffer_ref(), NUM_INSTANCES)
        .map_err(|e| format!("build_instance_tlas[1] failed: {e}"))?;
    let (tlas2, scratch2) = metal
        .build_instance_tlas(&blas_refs, inst_desc_ring[2].raw_buffer_ref(), NUM_INSTANCES)
        .map_err(|e| format!("build_instance_tlas[2] failed: {e}"))?;
    let tlas_ring: [MetalAccelStruct; FRAME_RING_LEN] = [tlas0, tlas1, tlas2];
    let tlas_scratch_ring: [MetalBuffer; FRAME_RING_LEN] = [scratch0, scratch1, scratch2];

    // 4. Open live 120 Hz ProMotion XDR HDR macOS NSWindow (`RGBA16Float` + Extended Linear Display P3)!
    let mut window = LiveMetalWindow::open_hdr(
        &metal,
        "Blaze Pure-Rust 120 Hz XDR HDR Hardware Ray Tracing + Symbolic Diff",
        1280,
        800,
    )
    .map_err(|e| format!("LiveMetalWindow::open_hdr failed: {e}"))?;

    let mut tex_w = window.width_px().max(1);
    let mut tex_h = window.height_px().max(1);
    let (mut raw_tex, mut gbuf_tex, mut hist_tex) = alloc_pipeline_textures(&metal, tex_w, tex_h)?;
    let mut hist_ping: usize = 0;

    let init_edr = window.max_edr_headroom();
    println!(
        "Blaze Pure-Rust 120 Hz XDR HDR RT opened on {gpu_name} | \
         compiled {msl_bytes}B Metal 3.2 MSL ({diff_bytes}B from gpu::diff) | \
         Compacted 5 BLASes: {:.1} KB -> {:.1} KB ({saved_pct:.1}% saved, knot ratio {knot_ratio:.2}) | \
         {NUM_INSTANCES} TLAS instances, {NUM_LIGHTS} ReSTIR lights ({total_instanced_tris} tris) | \
         EDR headroom {init_edr:.2}x | \
         Drag=orbit, Scroll=zoom, Space=pause, R=reset, D=diff, V=SVGF, H=HDR, O=opt, 1/2/4=SPP, Esc=quit",
        f64_from_usize(total_uncompacted) / 1024.0,
        f64_from_usize(total_compacted) / 1024.0,
    );

    let mut cam_yaw = 0.45_f32;
    let mut cam_pitch = 0.28_f32;
    let mut cam_dist = 5.45_f32;
    let mut paused = false;
    let mut diff_mode = false;
    let mut denoise_on = true;
    let mut hdr_mode = true;
    let mut opt_active = false;
    let mut opt_loss = 0.0_f32;
    let mut sim_time = 0.0_f32;
    let mut spp: u32 = if tex_w >= 2000 { 1 } else { 2 };
    let mut frame_idx: u32 = 0;
    let mut total_frames: u64 = 0;

    let mut last_tick = Instant::now();
    let mut hud_timer = Instant::now();
    let mut hud_frames: u32 = 0;
    let mut gpu_ns_ema: f64 = 0.0;

    loop {
        let now = Instant::now();
        let dt = (now - last_tick).as_secs_f32().clamp(0.0, 0.05);
        last_tick = now;

        let input = window.poll_events();
        if input.should_close {
            if total_frames < smoke_frames {
                return Err(format!("window closed after {total_frames}/{smoke_frames} smoke frames"));
            }
            break;
        }
        let mut camera_moved = false;
        if input.drag_dx != 0.0 || input.drag_dy != 0.0 {
            cam_yaw -= input.drag_dx * 0.0065;
            cam_pitch = (cam_pitch + input.drag_dy * 0.0055).clamp(-0.35, 1.15);
            camera_moved = true;
        }
        if input.scroll_dy != 0.0 {
            cam_dist = (cam_dist * (1.0 - input.scroll_dy * 0.035)).clamp(2.4, 14.0);
            camera_moved = true;
        }
        if input.toggle_pause {
            paused = !paused;
        }
        if input.reset_camera {
            cam_yaw = 0.45;
            cam_pitch = 0.28;
            cam_dist = 5.45;
            camera_moved = true;
        }
        if input.toggle_diff_mode {
            diff_mode = !diff_mode;
            camera_moved = true;
        }
        if input.toggle_denoise {
            denoise_on = !denoise_on;
        }
        if input.toggle_hdr_boost {
            hdr_mode = !hdr_mode;
        }
        if input.toggle_optimize {
            opt_active = !opt_active;
            if opt_active && (hero_roughness - 0.145).abs() < 0.01 {
                hero_roughness = 0.38;
            }
        }
        if input.requested_spp != 0 {
            spp = input.requested_spp;
        }
        if !paused {
            sim_time += dt;
        }

        // Live 120 Hz inverse-rendering gradient descent on hero gold torus roughness
        // using reverse-mode AD (`gpu::diff::eval_bwd_diff_fn` + `BwdGrads::accum_into_f32`)!
        if opt_active {
            let ndh_probe = 0.96_f32;
            let target_ndf = 2.65_f32;
            let cur_ndf = ggx_ndf(ndh_probe, hero_roughness);
            let err = cur_ndf - target_ndf;
            opt_loss = 0.5 * err * err;
            let mut grad_loss = 0.0_f32;
            let grads = eval_bwd_diff_fn(
                &ggx_ndf::IR,
                &[
                    ("ndh", EvalVal::F32(ndh_probe)),
                    ("rough", EvalVal::F32(hero_roughness)),
                ],
                EvalVal::F32(err),
            )
            .map_err(|e| format!("eval_bwd_diff_fn(ggx_ndf) failed: {e}"))?;
            if !grads.accum_into_f32("rough", &mut grad_loss) {
                return Err("ggx_ndf missing scalar roughness gradient".into());
            }
            let step = (grad_loss * 0.0018).clamp(-0.0035, 0.0035);
            hero_roughness = (hero_roughness - step).clamp(0.048, 0.45);
        }

        let w = input.drawable_width.max(1);
        let h = input.drawable_height.max(1);
        if w != tex_w || h != tex_h {
            let (rt_new, gb_new, hi_new) = alloc_pipeline_textures(&metal, w, h)?;
            raw_tex = rt_new;
            gbuf_tex = gb_new;
            hist_tex = hi_new;
            tex_w = w;
            tex_h = h;
            frame_idx = 0;
        }

        let slot = window.ring_slot();
        let edr_headroom = window.max_edr_headroom();

        // Animate all 26 TLAS instances + 16 ReSTIR area lights in this ring slot's unified memory!
        update_scene(
            sim_time,
            hero_roughness,
            &mut inst_desc_ring[slot],
            &mut inst_meta_ring[slot],
            &mut lights_ring[slot],
        )?;

        let target = vec3(0.0, 0.12, 0.0);
        let eye = vec3(
            cam_dist * cam_pitch.cos() * cam_yaw.sin(),
            0.20 + cam_dist * cam_pitch.sin(),
            cam_dist * cam_pitch.cos() * cam_yaw.cos(),
        );
        let fwd = normalize(target - eye);
        let right = normalize(cross(fwd, vec3(0.0, 1.0, 0.0)));
        let up = normalize(cross(right, fwd));

        let root = root_ring[slot]
            .try_as_mut_slice()
            .map_err(|e| format!("map frame root {slot}: {e}"))?;
        root[0] = RtFrameRoot {
            cam_pos: vec4(eye.x, eye.y, eye.z, 1.0),
            cam_right: vec4(right.x, right.y, right.z, 0.0),
            cam_up: vec4(up.x, up.y, up.z, 0.0),
            cam_fwd: vec4(fwd.x, fwd.y, fwd.z, 0.0),
            dims: uvec4(w, h, frame_idx, spp),
            flags: uvec4(
                u32::from(diff_mode),
                u32::from(denoise_on),
                u32::from(hdr_mode),
                u32::from(opt_active),
            ),
            tuning: vec4(
                sim_time,
                edr_headroom,
                hero_roughness,
                if camera_moved { 1.0 } else { 0.0 },
            ),
        };

        let tg = [to_usize(w).div_ceil(8), to_usize(h).div_ceil(8), 1];
        let hist_in = &hist_tex[hist_ping];
        let hist_out = &hist_tex[1 - hist_ping];

        // Compile-time-verified typed resource slot bindings (`typed::*`) across all 3 passes!
        let p1_bufs = [
            (rt_trace_restir_pass::typed::root.index(), root_ring[slot].raw_buffer_ref()),
            (rt_trace_restir_pass::typed::vertices.index(), vtx_buf.raw_buffer_ref()),
            (rt_trace_restir_pass::typed::indices.index(), idx_buf.raw_buffer_ref()),
            (rt_trace_restir_pass::typed::meshes.index(), mesh_buf.raw_buffer_ref()),
            (rt_trace_restir_pass::typed::instances.index(), inst_meta_ring[slot].raw_buffer_ref()),
            (rt_trace_restir_pass::typed::lights.index(), lights_ring[slot].raw_buffer_ref()),
        ];
        let p1_write_tex = [
            (rt_trace_restir_pass::typed::raw_tex.index(), &raw_tex),
            (rt_trace_restir_pass::typed::gbuf_tex.index(), &gbuf_tex),
        ];

        let p2_bufs = [(svgf_denoise_pass::typed::root.index(), root_ring[slot].raw_buffer_ref())];
        let p2_read_tex = [
            (svgf_denoise_pass::typed::raw_tex.index(), &raw_tex),
            (svgf_denoise_pass::typed::gbuf_tex.index(), &gbuf_tex),
            (svgf_denoise_pass::typed::hist_in.index(), hist_in),
        ];
        let p2_write_tex = [(svgf_denoise_pass::typed::hist_out.index(), hist_out)];

        let p3_bufs = [(xdr_present_pass::typed::root.index(), root_ring[slot].raw_buffer_ref())];
        let p3_read_tex = [(xdr_present_pass::typed::hist_tex.index(), hist_out)];

        let passes = [
            RtComputePass {
                kernel: &kernel_rt,
                buffers: &p1_bufs,
                read_textures: &[],
                write_textures: &p1_write_tex,
                bind_drawable_slot: None,
                tlas: Some((rt_trace_restir_pass::typed::scene.index(), &tlas_ring[slot])),
                threadgroups: tg,
                threads_per_tg: [8, 8, 1],
            },
            RtComputePass {
                kernel: &kernel_svgf,
                buffers: &p2_bufs,
                read_textures: &p2_read_tex,
                write_textures: &p2_write_tex,
                bind_drawable_slot: None,
                tlas: None,
                threadgroups: tg,
                threads_per_tg: [8, 8, 1],
            },
            RtComputePass {
                kernel: &kernel_xdr,
                buffers: &p3_bufs,
                read_textures: &p3_read_tex,
                write_textures: &[],
                bind_drawable_slot: Some(xdr_present_pass::typed::out_tex.index()),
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
                    NUM_INSTANCES,
                    &tlas_scratch_ring[slot],
                )),
            )
            .map_err(|e| format!("present_rt_passes failed: {e}"))?;

        if timing.last_gpu_elapsed_ns > 0 {
            let ns = f64_from_u64(timing.last_gpu_elapsed_ns);
            gpu_ns_ema = if gpu_ns_ema == 0.0 { ns } else { gpu_ns_ema * 0.90 + ns * 0.10 };
        }
        if timing.presented {
            hist_ping = 1 - hist_ping;
            frame_idx = frame_idx.wrapping_add(1);
            hud_frames += 1;
            total_frames += 1;
        }

        let hud_dt = hud_timer.elapsed().as_secs_f64();
        if hud_dt >= 0.25 && hud_frames > 0 {
            let fps = f64::from(hud_frames) / hud_dt;
            let gpu_ms = gpu_ns_ema / 1e6;
            // ~4.6 hardware rays/sample average (primary + 1 ReSTIR shadow + 1 sun shadow + ~1.6 bounces)
            let est_rays_per_frame = f64::from(w) * f64::from(h) * f64::from(spp) * 4.6;
            let grays_per_sec =
                if gpu_ns_ema > 0.0 { est_rays_per_frame / gpu_ns_ema } else { 0.0 };
            let hdr_tag = if hdr_mode { format!("HDR {edr_headroom:.1}x") } else { "SDR".into() };
            let svgf_tag = if denoise_on { "SVGF" } else { "RAW" };
            let diff_tag = if diff_mode { " | DIFF" } else { "" };
            let opt_tag = if opt_active {
                format!(" | OPT r={hero_roughness:.3} L={opt_loss:.3}")
            } else {
                String::new()
            };
            let title = format!(
                "Blaze SOTA RT | {gpu_name} | {w}x{h} | {fps:.1} FPS | GPU {gpu_ms:.2} ms | \
                 ~{grays_per_sec:.2} Grays/s | {spp} SPP | BVH -{saved_pct:.0}% | {hdr_tag} | {svgf_tag}{diff_tag}{opt_tag}"
            );
            window.set_title(&title);
            if smoke_frames > 0 {
                println!("{title}");
            }
            hud_timer = Instant::now();
            hud_frames = 0;
        }

        if smoke_frames > 0 && total_frames >= smoke_frames {
            println!("Smoke test complete ({total_frames} live 3-pass XDR HDR hardware-RT frames rendered).");
            break;
        }
    }

    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("rt_120hz_live error: {err}");
            ExitCode::FAILURE
        }
    }
}
