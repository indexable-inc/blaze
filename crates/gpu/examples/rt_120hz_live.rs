//! Live 120 Hz ProMotion Hardware Ray-Tracing Window on Apple Silicon — **100% Pure Rust**.
//!
//! Zero handwritten MSL strings, zero external crates, zero PNG files, zero CPU fallback:
//! - Every GPU data structure (`RtVertex`, `MeshRange`, `InstanceMeta`, `RtFrameRoot`),
//!   shading helper (`hash_u32`, `env_sky`, `fresnel_schlick`, `ggx_spec`, `checker_marble`,
//!   `aces_tonemap`, `to_srgb`), and the `hardware_rt_120hz` compute kernel is written ONCE in
//!   real, type-checked Rust (`#[derive(gpu::Pod, gpu::ShaderStruct)]`, `#[gpu::helper]`,
//!   `#[gpu::kernel(threads = (8, 8), ir)]`).
//! - `gpu::emit::emit_msl` compiles the Rust Shader IR directly into Metal 3.2 MSL using
//!   `metal::raytracing::intersector<triangle_data, instancing>` and `texture2d<float, access::write>`,
//!   while binding slots (`hardware_rt_120hz::ROOT`, `SCENE`, `VERTICES`, `OUT_TEX`, ...) are
//!   verified at compile time by the Rust compiler.
//! - Real Apple Silicon hardware ray-tracing cores (`MTLAccelerationStructure` BLAS + per-frame
//!   animated GPU TLAS rebuild in the same command buffer) render 6-bounce physically-based
//!   reflections, Snell's-law refraction + Beer-Lambert glass/diamond absorption, hardware-RT
//!   soft shadows, and ACES Filmic tone mapping directly into a triple-buffered 120 Hz ProMotion
//!   `NSWindow` + `CAMetalLayer`.
//!
//! Controls:
//! - Drag mouse: orbit camera
//! - Scroll wheel / trackpad: zoom in/out
//! - `Space`: pause / resume animation
//! - `R`: reset camera
//! - `1` / `2` / `4`: switch samples-per-pixel live (1, 2, or 4 SPP)
//! - `Esc` / `Q` or close button: quit

use blaze_silicon::metal::{MetalDevice, MetalLanguageVersion};
use blaze_silicon::{LiveMetalWindow, MTL_INSTANCE_OPTION_OPAQUE, MtlInstanceDescriptor};
use core::f32::consts::{PI, TAU};
use gpu::emit::{IrEntry, IrTy, ShaderModule, emit_msl};
use gpu::prelude::*;
use std::env;
use std::process::ExitCode;
use std::time::Instant;

// =============================================================================
// 1. Shared Rust <-> GPU Shader Structs (100% 16-byte aligned, zero padding)
// =============================================================================

/// Smooth triangle vertex shared byte-for-byte between Rust host, hardware BLAS, and GPU kernel.
/// `build_triangle_blas` reads `pos.xyz` as `MTLAttributeFormatFloat3` with `vertex_stride = 32`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, gpu::Pod, gpu::ShaderStruct)]
pub struct RtVertex {
    pub pos: Vec4,
    pub normal: Vec4,
}

/// Per-BLAS vertex/index offsets inside the unified scene geometry buffers.
/// `offsets = (vertex_offset, index_offset, tri_count, 0)`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, gpu::Pod, gpu::ShaderStruct)]
pub struct MeshRange {
    pub offsets: UVec4,
}

/// Per-instance orientation (upper 3×3 rotation columns) & PBR material properties.
/// `flags = (mesh_id, mat_kind, 0, 0)` where `mat_kind`:
/// `0 = satin dielectric`, `1 = brushed/mirror metal`, `2 = refractive glass/diamond`,
/// `3 = emissive area light`, `4 = checkered marble + gold inlay floor`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, gpu::Pod, gpu::ShaderStruct)]
pub struct InstanceMeta {
    pub rot_col0: Vec4,
    pub rot_col1: Vec4,
    pub rot_col2: Vec4,
    pub albedo_rough: Vec4,
    pub emissive_ior: Vec4,
    pub flags: UVec4,
}

/// Per-frame uniform camera, dynamic area lights, and viewport parameters.
/// `cam_pos.w = time_secs`, `dims = (width, height, frame_idx, spp)`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, gpu::Pod, gpu::ShaderStruct)]
pub struct RtFrameRoot {
    pub cam_pos: Vec4,
    pub cam_right: Vec4,
    pub cam_up: Vec4,
    pub cam_fwd: Vec4,
    pub light0_pos: Vec4,
    pub light1_pos: Vec4,
    pub dims: UVec4,
}

const _: () = {
    assert!(core::mem::size_of::<RtVertex>() == 32);
    assert!(core::mem::size_of::<MeshRange>() == 16);
    assert!(core::mem::size_of::<InstanceMeta>() == 96);
    assert!(core::mem::size_of::<RtFrameRoot>() == 112);
};

// =============================================================================
// 2. Pure-Rust GPU Helper Functions (compiled directly to Metal 3.2 via #[gpu::helper])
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
pub fn env_sky(d: Vec3) -> Vec3 {
    let t: f32 = (d.y * 0.5 + 0.5).clamp(0.0, 1.0);
    let zenith: Vec3 = vec3(0.025, 0.045, 0.11);
    let horizon: Vec3 = vec3(0.14, 0.19, 0.30);
    let ground: Vec3 = vec3(0.03, 0.035, 0.05);
    let mut sky: Vec3 = mix(horizon, zenith, pow(t, 0.65));
    if d.y < 0.0 {
        sky = mix(horizon * 0.65, ground, (-d.y).clamp(0.0, 1.0));
    }
    let key_dir: Vec3 = normalize(vec3(0.52, 0.68, 0.45));
    let key_d: f32 = dot(d, key_dir).max(0.0);
    sky += vec3(1.0, 0.90, 0.72) * (pow(key_d, 160.0) * 4.5 + pow(key_d, 14.0) * 0.42);
    let rim_dir: Vec3 = normalize(vec3(-0.72, 0.35, -0.58));
    let rim_d: f32 = dot(d, rim_dir).max(0.0);
    sky += vec3(0.28, 0.62, 1.0) * (pow(rim_d, 48.0) * 1.45 + pow(rim_d, 8.0) * 0.22);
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
pub fn aces_tonemap(x: Vec3) -> Vec3 {
    let a: f32 = 2.51;
    let b: f32 = 0.03;
    let c: f32 = 2.43;
    let d: f32 = 0.59;
    let e: f32 = 0.14;
    let num: Vec3 = x * (x * a + Vec3::splat(b));
    let den: Vec3 = x * (x * c + Vec3::splat(d)) + Vec3::splat(e);
    (num / den).clamp(Vec3::splat(0.0), Vec3::splat(1.0))
}

#[gpu::helper]
pub fn to_srgb(c: Vec3) -> Vec3 {
    let g: f32 = 1.0 / 2.2;
    vec3(pow(c.x, g), pow(c.y, g), pow(c.z, g))
}

#[gpu::helper]
pub fn beer_lambert(tint: Vec3, dist: f32) -> Vec3 {
    let absorb: Vec3 = (Vec3::splat(1.0) - tint) * 1.65;
    vec3(
        exp(-absorb.x * dist),
        exp(-absorb.y * dist),
        exp(-absorb.z * dist),
    )
}

// =============================================================================
// 3. Pure-Rust Hardware Ray-Tracing Compute Kernel (#[gpu::kernel(threads = (8, 8), ir)])
// =============================================================================

#[gpu::kernel(threads = (8, 8), ir)]
pub fn hardware_rt_120hz(
    t: Thread,
    root: &RtFrameRoot,
    scene: &Tlas,
    vertices: &[RtVertex],
    indices: &[u32],
    meshes: &[MeshRange],
    instances: &[InstanceMeta],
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

    let spp: u32 = root.dims.w;
    let frame_idx: u32 = root.dims.z;
    let aspect: f32 = to_f32(w) / to_f32(h);
    let mut accum: Vec3 = Vec3::splat(0.0);

    let mut s: u32 = 0u32;
    while s < spp {
        let seed_base: u32 =
            (px * 1973u32) ^ (py * 9277u32) ^ ((frame_idx * 17u32 + s * 31u32) * 26699u32);
        let mut jx: f32 = 0.5;
        let mut jy: f32 = 0.5;
        if spp == 2u32 {
            if s == 0u32 {
                jx = 0.25;
                jy = 0.35;
            } else {
                jx = 0.75;
                jy = 0.65;
            }
        } else if spp >= 4u32 {
            jx = (to_f32(s & 1u32) + 0.5) * 0.5;
            jy = (to_f32((s >> 1u32) & 1u32) + 0.5) * 0.5;
        }
        let ndc_x: f32 = ((to_f32(px) + jx) / to_f32(w)) * 2.0 - 1.0;
        let ndc_y: f32 = 1.0 - ((to_f32(py) + jy) / to_f32(h)) * 2.0;

        let mut ro: Vec3 = root.cam_pos.xyz();
        let mut rd: Vec3 = normalize(
            root.cam_fwd.xyz()
                + root.cam_right.xyz() * (ndc_x * aspect * 0.56)
                + root.cam_up.xyz() * (ndc_y * 0.56),
        );
        let mut throughput: Vec3 = Vec3::splat(1.0);
        let mut radiance: Vec3 = Vec3::splat(0.0);

        let mut bounce: u32 = 0u32;
        while bounce < 6u32 {
            // True Apple Silicon hardware BVH triangle intersection via Metal RT cores!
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
            let n0: Vec3 = at(vertices, i0).normal.xyz();
            let n1: Vec3 = at(vertices, i1).normal.xyz();
            let n2: Vec3 = at(vertices, i2).normal.xyz();
            let obj_n: Vec3 = normalize(n0 * bw + n1 * bu + n2 * bv);

            let world_n: Vec3 = normalize(
                meta.rot_col0.xyz() * obj_n.x
                    + meta.rot_col1.xyz() * obj_n.y
                    + meta.rot_col2.xyz() * obj_n.z,
            );
            let p: Vec3 = ro + rd * hit.t;
            let front: bool = dot(world_n, rd) < 0.0;
            let mut n: Vec3 = world_n;
            if !front {
                n = -world_n;
            }
            let view_d: Vec3 = -rd;
            let mat_kind: u32 = meta.flags.y;

            // Emissive orbiting area-light orbs
            if mat_kind == 3u32 {
                radiance += throughput * meta.emissive_ior.xyz();
                break;
            }

            let mut albedo: Vec3 = meta.albedo_rough.xyz();
            let mut rough: f32 = meta.albedo_rough.w;
            if mat_kind == 4u32 {
                let cm: Vec4 = checker_marble(p);
                albedo = cm.xyz();
                rough = cm.w;
            }

            // Glass / Diamond dielectric refraction + Beer-Lambert absorption + Fresnel reflection
            if mat_kind == 2u32 {
                let ior: f32 = meta.emissive_ior.w;
                let mut eta: f32 = ior;
                if front {
                    eta = 1.0 / ior;
                } else {
                    throughput *= beer_lambert(albedo, hit.t);
                }
                let cos_i: f32 = dot(-rd, n).clamp(0.0, 1.0);
                let r0_s: f32 = (1.0 - ior) / (1.0 + ior);
                let r0: f32 = r0_s * r0_s;
                let fres: f32 = r0 + (1.0 - r0) * pow(1.0 - cos_i, 5.0);

                let refr_d: Vec3 = refract(rd, n, eta);
                let tir: bool = dot(refr_d, refr_d) < 0.0001;
                let pick: f32 = rand01(seed_base + bounce * 97u32);
                if tir || pick < fres {
                    ro = p + n * 0.002;
                    rd = normalize(reflect(rd, n));
                } else {
                    ro = p - n * 0.002;
                    rd = normalize(refr_d);
                }
                bounce += 1u32;
                continue;
            }

            // Direct lighting with hardware-RT shadow rays to both orbiting lights + studio sun
            let mut f0: Vec3 = Vec3::splat(0.04);
            let mut diff_scale: f32 = 1.0;
            if mat_kind == 1u32 {
                f0 = albedo;
                diff_scale = 0.0;
            }
            let p_off: Vec3 = p + n * 0.0025;
            let j_seed: u32 = seed_base + bounce * 131u32;
            let j_off: Vec3 = vec3(
                rand01(j_seed) - 0.5,
                rand01(j_seed + 1u32) - 0.5,
                rand01(j_seed + 2u32) - 0.5,
            ) * 0.16;

            // Light 0 (warm amber orbiting orb)
            let to_l0: Vec3 = root.light0_pos.xyz() + j_off - p_off;
            let d0: f32 = length(to_l0);
            let l0: Vec3 = to_l0 / d0;
            let ndl0: f32 = dot(n, l0).max(0.0);
            if ndl0 > 0.0 {
                if !scene.trace_occluded(p_off, l0, 0.002, d0 - 0.20, 0xFFu32) {
                    let att0: f32 = 14.0 / (d0 * d0 + 0.45);
                    let spec0: Vec3 = ggx_spec(n, view_d, l0, rough, f0);
                    let diff0: Vec3 = albedo * (diff_scale * (1.0 / 3.14159265));
                    radiance += throughput * vec3(1.0, 0.72, 0.36) * (diff0 + spec0) * (ndl0 * att0);
                }
            }

            // Light 1 (cool cyan orbiting orb)
            let to_l1: Vec3 = root.light1_pos.xyz() - j_off - p_off;
            let d1: f32 = length(to_l1);
            let l1: Vec3 = to_l1 / d1;
            let ndl1: f32 = dot(n, l1).max(0.0);
            if ndl1 > 0.0 {
                if !scene.trace_occluded(p_off, l1, 0.002, d1 - 0.20, 0xFFu32) {
                    let att1: f32 = 14.0 / (d1 * d1 + 0.45);
                    let spec1: Vec3 = ggx_spec(n, view_d, l1, rough, f0);
                    let diff1: Vec3 = albedo * (diff_scale * (1.0 / 3.14159265));
                    radiance += throughput * vec3(0.32, 0.78, 1.0) * (diff1 + spec1) * (ndl1 * att1);
                }
            }

            // Key studio sun light
            let sun_l: Vec3 = normalize(vec3(0.52, 0.68, 0.45));
            let ndls: f32 = dot(n, sun_l).max(0.0);
            if ndls > 0.0 {
                if !scene.trace_occluded(p_off, sun_l, 0.002, 50.0, 0xFFu32) {
                    let specs: Vec3 = ggx_spec(n, view_d, sun_l, rough, f0);
                    let diffs: Vec3 = albedo * (diff_scale * (1.0 / 3.14159265));
                    radiance += throughput * vec3(1.0, 0.94, 0.84) * (diffs + specs) * (ndls * 2.2);
                }
            }

            // Soft sky ambient fill for diffuse surfaces
            if diff_scale > 0.0 {
                let amb_sky: Vec3 = mix(vec3(0.03, 0.035, 0.05), vec3(0.11, 0.15, 0.24), n.y * 0.5 + 0.5);
                radiance += throughput * albedo * amb_sky * 0.35;
            }

            // Next specular reflection bounce (metals, marble floor, glossy obsidian)
            let ndv: f32 = dot(n, view_d).max(0.0);
            let fres_refl: Vec3 = fresnel_schlick(ndv, f0);
            let mut refl_weight: Vec3 = fres_refl;
            if mat_kind == 4u32 {
                refl_weight = fres_refl * 0.85 + Vec3::splat(0.18);
            } else if mat_kind == 0u32 {
                refl_weight = fres_refl * 0.65;
            }
            throughput *= refl_weight;
            let energy: f32 = throughput.x.max(throughput.y).max(throughput.z);
            if energy < 0.015 {
                break;
            }

            let mut next_d: Vec3 = reflect(rd, n);
            if rough > 0.05 {
                let r_jit: Vec3 = vec3(
                    rand01(j_seed + 11u32) - 0.5,
                    rand01(j_seed + 12u32) - 0.5,
                    rand01(j_seed + 13u32) - 0.5,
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
    let mapped: Vec3 = aces_tonemap(avg * 1.15);
    let srgb: Vec3 = to_srgb(mapped);
    out_tex.store(uvec2(px, py), vec4(srgb.x, srgb.y, srgb.z, 1.0));
}

/// Complete pure-Rust ShaderModule compiled directly to Metal 3.2 MSL via `gpu::emit::emit_msl`.
const RT_SHADER_MODULE: ShaderModule<'static> = ShaderModule {
    structs: &[RtVertex::IR, MeshRange::IR, InstanceMeta::IR, RtFrameRoot::IR],
    helpers: &[
        hash_u32::IR,
        rand01::IR,
        fresnel_schlick::IR,
        ggx_spec::IR,
        env_sky::IR,
        checker_marble::IR,
        aces_tonemap::IR,
        to_srgb::IR,
        beer_lambert::IR,
    ],
    entries: &[IrEntry {
        desc: &hardware_rt_120hz::ENTRY,
        param_types: &[
            IrTy::Void,                  // t: Thread
            IrTy::Struct("RtFrameRoot"), // root: &RtFrameRoot
            IrTy::Void,                  // scene: &Tlas
            IrTy::Struct("RtVertex"),    // vertices: &[RtVertex]
            IrTy::U32,                   // indices: &[u32]
            IrTy::Struct("MeshRange"),   // meshes: &[MeshRange]
            IrTy::Struct("InstanceMeta"),// instances: &[InstanceMeta]
            IrTy::Void,                  // out_tex: &Texture2dWrite
        ],
        body: hardware_rt_120hz::IR_BODY,
    }],
};

// =============================================================================
// 4. Procedural Smooth 3D Mesh Generators (for real hardware BLASes)
// =============================================================================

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
        let local_base = (verts.len() as u32) - base_v;
        for c in corners {
            verts.push(RtVertex {
                pos: vec4(c[0], c[1], c[2], 1.0),
                normal: vec4(n[0], n[1], n[2], 0.0),
            });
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

fn build_gallery_floor(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) -> (MeshRange, usize) {
    let v0 = verts.len() as u32;
    let i0 = idxs.len() as u32;
    let y = -1.15;
    let s = 18.0;
    let corners = [[-s, y, -s], [-s, y, s], [s, y, s], [s, y, -s]];
    for c in corners {
        verts.push(RtVertex {
            pos: vec4(c[0], c[1], c[2], 1.0),
            normal: vec4(0.0, 1.0, 0.0, 0.0),
        });
    }
    idxs.extend_from_slice(&[0, 1, 2, 0, 2, 3]);
    let tris = 2;
    (MeshRange { offsets: uvec4(v0, i0, tris as u32, 0) }, tris)
}

fn build_gallery_pillars(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) -> (MeshRange, usize) {
    let v0 = verts.len() as u32;
    let i0 = idxs.len() as u32;
    // Central tiered plinth beneath the hero golden torus knot
    push_box(verts, idxs, v0, [0.0, -1.03, 0.0], [1.15, 0.12, 1.15]);
    push_box(verts, idxs, v0, [0.0, -0.86, 0.0], [0.85, 0.06, 0.85]);
    // 6 surrounding colonnade pillars framing reflections
    for k in 0..6 {
        let ang = (k as f32) * (TAU / 6.0) + 0.35;
        let r = 5.4;
        let x = r * ang.cos();
        let z = r * ang.sin();
        push_box(verts, idxs, v0, [x, 0.95, z], [0.34, 2.1, 0.34]);
        push_box(verts, idxs, v0, [x, -1.02, z], [0.48, 0.13, 0.48]);
    }
    let tris = (idxs.len() - i0 as usize) / 3;
    (MeshRange { offsets: uvec4(v0, i0, tris as u32, 0) }, tris)
}

fn build_uv_sphere(
    verts: &mut Vec<RtVertex>,
    idxs: &mut Vec<u32>,
    seg_u: usize,
    seg_v: usize,
) -> (MeshRange, usize) {
    let v0 = verts.len() as u32;
    let i0 = idxs.len() as u32;
    for iv in 0..=seg_v {
        let phi = PI * (iv as f32) / (seg_v as f32);
        let sin_p = phi.sin();
        let cos_p = phi.cos();
        for iu in 0..=seg_u {
            let theta = TAU * (iu as f32) / (seg_u as f32);
            let x = sin_p * theta.cos();
            let y = cos_p;
            let z = sin_p * theta.sin();
            verts.push(RtVertex {
                pos: vec4(x, y, z, 1.0),
                normal: vec4(x, y, z, 0.0),
            });
        }
    }
    let row = (seg_u + 1) as u32;
    for iv in 0..seg_v as u32 {
        for iu in 0..seg_u as u32 {
            let a = iv * row + iu;
            let b = a + row;
            idxs.extend_from_slice(&[a, b, a + 1, a + 1, b, b + 1]);
        }
    }
    let tris = (idxs.len() - i0 as usize) / 3;
    (MeshRange { offsets: uvec4(v0, i0, tris as u32, 0) }, tris)
}

fn build_torus_knot(
    verts: &mut Vec<RtVertex>,
    idxs: &mut Vec<u32>,
    seg_u: usize,
    seg_v: usize,
) -> (MeshRange, usize) {
    let v0 = verts.len() as u32;
    let i0 = idxs.len() as u32;
    let knot_pos = |t: f32| -> Vec3 {
        let p = 2.0_f32;
        let q = 3.0_f32;
        let r = 0.68 + 0.24 * (q * t).cos();
        vec3(r * (p * t).cos(), 0.34 * (q * t).sin(), r * (p * t).sin())
    };
    let tube_r = 0.21_f32;

    for iu in 0..=seg_u {
        let t = TAU * (iu as f32) / (seg_u as f32);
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
            let a = TAU * (iv as f32) / (seg_v as f32);
            let dir = normalize(n * a.cos() + b * a.sin());
            let p = c + dir * tube_r;
            verts.push(RtVertex {
                pos: vec4(p.x, p.y, p.z, 1.0),
                normal: vec4(dir.x, dir.y, dir.z, 0.0),
            });
        }
    }
    let row = (seg_v + 1) as u32;
    for iu in 0..seg_u as u32 {
        for iv in 0..seg_v as u32 {
            let a = iu * row + iv;
            let b = a + row;
            idxs.extend_from_slice(&[a, b, a + 1, a + 1, b, b + 1]);
        }
    }
    let tris = (idxs.len() - i0 as usize) / 3;
    (MeshRange { offsets: uvec4(v0, i0, tris as u32, 0) }, tris)
}

fn build_crystal_gem(verts: &mut Vec<RtVertex>, idxs: &mut Vec<u32>) -> (MeshRange, usize) {
    let v0 = verts.len() as u32;
    let i0 = idxs.len() as u32;
    let top = vec3(0.0, 1.35, 0.0);
    let bot = vec3(0.0, -1.35, 0.0);
    let mut ring = [Vec3::splat(0.0); 6];
    for (k, slot) in ring.iter_mut().enumerate() {
        let a = (k as f32) * (TAU / 6.0);
        *slot = vec3(a.cos() * 0.72, 0.0, a.sin() * 0.72);
    }
    let mut push_tri = |a: Vec3, b: Vec3, c: Vec3| {
        let n = normalize(cross(b - a, c - a));
        let base = (verts.len() as u32) - v0;
        for p in [a, b, c] {
            verts.push(RtVertex {
                pos: vec4(p.x, p.y, p.z, 1.0),
                normal: vec4(n.x, n.y, n.z, 0.0),
            });
        }
        idxs.extend_from_slice(&[base, base + 1, base + 2]);
    };
    for k in 0..6 {
        let next = (k + 1) % 6;
        push_tri(top, ring[next], ring[k]);
        push_tri(bot, ring[k], ring[next]);
    }
    let tris = (idxs.len() - i0 as usize) / 3;
    (MeshRange { offsets: uvec4(v0, i0, tris as u32, 0) }, tris)
}

fn make_transform(
    pos: [f32; 3],
    rot_y: f32,
    rot_x: f32,
    scale: f32,
) -> ([[f32; 3]; 4], Vec4, Vec4, Vec4) {
    let (sy, cy) = rot_y.sin_cos();
    let (sx, cx) = rot_x.sin_cos();
    let c0 = [cy, 0.0, -sy];
    let c1 = [sy * sx, cx, cy * sx];
    let c2 = [sy * cx, -sx, cy * cx];
    let mat = [
        [c0[0] * scale, c0[1] * scale, c0[2] * scale],
        [c1[0] * scale, c1[1] * scale, c1[2] * scale],
        [c2[0] * scale, c2[1] * scale, c2[2] * scale],
        pos,
    ];
    (
        mat,
        vec4(c0[0], c0[1], c0[2], 0.0),
        vec4(c1[0], c1[1], c1[2], 0.0),
        vec4(c2[0], c2[1], c2[2], 0.0),
    )
}

fn pod_slice_bytes<T: gpu::Pod>(slice: &[T]) -> &[u8] {
    let ptr = slice.as_ptr().cast::<u8>();
    let len = core::mem::size_of_val(slice);
    // SAFETY: `T: gpu::Pod` guarantees zero padding and initialized bytes across `slice`.
    unsafe { core::slice::from_raw_parts(ptr, len) }
}

// =============================================================================
// 5. Live 120 Hz ProMotion Hardware Ray-Tracing Main Loop
// =============================================================================

fn run() -> Result<(), String> {
    let mut smoke_frames: u64 = 0;
    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        if arg == "--smoke-frames" {
            if let Some(v) = args.next() {
                smoke_frames = v.parse::<u64>().map_err(|_| format!("invalid --smoke-frames: {v}"))?;
            }
        }
    }

    let metal = MetalDevice::system_default().map_err(|e| format!("Metal init failed: {e}"))?;
    if !metal.supports_raytracing() {
        return Err("GPU reports supportsRaytracing == false (refusing CPU fallback)".into());
    }
    let gpu_name = metal.info().name.as_str().to_owned();

    // 1. Compile our pure-Rust `#[gpu::kernel]` + `#[gpu::helper]` shader directly to Metal 3.2 MSL!
    let mut msl_src = String::with_capacity(16 * 1024);
    emit_msl(&RT_SHADER_MODULE, &mut msl_src)
        .map_err(|e| format!("Rust -> MSL emission failed: {e}"))?;
    let msl_bytes = msl_src.len();

    let kernel = metal
        .compile_msl_with_version(&msl_src, hardware_rt_120hz::ENTRY.name, MetalLanguageVersion::V3_2)
        .map_err(|e| format!("Metal 3.2 hardware RT shader compile failed: {e}\n--- emitted MSL ---\n{msl_src}"))?;

    // 2. Build 5 smooth triangle meshes and their hardware BLAS BVHs on Apple Silicon RT cores.
    let mut vertices: Vec<RtVertex> = Vec::with_capacity(20_000);
    let mut indices: Vec<u32> = Vec::with_capacity(80_000);

    let (m_floor, t_floor) = build_gallery_floor(&mut vertices, &mut indices);
    let (m_pillars, t_pillars) = build_gallery_pillars(&mut vertices, &mut indices);
    let (m_knot, t_knot) = build_torus_knot(&mut vertices, &mut indices, 160, 32);
    let (m_sphere, t_sphere) = build_uv_sphere(&mut vertices, &mut indices, 64, 32);
    let (m_gem, t_gem) = build_crystal_gem(&mut vertices, &mut indices);
    let meshes = [m_floor, m_pillars, m_knot, m_sphere, m_gem];

    let vtx_stride = core::mem::size_of::<RtVertex>();
    let vtx_buf = metal
        .new_buffer_from_bytes(pod_slice_bytes(&vertices))
        .map_err(|e| format!("vertex buffer alloc failed: {e}"))?;
    let idx_buf = metal
        .new_buffer_from_bytes(pod_slice_bytes(&indices))
        .map_err(|e| format!("index buffer alloc failed: {e}"))?;
    let mesh_buf = metal
        .new_buffer_from_bytes(pod_slice_bytes(&meshes))
        .map_err(|e| format!("mesh buffer alloc failed: {e}"))?;

    let blas_build = |mr: MeshRange, tris: usize| -> Result<blaze_silicon::MetalAccelStruct, String> {
        let i_start = mr.offsets.y as usize;
        let i_end = i_start + tris * 3;
        let v_start = mr.offsets.x as usize;
        let max_v = indices[i_start..i_end].iter().copied().max().unwrap_or(0) as usize + 1;
        let vb = metal
            .new_buffer_from_bytes(pod_slice_bytes(&vertices[v_start..v_start + max_v]))
            .map_err(|e| format!("BLAS vertex buffer alloc failed: {e}"))?;
        let ib = metal
            .new_buffer_from_bytes(pod_slice_bytes(&indices[i_start..i_end]))
            .map_err(|e| format!("BLAS index buffer alloc failed: {e}"))?;
        metal
            .build_triangle_blas(&vb, vtx_stride, &ib, tris)
            .map_err(|e| format!("build_triangle_blas failed: {e}"))
    };

    let blas_floor = blas_build(m_floor, t_floor)?;
    let blas_pillars = blas_build(m_pillars, t_pillars)?;
    let blas_knot = blas_build(m_knot, t_knot)?;
    let blas_sphere = blas_build(m_sphere, t_sphere)?;
    let blas_gem = blas_build(m_gem, t_gem)?;
    let blas_refs = [&blas_floor, &blas_pillars, &blas_knot, &blas_sphere, &blas_gem];

    // 3. Allocate 12 live animated hardware TLAS instances + GPU rebuild scratch buffer.
    const NUM_INSTANCES: usize = 12;
    let total_instanced_tris = t_floor + t_pillars + t_knot + t_sphere * 7 + t_gem * 2;

    let mut inst_desc_buf = metal
        .new_buffer_shared(NUM_INSTANCES * core::mem::size_of::<MtlInstanceDescriptor>())
        .map_err(|e| format!("instance descriptor buffer alloc failed: {e}"))?;
    let mut inst_meta_buf = metal
        .new_buffer_shared(NUM_INSTANCES * core::mem::size_of::<InstanceMeta>())
        .map_err(|e| format!("instance meta buffer alloc failed: {e}"))?;
    let mut root_buf = metal
        .new_buffer_shared(core::mem::size_of::<RtFrameRoot>())
        .map_err(|e| format!("root buffer alloc failed: {e}"))?;

    let update_scene = |t: f32,
                        descs: &mut [MtlInstanceDescriptor],
                        metas: &mut [InstanceMeta]|
     -> ([f32; 3], [f32; 3]) {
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
            let (mat, r0, r1, r2) = make_transform(pos, ry, rx, scale);
            descs[idx] = MtlInstanceDescriptor {
                transformation_matrix: mat,
                options: MTL_INSTANCE_OPTION_OPAQUE,
                mask: 0xFF,
                intersection_function_table_offset: 0,
                acceleration_structure_index: blas_id,
            };
            metas[idx] = InstanceMeta {
                rot_col0: r0,
                rot_col1: r1,
                rot_col2: r2,
                albedo_rough: vec4(albedo[0], albedo[1], albedo[2], rough),
                emissive_ior: vec4(emissive[0], emissive[1], emissive[2], ior),
                flags: uvec4(blas_id, mat_kind, 0, 0),
            };
        };

        // 0: Checkered dark marble + gold inlay reflective gallery floor
        set_inst(0, 0, [0.0, 0.0, 0.0], 0.0, 0.0, 1.0, [0.12, 0.13, 0.16], 0.08, [0.0; 3], 1.5, 4);
        // 1: Dark satin obsidian pedestals & colonnade pillars
        set_inst(1, 1, [0.0, 0.0, 0.0], 0.0, 0.0, 1.0, [0.08, 0.09, 0.12], 0.22, [0.0; 3], 1.5, 0);
        // 2: Hero rotating sculpted metallic gold (2,3) Torus Knot
        set_inst(
            2,
            2,
            [0.0, 0.44 + 0.08 * (t * 1.4).sin(), 0.0],
            t * 0.55,
            0.35 * (t * 0.37).sin(),
            1.0,
            [0.98, 0.76, 0.34],
            0.055,
            [0.0; 3],
            1.5,
            1,
        );

        let orbit_r = 2.15_f32;
        let a0 = t * 0.65;
        // 3: Pure Diamond Sphere (IOR 2.42)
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

        // 8..9: Orbiting warm amber & cool cyan area-light orbs
        let la0 = -t * 0.95 + 0.4;
        let light0 = [3.1 * la0.cos(), 1.85 + 0.38 * (t * 1.1).sin(), 3.1 * la0.sin()];
        set_inst(8, 3, light0, 0.0, 0.0, 0.16, [1.0, 0.85, 0.55], 0.0, [20.0, 13.5, 6.5], 1.0, 3);

        let la1 = -t * 0.95 + PI + 0.4;
        let light1 = [3.1 * la1.cos(), 1.65 + 0.42 * (t * 1.3 + 1.4).cos(), 3.1 * la1.sin()];
        set_inst(9, 3, light1, 0.0, 0.0, 0.16, [0.55, 0.90, 1.0], 0.0, [6.5, 15.0, 22.0], 1.0, 3);

        // 10..11: Counter-orbiting faceted ruby & amethyst refractive crystal gems
        let ga0 = -t * 0.48 + 0.9;
        set_inst(
            10,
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
            11,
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

        (light0, light1)
    };

    // Initial TLAS build on GPU (writes directly into unified shared GPU memory!)
    update_scene(0.0, inst_desc_buf.as_mut_slice(), inst_meta_buf.as_mut_slice());
    let (tlas, tlas_scratch) = metal
        .build_instance_tlas(&blas_refs, &inst_desc_buf, NUM_INSTANCES)
        .map_err(|e| format!("build_instance_tlas failed: {e}"))?;

    // 4. Open live 120 Hz ProMotion macOS NSWindow + CAMetalLayer!
    let mut window = LiveMetalWindow::open(
        &metal,
        "Blaze Pure-Rust 120 Hz Hardware Ray Tracing",
        1280,
        800,
    )
    .map_err(|e| format!("LiveMetalWindow::open failed: {e}"))?;

    println!(
        "Blaze Pure-Rust 120 Hz Hardware Ray Tracing opened on {gpu_name} | \
         compiled {msl_bytes}B MSL from #[gpu::kernel] | \
         5 hardware BLASes, {NUM_INSTANCES} live TLAS instances ({total_instanced_tris} tris) | \
         Drag=orbit, Scroll=zoom, Space=pause, R=reset, 1/2/4=SPP, Esc=quit"
    );

    let mut cam_yaw = 0.45_f32;
    let mut cam_pitch = 0.28_f32;
    let mut cam_dist = 5.45_f32;
    let mut paused = false;
    let mut sim_time = 0.0_f32;
    let mut spp: u32 = if window.width_px() >= 2000 { 1 } else { 2 };
    let mut frame_idx: u32 = 0;
    let mut total_frames: u64 = 0;

    let mut last_tick = Instant::now();
    let mut hud_timer = Instant::now();
    let mut hud_frames: u32 = 0;
    let mut gpu_ns_ema: f64 = 0.0;

    // Compile-time-verified resource slots generated by `#[gpu::kernel]`!
    let root_slot = hardware_rt_120hz::root.index();
    let scene_slot = hardware_rt_120hz::scene.index();
    let vertices_slot = hardware_rt_120hz::vertices.index();
    let indices_slot = hardware_rt_120hz::indices.index();
    let meshes_slot = hardware_rt_120hz::meshes.index();
    let instances_slot = hardware_rt_120hz::instances.index();
    let out_tex_slot = hardware_rt_120hz::out_tex.index();

    loop {
        let now = Instant::now();
        let dt = (now - last_tick).as_secs_f32().clamp(0.0, 0.05);
        last_tick = now;

        let input = window.poll_events();
        if input.should_close {
            break;
        }
        cam_yaw -= input.drag_dx * 0.0065;
        cam_pitch = (cam_pitch + input.drag_dy * 0.0055).clamp(-0.35, 1.15);
        if input.scroll_dy != 0.0 {
            cam_dist = (cam_dist * (1.0 - input.scroll_dy * 0.035)).clamp(2.4, 14.0);
        }
        if input.toggle_pause {
            paused = !paused;
        }
        if input.reset_camera {
            cam_yaw = 0.45;
            cam_pitch = 0.28;
            cam_dist = 5.45;
        }
        if input.requested_spp != 0 {
            spp = input.requested_spp;
        }
        if !paused {
            sim_time += dt;
        }

        let w = input.drawable_width.max(1);
        let h = input.drawable_height.max(1);

        // Animate hardware TLAS transforms & materials directly in unified memory
        let (l0, l1) = update_scene(
            sim_time,
            inst_desc_buf.as_mut_slice(),
            inst_meta_buf.as_mut_slice(),
        );

        // Orbit camera basis
        let target = vec3(0.0, 0.12, 0.0);
        let eye = vec3(
            cam_dist * cam_pitch.cos() * cam_yaw.sin(),
            0.20 + cam_dist * cam_pitch.sin(),
            cam_dist * cam_pitch.cos() * cam_yaw.cos(),
        );
        let fwd = normalize(target - eye);
        let right = normalize(cross(fwd, vec3(0.0, 1.0, 0.0)));
        let up = normalize(cross(right, fwd));

        root_buf.as_mut_slice::<RtFrameRoot>()[0] = RtFrameRoot {
            cam_pos: vec4(eye.x, eye.y, eye.z, sim_time),
            cam_right: vec4(right.x, right.y, right.z, 0.0),
            cam_up: vec4(up.x, up.y, up.z, 0.0),
            cam_fwd: vec4(fwd.x, fwd.y, fwd.z, 0.0),
            light0_pos: vec4(l0[0], l0[1], l0[2], 0.0),
            light1_pos: vec4(l1[0], l1[1], l1[2], 0.0),
            dims: uvec4(w, h, frame_idx, spp),
        };

        let tg = [((w as usize) + 7) / 8, ((h as usize) + 7) / 8, 1];
        let timing = window
            .present_rt_frame(
                &metal,
                &kernel,
                &[
                    (root_slot, &root_buf),
                    (vertices_slot, &vtx_buf),
                    (indices_slot, &idx_buf),
                    (meshes_slot, &mesh_buf),
                    (instances_slot, &inst_meta_buf),
                ],
                scene_slot,
                &tlas,
                &blas_refs,
                out_tex_slot,
                Some((&inst_desc_buf, NUM_INSTANCES, &tlas_scratch)),
                tg,
                [8, 8, 1],
            )
            .map_err(|e| format!("present_rt_frame failed: {e}"))?;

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
            // ~5.2 hardware rays/sample average (primary + 3 shadow rays + ~1.2 reflection/refraction bounces)
            let est_rays_per_frame = (w as f64) * (h as f64) * (spp as f64) * 5.2;
            let grays_per_sec = if gpu_ns_ema > 0.0 {
                est_rays_per_frame / gpu_ns_ema
            } else {
                0.0
            };
            let state = if paused { "PAUSED" } else { "LIVE" };
            let title = format!(
                "Blaze Pure-Rust RT | {gpu_name} | {w}x{h} | {fps:.1} FPS | GPU {gpu_ms:.2} ms | ~{grays_per_sec:.2} Grays/s | {spp} SPP | {state}"
            );
            window.set_title(&title);
            if smoke_frames > 0 {
                println!("{title}");
            }
            hud_timer = Instant::now();
            hud_frames = 0;
        }

        if smoke_frames > 0 && total_frames >= smoke_frames {
            println!("Smoke test complete ({total_frames} live hardware-RT frames rendered).");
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
