//! `blaze-pbr`: Reusable `#![no_std]` sans-IO physically-based rendering & CC0 material library.
//!
//! Designed to be imported both by CAD (`blaze-cad-picture`, `blaze-cad`, `blaze-cad-cloth`) and
//! by external game engines, Flecs worlds, and renderers built on blaze:
//!
//! | module | what |
//! |---|---|
//! | [`brdf`] | Cook-Torrance GGX microfacet BRDF (anisotropy, height-correlated Smith G2, multi-scattering boost, clearcoat, Charlie sheen, dielectric IOR) |
//! | [`tonemap`] | AgX, AgX Punchy, and ACES Fitted filmic tone mapping + deterministic sRGB conversion |
//! | [`env`] | Procedural HDRI environments (`StudioSoftbox`, `GoldenHour`, `OvercastSky`, `HangarBay`) and deterministic roughness-filtered IBL + transmission |
//! | [`texture`] | Bilinear, stochastic hex-tile anti-repetition, and world-space triplanar sampling, tangent-space normal decoding, RNM normal blending, and deterministic 3D fBm noise |
//! | [`smart`] | Context-aware smart-material layering driven by `[AO, Curvature, Cavity, Height]` masks (edge wear, crevice grime, upward dust, macro breakup) |
//! | [`cc0`] | CC0 PBR texture pack descriptors (`Cc0PackView`) and seamless procedural PBR texture synthesis (`TimberPlanks`, `SlateShingles`, `AshlarStone`, `HullPlating`, `BrushedMetal`) |

#![no_std]
#![feature(register_tool, custom_inner_attributes, core_float_math)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

pub mod bloom;
pub mod brdf;
pub mod cc0;
pub mod denoise;
pub mod env;
pub mod smart;
pub mod texture;
pub mod tonemap;

pub use bloom::{PostProcessOpts, post_process_hdr};
pub use brdf::{
    SurfacePbr, charlie_d, dielectric_f0, eval_direct_brdf, fresnel_schlick, fresnel_schlick_roughness, ggx_d, ggx_d_aniso,
    multi_scatter_boost, sample_ggx_vndf, smith_v_ggx, specular_ao,
};
pub use cc0::{Cc0PackView, ProceduralKind, SynthesizedPack, synthesize_cc0_pack};
pub use denoise::{DenoiseOpts, GBufferPixel, denoise_atrous};
pub use env::{DominantLight, EnvironmentPreset, dominant_light, eval_ibl, eval_ibl_with_irradiance, sample_environment};
pub use smart::{SmartMaterial, SurfaceMasks, apply_smart_material};
pub use texture::{
    OwnedTexture, TextureView, decode_tangent_normal, fbm3, hash2, hash3, noise3, perturb_normal, rnm_blend, sample_bilinear,
    sample_bilinear_normal, sample_bilinear_srgb, sample_hex_tile, sample_hex_tile_normal, sample_hex_tile_srgb, sample_triplanar,
    sample_triplanar_normal, sample_triplanar_srgb,
};
pub use tonemap::{ToneMap, apply_tonemap, linear_to_srgb, quantize_u8, srgb_to_linear, srgb_to_linear_u8};

#[inline]
pub(crate) fn zip_rgb(a: [f64; 3], b: [f64; 3], f: impl Fn(f64, f64) -> f64) -> [f64; 3] {
    let [ar, ag, ab] = a;
    let [br, bg, bb] = b;
    [f(ar, br), f(ag, bg), f(ab, bb)]
}

/// Truncate toward zero, saturating out-of-range coordinates and mapping NaN to zero.
#[inline]
pub(crate) fn trunc_i64(value: f64) -> i64 {
    let bits = value.to_bits();
    let exponent = (bits >> 52) & 0x7ff;
    if exponent < 1023 || value.is_nan() {
        return 0;
    }
    if exponent >= 1023 + 63 {
        return if value.is_sign_negative() { i64::MIN } else { i64::MAX };
    }
    // Shift the implicit leading one from bit 52 to bit 0..=62.
    let significand = (bits & ((1 << 52) - 1)) | (1 << 52);
    let magnitude = (significand << 10) >> (1023 + 62 - exponent);
    let integer = i64::from_le_bytes(magnitude.to_le_bytes());
    if value.is_sign_negative() { -integer } else { integer }
}

#[cfg(test)]
mod tests {
    use blaze_math::Vec3;
    use blaze_own::testing::heap;
    use blaze_own::DropWith;

    use super::{
        Cc0PackView, DenoiseOpts, GBufferPixel, PostProcessOpts, ProceduralKind, SmartMaterial, SurfaceMasks, SurfacePbr,
        ToneMap, apply_smart_material, apply_tonemap, decode_tangent_normal, denoise_atrous, eval_direct_brdf,
        linear_to_srgb, post_process_hdr, quantize_u8, sample_bilinear, sample_ggx_vndf, sample_hex_tile,
        srgb_to_linear_u8, synthesize_cc0_pack,
    };

    #[test]
    fn ggx_brdf_energy_and_metallic_fresnel_behave_physically() {
        let n = Vec3::new(0.0, 0.0, 1.0);
        let t = Vec3::new(1.0, 0.0, 0.0);
        let b = Vec3::new(0.0, 1.0, 0.0);
        let Some(v) = Vec3::new(0.0, -0.5, 0.8660254).normalized() else { panic!("invalid view") };
        let Some(l) = Vec3::new(0.0, 0.5, 0.8660254).normalized() else { panic!("invalid mirror reflection") };

        let metal = SurfacePbr { base_colour: [0.95, 0.72, 0.35], metallic: 1.0, roughness: 0.15, ..SurfacePbr::DEFAULT };
        let matte = SurfacePbr { base_colour: [0.95, 0.72, 0.35], metallic: 0.0, roughness: 0.85, ..SurfacePbr::DEFAULT };
        let r_metal = eval_direct_brdf(&metal, n, t, b, v, l);
        let r_matte = eval_direct_brdf(&matte, n, t, b, v, l);

        assert!(r_metal[0] > r_matte[0] * 3.0, "smooth gold mirror highlight must vastly exceed matte: {r_metal:?} vs {r_matte:?}");
        assert!(r_metal[0] > r_metal[2] * 2.0, "gold specular must preserve metallic tint: {r_metal:?}");
        assert!(r_metal.iter().all(|x| x.is_finite() && *x >= 0.0));
    }

    #[test]
    fn agx_preserves_neutral_greys_and_srgb_bytes_round_trip() {
        for mode in [ToneMap::AgX, ToneMap::AgXPunchy] {
            for grey in [0.05, 0.18, 1.0, 4.0] {
                let [r, g, b] = apply_tonemap([grey; 3], 1.0, mode);
                assert!((r - g).abs() < 0.002 && (r - b).abs() < 0.002);
            }
        }
        for byte in 0..=u8::MAX {
            assert_eq!(quantize_u8(linear_to_srgb(srgb_to_linear_u8(byte))), byte);
        }
    }

    #[test]
    fn agx_and_aces_tonemap_compress_hdr_monotonically_without_nan() {
        for mode in [ToneMap::AgX, ToneMap::AgXPunchy, ToneMap::Aces] {
            let low = apply_tonemap([0.2, 0.2, 0.2], 1.0, mode);
            let mid = apply_tonemap([1.0, 1.0, 1.0], 1.0, mode);
            let high = apply_tonemap([12.0, 12.0, 12.0], 1.0, mode);
            assert!(low[0] < mid[0] && mid[0] < high[0], "{mode:?} must be strictly monotonic: {low:?} {mid:?} {high:?}");
            assert!(high[0] <= 1.0 && high[0] > 0.75, "{mode:?} must compress HDR smoothly into (0.75, 1.0]: {high:?}");
        }
    }

    #[test]
    fn smart_material_wears_convex_edges_and_darkens_concave_crevices() {
        let base = SurfacePbr { base_colour: [0.18, 0.26, 0.34], metallic: 0.1, roughness: 0.45, ..SurfacePbr::DEFAULT };
        let up = Vec3::new(0.0, 0.0, 1.0);
        let p = Vec3::new(0.5, 0.25, 0.1);
        let n = Vec3::new(0.0, 0.0, 1.0);

        let convex = apply_smart_material(
            base,
            SurfaceMasks { ao: 1.0, curvature: 0.90, cavity: 1.0, height: 0.5 },
            p,
            n,
            up,
            &SmartMaterial::PAINTED_METAL,
            1.0,
        );
        let concave = apply_smart_material(
            base,
            SurfaceMasks { ao: 0.25, curvature: 0.10, cavity: 0.15, height: 0.5 },
            p,
            n,
            up,
            &SmartMaterial::PAINTED_METAL,
            1.0,
        );
        assert!(convex.metallic > base.metallic + 0.25, "convex edge must expose bare metal: {}", convex.metallic);
        assert!(convex.base_colour[0] > concave.base_colour[0] * 2.0, "convex wear must be brighter than crevice grime");
        assert!(concave.roughness > convex.roughness + 0.25, "crevice grime must be rougher than burnished edge");
    }

    #[test]
    fn cc0_defaults_keep_uvs_and_relief_follows_increasing_v() {
        let h = heap().alloc();
        let pack = match synthesize_cc0_pack(
            ProceduralKind::TimberPlanks { base_rgb: [0.36, 0.20, 0.10], planks: 4 },
            64,
            h,
            h,
        ) {
            Ok(pack) => pack,
            Err(error) => panic!("timber synthesis failed: {error:?}"),
        };
        let view = Cc0PackView { normal: Some(pack.textures().normal.view()), ..Cc0PackView::default() };
        assert_eq!(view.uv_scale, [1.0, 1.0]);
        assert_eq!(view.normal_scale, 1.0);
        // From row 0 to row 2 the board rises out of the lap groove.
        // At row 1 the normal must tilt toward decreasing V.
        let Some(normal) = view.normal else { panic!("missing timber normal map") };
        let sample = sample_bilinear(&normal, [0.5 / 64.0, 1.5 / 64.0]);
        assert!(decode_tangent_normal(sample, view.normal_scale)[1] < 0.0);
    }

    #[test]
    fn synthesize_cc0_pack_is_deterministic_and_non_trivial() {
        let h = heap().alloc();
        let synth = || {
            let kind = ProceduralKind::TimberPlanks { base_rgb: [0.36, 0.20, 0.10], planks: 6 };
            match synthesize_cc0_pack(kind, 64, h, h) {
                Ok(pack) => pack,
                Err(error) => panic!("timber synthesis failed: {error:?}"),
            }
        };
        let a = synth();
        let b = synth();
        let (a, b) = (a.textures(), b.textures());
        assert_eq!(a.albedo.pixels.as_slice(), b.albedo.pixels.as_slice());
        assert_eq!(a.normal.pixels.as_slice(), b.normal.pixels.as_slice());
        assert_eq!(a.orm.pixels.as_slice(), b.orm.pixels.as_slice());
        let non_flat = a.normal.pixels.chunks_exact(4).filter(|p| !p.starts_with(&[128, 128])).count();
        assert!(non_flat > 500, "synthesized wood normal map must have rich grain/plank relief: {non_flat}");

        // Hex tiling returns valid finite normalized colors.
        let s = sample_hex_tile(&a.albedo.view(), [3.7, 2.4], 0.5);
        assert!(s.iter().all(|c| c.is_finite() && (0.0..=1.0).contains(c)));
    }

    #[test]
    fn allocation_failures_release_partial_texture_packs_and_frames() {
        use blaze_own::{AllocFailure, Erased, testing::every_failure};

        let events = match every_failure(&heap().alloc(), |allocator| -> Result<(), AllocFailure> {
            let erased = Erased::new(allocator);
            let alloc = erased.handle();
            let kind = ProceduralKind::BrushedMetal { base_rgb: [0.5; 3], roughness: 0.3 };
            let pack = synthesize_cc0_pack(kind, 16, alloc, alloc)?;
            assert_eq!(pack.textures().orm.pixels.len(), 16 * 16 * 4);
            let hdr = [[2.0; 3]; 16];
            let pixels = post_process_hdr(&hdr, 4, 4, PostProcessOpts::DEFAULT, alloc, alloc)?;
            pixels.drop_with(alloc);
            Ok(())
        }) {
            Ok(events) => events,
            Err(error) => panic!("refusals must propagate and release earlier allocations: {error:?}"),
        };
        assert!(events >= 8);
    }

    #[test]
    fn hdr_post_process_bloom_creates_deterministic_emissive_halo() {
        let h = heap().alloc();
        let mut hdr = [[0.01; 3]; 32 * 32];
        for row in hdr.chunks_exact_mut(32).skip(14).take(4) {
            row[14..=17].fill([0.8, 10.0, 14.0]);
        }
        let opts_on = PostProcessOpts {
            bloom_threshold: 1.0,
            bloom_strength: 0.25,
            vignette: 0.0,
            ..PostProcessOpts::DEFAULT
        };
        let opts_off = PostProcessOpts {
            bloom_strength: 0.0,
            vignette: 0.0,
            ..opts_on
        };
        let render = |opts| match post_process_hdr(&hdr, 32, 32, opts, h, h) {
            Ok(pixels) => {
                let frame = <[u8; 32 * 32 * 4]>::try_from(pixels.as_slice());
                pixels.drop_with(h);
                let Ok(frame) = frame else { panic!("expected a 32 × 32 RGBA frame") };
                frame
            }
            Err(error) => panic!("HDR post-processing failed: {error:?}"),
        };
        let out_bloom = render(opts_on);
        let out_bloom2 = render(opts_on);
        let out_none = render(opts_off);

        assert_eq!(out_bloom, out_bloom2, "HDR bloom must be bit-identical across runs");
        // Pixel (19, 15) is 2px outside the emissive block: bloom must brighten its cyan channels!
        let idx = (15 * 32 + 19) * 4;
        assert!(
            out_bloom[idx + 2] > out_none[idx + 2] + 15,
            "bloom must spill cyan halo onto neighboring dark pixels: with={} without={}",
            out_bloom[idx + 2],
            out_none[idx + 2]
        );
    }

    #[test]
    fn vndf_ggx_samples_tight_lobe_when_smooth_and_broad_when_rough() {
        let n = Vec3::new(0.0, 0.0, 1.0);
        let t = Vec3::new(1.0, 0.0, 0.0);
        let b = Vec3::new(0.0, 1.0, 0.0);
        let Some(v) = Vec3::new(0.0, -0.6, 0.8).normalized() else { panic!("invalid view") };
        let Some(mirror) = Vec3::new(0.0, 0.6, 0.8).normalized() else { panic!("invalid mirror reflection") };

        let mut dot_smooth = 0.0;
        let mut dot_rough = 0.0;
        for i in 0..16 {
            let u1 = (f64::from(i) + 0.5) / 16.0;
            let x = f64::from(i) * 0.6180339887;
            // The sample index is nonnegative, so floor equals truncation.
            let u2 = x - core::f64::math::floor(x);
            let ls = sample_ggx_vndf(v, n, t, b, 0.05, 0.0, u1, u2);
            let lr = sample_ggx_vndf(v, n, t, b, 0.65, 0.0, u1, u2);
            dot_smooth += ls.dot(mirror);
            dot_rough += lr.dot(mirror);
        }
        assert!(dot_smooth / 16.0 > 0.98, "smooth GGX VNDF must hug mirror vector: {}", dot_smooth / 16.0);
        assert!(dot_rough / 16.0 < dot_smooth / 16.0 - 0.15, "rough GGX VNDF must spread wider than smooth");
    }

    #[test]
    fn atrous_denoiser_smooths_flat_noise_while_preserving_sharp_albedo_and_depth_edges() {
        let h = heap().alloc();
        let mut hdr = [[0.0; 3]; 24 * 24];
        let mut gbuf = [GBufferPixel::SKY; 24 * 24];
        for y in 0..24 {
            for x in 0..24 {
                let right_half = x >= 12;
                let noise = if (x + y) % 2 == 0 { 0.12 } else { -0.12 };
                let base = if right_half { 0.80 } else { 0.20 };
                hdr[y * 24 + x] = [base + noise; 3];
                gbuf[y * 24 + x] = GBufferPixel {
                    albedo: if right_half { [0.8, 0.8, 0.8] } else { [0.2, 0.2, 0.2] },
                    normal: [0.0, 0.0, 1.0],
                    depth: if right_half { 2.0 } else { 5.0 },
                    preserve: 0.0,
                };
            }
        }
        let mut hdr_copy = hdr;
        for frame in [&mut hdr, &mut hdr_copy] {
            if let Err(error) = denoise_atrous(frame, &gbuf, 24, 24, DenoiseOpts::DEFAULT, h) {
                panic!("denoise failed: {error:?}");
            }
        }
        assert_eq!(hdr, hdr_copy, "denoiser must be deterministic");

        // Flat interior checkerboard noise must be drastically reduced.
        let p_a = hdr[10 * 24 + 5][0];
        let p_b = hdr[10 * 24 + 6][0];
        assert!((p_a - p_b).abs() < 0.05, "flat interior noise must smooth out: {p_a} vs {p_b}");

        // Sharp depth + albedo edge at x=11 vs x=12 must stay razor sharp!
        let left_edge = hdr[10 * 24 + 11][0];
        let right_edge = hdr[10 * 24 + 12][0];
        assert!(right_edge - left_edge > 0.45, "sharp G-buffer edge must not bleed: left={left_edge} right={right_edge}");
    }
}
