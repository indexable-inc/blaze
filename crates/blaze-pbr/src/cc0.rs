//! CC0 PBR texture pack descriptors and deterministic procedural CC0-format texture synthesis
//! (seamless tileable albedo, tangent-space normal, and glTF-standard packed ORM maps).
//!
//! Works seamlessly with external CC0 PBR packs (AmbientCG, Poly Haven) loaded as RGBA8 images
//! as well as built-in zero-dependency synthesized packs for `#![no_std]` builds and tests.

#![blaze::sans_io]

use blaze_math::{Vec3, cos, sin, sqrt};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap};

use crate::brdf::unit;
use crate::texture::{OwnedTexture, TextureView, fbm3, hash2};
use crate::tonemap::{linear_to_srgb, quantize_u8};

/// Borrowed CC0 PBR texture pack (compatible with AmbientCG / Poly Haven / glTF 2.0 ORM).
#[derive(Clone, Copy, Debug)]
pub struct Cc0PackView<'a> {
    /// sRGB RGBA8 base colour map.
    pub albedo: Option<TextureView<'a>>,
    /// Linear tangent-space RGB normal map (`[128, 128, 255]` = flat).
    pub normal: Option<TextureView<'a>>,
    /// glTF 2.0 packed ORM map: `R = AO`, `G = Roughness`, `B = Metallic`.
    pub orm: Option<TextureView<'a>>,
    /// Normal map bump strength (default `1.0`).
    pub normal_scale: f64,
    /// Whether to apply stochastic hex-tiling to eliminate periodic repetition on large spans.
    pub hex_tile: bool,
    /// UV repeat scale (`1.0` = use mesh metric UVs verbatim).
    pub uv_scale: [f64; 2],
}

impl Default for Cc0PackView<'_> {
    fn default() -> Self {
        Self::NONE
    }
}

impl<'a> Cc0PackView<'a> {
    pub const NONE: Cc0PackView<'static> = Cc0PackView {
        albedo: None,
        normal: None,
        orm: None,
        normal_scale: 1.0,
        hex_tile: false,
        uv_scale: [1.0, 1.0],
    };
}

/// Three maps sharing one allocator. A 4096² RGBA8 map fits a compact vector.
#[blaze::linear]
#[derive(Debug)]
pub struct PackTextures {
    pub albedo: OwnedTexture,
    pub normal: OwnedTexture,
    /// glTF 2.0 packed ORM: `R = AO`, `G = Roughness`, `B = Metallic`, `A = 255`.
    pub orm: OwnedTexture,
}

impl<'a> DropWith<Alloc<'a>> for PackTextures {
    fn drop_with(self, alloc: Alloc<'a>) {
        (self.albedo, (self.normal, self.orm)).drop_with(alloc);
    }
}

/// Owned tileable PBR textures. A single guard releases all maps when the pack
/// leaves scope. Borrowed field access keeps the maps paired with their allocator.
pub struct SynthesizedPack<'a>(
    LinearGuard<(PackTextures, Alloc<'a>), for<'b> fn((PackTextures, Alloc<'b>))>,
);

impl core::fmt::Debug for SynthesizedPack<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Debug::fmt(self.textures(), f)
    }
}

impl SynthesizedPack<'_> {
    /// Borrow the original maps for export without transferring their storage.
    pub fn textures(&self) -> &PackTextures {
        &self.0.0
    }

    pub fn view(&self, normal_scale: f64, hex_tile: bool) -> Cc0PackView<'_> {
        let maps = self.textures();
        Cc0PackView {
            albedo: Some(maps.albedo.view()),
            normal: Some(maps.normal.view()),
            orm: Some(maps.orm.view()),
            normal_scale,
            hex_tile,
            uv_scale: [1.0, 1.0],
        }
    }
}

/// Built-in procedural CC0-style seamless tileable material generators.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum ProceduralKind {
    /// Horizontal milled timber planks with flowing organic wood grain, knots, bevel plank seams,
    /// and realistic per-plank colour & roughness variation.
    TimberPlanks {
        /// Base linear RGB wood colour (e.g. `[0.34, 0.19, 0.09]`).
        base_rgb: [f64; 3],
        /// Number of planks across one vertical tile (`4..=12`).
        planks: u32,
    },
    /// Continuous solid milled hardwood (oak, walnut, cedar timber posts, beams, window mullions,
    /// and paneled doors) with elongated natural wood grain and zero clapboard seams.
    MilledWood {
        /// Base linear RGB wood colour (e.g. `[0.16, 0.085, 0.042]` for stained oak).
        base_rgb: [f64; 3],
        /// Base surface roughness (`0.38..=0.62` for oiled/satin architectural timber).
        roughness: f64,
    },
    /// Overlapping weathered slate roof shingles with beveled courses, cleft stone micro-relief,
    /// and slight mineral colour variation.
    SlateShingles {
        base_rgb: [f64; 3],
        rows: u32,
        cols: u32,
    },
    /// Coursed architectural ashlar stone blocks with recessed mortar joints and chiseled texture.
    AshlarStone {
        base_rgb: [f64; 3],
        rows: u32,
        cols: u32,
    },
    /// Aerospace/naval painted hull plating with recessed panel seams, corner rivets, subtle
    /// orange-peel micro-texture, and oil streaks.
    HullPlating {
        base_rgb: [f64; 3],
        metallic: f64,
        roughness: f64,
        panels: u32,
    },
    /// Directional brushed/machined titanium or steel with fine anisotropic streaks.
    BrushedMetal {
        base_rgb: [f64; 3],
        roughness: f64,
    },
    /// Diagonal 2×2 twill aerospace carbon-fiber composite weave.
    CarbonWeave {
        base_rgb: [f64; 3],
        roughness: f64,
    },
    /// Hand-forged matte architectural wrought iron or blackened steel with micro-hammering.
    WroughtIron {
        base_rgb: [f64; 3],
        roughness: f64,
    },
    /// Architectural aged copper or standing-seam zinc with subtle verdigris patina in crevices.
    AgedCopper {
        base_rgb: [f64; 3],
        /// Patina blend strength in `0.0..=1.0`.
        patina: f64,
    },
    /// Deep furrowed alpine conifer/spruce bark with warm inner fissures and mossy ridges.
    TreeBark {
        base_rgb: [f64; 3],
    },
    /// Layered alpine spruce/pine needle clusters with organic colour variation and deep shade.
    PineFoliage {
        base_rgb: [f64; 3],
    },
    /// Fractured natural alpine granite / basalt rock with mineral speckles, dark crevices,
    /// and organic moss/lichen patches (zero masonry grid — ideal for boulders & flagstones).
    WeatheredRock {
        base_rgb: [f64; 3],
        /// Moss & lichen coverage strength in `0.0..=1.0`.
        moss: f64,
    },
}

/// Synthesize a seamless tileable `resolution × resolution` PBR pack (`albedo`, `normal`, `orm`)
/// deterministically in `alloc`. Resolutions above 4096 return a capacity error.
pub fn synthesize_cc0_pack<'a>(
    kind: ProceduralKind,
    resolution: u32,
    alloc: Alloc<'a>,
    scratch: Alloc<'_>,
) -> Result<SynthesizedPack<'a>, AllocFailure> {
    let resolution = resolution.max(16);
    let res = usize::try_from(resolution).unwrap_or(usize::MAX);
    let overflow = AllocFailure::CapacityOverflow {
        what: "CC0 texture resolution",
        len: 0,
        additional: res,
    };
    // Three RGBA8 maps and one f64 height field use 320 MiB at 4096².
    if res > 4096 {
        return Err(overflow);
    }
    let n = res.checked_mul(res).ok_or(overflow)?;
    let rgba_bytes = n.checked_mul(4).ok_or(overflow)?;
    // Material inputs are normalized channels. Bound them once before generating pixels.
    let mut kind = kind;
    let rgb = match &mut kind {
        ProceduralKind::TimberPlanks { base_rgb, .. }
        | ProceduralKind::SlateShingles { base_rgb, .. }
        | ProceduralKind::AshlarStone { base_rgb, .. }
        | ProceduralKind::TreeBark { base_rgb }
        | ProceduralKind::PineFoliage { base_rgb } => base_rgb,
        ProceduralKind::MilledWood { base_rgb, roughness }
        | ProceduralKind::BrushedMetal { base_rgb, roughness }
        | ProceduralKind::CarbonWeave { base_rgb, roughness }
        | ProceduralKind::WroughtIron { base_rgb, roughness } => {
            *roughness = unit(*roughness);
            base_rgb
        }
        ProceduralKind::HullPlating { base_rgb, metallic, roughness, .. } => {
            *metallic = unit(*metallic);
            *roughness = unit(*roughness);
            base_rgb
        }
        ProceduralKind::AgedCopper { base_rgb, patina } => {
            *patina = unit(*patina);
            base_rgb
        }
        ProceduralKind::WeatheredRock { base_rgb, moss } => {
            *moss = unit(*moss);
            base_rgb
        }
    };
    *rgb = (*rgb).map(unit);

    // At most 4096² heights, so both length and capacity fit in u32.
    let mut height = LinearGuard::new(
        with alloc = scratch { cap::CompactVec::<f64>::try_with_capacity(n) }?,
        move |v| v.drop_with(scratch),
    );
    fn release(#[blaze::consumes] (maps, alloc): (PackTextures, Alloc<'_>)) {
        maps.drop_with(alloc);
    }
    let empty = || OwnedTexture { width: resolution, height: resolution, pixels: cap::CompactVec::new() };
    let maps = PackTextures { albedo: empty(), normal: empty(), orm: empty() };
    let mut pack = SynthesizedPack(LinearGuard::new((maps, alloc), release));
    let maps = &mut pack.0.0;
    with alloc = alloc {
        maps.albedo.pixels.try_reserve_exact(rgba_bytes)?;
        maps.orm.pixels.try_reserve_exact(rgba_bytes)?;
        maps.normal.pixels.try_reserve_exact(rgba_bytes)?;
    }

    let scale = f64::from(resolution);
    let inv_res = 1.0 / scale;

    for py in 0..resolution {
        let v = (f64::from(py) + 0.5) * inv_res;
        for px in 0..resolution {
            let u = (f64::from(px) + 0.5) * inv_res;
            let s = eval_procedural_sample(kind, u, v);
            with alloc = scratch { height.try_push(s.height) }.map_err(|r| r.why)?;

            with alloc = alloc {
                maps.albedo.pixels.try_extend_from_slice(&s.albedo)?;
                maps.orm.pixels.try_extend_from_slice(&s.orm)?;
            }
        }
    }

    // Derive seamless periodic tangent-space normal map via central differences of `height`.
    let bump_gain = match kind {
        ProceduralKind::TimberPlanks { .. } => 0.85,
        ProceduralKind::MilledWood { .. } => 0.45,
        ProceduralKind::SlateShingles { .. } => 1.45,
        ProceduralKind::AshlarStone { .. } => 1.55,
        ProceduralKind::HullPlating { .. } => 1.20,
        ProceduralKind::BrushedMetal { .. } => 0.20,
        ProceduralKind::CarbonWeave { .. } => 0.75,
        ProceduralKind::WroughtIron { .. } => 0.85,
        ProceduralKind::AgedCopper { .. } => 0.40,
        ProceduralKind::TreeBark { .. } => 1.95,
        ProceduralKind::PineFoliage { .. } => 1.35,
        ProceduralKind::WeatheredRock { .. } => 1.85,
    };
    let height_at = |x: usize, y: usize| height.as_slice().get(y * res + x).copied().ok_or(overflow);
    for py in 0..res {
        let ym = (py + res - 1) % res;
        let yp = (py + 1) % res;
        for px in 0..res {
            let xm = (px + res - 1) % res;
            let xp = (px + 1) % res;
            let dh_dx = (height_at(xp, py)? - height_at(xm, py)?) * 0.5 * scale * 0.06 * bump_gain;
            let dh_dy = (height_at(px, yp)? - height_at(px, ym)?) * 0.5 * scale * 0.06 * bump_gain;
            // Both UV coordinates increase with pixel indices. The tangent-space
            // normal opposes the height gradient along both +U and +V.
            let nx = -dh_dx;
            let ny = -dh_dy;
            let nz = 1.0;
            let inv = 1.0 / sqrt(nx * nx + ny * ny + nz * nz);
            let [r, g, b] = [nx, ny, nz].map(|v| quantize_u8(v * inv * 0.5 + 0.5));
            with alloc = alloc { maps.normal.pixels.try_extend_from_slice(&[r, g, b, 255]) }?;
        }
    }

    Ok(pack)
}

// Only height feeds further arithmetic. Both colour maps are ready to append.
struct Sample {
    height: f64,
    albedo: [u8; 4],
    orm: [u8; 4],
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Sample>() == 16);

impl Sample {
    fn encode(albedo: [f64; 3], height: f64, orm: [f64; 3]) -> Self {
        let [r, g, b] = albedo.map(|channel| quantize_u8(linear_to_srgb(channel)));
        let [ao, roughness, metallic] = orm.map(quantize_u8);
        Self { height, albedo: [r, g, b, 255], orm: [ao, roughness, metallic, 255] }
    }
}

/// Seamless tileable 2D noise mapped onto a 4D torus-projected 3D loop so edges wrap with zero seam.
#[inline]
fn tile_fbm(u: f64, v: f64, freq_u: f64, freq_v: f64, octaves: u8) -> f64 {
    let au = u * core::f64::consts::TAU;
    let av = v * core::f64::consts::TAU;
    let p = Vec3::new(
        cos(au) * freq_u * 0.5 + sin(av) * freq_v * 0.17,
        sin(au) * freq_u * 0.5 + cos(av) * freq_v * 0.5,
        sin(av) * freq_v * 0.5 - cos(au) * freq_u * 0.17,
    );
    fbm3(p, octaves)
}

fn eval_procedural_sample(kind: ProceduralKind, u: f64, v: f64) -> Sample {
    // Unit UVs scaled by u32 repeat counts give nonnegative cell coordinates.
    let cell = |x: f64| {
        let bounded = if x.is_finite() { x.clamp(0.0, f64::from(u32::MAX)) } else { 0.0 };
        let index = core::f64::math::floor(bounded);
        (crate::trunc_i64(index), bounded - index)
    };
    match kind {
        ProceduralKind::TimberPlanks { base_rgb: [red, green, blue], planks } => {
            let np = f64::from(planks.max(2));
            let row_f = v * np;
            let (row, rv) = cell(row_f);
            let stagger = hash2(row, 11, 0x1234);
            let col_f = core::f64::math::rem_euclid(u + stagger, 1.0);
            let (col, cu) = cell(col_f);

            // Real architectural Western Red Cedar shiplap/clapboard: crisp horizontal shadow-line
            // lap groove + ultra-subtle tight end-grain hairline butt joint (1 per board span).
            let seam_v = (rv.min(1.0 - rv) / 0.036).clamp(0.0, 1.0);
            let seam_u = 0.72 + 0.28 * (cu.min(1.0 - cu) / 0.0045).clamp(0.0, 1.0);
            let seam = (seam_v * seam_u).clamp(0.0, 1.0);
            let lap_slope = rv; // subtle clapboard taper toward bottom drip edge
            let bevel = (rv.min(1.0 - rv) / 0.09).clamp(0.0, 1.0);

            // Kiln-dried cedar: elongated natural wood fibers along U + rich organic cathedrals.
            let plank_seed = hash2(row, col, 0x5678);
            let warp = tile_fbm(u, v, 1.4, 4.2, 3);
            let rings = sin((rv * 11.0 + warp * 2.8 + plank_seed * 9.0) * core::f64::consts::PI) * 0.5 + 0.5;
            let fine = tile_fbm(u, v, 1.6, 32.0, 3);
            let streak = tile_fbm(u, v, 0.9, 18.0, 2);
            let grain = 0.45 * rings + 0.35 * fine + 0.20 * streak;

            // Natural board-to-board honey / warm-chestnut tonal variation.
            let h_tone = hash2(row, 19, 0x9abc);
            let h_warm = hash2(row + 7, 5, 0x4242);
            let plank_tone = 0.76 + 0.44 * h_tone;
            let tone = plank_tone * (0.78 + 0.38 * grain) * (0.30 + 0.70 * seam);
            let albedo = [
                (red * tone * (0.93 + 0.16 * h_warm)).clamp(0.01, 0.95),
                (green * tone * (0.90 + 0.14 * h_warm)).clamp(0.01, 0.95),
                (blue * tone * (0.85 + 0.14 * (1.0 - h_warm))).clamp(0.01, 0.95),
            ];
            let roughness = (0.48 + 0.26 * (1.0 - grain) + 0.12 * (1.0 - h_tone) + 0.18 * (1.0 - seam)).clamp(0.26, 0.96);
            let ao = (0.24 + 0.76 * seam) * (0.88 + 0.12 * grain);
            let height = 0.14 * seam_v + 0.06 * lap_slope + 0.03 * bevel + 0.020 * grain;
            Sample::encode(albedo, height, [ao, roughness, 0.0])
        }
        ProceduralKind::MilledWood { base_rgb: [red, green, blue], roughness } => {
            // Continuous flowing solid hardwood grain (ideal for structural posts, beams, mullions & doors).
            let warp = tile_fbm(u, v, 1.2, 4.5, 3);
            let rings = sin((v * 14.0 + warp * 3.0) * core::f64::consts::PI) * 0.5 + 0.5;
            let fibers = tile_fbm(u, v, 1.6, 30.0, 3);
            let pores = tile_fbm(u, v, 4.0, 48.0, 2);
            let grain = 0.50 * rings + 0.35 * fibers + 0.15 * pores;
            let tone = 0.76 + 0.44 * grain;
            let albedo = [
                (red * tone).clamp(0.01, 0.95),
                (green * tone * 0.97).clamp(0.01, 0.95),
                (blue * tone * 0.92).clamp(0.01, 0.95),
            ];
            let r_out = (roughness + (1.0 - grain) * 0.22).clamp(0.22, 0.92);
            let ao = 0.86 + 0.14 * grain;
            let height = 0.028 * grain;
            Sample::encode(albedo, height, [ao, r_out, 0.0])
        }
        ProceduralKind::SlateShingles { base_rgb: [red, green, blue], rows, cols } => {
            let nr = f64::from(rows.max(2));
            let nc = f64::from(cols.max(2));
            // Subtle organic hand-riven drip-edge wave so courses read like authentic split Welsh slate!
            let edge_wave = (tile_fbm(u, v, 10.0, 5.0, 3) - 0.5) * 0.065;
            let rf = core::f64::math::rem_euclid(v * nr + edge_wave, nr);
            let (row, rv) = cell(rf);
            let offset = if row.rem_euclid(2) == 0 { 0.0 } else { 0.5 };
            let cf = core::f64::math::rem_euclid(u * nc + offset, nc);
            let (col, cu) = cell(cf);

            let edge_u = (cu.min(1.0 - cu) / 0.036).clamp(0.0, 1.0);
            let edge_v = (rv.min(1.0 - rv) / 0.062).clamp(0.0, 1.0);
            let drip_shadow = (rv / 0.12).clamp(0.0, 1.0);
            let lap = edge_u * edge_v;
            let cleft = tile_fbm(u, v, 6.0, 14.0, 4);
            let lichen = ((tile_fbm(u, v, 9.0, 9.0, 3) - 0.60) / 0.26).clamp(0.0, 1.0) * (1.0 - rv * 0.7);
            let chip = hash2(row, col, 0x3141);
            let tint = hash2(row + 13, col + 5, 0x7711);
            let tone = (0.64 + 0.62 * chip) * (0.76 + 0.36 * cleft) * (0.26 + 0.74 * lap) * (0.62 + 0.38 * drip_shadow);
            let [r, g, b] = [
                (red * tone * (0.88 + 0.22 * tint)).clamp(0.01, 0.9),
                (green * tone * (0.92 + 0.14 * chip)).clamp(0.01, 0.9),
                (blue * tone * (0.98 + 0.18 * (1.0 - tint))).clamp(0.01, 0.9),
            ];
            // Very subtle alpine moss/lichen whisper along shaded shingle laps.
            let moss_w = lichen * 0.20;
            let albedo = [
                r * (1.0 - moss_w) + 0.10 * moss_w,
                g * (1.0 - moss_w) + 0.13 * moss_w,
                b * (1.0 - moss_w) + 0.07 * moss_w,
            ];
            let roughness = (0.36 + 0.30 * (1.0 - cleft) + 0.16 * (1.0 - chip) + 0.22 * (1.0 - lap) + 0.12 * moss_w).clamp(0.20, 0.96);
            let ao = (0.22 + 0.78 * lap) * (0.70 + 0.30 * drip_shadow) * (0.84 + 0.16 * cleft);
            let height = 0.36 * (1.0 - rv) * edge_u + 0.055 * cleft + 0.12 * lap;
            Sample::encode(albedo, height, [ao, roughness, 0.04])
        }
        ProceduralKind::AshlarStone { base_rgb: [red, green, blue], rows, cols } => {
            let nr = f64::from(rows.max(2));
            let nc = f64::from(cols.max(2));
            let rf = v * nr;
            let (row, rv) = cell(rf);
            let offset = if row.rem_euclid(2) == 0 { 0.0 } else { 0.47 };
            let cf = core::f64::math::rem_euclid(u * nc + offset, nc);
            let (col, cu) = cell(cf);

            let jitter = (tile_fbm(u, v, 8.0, 8.0, 3) - 0.5) * 0.025;
            let m_u = ((cu.min(1.0 - cu) + jitter) / 0.048).clamp(0.0, 1.0);
            let m_v = ((rv.min(1.0 - rv) + jitter) / 0.068).clamp(0.0, 1.0);
            let block = m_u.min(m_v);

            let rock = tile_fbm(u, v, 10.0, 10.0, 4);
            let speckle = tile_fbm(u, v, 28.0, 28.0, 2);
            let block_tone = 0.78 + 0.40 * hash2(row, col, 0x2718);
            let block_warm = hash2(row + 9, col + 2, 0x6161);
            let [mix_r, mix_g, mix_b] = [0.24, 0.23, 0.21];
            let stone_tone = block_tone * (0.80 + 0.28 * rock) * (0.92 + 0.16 * speckle);
            let albedo = [
                (mix_r + (red * stone_tone * (0.94 + 0.14 * block_warm) - mix_r) * block).clamp(0.01, 0.92),
                (mix_g + (green * stone_tone * (0.95 + 0.10 * block_warm) - mix_g) * block).clamp(0.01, 0.92),
                (mix_b + (blue * stone_tone * (0.92 + 0.14 * (1.0 - block_warm)) - mix_b) * block).clamp(0.01, 0.92),
            ];
            let roughness = (0.92 - 0.18 * rock * block - 0.08 * speckle * block).clamp(0.52, 0.98);
            let ao = (0.34 + 0.66 * block) * (0.86 + 0.14 * rock);
            let height = 0.26 * block + 0.075 * rock * block + 0.018 * speckle * block;
            Sample::encode(albedo, height, [ao, roughness, 0.0])
        }
        ProceduralKind::HullPlating { base_rgb: [red, green, blue], metallic, roughness, panels } => {
            let np = f64::from(panels.max(1));
            let pf_u = u * np;
            let pf_v = v * np;
            let (pi_u, lu) = cell(pf_u);
            let (pi_v, lv) = cell(pf_v);

            // Crisp CNC recessed panel seam.
            let du = lu.min(1.0 - lu);
            let dv = lv.min(1.0 - lv);
            let seam = (du.min(dv) / 0.022).clamp(0.0, 1.0);

            // Recessed fasteners near the 4 corners of each panel!
            let rx = (lu - 0.08).abs().min((lu - 0.92).abs());
            let ry = (lv - 0.08).abs().min((lv - 0.92).abs());
            let rdist = sqrt(rx * rx + ry * ry);
            let radius = 1.0 - (rdist / 0.024).clamp(0.0, 1.0);
            let rivet = radius * radius;

            let peel = tile_fbm(u, v, 14.0, 14.0, 3);
            let panel_var = 0.90 + 0.20 * hash2(pi_u, pi_v, 0xbeef);
            let tone = panel_var * (0.92 + 0.16 * peel) * (0.45 + 0.55 * seam);
            let albedo = [
                (red * tone).clamp(0.01, 0.95),
                (green * tone).clamp(0.01, 0.95),
                (blue * tone).clamp(0.01, 0.95),
            ];
            let r_out = (roughness + (peel - 0.5) * 0.14 + 0.25 * (1.0 - seam)).clamp(0.08, 0.95);
            let ao = (0.45 + 0.55 * seam) * (1.0 - 0.28 * rivet);
            // Smooth satin aerospace sheet metal: crisp CNC seams & recessed rivets without lumpy peel!
            let height = 0.22 * seam - 0.10 * rivet + 0.004 * peel;
            Sample::encode(albedo, height, [ao, r_out, metallic])
        }
        ProceduralKind::BrushedMetal { base_rgb: [red, green, blue], roughness } => {
            let streaks = tile_fbm(u, v, 1.5, 28.0, 3);
            let micro = tile_fbm(u, v, 12.0, 12.0, 2);
            let tone = 0.92 + 0.16 * streaks;
            let albedo = [
                (red * tone).clamp(0.02, 0.98),
                (green * tone).clamp(0.02, 0.98),
                (blue * tone).clamp(0.02, 0.98),
            ];
            let r_out = (roughness + (streaks - 0.5) * 0.14 + (micro - 0.5) * 0.04).clamp(0.06, 0.85);
            Sample::encode(albedo, 0.025 * streaks, [0.94 + 0.06 * streaks, r_out, 0.95])
        }
        ProceduralKind::CarbonWeave { base_rgb: [red, green, blue], roughness } => {
            let freq = 24.0;
            let fu = u * freq;
            let fv = v * freq;
            let (iu, lu) = cell(fu);
            let (iv, lv) = cell(fv);
            // 2×2 diagonal twill weave: alternating warp/weft ribbons.
            let diag = (iu + iv).rem_euclid(4);
            let warp = diag < 2;
            let profile = if warp {
                sin(lu * core::f64::consts::PI) * (0.7 + 0.3 * sin(lv * core::f64::consts::PI))
            } else {
                sin(lv * core::f64::consts::PI) * (0.7 + 0.3 * sin(lu * core::f64::consts::PI))
            };
            let sheen_var = if warp { 1.18 } else { 0.82 };
            let tone = (0.55 + 0.65 * profile) * sheen_var;
            let albedo = [
                (red * tone).clamp(0.015, 0.85),
                (green * tone).clamp(0.015, 0.85),
                (blue * tone).clamp(0.015, 0.85),
            ];
            let r_out = (roughness + (1.0 - profile) * 0.22).clamp(0.14, 0.78);
            let ao = 0.65 + 0.35 * profile;
            Sample::encode(albedo, 0.075 * profile, [ao, r_out, 0.22])
        }
        ProceduralKind::WroughtIron { base_rgb: [red, green, blue], roughness } => {
            let hammer = tile_fbm(u, v, 8.0, 8.0, 4);
            let scale = tile_fbm(u, v, 24.0, 24.0, 3);
            let tone = 0.72 + 0.45 * hammer * (0.85 + 0.3 * scale);
            let albedo = [
                (red * tone).clamp(0.015, 0.8),
                (green * tone).clamp(0.015, 0.8),
                (blue * tone * 1.04).clamp(0.015, 0.8),
            ];
            let r_out = (roughness + (0.5 - hammer) * 0.22 + (0.5 - scale) * 0.12).clamp(0.24, 0.90);
            Sample::encode(albedo, 0.09 * hammer + 0.03 * scale, [0.78 + 0.22 * hammer, r_out, 0.88])
        }
        ProceduralKind::AgedCopper { base_rgb: [red, green, blue], patina } => {
            let blotch = tile_fbm(u, v, 5.0, 5.0, 4);
            let fine = tile_fbm(u, v, 18.0, 18.0, 3);
            let ox = ((blotch * 0.75 + fine * 0.25 - 0.42) * 2.4).clamp(0.0, 1.0) * patina;
            let [mix_r, mix_g, mix_b] = [0.14, 0.36, 0.28];
            let metal_tone = 0.84 + 0.28 * fine;
            let albedo = [
                (red * metal_tone * (1.0 - ox) + mix_r * ox).clamp(0.02, 0.95),
                (green * metal_tone * (1.0 - ox) + mix_g * ox).clamp(0.02, 0.95),
                (blue * metal_tone * (1.0 - ox) + mix_b * ox).clamp(0.02, 0.95),
            ];
            let metallic = (0.94 * (1.0 - ox * 0.85)).clamp(0.05, 0.98);
            let roughness = (0.28 + 0.56 * ox + (0.5 - fine) * 0.12).clamp(0.16, 0.92);
            Sample::encode(albedo, 0.04 * fine + 0.03 * ox, [0.86 + 0.14 * (1.0 - ox), roughness, metallic])
        }
        ProceduralKind::TreeBark { base_rgb: [red, green, blue] } => {
            // Deep vertical conifer bark ridges and warm reddish inner fissures.
            let warp = tile_fbm(u, v, 3.0, 2.0, 3);
            let furrows = sin((u * 14.0 + warp * 2.6) * core::f64::consts::TAU) * 0.5 + 0.5;
            let plates = tile_fbm(u, v, 14.0, 4.5, 4);
            let ridge = (furrows * 0.60 + plates * 0.40).clamp(0.0, 1.0);
            let fissure = (ridge / 0.45).clamp(0.0, 1.0);
            let tone = 0.35 + 0.85 * ridge;
            let albedo = [
                (red * tone * (1.08 - 0.12 * fissure)).clamp(0.01, 0.85),
                (green * tone).clamp(0.01, 0.85),
                (blue * tone * 0.90).clamp(0.01, 0.85),
            ];
            let roughness = (0.94 - 0.12 * ridge).clamp(0.70, 0.98);
            Sample::encode(albedo, 0.26 * ridge, [0.25 + 0.75 * fissure, roughness, 0.0])
        }
        ProceduralKind::PineFoliage { base_rgb: [red, green, blue] } => {
            let clusters = tile_fbm(u, v, 9.0, 9.0, 4);
            let needles = tile_fbm(u, v, 32.0, 16.0, 3);
            let tip = ((clusters * 0.6 + needles * 0.4 - 0.35) * 1.6).clamp(0.0, 1.0);
            let tone = 0.42 + 0.85 * tip;
            let albedo = [
                (red * tone * (0.90 + 0.22 * needles)).clamp(0.01, 0.75),
                (green * tone * (0.95 + 0.18 * tip)).clamp(0.01, 0.80),
                (blue * tone * 0.88).clamp(0.01, 0.70),
            ];
            let roughness = (0.76 - 0.18 * tip).clamp(0.42, 0.92);
            Sample::encode(albedo, 0.18 * clusters + 0.08 * needles, [0.32 + 0.68 * tip, roughness, 0.0])
        }
        ProceduralKind::WeatheredRock { base_rgb: [red, green, blue], moss } => {
            // Multi-scale ridged fracture granite with fine mica speckle & organic alpine moss.
            let strata = tile_fbm(u, v, 4.0, 6.5, 4);
            let ridge = 1.0 - (tile_fbm(u, v, 7.5, 7.5, 4) * 2.0 - 1.0).abs();
            let crack = ((ridge - 0.42) / 0.48).clamp(0.0, 1.0);
            let grain = tile_fbm(u, v, 24.0, 24.0, 3);
            let moss_n = ((tile_fbm(u, v, 5.5, 5.5, 3) - 0.48) * 2.6).clamp(0.0, 1.0) * moss;
            let tone = (0.48 + 0.68 * strata) * (0.55 + 0.45 * crack) * (0.86 + 0.28 * grain);
            let [mix_r, mix_g, mix_b] = [0.075, 0.125, 0.052];
            let albedo = [
                (red * tone * (1.0 - moss_n) + mix_r * moss_n).clamp(0.015, 0.88),
                (green * tone * (1.0 - moss_n) + mix_g * moss_n).clamp(0.015, 0.88),
                (blue * tone * (1.0 - moss_n) + mix_b * moss_n).clamp(0.015, 0.88),
            ];
            let roughness = (0.90 - 0.18 * grain + 0.08 * moss_n).clamp(0.58, 0.98);
            let ao = (0.28 + 0.72 * crack) * (0.80 + 0.20 * strata);
            let height = 0.22 * strata + 0.14 * crack + 0.03 * grain;
            Sample::encode(albedo, height, [ao, roughness, 0.0])
        }
    }
}
