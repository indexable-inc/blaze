//! Deterministic 2D texture sampling (bilinear, stochastic hex-tiling anti-repetition, and
//! world-space triplanar mapping), tangent-space normal decoding & RNM blending, and
//! deterministic 3D value noise / fBm.

#![blaze::sans_io]

use blaze_math::{Vec3, cos, sin, sqrt};
use blaze_own::{Alloc, Vec};

use crate::brdf::unit;
use crate::tonemap::srgb_to_linear_u8;

// Multiplicative identity for unavailable images and undefined projections.
const UNTEXTURED: [f64; 4] = [1.0; 4];
const FLAT_NORMAL: [f64; 4] = [0.5, 0.5, 1.0, 1.0];

/// Borrowed RGBA8 image view (row-major, top-to-bottom, 4 bytes per pixel).
#[derive(Clone, Copy, Debug)]
pub struct TextureView<'a> {
    pub width: u32,
    pub height: u32,
    pub pixels: &'a [u8],
}

/// Owned RGBA8 image buffer in a named allocator.
#[derive(Debug)]
pub struct OwnedTexture<'a> {
    pub width: u32,
    pub height: u32,
    pub pixels: Vec<u8, Alloc<'a>>,
}

impl<'a> OwnedTexture<'a> {
    #[inline]
    pub fn view(&self) -> TextureView<'_> {
        TextureView { width: self.width, height: self.height, pixels: &self.pixels }
    }
}

/// Wrapping bilinear sample of an RGBA8 texture in normalized `[0, 1]` channels.
/// As in glTF, the origin is at the top left and V increases down the image.
/// Empty or truncated views and undefined coordinates contribute opaque white.
pub fn sample_bilinear(tex: &TextureView<'_>, uv: [f64; 2]) -> [f64; 4] {
    bilinear::<false, false>(tex, uv)
}

/// Like [`sample_bilinear`], decoding sRGB texels before filtering. Alpha stays linear.
pub fn sample_bilinear_srgb(tex: &TextureView<'_>, uv: [f64; 2]) -> [f64; 4] {
    bilinear::<true, false>(tex, uv)
}

/// Sample tangent-space detail, keeping the surface flat when the sample is unavailable.
pub fn sample_bilinear_normal(tex: &TextureView<'_>, uv: [f64; 2], strength: f64) -> [f64; 3] {
    decode_tangent_normal(bilinear::<false, true>(tex, uv), strength)
}

fn bilinear<const SRGB: bool, const NORMAL: bool>(tex: &TextureView<'_>, uv: [f64; 2]) -> [f64; 4] {
    let w = tex.width as usize;
    let h = tex.height as usize;
    let pixel_count = tex.pixels.len() / 4;
    let missing = if NORMAL { FLAT_NORMAL } else { UNTEXTURED };
    // Count whole rows without multiplying attacker-controlled dimensions.
    if w == 0 || h == 0 || h > pixel_count / w || !uv[0].is_finite() || !uv[1].is_finite() {
        return missing;
    }
    let u = core::f64::math::rem_euclid(uv[0], 1.0);
    let v = core::f64::math::rem_euclid(uv[1], 1.0);

    let fx = u * (w as f64) - 0.5;
    let fy = v * (h as f64) - 0.5;
    // A negative neighbour at the seam wraps to the last texel.
    let x0 = core::f64::math::floor(fx).clamp(-1.0, (w - 1) as f64) as isize;
    let y0 = core::f64::math::floor(fy).clamp(-1.0, (h - 1) as f64) as isize;
    let tx = fx - (x0 as f64);
    let ty = fy - (y0 as f64);

    let ix0 = x0.rem_euclid(w as isize) as usize;
    let iy0 = y0.rem_euclid(h as isize) as usize;
    let ix1 = (ix0 + 1) % w;
    let iy1 = (iy0 + 1) % h;

    // Both wrapped rows fit in the complete image above, including all four bytes per texel.
    let load = |x: usize, y: usize| {
        let start = (y * w + x) * 4;
        let Some(&[r, g, b, a]) = tex.pixels.get(start..start + 4) else { return missing };
        let rgb = |v: u8| if SRGB { srgb_to_linear_u8(v) } else { f64::from(v) / 255.0 };
        [rgb(r), rgb(g), rgb(b), f64::from(a) / 255.0]
    };
    let p00 = load(ix0, iy0);
    let p10 = load(ix1, iy0);
    let p01 = load(ix0, iy1);
    let p11 = load(ix1, iy1);

    core::array::from_fn(|c| {
        let top = p00[c] + (p10[c] - p00[c]) * tx;
        let bot = p01[c] + (p11[c] - p01[c]) * tx;
        top + (bot - top) * ty
    })
}

/// Stochastic hex-tile sampling (Deliot & Heitz 2018): eliminates visible periodic tiling on
/// arbitrarily large architectural/ship surfaces by randomly offsetting and rotating 3 overlapping
/// triangular lattice tiles per shading point with contrast-preserving weights.
pub fn sample_hex_tile(tex: &TextureView<'_>, uv: [f64; 2], scale: f64) -> [f64; 4] {
    hex_tile::<false, false>(tex, uv, scale)
}

/// Like [`sample_hex_tile`], filtering and blending sRGB textures in linear light.
pub fn sample_hex_tile_srgb(tex: &TextureView<'_>, uv: [f64; 2], scale: f64) -> [f64; 4] {
    hex_tile::<true, false>(tex, uv, scale)
}

/// Blend rotated hex tiles in the mesh tangent frame and decode the normal.
pub fn sample_hex_tile_normal(tex: &TextureView<'_>, uv: [f64; 2], scale: f64, strength: f64) -> [f64; 3] {
    decode_tangent_normal(hex_tile::<false, true>(tex, uv, scale), strength)
}

fn hex_tile<const SRGB: bool, const NORMAL: bool>(tex: &TextureView<'_>, uv: [f64; 2], scale: f64) -> [f64; 4] {
    // Transform UV into equilateral triangular grid coordinates.
    let s = scale.max(1e-4);
    let p = [uv[0] * s * 3.464101615, uv[1] * s * 3.464101615];
    // Skew matrix: [1, -1/sqrt(3); 0, 2/sqrt(3)]
    let gx = p[0] - p[1] * 0.577350269;
    let gy = p[1] * 1.154700538;
    if !scale.is_finite() || !in_grid(gx) || !in_grid(gy) {
        return if NORMAL { FLAT_NORMAL } else { UNTEXTURED };
    }

    let vx = core::f64::math::floor(gx);
    let vy = core::f64::math::floor(gy);
    let fx = gx - vx;
    let fy = gy - vy;

    let (v1, v2, v3, w1, w2, w3) = if fx + fy < 1.0 {
        ([vx, vy], [vx + 1.0, vy], [vx, vy + 1.0], 1.0 - fx - fy, fx, fy)
    } else {
        ([vx + 1.0, vy + 1.0], [vx + 1.0, vy], [vx, vy + 1.0], fx + fy - 1.0, 1.0 - fy, 1.0 - fx)
    };

    // Sharp contrast-preserving blend weights (avoids washed-out ghosting at tile seams).
    let p1 = w1 * w1 * w1;
    let p2 = w2 * w2 * w2;
    let p3 = w3 * w3 * w3;
    let inv_sum = 1.0 / (p1 + p2 + p3).max(1e-9);
    let bw2 = p2 * inv_sum;
    let bw3 = p3 * inv_sum;

    let c1 = hex_cell::<SRGB, NORMAL>(tex, uv, v1);
    let c2 = hex_cell::<SRGB, NORMAL>(tex, uv, v2);
    let c3 = hex_cell::<SRGB, NORMAL>(tex, uv, v3);

    // Interpolate differences so constant samples (especially flat normals) stay exact.
    core::array::from_fn(|c| c1[c] + (c2[c] - c1[c]) * bw2 + (c3[c] - c1[c]) * bw3)
}

fn hex_cell<const SRGB: bool, const NORMAL: bool>(tex: &TextureView<'_>, uv: [f64; 2], cell: [f64; 2]) -> [f64; 4] {
    let [x, y] = cell.map(|v| v as i64);
    let h1 = hash2(x, y, 0x9e37_79b9);
    let h2 = hash2(x, y, 0x85eb_ca6b);
    let h3 = hash2(x, y, 0xc2b2_ae35);
    // Rotate by a subtle deterministic angle (`±20°` keeps wood/brushed grain aligned while
    // breaking grid periodicity; or full 360° for isotropic stone/concrete).
    let ang = (h3 - 0.5) * 0.35;
    let c = cos(ang);
    let s = sin(ang);
    let mut rgba = bilinear::<SRGB, NORMAL>(tex, [uv[0] * c - uv[1] * s + h1, uv[0] * s + uv[1] * c + h2]);
    if NORMAL {
        // Pull the tangent components back by the transpose of the UV rotation.
        let x = rgba[0] - 0.5;
        let y = rgba[1] - 0.5;
        rgba[0] = 0.5 + c * x + s * y;
        rgba[1] = 0.5 - s * x + c * y;
    }
    rgba
}

/// World-space triplanar texture sampling (zero UV seams on arbitrary CAD geometry).
pub fn sample_triplanar(tex: &TextureView<'_>, pos: Vec3, normal: Vec3, tile_size_m: f64, hex_tile: bool) -> [f64; 4] {
    triplanar::<false>(tex, pos, normal, tile_size_m, hex_tile)
}

/// Like [`sample_triplanar`], filtering and blending sRGB textures in linear light.
pub fn sample_triplanar_srgb(tex: &TextureView<'_>, pos: Vec3, normal: Vec3, tile_size_m: f64, hex_tile: bool) -> [f64; 4] {
    triplanar::<true>(tex, pos, normal, tile_size_m, hex_tile)
}

fn projections(pos: Vec3, normal: Vec3, tile_size_m: f64) -> Option<([[f64; 2]; 3], [f64; 3])> {
    if !tile_size_m.is_finite() {
        return None;
    }
    let inv = 1.0 / tile_size_m.max(1e-4);
    // Common scaling cancels in the normalized fourth-power weights.
    let peak = normal.x.abs().max(normal.y.abs()).max(normal.z.abs());
    if peak == 0.0 || !normal.x.is_finite() || !normal.y.is_finite() || !normal.z.is_finite() {
        return None;
    }
    let nx = normal.x.abs() / peak;
    let ny = normal.y.abs() / peak;
    let nz = normal.z.abs() / peak;
    let wx = nx * nx * nx * nx;
    let wy = ny * ny * ny * ny;
    let wz = nz * nz * nz * nz;
    let inv_w = 1.0 / (wx + wy + wz);
    let (wx, wy, wz) = (wx * inv_w, wy * inv_w, wz * inv_w);

    let uv_x = [pos.y * inv, pos.z * inv];
    let uv_y = [pos.x * inv, pos.z * inv];
    let uv_z = [pos.x * inv, pos.y * inv];

    Some(([uv_x, uv_y, uv_z], [wx, wy, wz]))
}

fn triplanar<const SRGB: bool>(tex: &TextureView<'_>, pos: Vec3, normal: Vec3, tile_size_m: f64, use_hex: bool) -> [f64; 4] {
    let Some(([uv_x, uv_y, uv_z], [wx, wy, wz])) = projections(pos, normal, tile_size_m) else {
        return UNTEXTURED;
    };
    let sample = |uv| if use_hex { hex_tile::<SRGB, false>(tex, uv, 0.5) } else { bilinear::<SRGB, false>(tex, uv) };
    let sx = sample(uv_x);
    let sy = sample(uv_y);
    let sz = sample(uv_z);

    core::array::from_fn(|c| sx[c] * wx + sy[c] * wy + sz[c] * wz)
}

/// Return a world-space normal using the same projections as [`sample_triplanar`].
pub fn sample_triplanar_normal(
    tex: &TextureView<'_>, pos: Vec3, normal: Vec3, tile_size_m: f64, use_hex: bool, strength: f64,
) -> Vec3 {
    let [nx, ny, nz] = tangent_direction([normal.x, normal.y, normal.z]);
    let n = Vec3::new(nx, ny, nz);
    let Some((uvs, [wx, wy, wz])) = projections(pos, normal, tile_size_m) else {
        return n;
    };
    let [x, y, z] = uvs.map(|uv| {
        if use_hex { sample_hex_tile_normal(tex, uv, 0.5, strength) }
        else { sample_bilinear_normal(tex, uv, strength) }
    });
    // Each plane has its own +U and +V (YZ, XZ, XY). Project the combined
    // detail onto the actual tangent plane so flat maps preserve curved surfaces.
    let detail = Vec3::new(y[0] * wy + z[0] * wz, x[0] * wx + z[1] * wz, x[1] * wx + y[1] * wy);
    let height = x[2] * wx + y[2] * wy + z[2] * wz;
    (detail + n * (height - detail.dot(n))).normalized().unwrap_or(n)
}

/// Decode an RGBA tangent-space normal sample (`[0, 1]` channels) with normal scale `strength`.
#[inline]
pub fn decode_tangent_normal(rgba: [f64; 4], strength: f64) -> [f64; 3] {
    if !strength.is_finite() || !rgba[..3].iter().all(|v| v.is_finite()) {
        return [0.0, 0.0, 1.0];
    }
    let x = (unit(rgba[0]) * 2.0 - 1.0) * strength;
    let y = (unit(rgba[1]) * 2.0 - 1.0) * strength;
    let z = (unit(rgba[2]) * 2.0 - 1.0).max(1e-4);
    tangent_direction([x, y, z])
}

// Scale before squaring. Undefined directions leave the geometric normal unchanged.
fn tangent_direction(v: [f64; 3]) -> [f64; 3] {
    let peak = v[0].abs().max(v[1].abs()).max(v[2].abs());
    if peak == 0.0 || !v.iter().all(|c| c.is_finite()) {
        return [0.0, 0.0, 1.0];
    }
    let [x, y, z] = v.map(|c| c / peak);
    let inv = 1.0 / sqrt(x * x + y * y + z * z);
    [x * inv, y * inv, z * inv]
}

/// Reoriented Normal Mapping (Barré-Brisebois & Hill 2012): combines a base tangent-space
/// normal (e.g. baked SDF bevel map) with a detail tangent-space normal (e.g. CC0 micro-grain)
/// without flattening either!
#[inline]
pub fn rnm_blend(base: [f64; 3], detail: [f64; 3]) -> [f64; 3] {
    let t = [base[0], base[1], base[2] + 1.0];
    let u = [-detail[0], -detail[1], detail[2]];
    let d = t[0] * u[0] + t[1] * u[1] + t[2] * u[2];
    let inv_tz = 1.0 / t[2].max(1e-6);
    let r = [t[0] * d * inv_tz - u[0], t[1] * d * inv_tz - u[1], t[2] * d * inv_tz - u[2]];
    tangent_direction(r)
}

/// Perturb world normal `n` by tangent-space normal `tn` using orthonormal `(t, b, n)`.
#[inline]
pub fn perturb_normal(n: Vec3, t: Vec3, b: Vec3, tn: [f64; 3]) -> Vec3 {
    (t * tn[0] + b * tn[1] + n * tn[2]).normalized()
        .or_else(|| n.normalized())
        .unwrap_or(Vec3::new(0.0, 0.0, 1.0))
}

// The upper bound rounds to 2^63. Its predecessor leaves room for the +1 neighbour.
fn in_grid(x: f64) -> bool {
    x.is_finite() && x >= i64::MIN as f64 && x < i64::MAX as f64
}

/// Deterministic 3D smooth value noise in `[0, 1]` (zero RNG, identical on all targets).
pub fn noise3(p: Vec3) -> f64 {
    // The lattice needs a representable neighbour at +1. Beyond its domain,
    // contribute the mean, so even overflow in later octaves causes no bias.
    if !in_grid(p.x) || !in_grid(p.y) || !in_grid(p.z) {
        return 0.5;
    }
    let ix = core::f64::math::floor(p.x) as i64;
    let iy = core::f64::math::floor(p.y) as i64;
    let iz = core::f64::math::floor(p.z) as i64;
    let fx = p.x - (ix as f64);
    let fy = p.y - (iy as f64);
    let fz = p.z - (iz as f64);
    let ux = fx * fx * (3.0 - 2.0 * fx);
    let uy = fy * fy * (3.0 - 2.0 * fy);
    let uz = fz * fz * (3.0 - 2.0 * fz);

    let c000 = hash3(ix, iy, iz);
    let c100 = hash3(ix + 1, iy, iz);
    let c010 = hash3(ix, iy + 1, iz);
    let c110 = hash3(ix + 1, iy + 1, iz);
    let c001 = hash3(ix, iy, iz + 1);
    let c101 = hash3(ix + 1, iy, iz + 1);
    let c011 = hash3(ix, iy + 1, iz + 1);
    let c111 = hash3(ix + 1, iy + 1, iz + 1);

    let x00 = c000 + (c100 - c000) * ux;
    let x10 = c010 + (c110 - c010) * ux;
    let x01 = c001 + (c101 - c001) * ux;
    let x11 = c011 + (c111 - c011) * ux;
    let y0 = x00 + (x10 - x00) * uy;
    let y1 = x01 + (x11 - x01) * uy;
    y0 + (y1 - y0) * uz
}

/// Multi-octave 3D fractional Brownian motion in `[0, 1]`.
pub fn fbm3(p: Vec3, octaves: u8) -> f64 {
    let (sum, norm, _, _) = (0..octaves.min(8)).fold((0.0, 0.0, 0.5, 1.0), |(sum, norm, amp, freq), _| {
        (sum + amp * noise3(p * freq), norm + amp, amp * 0.5, freq * 2.03)
    });
    if norm > 0.0 { sum / norm } else { 0.5 }
}

/// Deterministic 2D hash in `[0, 1)`.
#[inline]
pub fn hash2(x: i64, y: i64, seed: u64) -> f64 {
    let mut h = (x as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)
        ^ (y as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9)
        ^ seed;
    h = (h ^ (h >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    h = (h ^ (h >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    h ^= h >> 31;
    ((h >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
}

/// Deterministic 3D hash in `[0, 1)`.
#[inline]
pub fn hash3(x: i64, y: i64, z: i64) -> f64 {
    let mut h = (x as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)
        ^ (y as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9)
        ^ (z as u64).wrapping_mul(0x94d0_49bb_1331_11eb);
    h = (h ^ (h >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    h = (h ^ (h >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    h ^= h >> 31;
    ((h >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unavailable_normal_maps_preserve_the_surface() {
        let tex = TextureView { width: 1, height: 1, pixels: &[255; 3] };
        let uv = [0.25, 0.75];
        let flat = [0.0, 0.0, 1.0];
        assert_eq!(sample_bilinear_normal(&tex, uv, 1.0), flat);
        assert_eq!(sample_hex_tile_normal(&tex, uv, 0.45, 1.0), flat);
        let x = Vec3::new(1.0, 0.0, 0.0);
        for use_hex in [false, true] {
            let n = sample_triplanar_normal(&tex, x, x * f64::MAX, 1.0, use_hex, 1.0);
            assert!(n.dot(x) > 1.0 - 1e-10);
        }
    }

    #[test]
    fn detail_follows_projected_u_and_hex_cell_rotation() {
        let tex = TextureView { width: 1, height: 1, pixels: &[204, 128, 230, 255] };
        let x = Vec3::new(1.0, 0.0, 0.0);
        let y = Vec3::new(0.0, 1.0, 0.0);
        let z = Vec3::new(0.0, 0.0, 1.0);
        for (axis, u) in [(x, y), (y, x), (z, x)] {
            for sign in [-1.0, 1.0] {
                let n = axis * sign;
                let perturbed = sample_triplanar_normal(&tex, z, n, 1.0, false, 1.0);
                assert!(perturbed.dot(u) > 0.55 && perturbed.dot(n) > 0.75);
            }
        }
        // Only the origin cell contributes at UV zero.
        let angle = (hash2(0, 0, 0xc2b2_ae35) - 0.5) * 0.35;
        let tn = sample_hex_tile_normal(&tex, [0.0, 0.0], 1.0, 1.0);
        let original = decode_tangent_normal(sample_bilinear(&tex, [0.0, 0.0]), 1.0);
        assert!((tn[1] + sin(angle) * original[0] - cos(angle) * original[1]).abs() < 1e-10);
    }

    #[test]
    fn wrapping_uses_gltf_rows_and_filters_albedo_in_linear_light() {
        let tex = TextureView { width: 1, height: 2, pixels: &[0, 128, 0, 128, 255, 128, 0, 128] };
        assert_eq!(sample_bilinear(&tex, [0.5, 0.25])[0], 0.0);
        assert_eq!(sample_bilinear(&tex, [0.5, -0.25])[0], 1.0);
        let mid = sample_bilinear_srgb(&tex, [0.5, 0.5]);
        assert_eq!(mid, [0.5, srgb_to_linear_u8(128), 0.0, 128.0 / 255.0]);
        let up = Vec3::new(0.0, 0.0, 1.0);
        let p = Vec3::new(0.5, 0.5, 0.0);
        assert_eq!(sample_triplanar_srgb(&tex, p, up, 1.0, false), mid);
        let hex = sample_hex_tile_srgb(&tex, [0.5, 0.5], 0.45);
        assert!((hex[1] - mid[1]).abs() < 1e-12 && (hex[3] - mid[3]).abs() < 1e-12);
    }

    #[test]
    fn sample_bilinear_interpolates_corners_and_fbm3_matches_scalar_fold() {
        let pixels: [u8; 16] = [
            0, 0, 0, 255, 255, 0, 0, 255, // top row: black, red
            0, 255, 0, 255, 255, 255, 0, 255, // bottom row: green, yellow
        ];
        let tex = TextureView { width: 2, height: 2, pixels: &pixels };
        let mid = sample_bilinear(&tex, [0.5, 0.5]);
        assert!((mid[0] - 0.5).abs() < 1e-12 && (mid[1] - 0.5).abs() < 1e-12 && mid[2].abs() < 1e-12 && (mid[3] - 1.0).abs() < 1e-12);

        assert_eq!(fbm3(Vec3::new(1.2, -0.4, 3.1), 0), 0.5);
        let p = Vec3::new(1.2, -0.4, 3.1);
        let mut expected_sum = 0.0;
        let mut expected_norm = 0.0;
        let mut amp = 0.5;
        let mut freq = 1.0;
        for _ in 0..5 {
            expected_sum += amp * noise3(p * freq);
            expected_norm += amp;
            amp *= 0.5;
            freq *= 2.03;
        }
        assert_eq!(fbm3(p, 5), expected_sum / expected_norm);
    }
}
