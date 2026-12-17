//! Deterministic separable HDR optical bloom and full-frame filmic post-processing (`blaze-pbr`).
//!
//! Operates on a linear HDR `[f64; 3]` framebuffer (`width × height`) in `#![no_std]` sans-IO
//! Rust with explicit scratch allocation: extracts HDR highlights above `threshold` (soft knee),
//! runs a multi-radius separable Gaussian blur (tight core + wide atmospheric halo), composites
//! back into the HDR buffer, applies subtle optional lens vignette, and finishes with AgX/ACES
//! tone mapping + sRGB RGBA8 encoding.

#![blaze::sans_io]

use blaze_own::{Alloc, AllocFailure, Vec};

use crate::tonemap::{ToneMap, apply_tonemap, linear_to_srgb, quantize_u8, radiance};

/// Validate the entire read footprint before allocating scratch or slicing any row.
pub(crate) fn frame_len(w: usize, h: usize, available: usize) -> Result<usize, AllocFailure> {
    let n = w.checked_mul(h).ok_or(AllocFailure::CapacityOverflow {
        what: "HDR width × height",
        len: 0,
        additional: usize::MAX,
    })?;
    if n > available {
        return Err(AllocFailure::CapacityOverflow {
            what: "HDR input too short for width × height",
            len: available,
            additional: n - available,
        });
    }
    Ok(n)
}

/// Optical post-processing settings applied to a linear HDR framebuffer.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct PostProcessOpts {
    pub tonemap: ToneMap,
    pub exposure: f64,
    /// Soft bloom luminance threshold in linear HDR units (e.g. `1.15`).
    pub bloom_threshold: f64,
    /// Bloom mix strength (`0.0` disables bloom; `0.18..=0.35` is natural photographic glow).
    pub bloom_strength: f64,
    /// Subtle edge darkening (`0.0` off; `0.12..=0.22` adds cinematic depth).
    pub vignette: f64,
}

impl PostProcessOpts {
    pub const DEFAULT: PostProcessOpts = PostProcessOpts {
        tonemap: ToneMap::AgXPunchy,
        exposure: 1.0,
        bloom_threshold: 1.15,
        bloom_strength: 0.24,
        vignette: 0.14,
    };
}

// Full-resolution pixel centers land at i / 2 - 1/4 in the half-resolution image.
// Select the two texels in integer space, clamping the unpaired edge of odd frames.
fn bloom_taps(i: usize, len: usize) -> (usize, usize, f64) {
    let lo = (i.saturating_sub(1) / 2).min(len - 1);
    let hi = (lo + 1).min(len - 1);
    let t = if i == 0 || lo == hi {
        0.0
    } else if i % 2 == 0 {
        0.75
    } else {
        0.25
    };
    (lo, hi, t)
}

/// Apply deterministic dual-scale HDR bloom, optional subtle lens vignette, exposure, filmic
/// tone mapping, and sRGB RGBA8 quantization to `hdr` (`width × height` linear RGB pixels),
/// returning `width * height * 4` bytes. A short frame reports `CapacityOverflow`.
/// Nonfinite samples contribute no light, including to neighboring pixels.
pub fn post_process_hdr<'a>(
    hdr: &[[f64; 3]],
    width: u32,
    height: u32,
    opts: PostProcessOpts,
    alloc: Alloc<'a>,
    scratch: Alloc<'_>,
) -> Result<Vec<u8, Alloc<'a>>, AllocFailure> {
    let w = width as usize;
    let h = height as usize;
    let n = frame_len(w, h, hdr.len())?;
    // n pixels already fit in a slice of 24-byte elements, so n * 4 fits too.
    let mut out: Vec<u8, Alloc<'a>> = Vec::try_with_capacity_in(n * 4, alloc)?;
    if n == 0 {
        return Ok(out);
    }
    let hdr = &hdr[..n];

    // Optional dual-radius separable Gaussian bloom on half-res downsampled bright pass (fast + wide halo!).
    let strength = radiance(opts.bloom_strength);
    let vignette = radiance(opts.vignette);
    if strength > 1e-4 && w >= 4 && h >= 4 {
        let bw = w / 2;
        let bh = h / 2;
        let bn = bw * bh;
        let mut bright: Vec<[f64; 3], Alloc<'_>> = Vec::try_with_capacity_in(bn, scratch)?;
        let thresh = opts.bloom_threshold.max(0.05).min(f64::from(f32::MAX));
        let knee = thresh * 0.5;

        // Complete pairs of rows and columns produce exactly bh × bw samples.
        let mut rows = hdr.chunks_exact(w);
        while let (Some(row0), Some(row1)) = (rows.next(), rows.next()) {
            for (top, bot) in core::iter::zip(row0.chunks_exact(2), row1.chunks_exact(2)) {
                if let (&[c00, c01], &[c10, c11]) = (top, bot) {
                    let avg: [f64; 3] = core::array::from_fn(|c| {
                        [c00[c], c01[c], c10[c], c11[c]].into_iter().fold(0.0, |acc, v| acc + radiance(v) * 0.25)
                    });
                    let luma = 0.2126 * avg[0] + 0.7152 * avg[1] + 0.0722 * avg[2];
                    // Soft quadratic knee around `thresh` prevents harsh threshold pops.
                    let soft = (luma - thresh + knee).clamp(0.0, 2.0 * knee);
                    let contrib =
                        ((luma - thresh).max(0.0) + (soft * soft) / (4.0 * knee + 1e-6)) / luma.max(1e-6);
                    let scale = contrib.clamp(0.0, 4.0);
                    bright.try_push(avg.map(|v| v * scale)).map_err(|r| r.why)?;
                }
            }
        }

        let mut tmp: Vec<[f64; 3], Alloc<'_>> = Vec::try_with_capacity_in(bn, scratch)?;
        let mut tight: Vec<[f64; 3], Alloc<'_>> = Vec::try_with_capacity_in(bn, scratch)?;
        for _ in 0..bn {
            tmp.try_push([0.0; 3]).map_err(|r| r.why)?;
            tight.try_push([0.0; 3]).map_err(|r| r.why)?;
        }

        // Pass 1: tight crisp glow (radius 3).
        blur_separable(&bright, &mut tmp, &mut tight, bw, bh, 3);
        // Reuse the bright pass for the wide halo, then blend in place.
        let mut wide = bright;
        blur_separable(&tight, &mut tmp, &mut wide, bw, bh, 10);

        let mut bloom_full = tight;
        for (pixel, &wi) in core::iter::zip(bloom_full.iter_mut(), wide.iter()) {
            let t = *pixel;
            *pixel = core::array::from_fn(|c| t[c] * 0.65 + wi[c] * 0.55);
        }

        let inv_w = 1.0 / (w as f64);
        let inv_h = 1.0 / (h as f64);
        for (y, hdr_row) in hdr.chunks_exact(w).enumerate() {
            let ny = (y as f64 + 0.5) * inv_h * 2.0 - 1.0;
            let (by0, by1, ty) = bloom_taps(y, bh);
            let brow0 = &bloom_full[by0 * bw..(by0 + 1) * bw];
            let brow1 = &bloom_full[by1 * bw..(by1 + 1) * bw];
            for (x, &src_col) in hdr_row.iter().enumerate() {
                let nx = (x as f64 + 0.5) * inv_w * 2.0 - 1.0;
                let (bx0, bx1, tx) = bloom_taps(x, bw);

                let b00 = brow0[bx0];
                let b10 = brow0[bx1];
                let b01 = brow1[bx0];
                let b11 = brow1[bx1];

                let mut col: [f64; 3] = core::array::from_fn(|c| {
                    let top = b00[c] + (b10[c] - b00[c]) * tx;
                    let bot = b01[c] + (b11[c] - b01[c]) * tx;
                    radiance(src_col[c]) + (top + (bot - top) * ty) * strength
                });
                if vignette > 0.0 {
                    let r2 = (nx * nx + ny * ny) * 0.5;
                    let vig = (1.0 - vignette * r2).clamp(0.55, 1.0);
                    col = col.map(|v| v * vig);
                }
                let mapped = apply_tonemap(col, opts.exposure, opts.tonemap);
                out.try_push(quantize_u8(linear_to_srgb(mapped[0]))).map_err(|r| r.why)?;
                out.try_push(quantize_u8(linear_to_srgb(mapped[1]))).map_err(|r| r.why)?;
                out.try_push(quantize_u8(linear_to_srgb(mapped[2]))).map_err(|r| r.why)?;
                out.try_push(255).map_err(|r| r.why)?;
            }
        }
        return Ok(out);
    }

    // No-bloom fast path.
    let inv_w = 1.0 / (w as f64);
    let inv_h = 1.0 / (h as f64);
    for (y, hdr_row) in hdr.chunks_exact(w).enumerate() {
        let ny = (y as f64 + 0.5) * inv_h * 2.0 - 1.0;
        for (x, &src_col) in hdr_row.iter().enumerate() {
            let nx = (x as f64 + 0.5) * inv_w * 2.0 - 1.0;
            let mut col = src_col.map(radiance);
            if vignette > 0.0 {
                let r2 = (nx * nx + ny * ny) * 0.5;
                let vig = (1.0 - vignette * r2).clamp(0.55, 1.0);
                col = col.map(|v| v * vig);
            }
            let mapped = apply_tonemap(col, opts.exposure, opts.tonemap);
            out.try_push(quantize_u8(linear_to_srgb(mapped[0]))).map_err(|r| r.why)?;
            out.try_push(quantize_u8(linear_to_srgb(mapped[1]))).map_err(|r| r.why)?;
            out.try_push(quantize_u8(linear_to_srgb(mapped[2]))).map_err(|r| r.why)?;
            out.try_push(255).map_err(|r| r.why)?;
        }
    }
    Ok(out)
}

/// Fast deterministic 2-pass separable Gaussian-like blur of radius `r`.
fn blur_separable(src: &[[f64; 3]], tmp: &mut [[f64; 3]], dst: &mut [[f64; 3]], w: usize, h: usize, radius: usize) {
    // Only equal, complete frames can be blurred. Check before touching either output.
    let n = src.len();
    if n == 0 || w.checked_mul(h) != Some(n) || tmp.len() != n || dst.len() != n {
        return;
    }
    let r_usize = radius.clamp(1, 16);
    let r = r_usize as isize;
    let klen = 2 * r_usize + 1;
    let sigma = (r as f64) * 0.48;
    let inv_2s2 = 1.0 / (2.0 * sigma * sigma);
    let mut weights = [0.0f64; 33];
    let kernel = &mut weights[..klen];
    for (slot, k) in core::iter::zip(kernel.iter_mut(), -r..=r) {
        *slot = blaze_math::exp(-((k * k) as f64) * inv_2s2);
    }
    let wsum: f64 = kernel.iter().copied().sum();
    for wt in kernel.iter_mut() {
        *wt /= wsum;
    }
    let kernel: &[f64] = kernel;

    // Horizontal pass: interior uses zero-bounds-check `windows(klen)`, borders clamp.
    let left_end = r_usize.min(w);
    let right_start = w.saturating_sub(r_usize).max(left_end);
    let max_x = (w - 1) as isize;
    for (src_row, tmp_row) in core::iter::zip(src.chunks_exact(w), tmp.chunks_exact_mut(w)) {
        for (x, out_px) in tmp_row[..left_end].iter_mut().enumerate() {
            *out_px = core::iter::zip(kernel, -r..=r).fold([0.0; 3], |acc, (&wt, k)| {
                let sx = (x as isize + k).clamp(0, max_x) as usize;
                let p = src_row[sx];
                [acc[0] + p[0] * wt, acc[1] + p[1] * wt, acc[2] + p[2] * wt]
            });
        }
        if left_end < right_start {
            for (out_px, win) in core::iter::zip(&mut tmp_row[left_end..right_start], src_row.windows(klen)) {
                *out_px = core::iter::zip(win, kernel).fold([0.0; 3], |acc, (&p, &wt)| {
                    [acc[0] + p[0] * wt, acc[1] + p[1] * wt, acc[2] + p[2] * wt]
                });
            }
        }
        for (ox, out_px) in tmp_row[right_start..].iter_mut().enumerate() {
            let x = right_start + ox;
            *out_px = core::iter::zip(kernel, -r..=r).fold([0.0; 3], |acc, (&wt, k)| {
                let sx = (x as isize + k).clamp(0, max_x) as usize;
                let p = src_row[sx];
                [acc[0] + p[0] * wt, acc[1] + p[1] * wt, acc[2] + p[2] * wt]
            });
        }
    }

    // Vertical pass: accumulate contiguous rows per kernel tap for cache locality & auto-vectorization.
    let max_y = (h - 1) as isize;
    for (y, dst_row) in dst.chunks_exact_mut(w).enumerate() {
        dst_row.fill([0.0; 3]);
        for (&wt, k) in core::iter::zip(kernel, -r..=r) {
            let sy = (y as isize + k).clamp(0, max_y) as usize;
            let src_row = &tmp[sy * w..(sy + 1) * w];
            for (acc, &p) in core::iter::zip(dst_row.iter_mut(), src_row.iter()) {
                acc[0] += p[0] * wt;
                acc[1] += p[1] * wt;
                acc[2] += p[2] * wt;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;

    use super::*;

    fn blur_separable_ref<'a>(
        src: &[[f64; 3]],
        w: usize,
        h: usize,
        radius: usize,
        alloc: Alloc<'a>,
    ) -> Vec<[f64; 3], Alloc<'a>> {
        let r = radius.clamp(1, 16) as isize;
        let sigma = (r as f64) * 0.48;
        let inv_2s2 = 1.0 / (2.0 * sigma * sigma);
        let mut weights = [0.0f64; 33];
        let mut wsum = 0.0f64;
        for k in -r..=r {
            let wt = blaze_math::exp(-((k * k) as f64) * inv_2s2);
            weights[(k + r) as usize] = wt;
            wsum += wt;
        }
        for wt in &mut weights[..=((2 * r) as usize)] {
            *wt /= wsum;
        }
        let n = w * h;
        let mut tmp = Vec::from_elem_in([0.0; 3], n, alloc);
        let mut dst = Vec::from_elem_in([0.0; 3], n, alloc);
        for y in 0..h {
            let row = y * w;
            for x in 0..w {
                let mut acc = [0.0; 3];
                for k in -r..=r {
                    let sx = (x as isize + k).clamp(0, (w - 1) as isize) as usize;
                    let wt = weights[(k + r) as usize];
                    let p = src[row + sx];
                    acc[0] += p[0] * wt;
                    acc[1] += p[1] * wt;
                    acc[2] += p[2] * wt;
                }
                tmp[row + x] = acc;
            }
        }
        for y in 0..h {
            for x in 0..w {
                let mut acc = [0.0; 3];
                for k in -r..=r {
                    let sy = (y as isize + k).clamp(0, (h - 1) as isize) as usize;
                    let wt = weights[(k + r) as usize];
                    let p = tmp[sy * w + x];
                    acc[0] += p[0] * wt;
                    acc[1] += p[1] * wt;
                    acc[2] += p[2] * wt;
                }
                dst[y * w + x] = acc;
            }
        }
        dst
    }

    #[test]
    fn blur_separable_matches_scalar_reference_bit_for_bit() {
        let h = heap().alloc();
        for (w, ht, radius) in [(3usize, 3usize, 3usize), (17, 13, 3), (8, 5, 10)] {
            let n = w * ht;
            let mut src = Vec::try_with_capacity_in(n, h).unwrap();
            for i in 0..n {
                let f = (i as f64) * 0.137;
                src.try_push([f, f * 0.5 + 1.0, (i % 7) as f64 * 0.25]).unwrap();
            }
            let mut tmp = Vec::from_elem_in([0.0; 3], n, h);
            let mut dst = Vec::from_elem_in([0.0; 3], n, h);
            blur_separable(&src, &mut tmp, &mut dst, w, ht, radius);
            let expected = blur_separable_ref(&src, w, ht, radius, h);
            assert_eq!(&*dst, &*expected, "mismatch for {w}x{ht} r={radius}");
        }
    }
}
