//! Deterministic separable HDR optical bloom and full-frame filmic post-processing (`blaze-pbr`).
//!
//! Operates on a linear HDR `[f64; 3]` framebuffer (`width × height`) in `#![no_std]` sans-IO
//! Rust with explicit scratch allocation: extracts HDR highlights above `threshold` (soft knee),
//! runs a multi-radius separable Gaussian blur (tight core + wide atmospheric halo), composites
//! back into the HDR buffer, applies subtle optional lens vignette, and finishes with AgX/ACES
//! tone mapping + sRGB RGBA8 encoding.

#![blaze::sans_io]

use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap};

use crate::tonemap::{ToneMap, apply_tonemap, linear_to_srgb, quantize_u8, radiance};

pub(crate) fn frame_size(width: u32, height: u32, available: usize) -> Result<(usize, usize, usize), AllocFailure> {
    // A u32 can fail this conversion only if the named axis exceeds usize::MAX.
    let dimension = |value: u32, what: &'static str| match usize::try_from(value) {
        Ok(size) => Ok(size),
        Err(_) => Err(AllocFailure::CapacityOverflow {
            what,
            len: 0,
            additional: usize::MAX,
        }),
    };
    let w = dimension(width, "HDR width exceeds usize")?;
    let h = dimension(height, "HDR height exceeds usize")?;
    Ok((w, h, frame_len(w, h, available)?))
}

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
/// Release the returned pixels with `drop_with(alloc)` using the output allocator.
pub fn post_process_hdr(
    hdr: &[[f64; 3]],
    width: u32,
    height: u32,
    opts: PostProcessOpts,
    alloc: Alloc<'_>,
    scratch: Alloc<'_>,
) -> Result<cap::Vec<u8>, AllocFailure> {
    let (w, h, n) = frame_size(width, height, hdr.len())?;
    // n pixels already fit in a slice of 24-byte elements, so n * 4 fits too.
    if n == 0 {
        return Ok(cap::Vec::new());
    }
    let mut out = LinearGuard::new(
        with alloc = alloc { cap::Vec::<u8>::try_with_capacity(n * 4) }?,
        move |v| v.drop_with(alloc),
    );
    let short = || AllocFailure::CapacityOverflow {
        what: "HDR frame or bloom buffer too short",
        len: hdr.len(),
        additional: n.saturating_sub(hdr.len()),
    };
    let hdr = hdr.get(..n).ok_or_else(short)?;

    // Optional dual-radius separable Gaussian bloom on half-res downsampled bright pass (fast + wide halo!).
    let strength = radiance(opts.bloom_strength);
    let vignette = radiance(opts.vignette);
    let bloom = if strength > 1e-4 && w >= 4 && h >= 4 {
        let bw = w / 2;
        let bh = h / 2;
        let bn = bw * bh;
        let mut bright = LinearGuard::new(
            with alloc = scratch { cap::Vec::<[f64; 3]>::try_with_capacity(bn) }?,
            move |v| v.drop_with(scratch),
        );
        let thresh = opts.bloom_threshold.max(0.05).min(f64::from(f32::MAX));
        let knee = thresh * 0.5;

        // Complete pairs of rows and columns produce exactly bh × bw samples.
        let mut rows = hdr.chunks_exact(w);
        while let (Some(row0), Some(row1)) = (rows.next(), rows.next()) {
            for (top, bot) in core::iter::zip(row0.chunks_exact(2), row1.chunks_exact(2)) {
                if let (&[c00, c01], &[c10, c11]) = (top, bot) {
                    let mut avg = [0.0; 3];
                    for pixel in [c00, c01, c10, c11] {
                        for (acc, v) in core::iter::zip(&mut avg, pixel) {
                            *acc += radiance(v) * 0.25;
                        }
                    }
                    let [red, green, blue] = avg;
                    let luma = 0.2126 * red + 0.7152 * green + 0.0722 * blue;
                    // Soft quadratic knee around `thresh` prevents harsh threshold pops.
                    let soft = (luma - thresh + knee).clamp(0.0, 2.0 * knee);
                    let contrib =
                        ((luma - thresh).max(0.0) + (soft * soft) / (4.0 * knee + 1e-6)) / luma.max(1e-6);
                    let scale = contrib.clamp(0.0, 4.0);
                    with alloc = scratch { bright.try_push(avg.map(|v| v * scale)) }.map_err(|r| r.why)?;
                }
            }
        }

        let mut tmp = with alloc = scratch { cap::Vec::try_from_elem([0.0; 3], bn) }?;
        let mut tight = match with alloc = scratch { cap::Vec::try_from_elem([0.0; 3], bn) } {
            Ok(buffer) => buffer,
            Err(error) => {
                tmp.drop_with(scratch);
                return Err(error);
            }
        };

        // Pass 1: tight crisp glow (radius 3).
        blur_separable(&bright, &mut tmp, &mut tight, bw, bh, 3);
        // Reuse the bright pass for the wide halo, then blend in place.
        let mut wide = bright;
        blur_separable(&tight, &mut tmp, &mut wide, bw, bh, 10);
        for (pixel, &tight_pixel) in core::iter::zip(wide.iter_mut(), tight.iter()) {
            for (halo, channel) in core::iter::zip(pixel, tight_pixel) {
                *halo = channel * 0.65 + *halo * 0.55;
            }
        }
        tight.drop_with(scratch);
        tmp.drop_with(scratch);
        Some((wide, bw, bh))
    } else {
        None
    };

    let inv_w = 1.0 / f64::from(width);
    let inv_h = 1.0 / f64::from(height);
    for ((y, hdr_row), py) in hdr.chunks_exact(w).enumerate().zip(0..height) {
        let ny = (f64::from(py) + 0.5) * inv_h * 2.0 - 1.0;
        let rows = if let Some((pixels, bw, bh)) = &bloom {
            let bw = *bw;
            let (by0, by1, ty) = bloom_taps(y, *bh);
            let row = |by: usize| pixels.get(by * bw..(by + 1) * bw).ok_or_else(short);
            Some((row(by0)?, row(by1)?, bw, ty))
        } else {
            None
        };
        for ((x, &src_col), px) in hdr_row.iter().enumerate().zip(0..width) {
            let nx = (f64::from(px) + 0.5) * inv_w * 2.0 - 1.0;
            let mut col = src_col.map(radiance);
            if let Some((row0, row1, bw, ty)) = rows {
                let (bx0, bx1, tx) = bloom_taps(x, bw);
                let interpolate = |row: &[[f64; 3]]| -> Result<[f64; 3], AllocFailure> {
                    let mut left = *row.get(bx0).ok_or_else(short)?;
                    let right = *row.get(bx1).ok_or_else(short)?;
                    for (v, r) in core::iter::zip(&mut left, right) {
                        *v += (r - *v) * tx;
                    }
                    Ok(left)
                };
                for (v, (top, bot)) in core::iter::zip(&mut col, core::iter::zip(interpolate(row0)?, interpolate(row1)?)) {
                    *v += (top + (bot - top) * ty) * strength;
                }
            }
            if vignette > 0.0 {
                let r2 = (nx * nx + ny * ny) * 0.5;
                let vig = (1.0 - vignette * r2).clamp(0.55, 1.0);
                col = col.map(|v| v * vig);
            }
            let [r, g, b] = apply_tonemap(col, opts.exposure, opts.tonemap)
                .map(|channel| quantize_u8(linear_to_srgb(channel)));
            with alloc = alloc { out.try_extend_from_slice(&[r, g, b, 255]) }?;
        }
    }
    Ok(LinearGuard::dismiss(out))
}

/// Fast deterministic 2-pass separable Gaussian-like blur of radius `r`.
fn blur_separable(src: &[[f64; 3]], tmp: &mut [[f64; 3]], dst: &mut [[f64; 3]], w: usize, h: usize, radius: usize) {
    // Only equal, complete frames can be blurred. Check before touching either output.
    let n = src.len();
    if n == 0 || w.checked_mul(h) != Some(n) || tmp.len() != n || dst.len() != n {
        return;
    }
    let r_usize = radius.clamp(1, 16);
    let r = match i16::try_from(r_usize) {
        Ok(r) => r,
        Err(_) => return,
    };
    let klen = 2 * r_usize + 1;
    let sigma = f64::from(r) * 0.48;
    let inv_2s2 = 1.0 / (2.0 * sigma * sigma);
    let mut weights = [0.0f64; 33];
    let kernel = match weights.get_mut(..klen) {
        Some(kernel) => kernel,
        None => return,
    };
    for (slot, k) in core::iter::zip(kernel.iter_mut(), -r..=r) {
        *slot = blaze_math::exp(-f64::from(k * k) * inv_2s2);
    }
    let wsum: f64 = kernel.iter().copied().sum();
    for wt in kernel.iter_mut() {
        *wt /= wsum;
    }
    let kernel: &[f64] = kernel;
    let accumulate = |acc: &mut [f64; 3], p: [f64; 3], wt: f64| {
        for (a, v) in core::iter::zip(acc, p) {
            *a += v * wt;
        }
    };

    // Horizontal pass: clamp the two borders and slide complete windows across the interior.
    let left_end = r_usize.min(w);
    let right_start = w.saturating_sub(r_usize).max(left_end);
    for (src_row, tmp_row) in core::iter::zip(src.chunks_exact(w), tmp.chunks_exact_mut(w)) {
        let mut outputs = tmp_row.iter_mut().enumerate();
        let border = |x: usize, out_px: &mut [f64; 3]| {
            *out_px = [0.0; 3];
            for (&wt, k) in core::iter::zip(kernel, -r..=r) {
                let sx = x.saturating_add_signed(isize::from(k)).min(w - 1);
                let &pixel = src_row.get(sx)?;
                accumulate(out_px, pixel, wt);
            }
            Some(())
        };
        for (x, pixel) in outputs.by_ref().take(left_end) {
            if border(x, pixel).is_none() {
                return;
            }
        }
        for ((_, pixel), win) in outputs.by_ref().take(right_start - left_end).zip(src_row.windows(klen)) {
            *pixel = [0.0; 3];
            for (&p, &wt) in core::iter::zip(win, kernel) {
                accumulate(pixel, p, wt);
            }
        }
        for (x, pixel) in outputs {
            if border(x, pixel).is_none() {
                return;
            }
        }
    }

    // Vertical pass: accumulate contiguous rows per kernel tap for cache locality & auto-vectorization.
    for (y, dst_row) in dst.chunks_exact_mut(w).enumerate() {
        dst_row.fill([0.0; 3]);
        for (&wt, k) in core::iter::zip(kernel, -r..=r) {
            let sy = y.saturating_add_signed(isize::from(k)).min(h - 1);
            let src_row = match tmp.get(sy * w..(sy + 1) * w) {
                Some(row) => row,
                None => return,
            };
            for (acc, &p) in core::iter::zip(dst_row.iter_mut(), src_row.iter()) {
                accumulate(acc, p, wt);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::blur_separable;

    fn blur_separable_ref(
        src: &[[f64; 3]],
        tmp: &mut [[f64; 3]],
        dst: &mut [[f64; 3]],
        w: usize,
        h: usize,
        radius: usize,
    ) {
        let radius = radius.clamp(1, 16);
        let Ok(r) = i16::try_from(radius) else { panic!("invalid blur radius {radius}") };
        let sigma = f64::from(r) * 0.48;
        let inv_2s2 = 1.0 / (2.0 * sigma * sigma);
        let mut weights = [0.0f64; 33];
        let mut wsum = 0.0f64;
        for (index, k) in (-r..=r).enumerate() {
            let wt = blaze_math::exp(-f64::from(k * k) * inv_2s2);
            weights[index] = wt;
            wsum += wt;
        }
        for wt in &mut weights[..=2 * radius] {
            *wt /= wsum;
        }
        let offset = |i: usize, k: i16, len: usize| {
            let distance = usize::from(k.unsigned_abs());
            if k < 0 { i.saturating_sub(distance) } else { (i + distance).min(len - 1) }
        };
        for y in 0..h {
            let row = y * w;
            for x in 0..w {
                let mut acc = [0.0; 3];
                for (index, k) in (-r..=r).enumerate() {
                    let sx = offset(x, k, w);
                    let wt = weights[index];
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
                for (index, k) in (-r..=r).enumerate() {
                    let sy = offset(y, k, h);
                    let wt = weights[index];
                    let p = tmp[sy * w + x];
                    acc[0] += p[0] * wt;
                    acc[1] += p[1] * wt;
                    acc[2] += p[2] * wt;
                }
                dst[y * w + x] = acc;
            }
        }
    }

    #[test]
    fn blur_separable_matches_scalar_reference_bit_for_bit() {
        const MAX_PIXELS: usize = 17 * 13;
        for (w, ht, radius) in [(3usize, 3usize, 3usize), (17, 13, 3), (8, 5, 10)] {
            let n = w * ht;
            let mut src = [[0.0; 3]; MAX_PIXELS];
            for (pixel, i) in src[..n].iter_mut().zip(0u32..) {
                let f = f64::from(i) * 0.137;
                *pixel = [f, f * 0.5 + 1.0, f64::from(i % 7) * 0.25];
            }
            let mut tmp = [[0.0; 3]; MAX_PIXELS];
            let mut dst = [[0.0; 3]; MAX_PIXELS];
            let mut expected = [[0.0; 3]; MAX_PIXELS];
            blur_separable(&src[..n], &mut tmp[..n], &mut dst[..n], w, ht, radius);
            blur_separable_ref(&src[..n], &mut tmp[..n], &mut expected[..n], w, ht, radius);
            assert_eq!(&dst[..n], &expected[..n], "mismatch for {w}x{ht} r={radius}");
        }
    }
}
