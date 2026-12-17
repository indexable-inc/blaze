//! GPU compute scoring & perceptual similarity integration over `bfind-gpu` and `bfind-extract`.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, explicit `SharedAlloc`.
//!
//! Wires all three `#[gpu::kernel]` compute kernels from `bfind-gpu`:
//! - `cosine_similarity_64` via [`rank_similar_via_gpu`] for `similar:<path>` visual search
//! - `trigram_bloom_filter` via [`screen_trigram_bloom_via_gpu`] for `--gpu-filter` pre-screening
//! - `bm25_batch_score` via [`score_bm25_batch_via_gpu`] for batched Okapi BM25F scoring
//! - MSL 2.4 & WGSL shader sizes via [`try_format_gpu_info`]

use core::fmt::{self, Write};

use bfind_extract::visual_descriptor_rgba;
use bfind_gpu::{
    BLOOM_WORDS_UVEC4, COSINE_DIMS, COSINE_LANES, DispatchError, KernelId, MAX_BLOOM_CLAUSES,
    WORKGROUP_SIZE, clause_mask_256, dispatch_bm25_batch_in, dispatch_cosine_batch_in,
    dispatch_trigram_filter_in, emit_kernel_msl, emit_kernel_wgsl, pack_bm25_doc_stats, pack_bm25_query_params,
    pack_embedding_64, pack_trigram_bloom_256,
};
use blaze_deflate::{Limits as DeflateLimits, MAX_RATIO, unzlib};
use blaze_own::cap::BrandedVec;
use blaze_own::{BrandedAlloc, DropWith, LinearGuard, SharedAlloc, String as OwnString, Vec as OwnVec};
use gpu::compute::{Grid, LaunchError};
use gpu::emit::StackWriter;

use crate::format::RenderError;

const PNG_SIG: [u8; 8] = [0x89, b'P', b'N', b'G', 0x0D, 0x0A, 0x1A, 0x0A];

/// Maximum PNG dimension decoded for perceptual visual descriptor extraction (rule 18 bound).
const MAX_DECODE_PIXELS: usize = 2_097_152; // 2 MPix (~8 MiB RGBA cap)
const MAX_IDAT_COMPRESSED: usize = 2 * 1024 * 1024;

/// Computes a 64-dim L2-normalized perceptual visual descriptor (`[f32; 64]`) for an image buffer.
///
/// Decodes 8-bit non-interlaced PNG (`IHDR` + `IDAT` via `blaze-deflate` RFC 1950, scanline filters
/// `None`/`Sub`/`Up`/`Average`/`Paeth`, Gray/RGB/Gray+Alpha/RGBA up to 2 MPix) and computes the
/// exact 64-dim color+spatial+Sobel descriptor via [`bfind_extract::visual_descriptor_rgba`].
///
/// Returns `None` for unsupported formats (JPEG/WebP, interlaced/16-bit PNGs, or oversized PNGs)
/// rather than substituting fabricated pixels from encoded container bytes.
pub fn extract_visual_descriptor(bytes: &[u8], alloc: SharedAlloc<'_>) -> Option<[f32; COSINE_DIMS]> {
    if !bytes.starts_with(&PNG_SIG) {
        return None;
    }
    decode_png_visual_descriptor(bytes, alloc)
}

/// Decodes an 8-bit non-interlaced PNG (Grayscale, RGB, Gray+Alpha, or RGBA) and computes its
/// 64-dim perceptual descriptor via `bfind_extract::visual_descriptor_rgba`.
fn decode_png_visual_descriptor(bytes: &[u8], alloc: SharedAlloc<'_>) -> Option<[f32; COSINE_DIMS]> {
    let mut rest = bytes.get(PNG_SIG.len()..)?;
    let header = rest.get(..25)?;
    if header.get(..8)? != b"\0\0\0\rIHDR" || header.get(16)? != &8 || header.get(18..21)? != [0, 0, 0] {
        return None;
    }
    let width = u32::from_be_bytes(header.get(8..12)?.try_into().ok()?);
    let height = u32::from_be_bytes(header.get(12..16)?.try_into().ok()?);
    let color_type = *header.get(17)?;
    rest = rest.get(25..)?;
    let w = usize::try_from(width).ok()?;
    let h = usize::try_from(height).ok()?;
    let pixels = w.checked_mul(h)?;
    if pixels == 0 || pixels > MAX_DECODE_PIXELS {
        return None;
    }
    let bpp: usize = match color_type {
        0 => 1, // Grayscale
        2 => 3, // RGB
        4 => 2, // Gray + Alpha
        6 => 4, // RGBA
        _ => return None,
    };
    let stride = w.checked_mul(bpp)?;
    let row_len = stride.checked_add(1)?;
    let raw_len = h.checked_mul(row_len)?;
    BrandedAlloc::scope(alloc, |cx| {
        let mut idat = LinearGuard::new(BrandedVec::new(), |v| v.drop_with(cx));
        let mut chunks_left = 2047usize;
        loop {
            chunks_left = chunks_left.checked_sub(1)?;
            let len = usize::try_from(u32::from_be_bytes(rest.get(..4)?.try_into().ok()?)).ok()?;
            let kind = rest.get(4..8)?;
            let end = 8usize.checked_add(len)?;
            let data = rest.get(8..end)?;
            rest = rest.get(end.checked_add(4)?..)?;
            if kind == b"IEND" {
                if !data.is_empty() || idat.is_empty() {
                    return None;
                }
                break;
            }
            if kind == b"IHDR" {
                return None;
            }
            if kind == b"IDAT" {
                if idat.len().checked_add(len)? > MAX_IDAT_COMPRESSED {
                    return None;
                }
                idat.try_extend_from_slice(cx, data).ok()?;
            }
        }

        let limits = DeflateLimits {
            most_out: u64::try_from(raw_len).ok()?,
            most_ratio: MAX_RATIO,
            most_header: 0,
        };
        // blaze_deflate::unzlib requires an owning Vec as its output sink.
        let mut raw = OwnVec::try_with_capacity_in(raw_len, alloc).ok()?;
        unzlib(idat.as_slice(), limits, alloc, &mut raw).ok()?;
        if raw.len() != raw_len {
            return None;
        }

        // Reconstruct in place. The preceding row stays available until the next row is complete.
        let mut prev: &[u8] = &[];
        let mut rgba = LinearGuard::new(
            BrandedVec::try_with_capacity_in(cx, pixels.checked_mul(4)?).ok()?,
            |v| v.drop_with(cx),
        );
        for row in raw.as_mut_slice().chunks_exact_mut(row_len) {
            let (&mut filter, cur) = row.split_first_mut()?;
            for i in 0..stride {
                let left = i.checked_sub(bpp);
                let a = left.and_then(|j| cur.get(j)).copied().unwrap_or(0);
                let b = prev.get(i).copied().unwrap_or(0);
                let c = left.and_then(|j| prev.get(j)).copied().unwrap_or(0);
                let delta = match filter {
                    0 => 0,
                    1 => a,
                    2 => b,
                    3 => (a & b) + ((a ^ b) >> 1),
                    4 => paeth_predictor(a, b, c),
                    _ => return None,
                };
                let x = cur.get_mut(i)?;
                *x = x.wrapping_add(delta);
            }
            if bpp == 4 {
                rgba.try_extend_from_slice(cx, cur).ok()?;
            } else {
                for pixel in cur.chunks_exact(bpp) {
                    let converted = match *pixel {
                        [g] => [g, g, g, 255],
                        [g, a] => [g, g, g, a],
                        [r, g, b] => [r, g, b, 255],
                        [] | [_, _, _, _, ..] => return None,
                    };
                    rgba.try_extend_from_slice(cx, &converted).ok()?;
                }
            }
            prev = cur;
        }

        visual_descriptor_rgba(width, height, rgba.as_slice())
    })
}

#[inline]
fn paeth_predictor(a: u8, b: u8, c: u8) -> u8 {
    let ai = i32::from(a);
    let bi = i32::from(b);
    let ci = i32::from(c);
    let p = ai + bi - ci;
    let pa = (p - ai).abs();
    let pb = (p - bi).abs();
    let pc = (p - ci).abs();
    if pa <= pb && pa <= pc {
        a
    } else if pb <= pc {
        b
    } else {
        c
    }
}

/// Reject an unrepresentable padded dispatch before packing any documents.
fn packed_capacity(count: usize, stride: usize) -> Result<usize, DispatchError> {
    let overflow = DispatchError::DocumentCountOverflow { count };
    let Ok(n) = u32::try_from(count) else { return Err(overflow) };
    if Grid::cover(n, WORKGROUP_SIZE).total_threads().is_none() {
        return Err(DispatchError::Launch(LaunchError::GridOverflow));
    }
    // Reserve at most 1 MiB of 16-byte lanes up front. Larger batches grow as packed.
    Ok(count.checked_mul(stride).ok_or(overflow)?.min(65_536))
}

/// Dispatches `bfind-gpu`'s `#[gpu::kernel]` [`bfind_gpu::cosine_similarity_64`] across `doc_descs`.
pub fn rank_similar_via_gpu<'a>(
    query_desc: &[f32; COSINE_DIMS],
    doc_descs: &[[f32; COSINE_DIMS]],
    alloc: SharedAlloc<'a>,
) -> Result<OwnVec<f32, SharedAlloc<'a>>, DispatchError> {
    if doc_descs.is_empty() {
        return Ok(OwnVec::new_in(alloc));
    }
    let query_packed = pack_embedding_64(query_desc);
    BrandedAlloc::scope(alloc, |cx| {
        let mut docs_packed = LinearGuard::new(
            BrandedVec::try_with_capacity_in(cx, packed_capacity(doc_descs.len(), COSINE_LANES)?)?,
            |v| v.drop_with(cx),
        );
        for desc in doc_descs.iter() {
            let packed = pack_embedding_64(desc);
            docs_packed.try_extend_from_slice(cx, &packed)?;
        }
        dispatch_cosine_batch_in(&query_packed, docs_packed.as_slice(), alloc)
    })
}

/// Dispatches `bfind-gpu`'s `#[gpu::kernel]` [`bfind_gpu::trigram_bloom_filter`] over 256-bit
/// trigram Bloom signatures of `doc_texts` against up to 8 conjunctive clauses!
///
/// Returns per-document `u32` matched-clause bitmasks (bit `c` set iff doc contains clause `c`).
pub fn screen_trigram_bloom_via_gpu<'a>(
    doc_texts: &[&[u8]],
    clauses_terms: &[&[&[u8]]],
    alloc: SharedAlloc<'a>,
) -> Result<OwnVec<u32, SharedAlloc<'a>>, DispatchError> {
    if !matches!(u32::try_from(clauses_terms.len()), Ok(count) if count <= MAX_BLOOM_CLAUSES) {
        return Err(DispatchError::TooManyClauses {
            got: clauses_terms.len(),
            max: MAX_BLOOM_CLAUSES,
        });
    }
    if doc_texts.is_empty() || clauses_terms.is_empty() {
        return Ok(OwnVec::new_in(alloc));
    }
    BrandedAlloc::scope(alloc, |cx| {
        let mut doc_blooms = LinearGuard::new(
            BrandedVec::try_with_capacity_in(cx, packed_capacity(doc_texts.len(), BLOOM_WORDS_UVEC4)?)?,
            |v| v.drop_with(cx),
        );
        for text in doc_texts.iter() {
            let [w0, w1] = pack_trigram_bloom_256(text);
            doc_blooms.try_extend_from_slice(cx, &[w0, w1])?;
        }

        let mut clause_masks = LinearGuard::new(
            BrandedVec::try_with_capacity_in(cx, clauses_terms.len() * BLOOM_WORDS_UVEC4)?,
            |v| v.drop_with(cx),
        );
        for terms in clauses_terms {
            let [w0, w1] = clause_mask_256(terms);
            clause_masks.try_extend_from_slice(cx, &[w0, w1])?;
        }

        dispatch_trigram_filter_in(doc_blooms.as_slice(), clause_masks.as_slice(), alloc)
    })
}

/// Dispatches `bfind-gpu`'s `#[gpu::kernel]` [`bfind_gpu::bm25_batch_score`] over packed per-doc
/// `(tf_exact, tf_prefix, doc_len_norm, path_prior)` tuples.
pub fn score_bm25_batch_via_gpu<'a>(
    idf_exact: f32,
    idf_prefix: f32,
    k1: f32,
    docs_stats: &[(f32, f32, f32, f32)],
    alloc: SharedAlloc<'a>,
) -> Result<OwnVec<f32, SharedAlloc<'a>>, DispatchError> {
    if docs_stats.is_empty() {
        return Ok(OwnVec::new_in(alloc));
    }
    let params = pack_bm25_query_params(idf_exact, idf_prefix, k1, 0.0);
    BrandedAlloc::scope(alloc, |cx| {
        let mut packed = LinearGuard::new(
            BrandedVec::try_with_capacity_in(cx, packed_capacity(docs_stats.len(), 1)?)?,
            |v| v.drop_with(cx),
        );
        for &(tf_exact, tf_prefix, dl_norm, path_prior) in docs_stats.iter() {
            packed.try_extend_from_slice(cx, &[pack_bm25_doc_stats(tf_exact, tf_prefix, dl_norm, path_prior)])?;
        }
        dispatch_bm25_batch_in(&params, packed.as_slice(), alloc)
    })
}

struct ShaderBytes(usize);

impl Write for ShaderBytes {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.0 = self.0.checked_add(text.len()).ok_or(fmt::Error)?;
        Ok(())
    }
}

/// Count emitted shader bytes without allocating the shaders themselves.
pub fn try_format_gpu_info<'a>(
    alloc: SharedAlloc<'a>,
) -> Result<OwnString<SharedAlloc<'a>>, RenderError<'a>> {
    let mut out = StackWriter::<1024>::new();
    writeln!(
        out,
        "bfind-gpu compute kernels (crates/gpu · #[gpu::kernel] · workgroup_size={WORKGROUP_SIZE})"
    )?;
    for kid in KernelId::ALL {
        let desc = kid.entry_desc();
        let [x, y, z] = desc.threads().ok_or(fmt::Error)?;
        let mut msl = ShaderBytes(0);
        let mut wgsl = ShaderBytes(0);
        emit_kernel_msl(kid, &mut msl)?;
        emit_kernel_wgsl(kid, &mut wgsl)?;
        writeln!(
            out,
            "  - {:<22} threads=({x},{y},{z})  params={}  MSL={}B  WGSL={}B",
            desc.name,
            desc.params.len(),
            msl.0,
            wgsl.0,
        )?;
    }
    Ok(OwnString::try_from_str_in(out.as_str(), alloc)?)
}
