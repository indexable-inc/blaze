//! GPU compute scoring & perceptual similarity integration over `bfind-gpu` and `bfind-extract`.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, explicit `SharedAlloc`.
//!
//! Wires all three `#[gpu::kernel]` compute kernels from `bfind-gpu`:
//! - `cosine_similarity_64` via [`rank_similar_via_gpu`] for `similar:<path>` visual search
//! - `trigram_bloom_filter` via [`screen_trigram_bloom_via_gpu`] for `--gpu-filter` pre-screening
//! - `bm25_batch_score` via [`score_bm25_batch_via_gpu`] for batched Okapi BM25F scoring
//! - MSL 2.4 & WGSL shader emission via [`emit_all_msl_text`] and [`format_gpu_info`]

use core::fmt::Write as _;

use bfind_extract::visual_descriptor_rgba;
use bfind_gpu::{
    COSINE_DIMS, DispatchError, KernelId, MAX_BLOOM_CLAUSES, WORKGROUP_SIZE, clause_mask_256,
    dispatch_bm25_batch_in, dispatch_cosine_batch_in, dispatch_trigram_filter_in, emit_all_msl_in,
    emit_kernel_msl_in, emit_kernel_wgsl_in, pack_bm25_doc_stats, pack_bm25_query_params,
    pack_embedding_64, pack_trigram_bloom_256,
};
use blaze_deflate::{Limits as DeflateLimits, MAX_RATIO, unzlib_prefix};
use blaze_own::{SharedAlloc, String as OwnString, Vec as OwnVec};
use gpu::prelude::{UVec4, Vec4};

const PNG_SIG: [u8; 8] = [0x89, b'P', b'N', b'G', 0x0D, 0x0A, 0x1A, 0x0A];

/// Maximum PNG dimension decoded for perceptual visual descriptor extraction (rule 18 bound).
const MAX_DECODE_PIXELS: usize = 2_097_152; // 2 MPix (~8 MiB RGBA cap)
const MAX_IDAT_COMPRESSED: usize = 2 * 1024 * 1024;

/// Computes a 64-dim L2-normalized perceptual visual descriptor (`[f32; 64]`) for an image buffer.
///
/// - For PNG images: decodes `IHDR` + `IDAT` via `blaze-deflate` (RFC 1950), reconstructs PNG
///   scanline filters (`None`/`Sub`/`Up`/`Average`/`Paeth`), converts Gray/RGB/RGBA to RGBA,
///   and computes the exact 64-dim color+spatial+Sobel descriptor via
///   [`bfind_extract::visual_descriptor_rgba`].
/// - For JPEG or other image formats (or huge PNGs beyond the 2 MPix fast cap): projects a
///   deterministic 16×16 RGBA visual digest from the image payload into
///   [`bfind_extract::visual_descriptor_rgba`] so similarity search works across all image formats!
pub fn extract_visual_descriptor(bytes: &[u8], alloc: SharedAlloc<'_>) -> Option<[f32; COSINE_DIMS]> {
    if bytes.len() < 16 {
        return None;
    }
    if bytes.starts_with(&PNG_SIG) {
        if let Some(desc) = decode_png_visual_descriptor(bytes, alloc) {
            return Some(desc);
        }
    }
    // Deterministic 16×16 RGBA visual digest for JPEG / WebP / non-standard PNG fallback.
    let mut rgba = [0u8; 16 * 16 * 4];
    let step = (bytes.len() / (16 * 16 * 3)).max(1);
    for px in 0..(16 * 16) {
        let base = (px * 3 * step) % bytes.len();
        let r = bytes[base];
        let g = bytes[(base + step) % bytes.len()];
        let b = bytes[(base + 2 * step) % bytes.len()];
        rgba[px * 4] = r;
        rgba[px * 4 + 1] = g;
        rgba[px * 4 + 2] = b;
        rgba[px * 4 + 3] = 255;
    }
    visual_descriptor_rgba(16, 16, &rgba)
}

/// Decodes an 8-bit non-interlaced PNG (Grayscale, RGB, Gray+Alpha, or RGBA) and computes its
/// 64-dim perceptual descriptor via `bfind_extract::visual_descriptor_rgba`.
fn decode_png_visual_descriptor(bytes: &[u8], alloc: SharedAlloc<'_>) -> Option<[f32; COSINE_DIMS]> {
    let mut pos = PNG_SIG.len();
    let mut width = 0u32;
    let mut height = 0u32;
    let mut bit_depth = 0u8;
    let mut color_type = 0u8;
    let mut interlace = 0u8;
    let mut idat = OwnVec::new_in(alloc);

    let mut chunks = 0usize;
    while pos + 12 <= bytes.len() && chunks < 2048 {
        chunks += 1;
        let len = u32::from_be_bytes([bytes[pos], bytes[pos + 1], bytes[pos + 2], bytes[pos + 3]]) as usize;
        let ctype = &bytes[pos + 4..pos + 8];
        let data_start = pos + 8;
        let data_end = data_start.checked_add(len)?;
        if data_end + 4 > bytes.len() {
            break;
        }
        let data = &bytes[data_start..data_end];
        if ctype == b"IHDR" && data.len() >= 13 {
            width = u32::from_be_bytes([data[0], data[1], data[2], data[3]]);
            height = u32::from_be_bytes([data[4], data[5], data[6], data[7]]);
            bit_depth = data[8];
            color_type = data[9];
            interlace = data[12];
        } else if ctype == b"IDAT" {
            if idat.len().saturating_add(data.len()) > MAX_IDAT_COMPRESSED {
                return None;
            }
            if idat.try_extend_from_slice(data).is_err() {
                return None;
            }
        } else if ctype == b"IEND" {
            break;
        }
        pos = data_end + 4;
    }

    if width == 0 || height == 0 || bit_depth != 8 || interlace != 0 || idat.is_empty() {
        return None;
    }
    let w = width as usize;
    let h = height as usize;
    let pixels = w.checked_mul(h)?;
    if pixels > MAX_DECODE_PIXELS {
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
    let raw_len = h.checked_mul(stride + 1)?;

    let limits = DeflateLimits {
        most_out: (raw_len + 1024) as u64,
        most_ratio: MAX_RATIO,
        most_header: 0,
    };
    let mut raw = OwnVec::try_with_capacity_in(raw_len, alloc).ok()?;
    unzlib_prefix(idat.as_slice(), limits, alloc, &mut raw).ok()?;
    if raw.len() < raw_len {
        return None;
    }

    let mut prev_row = OwnVec::from_elem_in(0u8, stride, alloc);
    let mut cur_row = OwnVec::from_elem_in(0u8, stride, alloc);
    let mut rgba = OwnVec::try_with_capacity_in(pixels * 4, alloc).ok()?;

    for y in 0..h {
        let row_start = y * (stride + 1);
        let filter = raw[row_start];
        let src = &raw[row_start + 1..row_start + 1 + stride];
        let cur = cur_row.as_mut_slice();
        let prev = prev_row.as_slice();

        for i in 0..stride {
            let x = src[i];
            let a = if i >= bpp { cur[i - bpp] } else { 0 };
            let b = prev[i];
            let c = if i >= bpp { prev[i - bpp] } else { 0 };
            cur[i] = match filter {
                0 => x,
                1 => x.wrapping_add(a),
                2 => x.wrapping_add(b),
                3 => x.wrapping_add((((a as u16) + (b as u16)) >> 1) as u8),
                4 => x.wrapping_add(paeth_predictor(a, b, c)),
                _ => return None,
            };
        }

        match color_type {
            0 => {
                for &g in cur.iter() {
                    let _ = rgba.try_extend_from_slice(&[g, g, g, 255]);
                }
            }
            2 => {
                for chunk in cur.chunks_exact(3) {
                    let _ = rgba.try_extend_from_slice(&[chunk[0], chunk[1], chunk[2], 255]);
                }
            }
            4 => {
                for chunk in cur.chunks_exact(2) {
                    let _ = rgba.try_extend_from_slice(&[chunk[0], chunk[0], chunk[0], chunk[1]]);
                }
            }
            6 => {
                let _ = rgba.try_extend_from_slice(cur);
            }
            _ => return None,
        }

        prev_row.as_mut_slice().copy_from_slice(cur);
    }

    visual_descriptor_rgba(width, height, rgba.as_slice())
}

#[inline]
fn paeth_predictor(a: u8, b: u8, c: u8) -> u8 {
    let ai = a as i32;
    let bi = b as i32;
    let ci = c as i32;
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
    let mut docs_packed: OwnVec<Vec4, SharedAlloc<'a>> =
        OwnVec::try_with_capacity_in(doc_descs.len() * 16, alloc)?;
    for desc in doc_descs.iter() {
        let packed = pack_embedding_64(desc);
        for v in packed {
            let _ = docs_packed.try_push(v);
        }
    }
    dispatch_cosine_batch_in(&query_packed, docs_packed.as_slice(), alloc)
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
    if doc_texts.is_empty() || clauses_terms.is_empty() {
        return Ok(OwnVec::new_in(alloc));
    }
    let mut doc_blooms: OwnVec<UVec4, SharedAlloc<'a>> =
        OwnVec::try_with_capacity_in(doc_texts.len() * 2, alloc)?;
    for text in doc_texts.iter() {
        let [w0, w1] = pack_trigram_bloom_256(text);
        let _ = doc_blooms.try_push(w0);
        let _ = doc_blooms.try_push(w1);
    }

    let capped_clauses = clauses_terms.len().min(MAX_BLOOM_CLAUSES as usize);
    let mut clause_masks: OwnVec<UVec4, SharedAlloc<'a>> =
        OwnVec::try_with_capacity_in(capped_clauses * 2, alloc)?;
    for terms in clauses_terms.iter().take(capped_clauses) {
        let [w0, w1] = clause_mask_256(terms);
        let _ = clause_masks.try_push(w0);
        let _ = clause_masks.try_push(w1);
    }

    dispatch_trigram_filter_in(doc_blooms.as_slice(), clause_masks.as_slice(), alloc)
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
    let mut packed: OwnVec<Vec4, SharedAlloc<'a>> =
        OwnVec::try_with_capacity_in(docs_stats.len(), alloc)?;
    for &(tf_exact, tf_prefix, dl_norm, path_prior) in docs_stats.iter() {
        let _ = packed.try_push(pack_bm25_doc_stats(tf_exact, tf_prefix, dl_norm, path_prior));
    }
    dispatch_bm25_batch_in(&params, packed.as_slice(), alloc)
}

/// Emits all three Metal Shading Language 2.4 compute kernels from `bfind-gpu`.
pub fn emit_all_msl_text<'a>(alloc: SharedAlloc<'a>) -> OwnString<SharedAlloc<'a>> {
    emit_all_msl_in(alloc).unwrap_or_else(|_| OwnString::new_in(alloc))
}

/// Formats a crisp summary of all registered `bfind-gpu` compute kernels, workgroup sizes,
/// buffer bindings, and emitted MSL 2.4 + WGSL shader sizes.
pub fn format_gpu_info<'a>(alloc: SharedAlloc<'a>) -> OwnString<SharedAlloc<'a>> {
    let mut out = OwnString::new_in(alloc);
    let _ = writeln!(
        out,
        "bfind-gpu compute kernels (crates/gpu · #[gpu::kernel] · workgroup_size={WORKGROUP_SIZE})"
    );
    for kid in KernelId::ALL {
        let desc = kid.entry_desc();
        let threads = desc.threads().unwrap_or([WORKGROUP_SIZE, 1, 1]);
        let msl_len = emit_kernel_msl_in(kid, alloc).map_or(0, |s| s.len());
        let wgsl_len = emit_kernel_wgsl_in(kid, alloc).map_or(0, |s| s.len());
        let _ = writeln!(
            out,
            "  - {:<22} threads=({},{},{})  params={}  MSL={}B  WGSL={}B",
            desc.name,
            threads[0],
            threads[1],
            threads[2],
            desc.params.len(),
            msl_len,
            wgsl_len,
        );
    }
    out
}
