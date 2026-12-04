//! `#[gpu::kernel]` compute entry points for batched multimodal cosine similarity, 256-bit
//! trigram Bloom screening, and batched Okapi BM25F scoring.
//!
//! All three kernels are pure `#![no_std]` Rust with zero `unsafe`, writing through safe
//! [`gpu::compute::Out`] views so they run identically on CPU via [`gpu::cpu::dispatch_compute`]
//! and emit matching MSL 2.4 / WGSL shaders via [`crate::shaders`].

use blaze_int::Int;
use gpu::compute::Out;
use gpu::prelude::{RawOut, Thread, UVec4, Vec4, dot, rsqrt, vec4};

use crate::bloom::MAX_BLOOM_CLAUSES;

/// 1D compute workgroup width shared by all `bfind-gpu` scoring kernels (multiple of Metal's 32
/// SIMD width and well within `gpu::MAX_THREADS = 1024`).
pub const WORKGROUP_SIZE: u32 = 64;

/// Number of `Vec4` lanes per 64-dimensional embedding (`16 * 4 = 64` `f32`s).
pub const COSINE_LANES: usize = 16;

/// Embedding dimensionality for [`cosine_similarity_64`].
pub const COSINE_DIMS: usize = COSINE_LANES * 4;

/// Minimum squared L2 norm threshold below which [`cosine_similarity_64`] returns `0.0` instead
/// of dividing by zero / amplifying subnormals.
pub const COSINE_NORM_SQ_EPS: f32 = 1e-20;

/// Minimum length-normalization clamp for [`bm25_batch_score`] to prevent division by zero.
pub const BM25_LEN_NORM_EPS: f32 = 1e-6;

/// Packs a 64-dim `f32` embedding into `[Vec4; 16]` for [`cosine_similarity_64`].
#[inline]
pub const fn pack_embedding_64(v: &[f32; COSINE_DIMS]) -> [Vec4; COSINE_LANES] {
    let mut out = [Vec4::splat(0.0); COSINE_LANES];
    let mut i = 0usize;
    while i < COSINE_LANES {
        let b = i * 4;
        out[i] = vec4(v[b], v[b + 1], v[b + 2], v[b + 3]);
        i += 1;
    }
    out
}

/// Packs per-document Okapi BM25F inputs `(tf_exact, tf_prefix, doc_len_norm, path_prior)` into a
/// `Vec4` for [`bm25_batch_score`].
#[inline]
pub const fn pack_bm25_doc_stats(tf_exact: f32, tf_prefix: f32, doc_len_norm: f32, path_prior: f32) -> Vec4 {
    vec4(tf_exact, tf_prefix, doc_len_norm, path_prior)
}

/// Packs query-level Okapi BM25F parameters `(idf_exact, idf_prefix, k1, b_unused)` into a `Vec4`
/// for [`bm25_batch_score`].
#[inline]
pub const fn pack_bm25_query_params(idf_exact: f32, idf_prefix: f32, k1: f32, b_unused: f32) -> Vec4 {
    vec4(idf_exact, idf_prefix, k1, b_unused)
}

/// Kernel 1: Batched 64-dim cosine similarity between one query vector (`&[Vec4; 16]`) and `N`
/// document / image / video-keyframe vectors (`&[Vec4]` of length `N * 16`), writing `N`
/// cosine similarity scores in `[-1.0, 1.0]` to `scores`.
///
/// One thread per document: accumulates `dot(q, d)`, `dot(q, q)`, and `dot(d, d)` across all 16
/// `Vec4` lanes and applies `rsqrt` with a zero-vector guard (`> 1e-20`).
#[gpu::kernel(threads = 64)]
pub fn cosine_similarity_64(t: Thread, query: &[Vec4; 16], docs: &[Vec4], scores: &RawOut<f32>) {
    let out = Out::new(scores);
    let doc_idx: usize = t.global().x.widen_to::<usize>();
    let doc_count = docs.len() / COSINE_LANES;
    if doc_idx >= out.len() || doc_idx >= doc_count {
        return;
    }

    let base = doc_idx * COSINE_LANES;
    let mut dot_qd = 0.0f32;
    let mut norm_q_sq = 0.0f32;
    let mut norm_d_sq = 0.0f32;
    let mut lane = 0usize;
    while lane < COSINE_LANES {
        let q = query[lane];
        let d = docs[base + lane];
        dot_qd += dot(q, d);
        norm_q_sq += dot(q, q);
        norm_d_sq += dot(d, d);
        lane += 1;
    }

    let score = if norm_q_sq > COSINE_NORM_SQ_EPS && norm_d_sq > COSINE_NORM_SQ_EPS {
        (dot_qd * rsqrt(norm_q_sq)) * rsqrt(norm_d_sq)
    } else {
        0.0
    };
    let _ = out.try_write(&t, score);
}

/// Kernel 2: Batched 256-bit trigram Bloom signature screening over `N` documents (`&[UVec4]`,
/// 2 × `UVec4` per document) against up to 8 query clause masks (`&[UVec4]`, 2 × `UVec4` per
/// clause), writing a per-document matched-clause bitmask (`u32`, bit `c` set iff clause `c`
/// matched) to `matches`.
///
/// `params` carries `(clause_count, doc_count, 0, 0)`.
#[gpu::kernel(threads = 64)]
pub fn trigram_bloom_filter(
    t: Thread,
    params: &UVec4,
    docs: &[UVec4],
    clauses: &[UVec4],
    matches: &RawOut<u32>,
) {
    let out = Out::new(matches);
    let doc_idx: usize = t.global().x.widen_to::<usize>();
    let doc_cap = docs.len() / 2;
    let param_docs: usize = params.y.widen_to::<usize>();
    let doc_limit = param_docs.min(out.len()).min(doc_cap);
    if doc_idx >= doc_limit {
        return;
    }

    let clause_cap = clauses.len() / 2;
    let max_clauses: usize = MAX_BLOOM_CLAUSES.widen_to::<usize>();
    let param_clauses: usize = params.x.widen_to::<usize>();
    let clause_count = param_clauses.min(max_clauses).min(clause_cap);

    let d_base = doc_idx * 2;
    let d0 = docs[d_base];
    let d1 = docs[d_base + 1];

    let mut hit_mask = 0u32;
    let mut c = 0usize;
    while c < clause_count {
        let c_base = c * 2;
        let m0 = clauses[c_base];
        let m1 = clauses[c_base + 1];
        let miss0 = m0 ^ (d0 & m0);
        let miss1 = m1 ^ (d1 & m1);
        let miss = miss0 | miss1;
        let any_miss = (miss.x | miss.y) | (miss.z | miss.w);
        if any_miss == 0 {
            hit_mask |= 1u32 << c;
        }
        c += 1;
    }

    let _ = out.try_write(&t, hit_mask);
}

/// Kernel 3: Batched Okapi BM25F scoring across `N` documents.
///
/// - `params`: `(idf_exact, idf_prefix, k1, b_unused)`
/// - `doc_stats[i]`: `(tf_exact, tf_prefix, doc_len_norm, path_prior)`
/// - `scores[i]`: combined BM25F score
#[gpu::kernel(threads = 64)]
pub fn bm25_batch_score(t: Thread, params: &Vec4, doc_stats: &[Vec4], scores: &RawOut<f32>) {
    let out = Out::new(scores);
    let doc_idx: usize = t.global().x.widen_to::<usize>();
    let limit = out.len().min(doc_stats.len());
    if doc_idx >= limit {
        return;
    }

    let s = doc_stats[doc_idx];
    let tf_exact = s.x;
    let tf_prefix = s.y;
    let len_norm = if s.z > BM25_LEN_NORM_EPS { s.z } else { BM25_LEN_NORM_EPS };
    let path_prior = s.w;

    let idf_exact = params.x;
    let idf_prefix = params.y;
    let k1 = params.z;
    let k1_plus_1 = k1 + 1.0;
    let k1_norm = k1 * len_norm;

    let mut score = path_prior;
    if tf_exact > 0.0 {
        score += (idf_exact * (tf_exact * k1_plus_1)) / (tf_exact + k1_norm);
    }
    if tf_prefix > 0.0 {
        score += (idf_prefix * (tf_prefix * k1_plus_1)) / (tf_prefix + k1_norm);
    }

    let _ = out.try_write(&t, score);
}
