//! Standalone `#![no_std]` GPU compute scoring crate for `bfind`, dogfooding `packages/gpu`
//! (`#[gpu::kernel]`, `gpu::entries!`, `gpu::emit`, `gpu::cpu`).
//!
//! Provides three zero-`unsafe`, zero-third-party-dep compute kernels with matching MSL 2.4 + WGSL
//! shader emission and deterministic CPU execution:
//!
//! 1. [`cosine_similarity_64`]: batched 64-dim cosine similarity across `N` multimodal
//!    document/image/video-keyframe embeddings (`16 × Vec4` lanes + `rsqrt` normalization guard).
//! 2. [`trigram_bloom_filter`]: batched 256-bit trigram Bloom signature screening (`2 × UVec4` per
//!    document) against up to 8 conjunctive query clause masks, paired with
//!    [`pack_trigram_bloom_256`] and [`clause_mask_256`].
//! 3. [`bm25_batch_score`]: batched Okapi BM25F scoring across `N` documents from packed `Vec4`
//!    stats `(tf_exact, tf_prefix, doc_len_norm, path_prior)` and query params
//!    `(idf_exact, idf_prefix, k1, b_unused)`.

#![no_std]
#![forbid(unsafe_code)]

pub mod bloom;
pub mod dispatch;
pub mod kernels;
pub mod shaders;

pub use bloom::{
    BLOOM_WORDS_UVEC4, MAX_BLOOM_CLAUSES, bloom_contains_256, clause_mask_256,
    pack_trigram_bloom_256, pack_trigram_bloom_256_nul_separated, trigram_bits,
};
pub use dispatch::{
    DispatchError, dispatch_bm25_batch, dispatch_bm25_batch_in, dispatch_cosine_batch,
    dispatch_cosine_batch_in, dispatch_trigram_filter, dispatch_trigram_filter_in,
};
pub use kernels::{
    BM25_LEN_NORM_EPS, COSINE_DIMS, COSINE_LANES, COSINE_NORM_SQ_EPS, WORKGROUP_SIZE,
    bm25_batch_score, cosine_similarity_64, pack_bm25_doc_stats, pack_bm25_query_params,
    pack_embedding_64, trigram_bloom_filter,
};
pub use shaders::{
    KernelId, emit_all_msl, emit_all_msl_in, emit_kernel_msl, emit_kernel_msl_in,
    emit_kernel_wgsl, emit_kernel_wgsl_in,
};

gpu::entries![
    kernels::cosine_similarity_64,
    kernels::trigram_bloom_filter,
    kernels::bm25_batch_score,
];

#[cfg(test)]
mod tests;
