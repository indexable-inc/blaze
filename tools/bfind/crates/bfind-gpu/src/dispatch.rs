//! Deterministic `#![no_std]` CPU compute dispatch helpers backed by [`gpu::cpu::dispatch_compute`]
//! and [`gpu::compute::check_launch`].
//!
//! Each helper validates input shapes, verifies the dispatch [`Grid`] against the kernel's
//! [`gpu::EntryDesc`] via [`gpu::compute::check_launch`], and executes the exact `#[gpu::kernel]`
//! function across all workgroups on CPU with zero `unsafe`.

use core::alloc::Allocator;
use core::fmt;

use blaze_int::Int;
use blaze_own::{AllocFailure, Vec};
use gpu::compute::{Grid, LaunchError, LaunchProof, check_launch};
use gpu::cpu::dispatch_compute;
use gpu::prelude::{RawOut, UVec4, Vec4, uvec4};

use crate::bloom::{BLOOM_WORDS_UVEC4, MAX_BLOOM_CLAUSES};
use crate::kernels::{
    COSINE_LANES, WORKGROUP_SIZE, bm25_batch_score, cosine_similarity_64, trigram_bloom_filter,
};

/// Errors returned by `bfind-gpu` batch dispatch helpers.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum DispatchError {
    /// `docs.len()` was not an exact multiple of the per-document stride (16 `Vec4`s for cosine,
    /// 2 `UVec4`s for trigram Bloom).
    MisalignedBuffer {
        buffer: &'static str,
        len: usize,
        stride: usize,
    },
    /// More than [`MAX_BLOOM_CLAUSES`] (8) query clauses were supplied to `trigram_bloom_filter`.
    TooManyClauses {
        got: usize,
        max: u32,
    },
    /// Document count exceeded `u32::MAX` (cannot form a 1D GPU dispatch grid).
    DocumentCountOverflow {
        count: usize,
    },
    /// Output slice was shorter than the number of documents in the batch.
    OutputTooSmall {
        required: usize,
        actual: usize,
    },
    /// Pre-dispatch verification via [`gpu::compute::check_launch`] failed.
    Launch(LaunchError),
    /// Explicit allocator refused an allocation in an `*_in` convenience helper.
    Alloc(AllocFailure),
}

impl From<LaunchError> for DispatchError {
    #[inline]
    fn from(err: LaunchError) -> Self {
        Self::Launch(err)
    }
}

impl From<AllocFailure> for DispatchError {
    #[inline]
    fn from(err: AllocFailure) -> Self {
        Self::Alloc(err)
    }
}

impl fmt::Display for DispatchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MisalignedBuffer { buffer, len, stride } => {
                write!(f, "bfind-gpu: `{buffer}` length {len} is not a multiple of stride {stride}")
            }
            Self::TooManyClauses { got, max } => {
                write!(f, "bfind-gpu: {got} bloom clauses exceed maximum {max}")
            }
            Self::DocumentCountOverflow { count } => {
                write!(f, "bfind-gpu: document count {count} exceeds u32::MAX")
            }
            Self::OutputTooSmall { required, actual } => {
                write!(f, "bfind-gpu: output slice length {actual} < required {required}")
            }
            Self::Launch(err) => write!(f, "bfind-gpu: check_launch failed: {err:?}"),
            Self::Alloc(err) => write!(f, "bfind-gpu: allocation failed: {err:?}"),
        }
    }
}

/// Validates a 1D tail-padded [`Grid::cover`] launch against `entry` using [`check_launch`].
///
/// Note: [`gpu::compute::check_launch`] requires `output_len >= grid.thread_count()` (the
/// workgroup-padded count). Because all `bfind-gpu` kernels guard tail lanes with bounds checks
/// and [`gpu::compute::Out::try_write`], we check `actual_out_len >= doc_count` and pass the
/// padded thread count to `check_launch` so unpadded caller slices work without wasting memory
/// while still proving stage, workgroup dimensions, and `MAX_THREADS`.
fn verify_1d_launch(
    entry: &gpu::EntryDesc,
    doc_count: usize,
    actual_out_len: usize,
) -> Result<(Grid, LaunchProof), DispatchError> {
    if actual_out_len < doc_count {
        return Err(DispatchError::OutputTooSmall { required: doc_count, actual: actual_out_len });
    }
    let Ok(doc_count_u32) = doc_count.narrow::<u32>() else {
        return Err(DispatchError::DocumentCountOverflow { count: doc_count });
    };
    let grid = Grid::cover(doc_count_u32, WORKGROUP_SIZE);
    let Ok(padded_len) = grid.thread_count().narrow::<usize>() else {
        return Err(DispatchError::DocumentCountOverflow { count: doc_count });
    };
    let proof = check_launch(entry, grid, padded_len)?;
    Ok((grid, proof))
}

/// Dispatches [`cosine_similarity_64`] on CPU via [`gpu::cpu::dispatch_compute`], writing `N`
/// cosine scores into `scores[..N]` (where `N = docs.len() / 16`).
///
/// Returns the [`LaunchProof`] produced by [`gpu::compute::check_launch`].
pub fn dispatch_cosine_batch(
    query: &[Vec4; COSINE_LANES],
    docs: &[Vec4],
    scores: &mut [f32],
) -> Result<LaunchProof, DispatchError> {
    if !docs.len().is_multiple_of(COSINE_LANES) {
        return Err(DispatchError::MisalignedBuffer {
            buffer: "docs",
            len: docs.len(),
            stride: COSINE_LANES,
        });
    }
    let doc_count = docs.len() / COSINE_LANES;
    let (grid, proof) = verify_1d_launch(&cosine_similarity_64::ENTRY, doc_count, scores.len())?;
    let raw_out = RawOut::from_slice(&mut scores[..doc_count]);
    dispatch_compute(grid, |t| cosine_similarity_64(t, query, docs, raw_out));
    Ok(proof)
}

/// Explicit-allocator variant of [`dispatch_cosine_batch`] returning a `blaze_own::Vec<f32, A>`.
pub fn dispatch_cosine_batch_in<A: Allocator>(
    query: &[Vec4; COSINE_LANES],
    docs: &[Vec4],
    alloc: A,
) -> Result<Vec<f32, A>, DispatchError> {
    if !docs.len().is_multiple_of(COSINE_LANES) {
        return Err(DispatchError::MisalignedBuffer {
            buffer: "docs",
            len: docs.len(),
            stride: COSINE_LANES,
        });
    }
    let doc_count = docs.len() / COSINE_LANES;
    let mut out = Vec::try_with_capacity_in(doc_count, alloc)?;
    for _ in 0..doc_count {
        out.try_push(0.0).map_err(|r| r.why)?;
    }
    dispatch_cosine_batch(query, docs, out.as_mut_slice())?;
    Ok(out)
}

/// Dispatches [`trigram_bloom_filter`] on CPU via [`gpu::cpu::dispatch_compute`], writing `N`
/// matched-clause bitmasks into `matches[..N]` (where `N = docs.len() / 2` and
/// `clause_count = clauses.len() / 2 <= 8`).
///
/// Bit `c` of `matches[doc_idx]` is `1` iff `docs[2*doc_idx..2*doc_idx+2]` contains all bits of
/// `clauses[2*c..2*c+2]`.
pub fn dispatch_trigram_filter(
    docs: &[UVec4],
    clauses: &[UVec4],
    matches: &mut [u32],
) -> Result<LaunchProof, DispatchError> {
    if !docs.len().is_multiple_of(BLOOM_WORDS_UVEC4) {
        return Err(DispatchError::MisalignedBuffer {
            buffer: "docs",
            len: docs.len(),
            stride: BLOOM_WORDS_UVEC4,
        });
    }
    if !clauses.len().is_multiple_of(BLOOM_WORDS_UVEC4) {
        return Err(DispatchError::MisalignedBuffer {
            buffer: "clauses",
            len: clauses.len(),
            stride: BLOOM_WORDS_UVEC4,
        });
    }
    let clause_count = clauses.len() / BLOOM_WORDS_UVEC4;
    if clause_count > MAX_BLOOM_CLAUSES.widen_to::<usize>() {
        return Err(DispatchError::TooManyClauses { got: clause_count, max: MAX_BLOOM_CLAUSES });
    }
    let doc_count = docs.len() / BLOOM_WORDS_UVEC4;
    let (grid, proof) = verify_1d_launch(&trigram_bloom_filter::ENTRY, doc_count, matches.len())?;

    let Ok(clause_count_u32) = clause_count.narrow::<u32>() else {
        return Err(DispatchError::TooManyClauses { got: clause_count, max: MAX_BLOOM_CLAUSES });
    };
    let Ok(doc_count_u32) = doc_count.narrow::<u32>() else {
        return Err(DispatchError::DocumentCountOverflow { count: doc_count });
    };
    let params = uvec4(clause_count_u32, doc_count_u32, 0, 0);
    let raw_out = RawOut::from_slice(&mut matches[..doc_count]);
    dispatch_compute(grid, |t| trigram_bloom_filter(t, &params, docs, clauses, raw_out));
    Ok(proof)
}

/// Explicit-allocator variant of [`dispatch_trigram_filter`] returning a `blaze_own::Vec<u32, A>`.
pub fn dispatch_trigram_filter_in<A: Allocator>(
    docs: &[UVec4],
    clauses: &[UVec4],
    alloc: A,
) -> Result<Vec<u32, A>, DispatchError> {
    if !docs.len().is_multiple_of(BLOOM_WORDS_UVEC4) {
        return Err(DispatchError::MisalignedBuffer {
            buffer: "docs",
            len: docs.len(),
            stride: BLOOM_WORDS_UVEC4,
        });
    }
    let doc_count = docs.len() / BLOOM_WORDS_UVEC4;
    let mut out = Vec::try_with_capacity_in(doc_count, alloc)?;
    for _ in 0..doc_count {
        out.try_push(0).map_err(|r| r.why)?;
    }
    dispatch_trigram_filter(docs, clauses, out.as_mut_slice())?;
    Ok(out)
}

/// Dispatches [`bm25_batch_score`] on CPU via [`gpu::cpu::dispatch_compute`], writing `N`
/// combined Okapi BM25F scores into `scores[..N]` (where `N = doc_stats.len()`).
pub fn dispatch_bm25_batch(
    params: &Vec4,
    doc_stats: &[Vec4],
    scores: &mut [f32],
) -> Result<LaunchProof, DispatchError> {
    let doc_count = doc_stats.len();
    let (grid, proof) = verify_1d_launch(&bm25_batch_score::ENTRY, doc_count, scores.len())?;
    let raw_out = RawOut::from_slice(&mut scores[..doc_count]);
    dispatch_compute(grid, |t| bm25_batch_score(t, params, doc_stats, raw_out));
    Ok(proof)
}

/// Explicit-allocator variant of [`dispatch_bm25_batch`] returning a `blaze_own::Vec<f32, A>`.
pub fn dispatch_bm25_batch_in<A: Allocator>(
    params: &Vec4,
    doc_stats: &[Vec4],
    alloc: A,
) -> Result<Vec<f32, A>, DispatchError> {
    let doc_count = doc_stats.len();
    let mut out = Vec::try_with_capacity_in(doc_count, alloc)?;
    for _ in 0..doc_count {
        out.try_push(0.0).map_err(|r| r.why)?;
    }
    dispatch_bm25_batch(params, doc_stats, out.as_mut_slice())?;
    Ok(out)
}
