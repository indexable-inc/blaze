//! Deterministic `#![no_std]` CPU compute dispatch helpers backed by [`gpu::cpu::dispatch_compute`]
//! and [`gpu::compute::check_launch_entry_covered`].
//!
//! Each helper validates input shapes, verifies the dispatch [`Grid`] against the kernel's
//! [`gpu::EntryDesc`] via [`gpu::compute::check_launch_entry_covered`], and executes the exact `#[gpu::kernel]`
//! function across all workgroups on CPU with zero `unsafe`.

use core::fmt;

use blaze_int::Int;
use blaze_own::cap::Vec;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard};
use gpu::compute::{Grid, LaunchError, LaunchProof, check_launch_entry_covered};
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
    /// Pre-dispatch verification via [`gpu::compute::check_launch_entry_covered`] failed.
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
            Self::Launch(err) => write!(f, "bfind-gpu: check_launch_entry_covered failed: {err:?}"),
            Self::Alloc(err) => write!(f, "bfind-gpu: allocation failed: {err:?}"),
        }
    }
}

fn batch_count(buffer: &'static str, len: usize, stride: usize) -> Result<usize, DispatchError> {
    if stride == 0 || len % stride != 0 {
        return Err(DispatchError::MisalignedBuffer { buffer, len, stride });
    }
    Ok(len / stride)
}

fn clause_count(clauses: &[UVec4]) -> Result<u32, DispatchError> {
    let got = batch_count("clauses", clauses.len(), BLOOM_WORDS_UVEC4)?;
    match got.narrow::<u32>() {
        Ok(n) if n <= MAX_BLOOM_CLAUSES => Ok(n),
        Ok(_) | Err(_) => Err(DispatchError::TooManyClauses { got, max: MAX_BLOOM_CLAUSES }),
    }
}

/// Validate the logical output length. Tail threads never need storage.
fn verify_1d_launch(
    entry: &gpu::EntryDesc,
    count: usize,
    output_len: usize,
) -> Result<(LaunchProof, u32), DispatchError> {
    if output_len < count {
        return Err(DispatchError::OutputTooSmall { required: count, actual: output_len });
    }
    // Retain the original usize in the public overflow diagnostic.
    let Ok(n) = count.narrow::<u32>() else {
        return Err(DispatchError::DocumentCountOverflow { count });
    };
    let proof = check_launch_entry_covered(entry, Grid::cover(n, WORKGROUP_SIZE), count, output_len)?;
    Ok((proof, n))
}

/// Check the grid before reserving or initializing a potentially oversized output.
fn batch_output<'a, T: Copy>(
    entry: &gpu::EntryDesc,
    count: usize,
    zero: T,
    storage: Alloc<'a>,
) -> Result<LinearGuard<Vec<T>, impl FnOnce(Vec<T>) + use<'a, T>>, DispatchError> {
    verify_1d_launch(entry, count, count)?;
    let out = with alloc = storage { Vec::try_from_elem(zero, count)? };
    Ok(LinearGuard::new(out, move |v| v.drop_with(storage)))
}

/// Dispatches [`cosine_similarity_64`] on CPU via [`gpu::cpu::dispatch_compute`], writing `N`
/// cosine scores into `scores[..N]` (where `N = docs.len() / 16`).
pub fn dispatch_cosine_batch(
    query: &[Vec4; COSINE_LANES],
    docs: &[Vec4],
    scores: &mut [f32],
) -> Result<LaunchProof, DispatchError> {
    let count = batch_count("docs", docs.len(), COSINE_LANES)?;
    let (proof, _) = verify_1d_launch(&cosine_similarity_64::ENTRY, count, scores.len())?;
    let raw_out = RawOut::from_slice(scores);
    dispatch_compute(proof.grid(), |t| cosine_similarity_64(t, query, docs, raw_out))?;
    Ok(proof)
}

/// [`dispatch_cosine_batch`] with output storage guarded by its allocation grant.
pub fn dispatch_cosine_batch_in<'a>(
    query: &[Vec4; COSINE_LANES],
    docs: &[Vec4],
    alloc: Alloc<'a>,
) -> Result<LinearGuard<Vec<f32>, impl FnOnce(Vec<f32>) + use<'a>>, DispatchError> {
    let count = batch_count("docs", docs.len(), COSINE_LANES)?;
    let mut out = batch_output(&cosine_similarity_64::ENTRY, count, 0.0, alloc)?;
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
    let count = batch_count("docs", docs.len(), BLOOM_WORDS_UVEC4)?;
    let clauses_len = clause_count(clauses)?;
    let (proof, n) = verify_1d_launch(&trigram_bloom_filter::ENTRY, count, matches.len())?;
    let params = uvec4(clauses_len, n, 0, 0);
    let raw_out = RawOut::from_slice(matches);
    dispatch_compute(proof.grid(), |t| trigram_bloom_filter(t, &params, docs, clauses, raw_out))?;
    Ok(proof)
}

/// [`dispatch_trigram_filter`] with output storage guarded by its allocation grant.
pub fn dispatch_trigram_filter_in<'a>(
    docs: &[UVec4],
    clauses: &[UVec4],
    alloc: Alloc<'a>,
) -> Result<LinearGuard<Vec<u32>, impl FnOnce(Vec<u32>) + use<'a>>, DispatchError> {
    let count = batch_count("docs", docs.len(), BLOOM_WORDS_UVEC4)?;
    clause_count(clauses)?;
    let mut out = batch_output(&trigram_bloom_filter::ENTRY, count, 0, alloc)?;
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
    let (proof, _) = verify_1d_launch(&bm25_batch_score::ENTRY, doc_stats.len(), scores.len())?;
    let raw_out = RawOut::from_slice(scores);
    dispatch_compute(proof.grid(), |t| bm25_batch_score(t, params, doc_stats, raw_out))?;
    Ok(proof)
}

/// [`dispatch_bm25_batch`] with output storage guarded by its allocation grant.
pub fn dispatch_bm25_batch_in<'a>(
    params: &Vec4,
    doc_stats: &[Vec4],
    alloc: Alloc<'a>,
) -> Result<LinearGuard<Vec<f32>, impl FnOnce(Vec<f32>) + use<'a>>, DispatchError> {
    let mut out = batch_output(&bm25_batch_score::ENTRY, doc_stats.len(), 0.0, alloc)?;
    dispatch_bm25_batch(params, doc_stats, out.as_mut_slice())?;
    Ok(out)
}
