//! Generic, multi-signal, cross-script search engine (`blaze-search`, re-exported as
//! `bstd::search::engine`).
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, explicit-allocator,
//! zero third-party dependencies.
//!
//! # Architecture
//!
//! - [`normalize`]: lossless cross-script Unicode folding (NFD diacritic stripping via
//!   `blaze-unicode`, Latin/European ligatures, Greek/Cyrillic lowercasing, Japanese
//!   Katakana -> Hiragana folding, Traditional -> Simplified Hanzi folding, CamelCase /
//!   snake_case / kebab-case / path splitting, CJK character bigrams, and [`ScriptKind`]).
//! - [`model`]: generic entity, field, graph edge, and behavioral event types (`DocId`,
//!   `DocKind`, `FieldKind`, `DocInput`, `Edge`, `SignalEvent`) decoupled from filesystems.
//! - [`graph`]: sparse directed [`EntityGraph`] with bounded co-change group ingestion,
//!   deterministic PageRank, and seed-biased Personalized PageRank.
//! - [`signals`]: [`SignalLedger`] computing exponential-decay frecency, log-bounded dwell
//!   time, order-independent Navboost query-doc voting, and BLAKE3-checksummed `BSG1` binary
//!   persistence.
//! - [`engine`]: multi-signal [`SearchEngine`] fusing BM25F, multi-branch cross-language
//!   Reciprocal Rank Fusion (RRF), graph authority, frecency, Navboost votes, recency, and
//!   optional external/dense scores, with transparent [`ScoreBreakdown`], facets, and
//!   LLM-first [`blaze_data::Value`], [`blaze_tab`], JSON, and `--explain` renderers.

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

pub mod engine;
pub mod graph;
pub mod model;
pub mod normalize;
pub mod signals;

/// Both halves and the power-of-two scale are exact. Only the sum rounds.
#[inline]
#[blaze::pure]
fn u64_to_f64(value: u64) -> f64 {
    let [a, b, c, d, e, f, g, h] = value.to_le_bytes();
    let low = u32::from_le_bytes([a, b, c, d]);
    let high = u32::from_le_bytes([e, f, g, h]);
    f64::from(high) * 4_294_967_296.0 + f64::from(low)
}

/// Keep scores within the finite f32 range while preserving NaN.
#[inline]
#[blaze::pure]
fn narrow(value: f64) -> f32 {
    f64_to_f32(value.clamp(f64::from(f32::MIN), f64::from(f32::MAX)))
}

/// Round the significand to nearest, ties to even, including subnormals.
#[inline]
#[blaze::pure]
fn f64_to_f32(value: f64) -> f32 {
    let bits = value.to_bits();
    let high = u32::try_from(bits >> 32).unwrap_or(u32::MAX);
    let sign = high & 0x8000_0000;
    let exp = (high >> 20) & 0x7ff;
    if value.is_nan() {
        return f32::NAN;
    }
    // 1023 - 150 is half the smallest f32 subnormal. 1023 + 128 overflows.
    if exp < 873 {
        return f32::from_bits(sign);
    }
    if exp >= 1151 {
        return f32::from_bits(sign | 0x7f80_0000);
    }
    let mantissa = (bits & 0x000f_ffff_ffff_ffff) | (1 << 52);
    // exp is in 873..=1150, so shift is 29..=53. Adding the rounding
    // bias to the 53-bit mantissa needs at most 54 bits.
    let shift = 29u32.strict_add(897u32.saturating_sub(exp));
    let half = 1u64.strict_shl(shift.strict_sub(1));
    let odd = (mantissa.strict_shr(shift)) & 1;
    let rounded = mantissa.strict_add(half.strict_sub(1)).strict_add(odd).strict_shr(shift);
    let base = exp.saturating_sub(897) << 23;
    f32::from_bits(sign | (base.strict_add(u32::try_from(rounded).unwrap_or(0))))
}

#[cfg(test)]
mod tests;

pub use engine::{
    FacetCount, IndexError, QueryBranch, ScoreBreakdown, SearchEngine, SearchFacets, SearchHit,
    SearchQuery, SearchResponse, SignalWeights,
};
pub use graph::{EntityGraph, MAX_COCHANGE_GROUP, authority_boost};
pub use model::{
    ActorKind, DocId, DocInput, DocKind, Edge, EdgeKind, EventKind, FieldKind, FieldSlice,
    SignalEvent,
};
pub use normalize::{ScriptKind, dominant_script, fold_text_in, for_each_token};
pub use signals::{
    BSG1_MAGIC, BSG1_VERSION, DEFAULT_FRECENCY_HALF_LIFE_MS, DEFAULT_NAVBOOST_HALF_LIFE_MS,
    LedgerError, SignalLedger, decay_factor, query_signature,
};
