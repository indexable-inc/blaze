//! `bfind-expr` — SOTA expressive dual-mode query language & AST for BOTH humans and LLMs.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, zero third-party
//! dependencies, explicit `SharedAlloc`, functional iterator style with zero manual indexed
//! slice loops.
//!
//! - [`ast`]: Unified [`QueryExpr`] AST, [`FieldKind`], [`FileKind`], [`BoostWeights`],
//!   [`QueryHints`], [`ParsedQuery`], and SIMD anchor helpers.
//! - [`range`]: Typed numeric and relative-time ranges ([`RangeFilter`], [`NumRange`], [`TimeRange`]).
//! - [`parser`]: Human + power-user recursive-descent parser ([`parse_query_str`]) with full
//!   precedence, proximity (`"a b"~5`, `NEAR/5`), fuzzy (`~term`, `term~2`), regex (`/pat/i`),
//!   boost (`story^3`), field prefixes, range units, and bounded recursion ([`MAX_PARSE_DEPTH`]).
//! - [`schema`]: LLM-first strict `blaze-tab` ([`parse_query_tab`]) and `blaze-json`
//!   ([`parse_query_json`]) decoders producing the exact same [`QueryExpr`] + [`QueryHints`].
//! - [`explain`]: Compact deterministic AST explanation ([`explain_ast`], [`write_explain_ast`]).
//! - [`eval`]: Sans-IO boolean evaluator ([`eval_bool_expr`], [`LeafPred`]) and bounded
//!   DNF/positive-term/trigram prefilter extractor ([`extract_positive_terms`]).

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

pub mod ast;
pub mod error;
pub mod eval;
pub mod explain;
mod guarded;
pub mod parser;
pub mod range;
pub mod schema;

#[cfg(test)]
mod tests;

pub use ast::{
    BoostWeights, DEFAULT_FUZZY_DIST, DEFAULT_NEAR_SLOP, FieldKind, FileKind, ParsedQuery,
    QueryBranch, QueryExpr, QueryHints, byte_rarity, fold_ascii, pick_rarest_byte_index,
    to_ascii_lowercase_in,
};
pub use blaze_search::engine::DEFAULT_RRF_K;
pub use error::{ParseError, SchemaError, TabSyntaxError};
pub use eval::{
    LeafPred, MAX_DNF_CLAUSES, PositiveLiteral, PositiveTerms, ValidatedExpr, eval_bool_expr,
    extract_positive_terms,
};
pub use explain::{explain_ast, write_explain_ast};
pub use guarded::GuardedVec;
pub use parser::{MAX_EXPR_NODES, MAX_PARSE_DEPTH, MAX_QUERY_BYTES, MAX_QUERY_TOKENS, parse_query_str};
pub use range::{
    NumRange, RangeFilter, TimeRange, parse_depth_range, parse_dimension_range,
    parse_duration_range, parse_mtime_range, parse_pages_range, parse_resolution_atom,
    parse_resolution_range, parse_seconds_atom, parse_size_bytes, parse_size_range,
};
pub use schema::{parse_query_json, parse_query_tab, parse_query_value, parse_query_value_in};
