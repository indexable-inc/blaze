//! LLM-first composable query language over Rust workspaces (`blaze query`).
//!
//! Pure `#![no_std]`, zero-`unsafe`, `#![blaze::sans_io]` core over explicit `blaze-own`
//! allocators and `blaze-lex` exact Rust tokenization (zero regex, comment- and string-safe):
//!
//! - [`parser`]: recursive-descent AST & parser for set expressions (`|`, `&`, `-`, `(...)`)
//!   over package graph atoms (`pkg`, `deps`, `rdeps`, `changed`), syntax/API atoms (`sigs`,
//!   `fields`, `item`, `callers`), and test determinism classification (`tests`).
//! - [`index`]: workspace `Cargo.toml` graph builder, glob matcher, single-pass `blaze-lex`
//!   syntax indexer, scoped caller scanner, and test determinism classifier (`Pure`, `DetSim`,
//!   `NonDet` with exact host-IO reason).
//! - [`eval`]: query evaluator supporting same-kind set algebra, cross-kind package scoping
//!   (e.g. `sigs(Dir) & pkg(blaze-std)` or `tests(nondet) & deps(pkg(blaze-cli))`), and compact
//!   text, deterministic JSON, and one-name-per-line formatters.

#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]

#[cfg(test)]
extern crate std;

pub mod eval;
pub mod index;
pub mod parser;
mod search;

#[cfg(test)]
mod tests;

pub use eval::{
    EvalContext, EvalError, QueryResult, evaluate, evaluate_with_stats, format_json_into,
    format_names_into, format_text_into,
};
pub use index::{
    CallerHit, FieldHit, ItemHit, PkgHit, SigHit, SourceFile, TestHit, TestKind, WorkspaceGraph,
    WorkspacePkg, glob_match, parse_cargo_toml_pkg, parse_workspace_excludes,
    parse_workspace_members,
};
pub use parser::{QueryError, QueryExpr, TestFilter, parse_query};
pub use search::{FmQueryStats, SubstringHit, SymbolSearchHit, search_substrings, search_symbols};
