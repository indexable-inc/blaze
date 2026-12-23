//! `blaze-bstd-convert`: sans-IO Rust-to-Blaze converter and explicit state-machine compiler.
//!
//! - [`catalog`]: mappings from Rust `std`, `alloc`, and common third-party crates onto Blaze packages,
//!   `blaze-*`, and `core`, plus IO/effect classification.
//! - [`analyze`]: pure sans-IO workspace & Rust 2024 AST analyzer (`syntax` + `blaze-toml`),
//!   computing external dependency tiers, intra-crate transitive effect closures, implicit-state /
//!   mixed-IO struct candidates, and custom proc-macro `comptime` reflection candidates.
//! - [`questions`]: grouped, deterministic decision engine (`Question` + JSON-roundtrippable
//!   `Decisions`) so ambiguous choices are answered explicitly instead of silently guessed.
//! - [`sm_compiler`]: compiler pass lowering imperative/blocking/async Rust functions into
//!   explicit `#![blaze::sans_io]` state machines (`Effect`/`Event`/`Step`/`State`/`Machine::step`)
//!   with exact backward dataflow liveness analysis, plus thin `runtime` drivers, simulation test
//!   skeletons, mixed-IO struct splitting, and custom proc-macro `comptime` reflection scaffolds.
//! - [`rewrite`]: lossless `Cargo.toml` rewriter (`blaze-toml`) and span-checked Rust AST rewriter.
//! - [`report`]: Markdown and strict RFC 8259 JSON reports (`blaze-json`).

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]
#![feature(register_tool)]
#![register_tool(blaze)]


extern crate alloc;
/// Keep driver reads, byte offsets and token counts within the syntax library's u32 range.
pub const MAX_SOURCE_BYTES: usize = 64 << 20;
// Bound speculative reservations in elements. Larger inputs grow as we process them.
const MAX_INITIAL_CAPACITY: usize = 1024;

fn source_fits(src: &str) -> bool {
    src.len() <= MAX_SOURCE_BYTES
}

/// First lexical or delimiter issue (byte offset and diagnostic) before parsing a file.
/// Bound token trees too, which the parser handles iteratively outside its recursion
/// budget. The parser distinguishes generic arguments from comparison operators.
pub fn rust_source_issue(src: &str) -> Option<(usize, alloc::string::String)> {
    use syntax::SyntaxKind::{L_BRACK, L_CURLY, L_PAREN, R_BRACK, R_CURLY, R_PAREN};

    const MAX_NESTING: usize = 256;
    if !source_fits(src) {
        return Some((0, "Rust source exceeds 64 MiB".into()));
    }
    let lex = syntax::LexedStr::new(syntax::Edition::CURRENT, src);
    if let Some((index, detail)) = lex.errors().next() {
        return Some((lex.text_start(index), detail.into()));
    }
    let mut stack = alloc::vec::Vec::new();
    for index in 0..lex.len() {
        let kind = lex.kind(index);
        if kind.is_l_delimiter() {
            if stack.len() == MAX_NESTING {
                return Some((lex.text_start(index), "Rust delimiter nesting exceeds 256".into()));
            }
            stack.push(index);
        } else if kind.is_r_delimiter() {
            let Some(open) = stack.pop() else {
                return Some((lex.text_start(index), "unexpected closing delimiter".into()));
            };
            if !matches!((lex.kind(open), kind), (L_BRACK, R_BRACK) | (L_CURLY, R_CURLY) | (L_PAREN, R_PAREN)) {
                return Some((lex.text_start(index), "mismatched closing delimiter".into()));
            }
        }
    }
    stack.pop().map(|open| (lex.text_start(open), "unclosed delimiter".into()))
}

pub mod analyze;
pub mod catalog;
pub mod questions;
pub mod report;
pub mod rewrite;
pub mod sm_compiler;

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_refusals;

pub use analyze::{WorkspaceAnalysis, WorkspaceSnapshot, analyze_workspace};
pub use questions::{Decisions, Question, build_questions};
pub use rewrite::{ConversionResult, RefusedLift, convert_workspace};
pub use sm_compiler::{
    CompiledStateMachine, LivenessInfo, SmAllocMode, SmCfg, SmRefusal, SmRefusalKind, compile_file_functions,
    compile_file_functions_opts, compile_fn, compile_struct_sm, generate_c_interop_scaffold,
    generate_comptime_scaffold,
};

/// Typed error returned by `blaze-bstd-convert` serialization and CLI operations (`errors-name-the-thing`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConvertError {
    /// Failed to serialize a JSON document (`blaze-json`).
    JsonWrite { detail: alloc::string::String },
    /// Failed to parse a JSON decisions document (`blaze-json`).
    JsonParse { detail: alloc::string::String },
    /// A field in `decisions.json` violated the expected schema.
    InvalidDecisionsField { field: alloc::string::String, expected: &'static str },
    /// Filesystem or CLI usage error in the thin binary driver.
    Cli { context: alloc::string::String, detail: alloc::string::String },
}

impl core::fmt::Display for ConvertError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::JsonWrite { detail } => write!(f, "json write failed: {detail}"),
            Self::JsonParse { detail } => write!(f, "json parse failed: {detail}"),
            Self::InvalidDecisionsField { field, expected } => {
                write!(f, "decisions field `{field}` must be {expected}")
            }
            Self::Cli { context, detail } => write!(f, "{context}: {detail}"),
        }
    }
}

impl core::error::Error for ConvertError {}
