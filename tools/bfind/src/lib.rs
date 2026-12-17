//! `bfind` — Google-style unified filesystem & content search core.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, zero third-party deps,
//! explicit allocators (`blaze_own::Alloc`).
//!
//! - [`query`]: Google-style query parser (free text, `a|b` OR groups, `"exact phrases"`,
//!   `-exclusions`, `ext:`, `in:`/`path:`, `type:`, `depth:`).
//! - [`tokenize`]: Identifier-aware tokenizer (camelCase, snake_case, kebab-case, path segments)
//!   with strict boundary classification (`ExactName` > `ExactToken` > `PrefixToken` > `Substring`).
//! - [`simd_scan`]: NEON/SSE2 16-lane SIMD content prefilter (`blaze_memchr`) using rarest-byte
//!   anchoring, NUL binary detection, multi-term line proximity, and snippet extraction.
//! - [`ignore`]: O(1) noise-dir pruning, file classification, project-root detection, and
//!   hierarchical `.gitignore` matching over `blaze_glob`.
//! - [`rank`]: Corpus-wide BM25F + shallow-directory/project priors + proximity + recency +
//!   anti-spam stem folding + project diversity (MMR) with 100% deterministic ordering.
//! - [`format`]: Pretty human/agent view, `blaze-tab`, `blaze-json`, `paths`, and untruncated
//!   overflow spill-file renderer.
//! - [`cli_spec`]: Pure `#![no_std]` declarative CLI parser and help text.

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate std;

pub mod cli_spec;
pub mod expr_bridge;
pub mod format;
pub mod gpu_search;
pub mod ignore;
pub mod index;
pub mod query;
pub mod rank;
pub mod signals;
pub mod simd_scan;
pub mod tokenize;

/// Round a byte or item count up to whole groups without overflowing.
/// Empty input needs no groups. For nonempty input a zero group size
/// cannot cover the input with any finite count, so saturate at `usize::MAX`.
pub const fn ceil_div(value: usize, divisor: usize) -> usize {
    if value == 0 {
        0
    } else if divisor == 0 {
        usize::MAX
    } else {
        1 + (value - 1) / divisor
    }
}

#[cfg(test)]
mod tests;
