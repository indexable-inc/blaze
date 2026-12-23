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

#[inline]
fn u32_to_f32(n: u32) -> f32 {
    let [a, b, c, d] = n.to_le_bytes();
    f32::from(u16::from_le_bytes([c, d])) * 65_536.0 + f32::from(u16::from_le_bytes([a, b]))
}

#[inline]
fn u64_to_f32(n: u64) -> f32 {
    if let Ok(small) = u32::try_from(n) {
        return u32_to_f32(small);
    }
    // Keep 32 significant bits and fold any discarded ones into the low bit.
    // This preserves ties when the addition rounds to 24 significant bits.
    let shift = 32 - n.leading_zeros();
    let sticky = u32::from(n & ((1_u64 << shift) - 1) != 0);
    let high = u32::try_from(n >> shift).unwrap_or(u32::MAX);
    u32_to_f32(high | sticky) * f32::from_bits((127 + shift) << 23)
}

#[inline]
fn usize_to_f32(n: usize) -> f32 {
    u64_to_f32(u64::try_from(n).unwrap_or(u64::MAX))
}

/// Truncate a measurement to whole units, saturating at the u64 bounds.
/// Negative values and NaN yield zero.
#[inline]
pub fn whole_units(value: f64) -> u64 {
    if value.is_nan() || value < 1.0 {
        return 0;
    }
    // Positive normal values have a 53-bit significand and exponent bias 1023.
    let bits = value.to_bits();
    let exponent = (bits >> 52) - 1023;
    if exponent >= 64 {
        return u64::MAX;
    }
    let significand = (bits & ((1_u64 << 52) - 1)) | (1_u64 << 52);
    (significand << 11) >> (63 - exponent)
}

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
