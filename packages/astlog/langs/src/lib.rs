//! The tree-sitter grammars astlog parses (Rust, TOML and Python) and a profile of each: which
//! nodes are atomic, commutative or comments, and which file names and extensions each takes.
//! `core` only; the grammars are tree-sitter's.

#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![deny(blaze::std_use)]

mod lang;
mod profiles;
mod types;

pub use lang::{Lang, detect, detect_from_extension};
pub use types::Profile;

#[cfg(test)]
mod tests;
