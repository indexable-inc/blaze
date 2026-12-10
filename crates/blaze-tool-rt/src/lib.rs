//! Shared `#![no_std]`, `#![forbid(unsafe_code)]` support primitives for lean core `blaze`
//! and its `git`-style sibling tool binaries (`blaze-prove`, `blaze-repl`, `blaze-mcp`,
//! `blaze-codemod`, `blaze-deploy`).
//!
//! One canonical home (Rule 30, zero copy-paste duplication):
//! - [`guarded`]: lifetime-covariant RAII guards and formatting helpers over `blaze_own::cap::*`
//! - [`checkout`]: checkout directory argument normalization (`Checkout::Here` / `Checkout::Under`)
//! - [`cli_util`]: edge environment variable readers, usage-text formatting, `--color` parser
//! - [`sibling`]: pure sans-IO sibling tool descriptor, candidate path resolver, `MissingTool`
//!   error, `FixBox` renderer, and argv normalizers

#![no_std]
#![forbid(unsafe_code)]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![deny(blaze::std_use)]

#[cfg(test)]
extern crate std;

pub mod checkout;
pub mod cli_util;
pub mod guarded;
pub mod sibling;
