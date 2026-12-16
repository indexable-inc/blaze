//! Shared runtime for core Blaze and sibling binaries. The host boundary in [`entry`]
//! normalizes direct and forwarded arguments, invokes the common CLI parser, and
//! carries each tool's own error type. [`sibling`] plans binary lookup without IO.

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

#[cfg(feature = "auth")]
pub mod auth;
pub mod entry;
pub mod env_files;
pub mod home;
#[cfg(feature = "monitor")]
pub mod monitor;
#[cfg(feature = "pkg-index")]
pub mod pkg_index;

/// The release stamped for the CLI and its sibling tools.
pub const BLAZE_VERSION: &str = match option_env!("BLAZE_RELEASE") {
    Some(version) => version,
    None => include_str!("../../blaze-cli/RELEASE"),
};
