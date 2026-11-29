//! [`Utf8Path`] and [`Utf8PathBuf`]: a std `Path` and `PathBuf` known to be UTF-8, for the test
//! tooling alone (test-utils' `project_root` and `target_dir`, a dev-dependency; no shipped binary
//! reaches this crate). It is a view of std's path by design, so it stays on std until its one
//! caller names std's `PathBuf` itself and the crate is deleted.

// `#![blaze::trust]` below names blaze's tool; inert under rustc.
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::trust(
    unsafe,
    reason = "`&Path` viewed as `&Utf8Path`, `#[repr(transparent)]` over it, so they share layout and pointer metadata; a UTF-8 path's text lent as `&str` unchecked (`utf8`)"
)]

mod utf8;

pub use utf8::{Utf8Component, Utf8Components, Utf8Path, Utf8PathBuf};
