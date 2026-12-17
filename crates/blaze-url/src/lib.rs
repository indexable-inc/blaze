//! Addresses as checked types (docs/plan/design/std.md, "Names are typed, and authority is
//! stored"), in one home: [`HostPort`] (a host and a port) in [`host`], and [`Scheme`],
//! [`Origin`] and [`Url`] in [`url`]. Each is checked as it is made; the host and port's check
//! is a `const fn`, so bstd's `host!` checks a literal as its crate compiles.
//!
//! bstd re-exports these unchanged (`bstd::net::HostPort`, `bstd::url`); blaze-http's client,
//! which bstd depends on, parses its URLs with them, so there is one URL rule in the tree.

#![no_std]
// `#[blaze::pure]` and the other markers name blaze's tool; inert under rustc.
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
// Not yet `blaze::std_use` or `blaze::implicit_allocator`: `Scheme`, `Url` and `UrlError` hold
// global-heap text (`alloc::sync::Arc<str>`, `alloc::string::String`) of up to 64 KiB, made
// by constructors that take no allocator, which bstd and blaze-http call; they move as one port
// with those callers (wave-1124-sansio, W1 group a's report). `HostPort` and its error hold
// their text inline (`FixedString`).
#![deny(blaze::sans_io_core, blaze::process_static)]
#![forbid(unsafe_code)]

// The global heap, until that port: every use says `// alloc:` beside it.
#[cfg(not(mblaze))]
extern crate alloc;

pub mod host;
// Stage 1 needs only the host grammar for manifest validation. Its bootstrap
// library has neither shared URL text (Arc<str>) nor socket address types.
#[cfg(not(mblaze))]
pub mod url;

#[cfg(test)]
mod tests;

pub use host::{HOST_MOST, HostPort, HostPortError, HostPortWhy};
#[cfg(not(mblaze))]
pub use url::{Origin, Scheme, Url, UrlError, UrlWhy};
