//! blaze's own tar, in place of the `tar` crate: a reader of the archives crates.io's `.crate`
//! files are (ustar and GNU headers, pax `path`/`linkpath`/`size`, GNU `L`/`K` long names) that
//! refuses whatever would escape its destination, and a deterministic writer. `no_std`, no IO:
//! bytes in, events out ([`Reader`]); entries in, bytes out ([`Writer`]).
//!
//! The reader checks the format and the paths, including ASCII case aliases of symlinks.
//! Hard links require exact names. Callers must check destination-specific aliases
//! (including Unicode folding and normalization) before writing files. A
//! `.crate` file is a gzip member: `blaze_deflate::GzipDecoder` feeds this reader.

#![no_std]
#![cfg_attr(test, feature(allocator_api))]
// `#![blaze::sans_io]` names blaze's tool; inert under rustc.
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate alloc;

mod error;
mod path;
mod plant;
mod read;
mod write;

#[cfg(test)]
mod tests;

pub use error::{Error, Field, Name, PathWhy, Why};
pub use plant::TarPlant;
pub use read::{Entry, Event, Kind, Limits, Links, PlantedReader, Reader, Step};
pub use write::{Make, PlantedWriter, WriteError, WriteWhy, Writer};

#[cfg(test)]
#[track_caller]
pub(crate) fn must_ok<T, E: core::fmt::Debug>(result: Result<T, E>, msg: &str) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("{msg}: {error:?}"),
    }
}

#[cfg(test)]
#[track_caller]
pub(crate) fn must_err<T: core::fmt::Debug, E>(result: Result<T, E>, msg: &str) -> E {
    match result {
        Err(error) => error,
        Ok(value) => panic!("{msg}: unexpected success {value:?}"),
    }
}

#[cfg(test)]
#[track_caller]
pub(crate) fn must_some<T>(value: Option<T>, msg: &str) -> T {
    match value {
        Some(value) => value,
        None => panic!("{msg}"),
    }
}
