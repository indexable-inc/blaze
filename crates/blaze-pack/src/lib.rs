//! `blaze-pack`: content-addressed source pack records (`BLZFPK05`), zero-copy [`PackView`],
//! [`pack::Builder`], canonical tree listing rules ([`tree`]), [`Blake3`], and lock-to-source
//! [`plan`] (`SourceId`, `Plan`, `Unit`, `Skip`).
//!
//! Extracted from `blaze-fetch` so readers (`blaze-toolchain`, `blaze-unit-graph`,
//! `blaze-scope`) depend only on the `#![no_std]` pack format and `blaze-zstd`, never on HTTP,
//! gzip/tar/bzip2 unpackers, attestation, or network fetch state machines.

#![no_std]
#![forbid(unsafe_code)]
#![deny(blaze::std_use)]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]

pub mod blake3;
mod casefold;
pub mod cut;
pub mod pack;
pub mod plan;
pub mod tree;

pub use crate::{
    blake3::Blake3,
    cut::Cut,
    pack::{Codec, File, FileBytes, FileEntry, Mode, PackRefused, PackView},
    plan::{Plan, PlanRefused, PlannedWithRegistries, Skip, SourceId, Unit},
};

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
pub(crate) fn must_some<T>(value: Option<T>, msg: &str) -> T {
    match value {
        Some(value) => value,
        None => panic!("{msg}"),
    }
}
