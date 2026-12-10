//! Leaf record types, instruction encodings, unwind/EH tables, and data records for blaze
//! (docs/plan/design/run.md, "End state").
//!
//! The unified code record format (`bzcode10`: `Emitted`, `Sealed`, `RecordView`, `seal`,
//! `encode`, `read`, `place`) lives in `blaze-tier::record`.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![forbid(unsafe_code)]

pub mod a64;
pub mod datum;
pub mod eh;
pub mod image;
pub mod place;
pub mod record;
pub mod tls;
pub mod trap;
pub mod unwind;

pub use record::{CodeId, InstanceKey, Read};

#[cfg(test)]
mod datum_tests;
#[cfg(test)]
mod eh_tests;
