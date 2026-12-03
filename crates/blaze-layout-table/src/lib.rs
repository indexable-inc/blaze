//! Layout-polymorphic storage (`PolyTable<'a, L>`) and PGO-driven physical layout selection.
//!
//! One algorithm written against [`PolyTable<'_, L>`] runs unchanged across physical memory
//! layouts — [`Aos`], [`Soa`], [`AoSoA`], [`Swizzled2D`], and [`AneNchw64`] — backed by an
//! explicit [`blaze_own::Alloc<'a>`] with `#![no_std]`, `#![forbid(unsafe_code)]`, and
//! `#![blaze::sans_io]`.
//!
//! - [`layout`]: compile-time [`FieldDesc`] and [`TableSchema`], the [`PhysicalLayout`] trait,
//!   [`LayoutKind`], and the four core zero-sized concrete layout types.
//! - [`ane`]: Apple Neural Engine (ANE) native 4D `NCHW` (`[1, C, 1, S]`) 64-byte channel-aligned
//!   layout ([`AneNchw64`], [`ANE_ROW_ALIGN`]) for zero-copy `IOSurface` sharing.
//! - [`table`]: [`PolyTable<'a, L>`], typed/byte field accessors, [`TableFull`], and lossless
//!   O(N) layout migration via [`PolyTable::convert_layout`].
//! - [`select`]: quantitative cache-line cost model ([`AccessProfile`], [`LayoutRecommendation`],
//!   [`select_optimal_layout`]) that picks the provably cheapest physical layout for a workload.

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

pub mod ane;
pub mod layout;
pub mod select;
pub mod table;

#[cfg(test)]
mod tests;

pub use ane::{ANE_ROW_ALIGN, AneNchw64, align_up_64};
pub use layout::{AoSoA, Aos, FieldDesc, LayoutKind, PhysicalLayout, Soa, Swizzled2D, TableSchema};
pub use select::{AccessProfile, LayoutRecommendation, select_optimal_layout};
pub use table::{PolyTable, TableFull};
