//! Structural ownership AIR emitted from checked bodies.

#![forbid(unsafe_code)]

pub mod emit;
pub mod facts;
pub mod identity;

pub use crate::region_facts::{RegionFacts, RegionsUnread, SigRegions, UnreadWhy};
pub use crate::regions::Region;
pub use emit::{BorrowAirError, BorrowAirOutcome, EmittedBorrowAir, check_with_borrow_air, emit_structural_air};
pub use facts::*;
pub use identity::{Identity, Role};
