//! The drive's names, keys, records and task types on the new item layer
//! (docs/plan/design/drive.md), which the engine (crates/blaze-engine, blaze-cli engine_*.rs)
//! builds on. The request machine that once stepped them (request.rs and its simulation) is
//! gone: `check`, `run` and `test` start from the engine. Nothing here touches the system, keeps
//! a clock or picks an allocator: each is passed in (rule 75).
//!
//! | module | what |
//! |---|---|
//! | [`key`] | names, sources, keys |
//! | [`record`] | the drive's record envelope: whole, shape, findings, parts |
//! | [`answers`] | pure page-index and byte-sizing arithmetic shared with `blaze-engine` |
//! | [`task`] | a task, its inputs, its wants, its failure and its printed finding |
//! | [`cells`] | part reads: one cell of a record, and its digest |
//! | [`condition`] | cfg conditions and the space a check covers |
//! | [`profile`] | counts per task kind, on every command |
//! | [`not_run`] | what did not run, grouped by the failure that stopped it |
//! | [`verified`] | bytes read by path, proven to be the swept ones |
//! | [`view`] | a unit's view of a body it shares: the name at a view and the plan (D191) |
//! | [`pointers`] | the checkout's last-answer pointers |
//! | [`table`] | the open-addressing map keyed by content ids |
//! | [`fetch_task`] | the `Fetch` task: one lock entry's sources, its name, record and finding |
//! | [`unit_graph_task`] | the `UnitGraph` task |
//!
//! What a command gives a task (a file's content read by path, a fact such as an environment
//! variable) is a [`Kind::Given`] name like any other ([`key::content_of`], [`key::fact_of`]),
//! found by its name, never an ambient input.
//!
//! # Collections
//!
//! blaze-own's, every one made in the allocator the caller passed; `alloc` is not linked and
//! no allocator is ambient, tests included (they take `blaze_own::testing::heap()`).

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes, variant_count)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate std;

pub mod cells;
pub mod condition;
pub mod fetch_task;
pub mod key;
pub mod not_run;
pub mod pointers;
pub mod profile;
pub mod record;
pub mod table;
pub mod task;
pub mod unit_graph_task;
pub mod verified;
pub mod view;
mod wire;

/// Pure page-index and byte-sizing arithmetic for content-addressed answer pages.
/// The old `BDP4`/`BDA2`/`BDL1` page table (`answers.rs`) was deleted (end-state.md D157).
pub mod answers {
    use crate::key::Name;

    /// Target bytes per page for self-contained answer paging (`32 KiB`).
    pub const PAGE_BYTES: u64 = 32 << 10;
    /// Maximum bits a root pages by: `65,536` pages.
    pub const MOST_BITS: u8 = 16;

    /// Which page of a root of `bits` holds `name`: its subject's leading bits.
    #[inline]
    pub fn page_of(name: Name, bits: u8) -> u32 {
        let lead = u32::from(name.subject.0[0]) << 8 | u32::from(name.subject.0[1]);
        match bits {
            0 => 0,
            bits => lead >> (16 - u32::from(bits.min(MOST_BITS))),
        }
    }

    /// The bit count for a table of `bytes` of pages.
    #[inline]
    pub fn bits_for(bytes: u64) -> u8 {
        let mut bits = 0;
        while bits < MOST_BITS && bytes > PAGE_BYTES << bits {
            bits += 1;
        }
        bits
    }

    /// Hysteresis-bounded bit count: keeps `old` while within two of what `bytes` asks.
    #[inline]
    pub fn bits_kept(bytes: u64, old: Option<u8>) -> u8 {
        let need = bits_for(bytes);
        match old {
            Some(old) if old >= need && old <= need.saturating_add(2) => old,
            _ => need,
        }
    }

    #[cfg(test)]
    mod tests {
        use super::{MOST_BITS, PAGE_BYTES, bits_for, bits_kept};

        #[test]
        fn pages_are_sized_by_bytes() {
            assert_eq!((bits_for(0), bits_for(PAGE_BYTES), bits_for(PAGE_BYTES + 1)), (0, 0, 1));
            let cap: u64 = PAGE_BYTES << MOST_BITS;
            assert_eq!(bits_for(cap), MOST_BITS);
            assert_eq!(bits_kept(PAGE_BYTES << 4, Some(5)), 5);
            assert_eq!(bits_kept(PAGE_BYTES << 4, Some(6)), 6);
            assert_eq!(bits_kept(PAGE_BYTES << 4, Some(7)), 4);
            assert_eq!(bits_kept(PAGE_BYTES << 4, Some(3)), 4);
            assert_eq!(bits_kept(PAGE_BYTES << 4, None), 4);
        }
    }
}

pub use crate::cells::{Cell, CellOf, CellRead, CellRefused, Cells, Seen};
pub use crate::condition::{Condition, ConditionError, Space, Var};
pub use crate::key::{Key, Kind, Name, Tool};
pub use crate::record::{Finding, Locate, Part, PathOf};
pub use crate::task::{Class, Command, Input, Print, Task, TaskFailure, Want, Why};
pub use crate::wire::{WireError, WireWhy};

/// Every byte form the drive writes, by name: what a tool's key holds (a bump changes every key,
/// so a record of another form is never fetched, only made again).
pub const FORMATS: [(&str, &[u8; 4]); 1] = [("record", record::MAGIC)];

#[cfg(test)]
mod formats_tests {
    use super::{FORMATS, record};

    /// Previous `FORMATS` included the deleted `answers.rs` magics (`BDP4`, `BDA2`, `BDL1`);
    /// removing them changes the tool-key format list so old homes rebuild cleanly (rule 26).
    #[test]
    fn previous_drive_formats_are_not_listed() {
        assert_eq!(FORMATS, [("record", record::MAGIC)]);
        for old in [b"BDP4", b"BDA2", b"BDL1"] {
            assert!(
                FORMATS.iter().all(|(_, magic)| *magic != old),
                "deleted answers.rs magic {old:?} must not remain in FORMATS"
            );
        }
    }
}
