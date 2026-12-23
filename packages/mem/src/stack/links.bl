//! A table of stack links over a reserved region, one `AtomicU32` per index, committed as
//! indices are made.

use core::mem;

use super::{Links, NONE};
use crate::{MemError, Region, Tag, sync::atomic::{AtomicU32, Ordering}};

pub(crate) struct LinkTable {
    region: Region,
}

impl LinkTable {
    const STRIDE: usize = mem::size_of::<AtomicU32>();

    pub(crate) fn new(count: u32, tag: Tag) -> Result<LinkTable, MemError> {
        let bytes = crate::index(count).checked_mul(Self::STRIDE).ok_or(MemError::TooLarge {
            tag,
            what: "a link table's entries",
            wanted: crate::index(count),
        })?;
        Ok(LinkTable { region: Region::reserve(bytes, tag)? })
    }

    /// Commit links through `index` before claiming any slots. Concurrent callers may
    /// prepare overlapping ranges because this does not initialize or overwrite links.
    pub(crate) fn ensure(&self, index: u32) -> Result<(), MemError> {
        let end = crate::index(index).checked_add(1)
            .and_then(|count| count.checked_mul(Self::STRIDE))
            .ok_or(MemError::TooLarge {
                tag: self.region.tag(),
                what: "a link table's index",
                wanted: crate::index(index),
            })?;
        self.region.ensure(end)
    }

    /// Initialize a newly claimed link, unlinked.
    ///
    /// # Safety
    ///
    /// `ensure` succeeded through `index` and the caller exclusively claimed this new slot.
    pub(crate) unsafe fn init_committed(&self, index: u32) {
        // The claiming thread owns the index until a release push publishes it.
        self.link(index).store(NONE, Ordering::Relaxed);
    }

    /// The bytes its region committed, counted to its tag.
    #[cfg(test)]
    pub(crate) fn committed(&self) -> usize {
        self.region.committed()
    }
}

impl Links for LinkTable {
    #[inline]
    fn link(&self, index: u32) -> &AtomicU32 {
        assert!(crate::index(index) < self.region.committed() / Self::STRIDE, "uncommitted stack link");
        let offset = crate::index(index) * Self::STRIDE;
        // SAFETY: the check covers a whole stride and prevents offset overflow. The page-aligned
        // reservation grows only, starts zeroed (valid for both core and blaze_check AtomicU32),
        // and is accessed only through shared atomics until this table is dropped.
        unsafe { self.region.at(offset).cast::<AtomicU32>().as_ref() }
    }
}
