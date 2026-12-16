//! A table of stack links over a reserved region, one `AtomicU32` per index, committed as
//! indices are made.

use core::mem;

use super::{Links, NONE};
use crate::{MemError, Region, Tag, sync::atomic::AtomicU32};

pub(crate) struct LinkTable {
    region: Region,
}

impl LinkTable {
    const STRIDE: usize = mem::size_of::<AtomicU32>();

    pub(crate) fn new(count: u32, tag: Tag) -> Result<LinkTable, MemError> {
        let bytes = (count as usize).checked_mul(Self::STRIDE).ok_or(MemError::TooLarge {
            tag,
            what: "a link table's entries",
            wanted: count as usize,
        })?;
        Ok(LinkTable { region: Region::reserve(bytes, tag)? })
    }

    /// Commit links through `index` before claiming any slots. Concurrent callers may
    /// prepare overlapping ranges because this does not initialize or overwrite links.
    pub(crate) fn ensure(&self, index: u32) -> Result<(), MemError> {
        let end = (index as usize).checked_add(1)
            .and_then(|count| count.checked_mul(Self::STRIDE))
            .ok_or(MemError::TooLarge {
                tag: self.region.tag(),
                what: "a link table's index",
                wanted: index as usize,
            })?;
        self.region.ensure(end)
    }

    /// Initialize a newly claimed link, unlinked.
    ///
    /// # Safety
    ///
    /// `ensure` succeeded through `index` and the caller exclusively claimed this new slot.
    pub(crate) unsafe fn init_committed(&self, index: u32) {
        let offset = index as usize * Self::STRIDE;
        debug_assert!(offset + Self::STRIDE <= self.region.committed());
        let link = self.region.at(offset).cast::<AtomicU32>();
        // SAFETY: the slot is committed by contract, aligned (a page-aligned base plus a
        // multiple of the stride) and, by the caller, reached by no other thread.
        unsafe { link.write(AtomicU32::new(NONE)) };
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
        let offset = index as usize * Self::STRIDE;
        debug_assert!(offset + Self::STRIDE <= self.region.committed());
        // SAFETY: every index a stack holds was made with `init_committed` first, so its link is
        // committed and initialized; the region lives as long as `self`.
        unsafe { self.region.at(offset).cast::<AtomicU32>().as_ref() }
    }
}
