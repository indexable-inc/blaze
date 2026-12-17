//! The index of interned lists: a list's content cannot be a map key without a second copy of
//! it, so the map is from the content's hash to the newest list with it, and each list links to
//! the previous one with the same hash. One `blaze_hash` table (rule 30); a lookup compares
//! content only among lists of equal hash.

use blaze_own::blaze_int::idx;
use blaze_hash::ByHash;
use blaze_own::Alloc;
use blaze_own::cap::Vec;

use crate::error::{CheckError, Limit, table_alloc};

const NONE: u32 = u32::MAX;

/// Lists by content hash. Lists are numbered densely in the order inserted.
pub(crate) struct ListIndex<'a> {
    newest: ByHash<u64, u32, Alloc<'a>>,
    /// Per list: the previous list with the same hash, or `NONE`.
    prev: Vec<u32>,
}

impl Drop for ListIndex<'_> {
    fn drop(&mut self) {
        with alloc = self.alloc() { self.prev.clear_and_free(); }
    }
}

impl<'a> ListIndex<'a> {
    pub(crate) fn new_in(alloc: Alloc<'a>) -> ListIndex<'a> {
        ListIndex { newest: ByHash::new_in(alloc), prev: Vec::new() }
    }

    /// The list of `hash` for which `eq` holds. The chain is at most every list.
    pub(crate) fn find(&self, hash: u64, mut eq: impl FnMut(u32) -> bool) -> Option<u32> {
        let mut at = *self.newest.get(&hash)?;
        for _ in 0..=self.prev.len() {
            if at == NONE {
                return None;
            }
            let &previous = self.prev.get(idx(at))?;
            if eq(at) {
                return Some(at);
            }
            at = previous;
        }
        None
    }

    pub(crate) fn alloc(&self) -> Alloc<'a> {
        *self.newest.allocator()
    }

    /// Finish all growth before the caller commits a stable list column.
    pub(crate) fn reserve_one(&mut self) -> Result<(), CheckError> {
        if crate::table_index(self.prev.len())? == NONE {
            return Err(CheckError::Limit(Limit::Table));
        }
        self.newest.try_reserve(1).map_err(table_alloc)?;
        with alloc = self.alloc() { self.prev.try_reserve(1) }.map_err(table_alloc)
    }

    /// Adds the next list, numbered in insertion order, under `hash`.
    pub(crate) fn push(&mut self, hash: u64) -> Result<u32, CheckError> {
        self.reserve_one()?;
        let id = crate::table_index(self.prev.len())?;
        let alloc = self.alloc();
        let head = self.newest.try_get_or_insert_with(&hash, |&key| (key, NONE)).map_err(table_alloc)?;
        with alloc = alloc { self.prev.try_push(*head) }.map_err(|r| table_alloc(r.why))?;
        *head = id;
        Ok(id)
    }

    /// Clears all indexed lists while retaining bounded backing capacity for reuse.
    pub(crate) fn clear(&mut self) {
        self.newest.clear();
        if self.newest.capacity() > 2048 {
            self.newest = ByHash::new_in(self.alloc());
        }
        self.prev.clear();
        if self.prev.capacity() > 2048 {
            with alloc = self.alloc() { self.prev.clear_and_free(); }
        }
    }
}
