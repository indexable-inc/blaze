//! The static table (RFC 7541 Appendix A) and the dynamic table (section 2.3.2, 4).
//!
//! Section 2.3.3, the index address space: "Indices between 1 and the length of the static table
//! (inclusive) refer to elements in the static table. Indices strictly greater than the length of
//! the static table refer to elements in the dynamic table. The length of the static table is
//! subtracted to find the index into the dynamic table." The dynamic table is newest first: "The
//! first and newest entry in a dynamic table is at the lowest index".
//!
//! Section 4.1, size: "The size of an entry is the sum of its name's length in octets ..., its
//! value's length in octets, and 32." Section 4.4: "Before a new entry is added to the dynamic
//! table, entries are evicted from the end of the dynamic table until the size of the dynamic
//! table is less than or equal to (maximum size - new entry size) or until the table is empty. If
//! the size of the new entry is less than or equal to the maximum size, that entry is added to
//! the table. It is not an error to attempt to add an entry that is larger than the maximum size;
//! an attempt to add an entry larger than the maximum size causes the table to be emptied of all
//! existing entries and results in an empty table." Section 4.3: a lowered maximum evicts the
//! same way.
//!
//! Storage: the live entries' bytes lie contiguous and oldest first in one buffer, from a moving
//! start; an eviction only moves the start, and the buffer is compacted when its dead prefix is
//! longer than its live part, so it holds at most about twice the maximum size and each byte is
//! moved a bounded number of times. Every entry is one slice: no copy on a lookup.

#![blaze::sans_io]

use blaze_own::{Alloc, AllocFailure, DropWith, cap::VecDeque, planted::Planted, replace_linear};

use crate::Buffer;

use crate::plant::{Control, Plant};

/// RFC 7541 Appendix A, in index order (index 1 first). TO VERIFY AGAINST THE RFC TEXT: written
/// from memory of the Appendix, not derived from blaze-http (QPACK's static table is another
/// table, RFC 9204 Appendix A). The Appendix C examples exercise entries 1, 2, 4, 5, 6, 7, 8,
/// 24, 26, 33, 46 and 55 byte for byte; the test `the_static_table_is_appendix_a` names a
/// sample of entries again by their index.
pub const STATIC: [(&[u8], &[u8]); 61] = [
    (b":authority", b""),
    (b":method", b"GET"),
    (b":method", b"POST"),
    (b":path", b"/"),
    (b":path", b"/index.html"),
    (b":scheme", b"http"),
    (b":scheme", b"https"),
    (b":status", b"200"),
    (b":status", b"204"),
    (b":status", b"206"),
    (b":status", b"304"),
    (b":status", b"400"),
    (b":status", b"404"),
    (b":status", b"500"),
    (b"accept-charset", b""),
    (b"accept-encoding", b"gzip, deflate"),
    (b"accept-language", b""),
    (b"accept-ranges", b""),
    (b"accept", b""),
    (b"access-control-allow-origin", b""),
    (b"age", b""),
    (b"allow", b""),
    (b"authorization", b""),
    (b"cache-control", b""),
    (b"content-disposition", b""),
    (b"content-encoding", b""),
    (b"content-language", b""),
    (b"content-length", b""),
    (b"content-location", b""),
    (b"content-range", b""),
    (b"content-type", b""),
    (b"cookie", b""),
    (b"date", b""),
    (b"etag", b""),
    (b"expect", b""),
    (b"expires", b""),
    (b"from", b""),
    (b"host", b""),
    (b"if-match", b""),
    (b"if-modified-since", b""),
    (b"if-none-match", b""),
    (b"if-range", b""),
    (b"if-unmodified-since", b""),
    (b"last-modified", b""),
    (b"link", b""),
    (b"location", b""),
    (b"max-forwards", b""),
    (b"proxy-authenticate", b""),
    (b"proxy-authorization", b""),
    (b"range", b""),
    (b"referer", b""),
    (b"refresh", b""),
    (b"retry-after", b""),
    (b"server", b""),
    (b"set-cookie", b""),
    (b"strict-transport-security", b""),
    (b"transfer-encoding", b""),
    (b"user-agent", b""),
    (b"vary", b""),
    (b"via", b""),
    (b"www-authenticate", b""),
];

/// The static table's length.
pub const STATIC_LEN: u32 = 61;

/// An entry's overhead in the size accounting (section 4.1).
pub const ENTRY_OVERHEAD: u32 = 32;

/// The size of an entry of `name` and `value` (section 4.1), saturating.
pub fn entry_size(name: &[u8], value: &[u8]) -> u64 {
    size_from_lengths(name.len(), value.len())
}

fn size_from_lengths(name: usize, value: usize) -> u64 {
    // usize to u64 cannot lose bits on any target blaze builds for.
    u64::try_from(name).unwrap_or(u64::MAX).saturating_add(u64::try_from(value).unwrap_or(u64::MAX))
        .saturating_add(u64::from(ENTRY_OVERHEAD))
}

/// Which side owns a table: a planted bug touches only the decoder's, so the two tables of a
/// round trip part ways.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Side {
    Encoder,
    Decoder,
}

/// One live entry: where its bytes start in the logical byte stream, and its lengths.
#[derive(Clone, Copy, Debug)]
struct Entry {
    at: usize,
    name: usize,
    value: usize,
}

/// A dynamic table.
pub struct Table<'a> {
    pub(super) plant: Control,
    side: Side,
    /// Live bytes, oldest entry first, following a dead prefix. The buffer starts at
    /// logical offset `origin`.
    bytes: Buffer<'a, u8>,
    origin: usize,
    /// The logical offset one past the newest entry's bytes.
    end: usize,
    /// Oldest first.
    entries: VecDeque<Entry>,
    /// The sum of the entries' sizes (section 4.1).
    size: u64,
    /// The maximum size (section 4.2).
    max: u32,
}

impl Drop for Table<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.entries, VecDeque::new()).drop_with(self.bytes.alloc());
    }
}

impl<'a> Table<'a> {
    /// An empty table of maximum size `max`.
    pub fn new(side: Side, max: u32, alloc: Alloc<'a>) -> Table<'a> {
        Table {
            plant: Control::default(),
            side,
            bytes: Buffer::new_in(alloc),
            origin: 0,
            end: 0,
            entries: VecDeque::new(),
            size: 0,
            max,
        }
    }

    /// How many entries it holds.
    pub fn len(&self) -> u32 {
        u32::try_from(self.entries.len()).unwrap_or(u32::MAX)
    }

    /// The sum of its entries' sizes (section 4.1).
    pub fn size(&self) -> u64 {
        self.size
    }

    /// Its maximum size.
    pub fn max(&self) -> u32 {
        self.max
    }

    /// The entry at dynamic index `i` (1 is the newest), as (name, value).
    pub fn get(&self, i: u32) -> Option<(&[u8], &[u8])> {
        let len = self.entries.len();
        let Ok(i) = usize::try_from(i) else { return None };
        if i == 0 {
            return None;
        }
        let entry = *self.entries.get(len.checked_sub(i)?)?;
        let start = entry.at.wrapping_sub(self.origin);
        let name_end = start.checked_add(entry.name)?;
        let value_end = name_end.checked_add(entry.value)?;
        let bytes = self.bytes.as_slice();
        Some((bytes.get(start..name_end)?, bytes.get(name_end..value_end)?))
    }

    /// The entries newest first, as (name, value).
    pub fn iter(&self) -> impl Iterator<Item = (&[u8], &[u8])> + '_ {
        (1..=self.len()).filter_map(move |i| self.get(i))
    }

    fn evict_oldest(&mut self) {
        if let Some(entry) = self.entries.pop_front() {
            self.size = self.size.saturating_sub(size_from_lengths(entry.name, entry.value));
        }
        if self.entries.is_empty() {
            // Nothing live: the whole buffer is dead.
            self.bytes.vec_mut().clear();
            self.origin = self.end;
        }
    }

    pub(super) fn clear(&mut self) {
        while !self.entries.is_empty() {
            self.evict_oldest();
        }
    }

    /// Sets the maximum size, evicting the oldest entries until the table fits (section 4.3).
    pub fn set_max(&mut self, max: u32) {
        self.max = max;
        while self.size > u64::from(self.max) {
            self.evict_oldest();
        }
        self.compact();
    }

    /// Adds an entry of `name` and `value` as section 4.4 says. `name` and `value` must not
    /// borrow this table (the caller copies a name taken from it first: an eviction here may
    /// drop the entry it came from, the section's caution).
    pub fn insert(&mut self, name: &[u8], value: &[u8]) -> Result<(), AllocFailure> {
        let new = entry_size(name, value);
        if new > u64::from(self.max) {
            self.clear();
            return Ok(());
        }
        // How many of the oldest entries must go so that size <= max - new.
        let mut evict = 0usize;
        let mut size = self.size;
        let additional = name.len().checked_add(value.len()).ok_or(AllocFailure::CapacityOverflow {
            what: "HPACK entry", len: name.len(), additional: value.len(),
        })?;
        let remaining = u64::from(self.max).saturating_sub(new);
        while size > remaining {
            let Some(entry) = self.entries.get(evict) else { break };
            size = size.saturating_sub(size_from_lengths(entry.name, entry.value));
            evict += 1;
        }
        if evict > 0 && self.side == Side::Decoder && self.plant.has(Plant::EvictOneTooFew) {
            evict -= 1;
        }
        for _ in 0..evict {
            self.evict_oldest();
        }
        self.compact();
        let at = self.end;
        let keep = self.bytes.as_slice().len();
        with alloc = self.bytes.alloc() {
            self.bytes.vec_mut().try_reserve(additional)?;
            self.bytes.vec_mut().try_extend_from_slice(name)?;
            if let Err(failure) = self.bytes.vec_mut().try_extend_from_slice(value) {
                self.bytes.vec_mut().truncate(keep);
                return Err(failure);
            }
            if let Err(refused) = self.entries.try_push_back(Entry { at, name: name.len(), value: value.len() }) {
                // Keep the surviving entries and discard the uncommitted bytes.
                self.bytes.vec_mut().truncate(keep);
                return Err(refused.why);
            }
        }
        // Offsets are modular. The distance to origin is bounded by the byte buffer.
        self.end = self.end.wrapping_add(additional);
        self.size = self.size.saturating_add(new);
        Ok(())
    }

    /// Drops the dead prefix when it is longer than the live part.
    fn compact(&mut self) {
        let Some(oldest) = self.entries.front() else {
            self.bytes.vec_mut().clear();
            self.origin = self.end;
            return;
        };
        let dead = oldest.at.wrapping_sub(self.origin);
        if self.bytes.as_slice().len().checked_sub(dead).is_some_and(|live| dead > live) {
            self.bytes.discard_prefix(dead);
            self.origin = oldest.at;
        }
    }
}

/// Where a field is found in the static table: a full match's index, else a name match's.
pub fn find_static(name: &[u8], value: &[u8]) -> (Option<u32>, Option<u32>) {
    let mut name_at = None;
    for (index, (n, v)) in (1..=STATIC_LEN).zip(STATIC.iter()) {
        if *n == name {
            if *v == value {
                return (Some(index), name_at.or(Some(index)));
            }
            name_at = name_at.or(Some(index));
        }
    }
    (None, name_at)
}
