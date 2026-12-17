//! Entry-local membership with worker-owned capacity. Only owned, copyable keys leave
//! a checker's frame. A slot collision always compares the complete canonical key.

use core::hash::{BuildHasher, Hash};
use core::mem::size_of;

use blaze_own::{Alloc, cap::Vec};
use crate::guarded::Covariant;

use super::recorder::{MOST_READS, ReadKey, TableRead};

fn bytes<T>(v: &Vec<T>) -> u64 {
    u64::try_from(v.capacity().saturating_mul(size_of::<T>())).unwrap_or(u64::MAX)
}

const INLINE_WORDS: usize = 4;

/// A stretch assigns these ordinals injectively to certified cells. Spill words
/// enter the reset list on their first zero-to-nonzero transition only.
pub(super) struct CoarseBitset<'a> {
    inline: [u64; INLINE_WORDS],
    spill: Covariant<'a, Vec<u64>>,
    touched: Covariant<'a, Vec<u32>>,
}

impl<'a> CoarseBitset<'a> {
    fn new(alloc: Alloc<'a>) -> Self {
        Self { inline: [0; INLINE_WORDS], spill: Covariant::new(Vec::new(), alloc), touched: Covariant::new(Vec::new(), alloc) }
    }

    /// Returns true for a repeat.
    #[inline]
    pub(super) fn test_and_set(&mut self, slot: u32) -> bool {
        let Ok(index) = usize::try_from(slot / 64) else { return false };
        let bit = 1u64 << (slot % 64);
        let word = if let Some(word) = self.inline.get_mut(index) {
            word
        } else {
            let at = index - INLINE_WORDS;
            if at >= self.spill.len() {
                with alloc = self.spill.get().1 { self.spill.resize(at + 1, 0); }
            }
            let Some(word) = self.spill.as_mut_slice().get_mut(at) else { return false };
            if *word == 0 {
                let Ok(index) = u32::try_from(at) else { return false };
                with alloc = self.touched.get().1 { self.touched.push(index); }
            }
            word
        };
        let repeat = *word & bit != 0;
        *word |= bit;
        repeat
    }

    fn clear(&mut self) {
        self.inline.fill(0);
        for &index in self.touched.iter() {
            if let Some(word) = usize::try_from(index).ok().and_then(|i| self.spill.as_mut_slice().get_mut(i)) {
                *word = 0;
            }
        }
        self.touched.clear();
    }

    fn bytes(&self) -> u64 {
        bytes(&self.spill) + bytes(&self.touched)
    }
}

const INLINE_KEYS: usize = 4;
// The recorder checks its cap before inserting. Pack the generation into the rest
// of each slot so a small check following a large one has no table-sized clear.
const GENERATION: u32 = 1 << 20;
const _: () = assert!(MOST_READS == blaze_own::blaze_int::idx(GENERATION));
const INDEX_MASK: u32 = GENERATION - 1;

pub(super) struct DenseReadIndex<'a, K> {
    inline: Option<[K; INLINE_KEYS]>,
    small: usize,
    keys: Covariant<'a, Vec<K>>,
    slots: Covariant<'a, Vec<u32>>,
    epoch: u32,
}

impl<'a, K: Copy + Eq + Hash> DenseReadIndex<'a, K> {
    pub(super) fn new(alloc: Alloc<'a>) -> Self {
        Self {
            inline: None,
            small: 0,
            keys: Covariant::new(Vec::new(), alloc),
            slots: Covariant::new(Vec::new(), alloc),
            epoch: GENERATION,
        }
    }

    pub(super) fn len(&self) -> usize {
        self.small + self.keys.len()
    }

    /// Canonical insertion order doubles as the placement column. Transferring
    /// a batch of raw reads never clears or reorders these keys.
    pub(super) fn as_slice(&self) -> &[K] {
        match &self.inline {
            Some(keys) => keys.get(..self.small).unwrap_or(keys),
            None => self.keys.as_slice(),
        }
    }

    pub(super) fn bytes(&self) -> u64 {
        bytes(&self.keys) + bytes(&self.slots)
    }

    pub(super) fn clear(&mut self) {
        self.inline = None;
        self.small = 0;
        if self.keys.is_empty() {
            return;
        }
        self.keys.clear();
        self.epoch = self.epoch.wrapping_add(GENERATION);
        if self.epoch == 0 {
            self.slots.fill(0);
            self.epoch = GENERATION;
        }
    }

    /// Ok for an exact hit, Err for the first vacant slot. At most 3/4 of
    /// slots are occupied, so a miss always terminates.
    #[inline]
    fn probe(&self, key: &K) -> Result<usize, usize> {
        let mask = self.slots.len().saturating_sub(1);
        let hash = blaze_hash::FixedState.hash_one(key);
        let mut at = usize::try_from(hash & u64::try_from(mask).unwrap_or(u64::MAX)).unwrap_or(0);
        loop {
            let Some(&slot) = self.slots.as_slice().get(at) else { return Err(at) };
            if slot & !INDEX_MASK != self.epoch {
                return Err(at);
            }
            if usize::try_from(slot & INDEX_MASK).ok().and_then(|i| self.keys.as_slice().get(i)) == Some(key) {
                return Ok(at);
            }
            at = (at + 1) & mask;
        }
    }

    fn rebuild(&mut self, count: usize) {
        if count > self.slots.len() {
            self.slots.fill(0);
            with alloc = self.slots.get().1 { self.slots.resize(count, 0); }
        }
        for (index, key) in (0..GENERATION).zip(self.keys.iter()) {
            let at = match self.probe(key) {
                Ok(at) | Err(at) => at,
            };
            if let Some(slot) = self.slots.as_mut_slice().get_mut(at) {
                *slot = self.epoch | index;
            }
        }
    }

    #[inline]
    pub(super) fn contains(&self, key: &K) -> bool {
        if self.keys.is_empty() {
            self.as_slice().contains(key)
        } else {
            self.probe(key).is_ok()
        }
    }

    /// Returns true for a new key. No key value is reserved as a sentinel.
    pub(super) fn insert(&mut self, key: K) -> bool {
        if self.keys.is_empty() {
            if self.as_slice().contains(&key) {
                return false;
            }
            let keys = self.inline.get_or_insert_with(|| [key; INLINE_KEYS]);
            if let Some(entry) = keys.get_mut(self.small) {
                *entry = key;
                self.small += 1;
                return true;
            }
            with alloc = self.keys.get().1 {
                self.keys.reserve(INLINE_KEYS * 2);
                self.keys.extend_from_slice(keys);
            }
            self.inline = None;
            self.small = 0;
            self.rebuild(INLINE_KEYS * 2);
        }
        let Err(mut at) = self.probe(&key) else { return false };
        let index = self.keys.len();
        if index >= MOST_READS {
            return false;
        }
        if index * 4 >= self.slots.len() * 3 {
            self.rebuild(self.slots.len() * 2);
            let Err(vacant) = self.probe(&key) else { return false };
            at = vacant;
        }
        let Ok(index) = u32::try_from(index) else { return false };
        let Some(slot) = self.slots.as_mut_slice().get_mut(at) else { return false };
        with alloc = self.keys.get().1 { self.keys.push(key); }
        *slot = self.epoch | index;
        true
    }
}

/// Worker capacity limit, including both indexes and bitset buffers.
/// A macro outlier can use the full recorder limit without retaining it per worker.
const RETAIN_BYTES: u64 = 2 << 20;

/// Construct with the worker heap when reusing across entries. The lifetime is
/// solely that of the allocator. No entry, item, or stretch references are stored.
pub struct BodyReadScratch<'a> {
    pub(super) seen: DenseReadIndex<'a, ReadKey>,
    pub(super) mapped: DenseReadIndex<'a, TableRead>,
    pub(super) coarse: CoarseBitset<'a>,
}

impl<'a> BodyReadScratch<'a> {
    pub fn new(alloc: Alloc<'a>) -> Self {
        Self {
            seen: DenseReadIndex::new(alloc),
            mapped: DenseReadIndex::new(alloc),
            coarse: CoarseBitset::new(alloc),
        }
    }

    /// Heap capacity in bytes, including retained empty buffers.
    pub fn bytes(&self) -> u64 {
        self.seen.bytes() + self.mapped.bytes() + self.coarse.bytes()
    }

    pub fn reset(&mut self) {
        if self.bytes() > RETAIN_BYTES {
            *self = Self::new(self.seen.keys.get().1);
            return;
        }
        self.seen.clear();
        self.mapped.clear();
        self.coarse.clear();
    }
}
