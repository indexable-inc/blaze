//! Insertion-ordered pools with checked generational links.
#![no_std]
#![forbid(unsafe_code)]

/// The ECS uses the whole stamp for its generation and reserves raw zero.
pub mod raw {
    /// Advance only the low generation bits. Never carry into the owner.
    pub const fn next(stamp: u32, generation_mask: u32) -> Option<u32> {
        if stamp & generation_mask == generation_mask { None } else { Some(stamp + 1) }
    }

    pub const fn pack(slot: u32, stamp: u32) -> u64 {
        let [a, b, c, d] = slot.to_le_bytes();
        let [e, f, g, h] = stamp.to_le_bytes();
        u64::from_le_bytes([a, b, c, d, e, f, g, h])
    }

    pub const fn slot(bits: u64) -> u32 {
        let [a, b, c, d, _, _, _, _] = bits.to_le_bytes();
        u32::from_le_bytes([a, b, c, d])
    }

    pub const fn stamp(bits: u64) -> u32 {
        let [_, _, _, _, e, f, g, h] = bits.to_le_bytes();
        u32::from_le_bytes([e, f, g, h])
    }
}

use blaze_own::{Alloc, AllocFailure, Vec};

use core::fmt;
use core::marker::PhantomData;
use core::num::NonZeroU64;
use core::ops::{Index, IndexMut};
use core::sync::atomic::{AtomicU32, Ordering};

const END: u32 = u32::MAX;
const GENERATIONS: u32 = 1 << 12;
const LAST_POOL: u32 = u32::MAX / GENERATIONS;

// Unrelated heaps must share one namespace.
static LAST_ISSUED: AtomicU32 = AtomicU32::new(0);

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    PoolsFull,
    SlotsFull,
    Allocation(AllocFailure),
}

fn issue(counter: &AtomicU32) -> Result<u32, Error> {
    counter.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |n| {
        (n < LAST_POOL).then_some(n + 1)
    }).map(|n| n + 1).map_err(|_| Error::PoolsFull)
}

/// A link owns no T and can cross threads independently of T.
#[repr(transparent)]
pub struct Id<T>(NonZeroU64, PhantomData<fn() -> T>);

impl<T> Copy for Id<T> {}
impl<T> Clone for Id<T> {
    fn clone(&self) -> Self { Self(self.0, PhantomData) }
}
impl<T> PartialEq for Id<T> {
    fn eq(&self, other: &Self) -> bool { self.0 == other.0 }
}
impl<T> Eq for Id<T> {}
impl<T> fmt::Debug for Id<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Id").field(&self.0).finish()
    }
}

impl<T> Id<T> {
    fn slot(&self) -> u32 { raw::slot(self.0.get()) }
    fn stamp(&self) -> u32 { raw::stamp(self.0.get()) }
}

struct Slot<T> {
    id: Id<T>,
    value: Option<T>,
    prev: u32,
    // Insertion order while live, free list while vacant.
    next: u32,
}

pub struct Pool<'a, T> {
    slots: Vec<Slot<T>, Alloc<'a>>,
    number: u32,
    free: u32,
    first: u32,
    last: u32,
    len: usize,
}

// Only internal links and validated ids reach this conversion.
fn index(slot: u32) -> usize {
    usize::try_from(slot).expect("slot came from a vector index")
}

impl<'a, T> Pool<'a, T> {
    pub fn new(alloc: Alloc<'a>) -> Result<Self, Error> {
        Ok(Self {
            slots: Vec::new_in(alloc),
            number: issue(&LAST_ISSUED)?,
            free: END, first: END, last: END, len: 0,
        })
    }

    pub fn len(&self) -> usize { self.len }
    pub fn is_empty(&self) -> bool { self.len == 0 }

    pub fn add(&mut self, value: T) -> Result<Id<T>, Error> {
        self.insert(value, END)
    }

    fn insert(&mut self, value: T, limit: u32) -> Result<Id<T>, Error> {
        let (slot, stamp) = if self.free == END {
            let slot = u32::try_from(self.slots.len()).map_err(|_| Error::SlotsFull)?;
            if slot >= limit { return Err(Error::SlotsFull); }
            (slot, self.number * GENERATIONS)
        } else {
            let old = &self.slots[index(self.free)];
            (self.free, old.id.stamp())
        };
        let bits = NonZeroU64::new(raw::pack(slot, stamp)).expect("pool numbers start at one");
        let id = Id(bits, PhantomData);
        let entry = Slot { id: id.clone(), value: Some(value), prev: self.last, next: END };
        if self.free == END {
            self.slots.try_push(entry).map_err(|e| Error::Allocation(e.why))?;
        } else {
            let vacant = &mut self.slots[index(slot)];
            self.free = vacant.next;
            *vacant = entry;
        }
        if self.last == END {
            self.first = slot;
        } else {
            self.slots[index(self.last)].next = slot;
        }
        self.last = slot;
        self.len += 1;
        Ok(id)
    }

    fn live(&self, id: &Id<T>) -> Option<usize> {
        let i = usize::try_from(id.slot()).ok()?;
        let entry = self.slots.get(i)?;
        (&entry.id == id && entry.value.is_some()).then_some(i)
    }

    pub fn get(&self, id: Id<T>) -> Option<&T> {
        self.slots[self.live(&id)?].value.as_ref()
    }

    pub fn get_mut(&mut self, id: Id<T>) -> Option<&mut T> {
        let i = self.live(&id)?;
        self.slots[i].value.as_mut()
    }

    pub fn two(&mut self, a: Id<T>, b: Id<T>) -> Option<(&mut T, &mut T)> {
        let indices = [self.live(&a)?, self.live(&b)?];
        let [x, y] = self.slots.as_mut_slice().get_disjoint_mut(indices).ok()?;
        Some((x.value.as_mut()?, y.value.as_mut()?))
    }

    pub fn remove(&mut self, id: Id<T>) -> Option<T> {
        let i = self.live(&id)?;
        let entry = &mut self.slots[i];
        let (prev, next) = (entry.prev, entry.next);
        let value = entry.value.take();
        if let Some(next_stamp) = raw::next(id.stamp(), GENERATIONS - 1) {
            entry.id.0 = NonZeroU64::new(raw::pack(id.slot(), next_stamp))
                .expect("a successor stamp is positive");
            entry.next = self.free;
            self.free = id.slot();
        }
        if prev == END { self.first = next; } else { self.slots[index(prev)].next = next; }
        if next == END { self.last = prev; } else { self.slots[index(next)].prev = prev; }
        self.len -= 1;
        value
    }

    pub fn iter(&self) -> impl Iterator<Item = (Id<T>, &T)> {
        let mut cursor = self.first;
        core::iter::from_fn(move || {
            if cursor == END { return None; }
            let entry = &self.slots[index(cursor)];
            cursor = entry.next;
            Some((entry.id, entry.value.as_ref()?))
        })
    }

    /// Ignore dead and foreign links. Visit each reachable node once before removing any.
    pub fn keep(
        &mut self,
        roots: impl IntoIterator<Item = Id<T>>,
        mut links: impl FnMut(&T, &mut dyn FnMut(Id<T>)),
    ) -> Result<usize, Error> {
        // Each mark doubles as a stack link. The bottom points to itself.
        let mut marks = Vec::try_with_capacity_in(self.slots.len(), *self.slots.allocator())
            .map_err(Error::Allocation)?;
        for _ in 0..self.slots.len() { marks.push(END); }
        let mut top = END;
        let enqueue = |id: Id<T>, marks: &mut [u32], top: &mut u32| {
            if let Some(i) = self.live(&id) {
                if marks[i] == END {
                    marks[i] = if *top == END { id.slot() } else { *top };
                    *top = id.slot();
                }
            }
        };
        for root in roots { enqueue(root, &mut marks, &mut top); }
        while top != END {
            let i = index(top);
            top = if marks[i] == top { END } else { marks[i] };
            if let Some(node) = &self.slots[i].value {
                links(node, &mut |id| enqueue(id, &mut marks, &mut top));
            }
        }
        let before = self.len;
        let mut cursor = self.first;
        while cursor != END {
            let i = index(cursor);
            cursor = self.slots[i].next;
            if marks[i] == END {
                let id = self.slots[i].id.clone();
                drop(self.remove(id));
            }
        }
        Ok(before - self.len)
    }
}

impl<T> Index<Id<T>> for Pool<'_, T> {
    type Output = T;
    #[track_caller]
    fn index(&self, id: Id<T>) -> &T {
        self.get(id).expect("dead id or id from another pool")
    }
}

impl<T> IndexMut<Id<T>> for Pool<'_, T> {
    #[track_caller]
    fn index_mut(&mut self, id: Id<T>) -> &mut T {
        self.get_mut(id).expect("dead id or id from another pool")
    }
}

#[cfg(test)]
mod tests;
