//! Generational handles (docs/plan/design/memory.md, "Generational handles"): objects that
//! are freed and their slots reused (plane tasks, I/O operations, timers, watch slots,
//! live-patch sites) are named by `(index, generation)`. A handle to a freed object is
//! detected, not dereferenced, even after its slot holds another.
//!
//! A [`Slab<T>`] grows in place in a reserved [`crate::Region`]. It keeps free slots on an
//! intrusive list, newest first (warm in cache). An entry's generation is odd while
//! it holds a value and even while free; a slot whose generation would wrap is retired, never
//! reused, so a stale handle can never match again.
//!
//! Cost: insert, remove and lookup are O(1) with no allocation once the slab has grown to its
//! working set: a lookup is a bounds check, one compare of the generation and a load.

use core::{
    cmp::Ordering,
    fmt,
    hash::{Hash, Hasher},
    marker::PhantomData,
    mem::{self, MaybeUninit},
};

use crate::{MemError, Tag, error::fail, region_column::RegionColumn};

/// A `T` in a [`Slab<T>`]: its slot and the generation the slot had when the value went in.
#[repr(C)]
pub struct Handle<T> {
    index: u32,
    generation: u32,
    _of: PhantomData<fn() -> T>,
}

// Eight bytes whatever `T` is, a large one included.
const _: () = assert!(mem::size_of::<Handle<[u64; 4]>>() == 8);

impl<T> Handle<T> {
    pub const fn index(self) -> u32 {
        self.index
    }

    pub const fn generation(self) -> u32 {
        self.generation
    }

    /// The handle as one `u64`: generation high, index low.
    pub const fn to_bits(self) -> u64 {
        let [a, b, c, d] = self.index.to_le_bytes();
        let [e, f, g, h] = self.generation.to_le_bytes();
        u64::from_le_bytes([a, b, c, d, e, f, g, h])
    }

    /// The handle [`Handle::to_bits`] gave. Any `u64` is a handle; one no slab issued is just
    /// stale.
    pub const fn from_bits(bits: u64) -> Handle<T> {
        let [a, b, c, d, e, f, g, h] = bits.to_le_bytes();
        Handle {
            index: u32::from_le_bytes([a, b, c, d]),
            generation: u32::from_le_bytes([e, f, g, h]),
            _of: PhantomData,
        }
    }
}

impl<T> Clone for Handle<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Handle<T> {}

impl<T> PartialEq for Handle<T> {
    fn eq(&self, other: &Self) -> bool {
        self.to_bits() == other.to_bits()
    }
}

impl<T> Eq for Handle<T> {}

impl<T> PartialOrd for Handle<T> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<T> Ord for Handle<T> {
    fn cmp(&self, other: &Self) -> Ordering {
        (self.index, self.generation).cmp(&(other.index, other.generation))
    }
}

impl<T> Hash for Handle<T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.to_bits());
    }
}

impl<T> fmt::Debug for Handle<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}v{}", self.index, self.generation)
    }
}

const NONE: u32 = u32::MAX;

struct Entry<T> {
    /// Odd: holds a value; even: free.
    generation: u32,
    /// The next free slot while free.
    next: u32,
    value: MaybeUninit<T>,
}

impl<T> Entry<T> {
    fn occupied(&self) -> bool {
        self.generation & 1 == 1
    }

    /// Whether the entry holds the value `handle` names. The occupied check is what keeps a
    /// handle made by [`Handle::from_bits`] with an even generation off a free slot.
    #[inline]
    fn holds(&self, handle: Handle<T>) -> bool {
        self.generation == handle.generation && self.occupied()
    }
}

/// Values named by generational [`Handle`]s, for one owner.
pub struct Slab<T> {
    entries: RegionColumn<Entry<T>>,
    free: u32,
    len: u32,
}

impl<T> Slab<T> {
    /// A slab of at most `max` values for `tag`, reserving their room and committing none.
    pub fn new(max: u32, tag: Tag) -> Result<Slab<T>, MemError> {
        let entries = RegionColumn::new(crate::index(max.min(NONE)), tag)?;
        Ok(Slab { entries, free: NONE, len: 0 })
    }

    pub fn len(&self) -> usize {
        crate::index(self.len)
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Slots made so far, live, free or retired.
    pub fn slots(&self) -> usize {
        self.entries.len()
    }

    pub fn tag(&self) -> Tag {
        self.entries.tag()
    }

    /// Places the value `make` builds from its own handle. If `make` unwinds,
    /// the handle it received stays stale even after this slot is reused.
    pub fn try_insert_with(
        &mut self,
        make: impl FnOnce(Handle<T>) -> T,
    ) -> Result<Handle<T>, MemError> {
        if self.free == NONE {
            let index = self.entries.len();
            let slot = match u32::try_from(index) {
                Ok(slot) if slot != NONE => slot,
                Ok(_) | Err(_) => return Err(MemError::TooLarge {
                    tag: self.tag(),
                    what: "a slab's slot count",
                    wanted: index,
                }),
            };
            self.entries.try_push(Entry { generation: 0, next: NONE, value: MaybeUninit::uninit() })?;
            self.free = slot;
        }
        let index = self.free;
        let tag = self.tag();
        let entry = self.entries.get_mut(crate::index(index)).ok_or(MemError::TooLarge {
            tag,
            what: "a slab's free slot index",
            wanted: crate::index(index),
        })?;
        let generation = entry.generation + 1;
        let handle = Handle { index, generation, _of: PhantomData };
        // The callback can publish the handle before panicking. Leave the slot
        // vacant at the next even generation, or retire it on its last use.
        match generation.checked_add(1) {
            Some(next) => entry.generation = next,
            None => self.free = entry.next,
        }
        let value = make(handle);
        self.free = entry.next;
        entry.value.write(value);
        entry.generation = generation;
        self.len += 1;
        Ok(handle)
    }

    #[track_caller]
    pub fn insert_with(&mut self, make: impl FnOnce(Handle<T>) -> T) -> Handle<T> {
        match self.try_insert_with(make) {
            Ok(handle) => handle,
            Err(error) => fail(&error),
        }
    }

    #[track_caller]
    pub fn insert(&mut self, value: T) -> Handle<T> {
        self.insert_with(|_| value)
    }

    pub fn try_insert(&mut self, value: T) -> Result<Handle<T>, MemError> {
        self.try_insert_with(|_| value)
    }

    fn entry(&self, handle: Handle<T>) -> Option<&Entry<T>> {
        self.entries.get(crate::index(handle.index)).filter(|entry| entry.holds(handle))
    }

    /// The value `handle` names, if it is still there.
    #[inline]
    pub fn get(&self, handle: Handle<T>) -> Option<&T> {
        let entry = self.entry(handle)?;
        // SAFETY: `holds` checked the generations match and the entry's is odd, so it holds a
        // value.
        Some(unsafe { entry.value.assume_init_ref() })
    }

    #[inline]
    pub fn get_mut(&mut self, handle: Handle<T>) -> Option<&mut T> {
        let entry = self.entries.get_mut(crate::index(handle.index))?;
        if !entry.holds(handle) {
            return None;
        }
        // SAFETY: `holds` proves initialization and get_mut uniquely borrowed this slot.
        Some(unsafe { entry.value.assume_init_mut() })
    }

    pub fn contains(&self, handle: Handle<T>) -> bool {
        self.entry(handle).is_some()
    }

    /// The handle of the value in slot `index`, if the slot holds one: for an owner that names
    /// its values by slot alone, such as an I/O tag that completes exactly once.
    pub fn handle_at(&self, index: u32) -> Option<Handle<T>> {
        let entry = self.entries.get(crate::index(index))?;
        entry.occupied().then_some(Handle { index, generation: entry.generation, _of: PhantomData })
    }

    /// Takes the value `handle` names out; every handle to it is stale from now on.
    pub fn remove(&mut self, handle: Handle<T>) -> Option<T> {
        let entry = self.entries.get_mut(crate::index(handle.index))?;
        if !entry.holds(handle) {
            return None;
        }
        // SAFETY: `holds` proves initialization. Exclusive access lasts through the
        // non-panicking transition to an even generation, preventing a second read or drop.
        let value = unsafe { entry.value.assume_init_read() };
        if entry.generation == u32::MAX {
            // Its next generation would wrap to one an old handle may hold: retire the slot.
            entry.generation = 0;
        } else {
            entry.generation += 1;
            entry.next = self.free;
            self.free = handle.index;
        }
        self.len -= 1;
        Some(value)
    }

    /// Every value with its handle, in slot order.
    pub fn iter(&self) -> impl Iterator<Item = (Handle<T>, &T)> {
        (0..NONE).zip(self.entries.iter()).filter(|(_, entry)| entry.occupied()).map(
            |(index, entry)| {
                let handle = Handle { index, generation: entry.generation, _of: PhantomData };
                // SAFETY: the entry is occupied, so it holds a value.
                (handle, unsafe { entry.value.assume_init_ref() })
            },
        )
    }

    pub fn iter_mut(&mut self) -> impl Iterator<Item = (Handle<T>, &mut T)> {
        (0..NONE).zip(self.entries.iter_mut()).filter(|(_, entry)| entry.occupied()).map(
            |(index, entry)| {
                let handle = Handle { index, generation: entry.generation, _of: PhantomData };
                // SAFETY: the filter proves initialization and iter_mut yields disjoint slots.
                (handle, unsafe { entry.value.assume_init_mut() })
            },
        )
    }

    /// Removes every value; every handle becomes stale.
    pub fn clear(&mut self) {
        for index in (0..NONE).take(self.entries.len()) {
            if let Some(handle) = self.handle_at(index) {
                drop(self.remove(handle));
            }
        }
    }
}

// RegionColumn's slice drop glue continues with the remaining entries if a T panics.
impl<T> Drop for Entry<T> {
    fn drop(&mut self) {
        if mem::needs_drop::<T>() && self.occupied() {
            // SAFETY: odd generation means initialized and never removed. This is the
            // entry's sole drop and MaybeUninit has no drop glue for its contents.
            unsafe { self.value.assume_init_drop() };
        }
    }
}

impl<T: fmt::Debug> fmt::Debug for Slab<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}
