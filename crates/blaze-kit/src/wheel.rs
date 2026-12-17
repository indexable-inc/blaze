//! [`TimerWheel<T, A>`]: a hierarchical timing wheel over a caller's clock (Varghese and Lauck,
//! 1987, in the layout tokio's timer uses): deadlines for the scheduler's waits and the
//! watchdog, where most timers are cancelled before they fire. In place of a
//! `BinaryHeap<Reverse<(deadline, id)>>` with lazy deletion.
//!
//! Time is a `u64` count of ticks the caller defines; the wheel never reads a clock (rule 75):
//! [`TimerWheel::poll`] is told what time it is. Eleven levels of 64 slots cover every `u64`:
//! level `L`'s slot `s` holds the timers whose deadline shares `elapsed`'s bits above digit `L`
//! (a digit is 6 bits) and has digit `L` equal to `s`. A timer whose deadline is at or before
//! `elapsed` waits in a due list. Each slot is a doubly linked list through a slab of entries,
//! and each level keeps a 64-bit word of which slots are occupied.
//!
//! A poll takes from the due list first; else it finds the lowest level with an occupied slot
//! at or after `elapsed`'s digit there (its start is the earliest any timer can fire), and when
//! that start is at or before `now` moves `elapsed` to it and places that slot's timers again,
//! one level down or into the due list. A timer is moved at most once per level: 11 times in
//! all, and none for a deadline under 64 ticks away.
//!
//! # Floor
//!
//! An entry is the value plus 24 bytes (deadline, two links, a generation and its list), in a
//! slab that reuses freed entries; the wheel itself is 705 list heads and 11 words, about 2.9
//! KB. Insert and cancel are O(1): one entry and at most two neighbours' lines, one head and
//! one occupancy word. A poll that fires is O(1) amortized plus the cascades, each O(1) per
//! timer moved; a poll that fires nothing reads at most 11 occupancy words.
//!
//! # Order
//!
//! Timers placed in the wheel fire in deadline order (a level-0 slot is one tick, so ties fire
//! in the order they reached it). Timers inserted with a deadline at or before `elapsed` fire
//! first, in insertion order.
//!
//! # Measured (`examples/heaps.rs`, release, one Mac run, 2026-11-15)
//!
//! ns per timer inserted and fired, at the example's three sizes: 15.2, 18.6, 62.6 against a
//! `BinaryHeap` with a set of cancelled timers beside it: 45.8, 106.4, 126.6.

#![forbid(unsafe_code)]

use core::alloc::Allocator;
use core::any::type_name;

use blaze_int::Int;
use blaze_own::{AllocFailure, Refused, Vec};

use crate::{
    error::{fail, overflow},
    plant::{self, Plant},
    table::MOST,
};

/// Levels: 11 digits of 6 bits cover 64 bits.
const LEVELS: usize = 11;

/// Slots per level.
const SLOTS: usize = 64;

/// The list of timers already due.
const DUE: usize = LEVELS * SLOTS;

/// No entry.
const NONE: u32 = u32::MAX;

/// A timer in the wheel, to cancel it: an entry and the generation it had when made, so a
/// handle to a timer that fired or was cancelled names nothing even after its entry is reused
/// in this wheel. An entry with no generation left retires permanently.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Timer {
    index: u32,
    generation: u32,
}

struct Entry<T> {
    deadline: u64,
    prev: u32,
    /// The next entry in its list, or in the free list while free.
    next: u32,
    generation: u32,
    /// The list it is on (a slot, or [`DUE`]).
    list: u32,
    /// `None` while free.
    value: Option<T>,
}

/// Timers holding `T`, in `A` (see the module).
pub struct TimerWheel<T, A: Allocator> {
    entries: Vec<Entry<T>, A>,
    free: u32,
    /// Entries on the free list, excluding permanently retired slots.
    free_count: usize,
    heads: [u32; DUE + 1],
    occupied: [u64; LEVELS],
    elapsed: u64,
    len: usize,
}

impl<T, A: Allocator> TimerWheel<T, A> {
    /// An empty wheel at time `now`.
    pub fn new_in(now: u64, alloc: A) -> TimerWheel<T, A> {
        TimerWheel {
            entries: Vec::new_in(alloc),
            free: NONE,
            free_count: 0,
            heads: [NONE; DUE + 1],
            occupied: [0; LEVELS],
            elapsed: now,
            len: 0,
        }
    }

    /// Timers waiting.
    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The latest time the wheel has reached.
    pub fn elapsed(&self) -> u64 {
        self.elapsed
    }

    /// Room for `additional` more timers without allocating.
    pub fn try_reserve(&mut self, additional: usize) -> Result<(), AllocFailure> {
        let needed = additional.saturating_sub(self.free_count);
        if needed > blaze_int::idx(MOST).saturating_sub(self.entries.len()) {
            return Err(overflow(type_name::<Self>(), self.entries.len(), needed));
        }
        self.entries.try_reserve(needed)
    }

    /// The list a timer of `deadline` goes on now.
    #[inline]
    fn place(&self, deadline: u64) -> usize {
        if deadline <= self.elapsed {
            return DUE;
        }
        let masked = (self.elapsed ^ deadline) | 63;
        let level = (63 - masked.leading_zeros()) / 6;
        let slot = (deadline >> (6 * level)) & 63;
        blaze_int::idx(level) * SLOTS + slot.truncate_to::<usize>()
    }

    /// Append in FIFO order, including during cascades. The head's prev stores the tail.
    #[inline]
    fn link(&mut self, at: u32, list: usize) -> Option<&mut Entry<T>> {
        let head = self.heads.get_mut(list)?;
        let occupied = if list == DUE { None } else { Some(self.occupied.get_mut(list / SLOTS)?) };
        // Validate the destination before publishing the new links.
        self.entries.get(blaze_int::idx(at))?;
        let prev = if *head == NONE {
            *head = at;
            at
        } else {
            let tail = self.entries.get(blaze_int::idx(*head))?.prev;
            self.entries.get_mut(blaze_int::idx(tail))?.next = at;
            self.entries.get_mut(blaze_int::idx(*head))?.prev = at;
            tail
        };
        let entry = self.entries.get_mut(blaze_int::idx(at))?;
        entry.prev = prev;
        entry.next = NONE;
        entry.list = list.truncate_to::<u32>();
        if let Some(bits) = occupied {
            *bits |= 1 << (list % SLOTS);
        }
        Some(entry)
    }

    /// Takes entry `at` off its list.
    #[inline]
    fn unlink(&mut self, at: u32) -> Option<()> {
        let entry = self.entries.get(blaze_int::idx(at))?;
        let (prev, next, list) = (entry.prev, entry.next, blaze_int::idx(entry.list));
        let head = self.heads.get_mut(list)?;
        if next != NONE {
            self.entries.get(blaze_int::idx(next))?;
        }
        if at == *head {
            if next == NONE && list < DUE {
                *self.occupied.get_mut(list / SLOTS)? &= !(1 << (list % SLOTS));
            }
            *head = next;
        } else {
            self.entries.get(blaze_int::idx(prev))?;
            if next == NONE {
                self.entries.get_mut(blaze_int::idx(*head))?.prev = prev;
            }
            self.entries.get_mut(blaze_int::idx(prev))?.next = next;
        }
        if next != NONE {
            self.entries.get_mut(blaze_int::idx(next))?.prev = prev;
        }
        Some(())
    }

    /// Adds a timer firing at `deadline` (at once when it is at or before
    /// [`TimerWheel::elapsed`]); refused with the value back and nothing changed.
    pub fn try_insert(&mut self, deadline: u64, value: T) -> Result<Timer, Refused<T>> {
        let len = self.entries.len();
        if self.free == NONE {
            let raw = match len.narrow::<u32>() {
                Ok(raw) if raw < MOST => raw,
                Ok(_) | Err(_) => return Err(Refused { value, why: overflow(type_name::<Self>(), len, 1) }),
            };
            if let Err(why) = self.entries.try_reserve(1) {
                return Err(Refused { value, why });
            }
            self.entries.push(Entry { deadline, prev: NONE, next: NONE, generation: 0, list: 0, value: None });
            self.free = raw;
            self.free_count += 1;
        }
        let at = self.free;
        let Some(free) = self.entries.get(blaze_int::idx(at)) else {
            return Err(Refused { value, why: overflow(type_name::<Self>(), len, 1) });
        };
        let next = free.next;
        let list = self.place(deadline);
        let Some(entry) = self.link(at, list) else {
            return Err(Refused { value, why: overflow(type_name::<Self>(), len, 1) });
        };
        entry.deadline = deadline;
        entry.value = Some(value);
        let generation = entry.generation;
        self.free = next;
        self.free_count -= 1;
        self.len += 1;
        Ok(Timer { index: at, generation })
    }

    /// [`TimerWheel::try_insert`], panicking with the refusal.
    pub fn insert(&mut self, deadline: u64, value: T) -> Timer {
        match self.try_insert(deadline, value) {
            Ok(timer) => timer,
            Err(refused) => fail(refused.why),
        }
    }

    /// Frees entry `at` (off its list already), giving its value back.
    fn release(&mut self, at: u32) -> Option<T> {
        let free = self.free;
        let entry = self.entries.get_mut(blaze_int::idx(at))?;
        let value = entry.value.take()?;
        if let Some(next_generation) = entry.generation.checked_add(1) {
            entry.generation = next_generation;
            entry.next = free;
            self.free = at;
            self.free_count += 1;
        }
        self.len = self.len.saturating_sub(1);
        Some(value)
    }

    /// Whether `timer` still waits.
    pub fn contains(&self, timer: Timer) -> bool {
        self.entries
            .get(blaze_int::idx(timer.index))
            .is_some_and(|entry| entry.generation == timer.generation && entry.value.is_some())
    }

    /// The deadline of `timer`, while it waits.
    pub fn deadline(&self, timer: Timer) -> Option<u64> {
        let entry = self.entries.get(blaze_int::idx(timer.index))?;
        (entry.generation == timer.generation && entry.value.is_some()).then_some(entry.deadline)
    }

    /// Takes `timer` out before it fires; its value, or `None` when it fired or was cancelled.
    pub fn cancel(&mut self, timer: Timer) -> Option<T> {
        if !self.contains(timer) {
            return None;
        }
        self.unlink(timer.index)?;
        self.release(timer.index)
    }

    /// The lowest level's earliest occupied slot at or after `elapsed`, and its start.
    fn next_slot(&self) -> Option<(usize, u64)> {
        for (level, &occupied) in self.occupied.iter().enumerate() {
            let shift = 6 * level;
            let digit = (self.elapsed >> shift) & 63;
            let bits = occupied & (!0u64 << digit);
            if bits == 0 {
                continue;
            }
            let slot = blaze_int::idx(bits.trailing_zeros());
            let above = shift + 6;
            let base = if above >= 64 { 0 } else { self.elapsed & !((1u64 << above) - 1) };
            let start = base + (slot.widen_to::<u64>() << shift);
            return Some((level * SLOTS + slot, start));
        }
        None
    }

    /// A lower bound on the earliest deadline waiting: the time to poll next. `None` when no
    /// timer waits.
    pub fn next_deadline(&self) -> Option<u64> {
        if *self.heads.last()? != NONE {
            return Some(self.elapsed);
        }
        self.next_slot().map(|(_, start)| start.max(self.elapsed))
    }

    /// A timer due at `now` and its value, or `None` when none is; the wheel moves to `now`.
    /// Call until `None` to fire all. An earlier clock reading returns `None` without advancing.
    #[track_caller]
    pub fn poll(&mut self, now: u64) -> Option<(Timer, T)> {
        if now < self.elapsed {
            return None;
        }
        loop {
            let due = *self.heads.last()?;
            if due != NONE {
                self.unlink(due)?;
                let generation = self.entries.get(blaze_int::idx(due))?.generation;
                let value = self.release(due)?;
                return Some((Timer { index: due, generation }, value));
            }
            let Some((list, start)) = self.next_slot() else {
                self.elapsed = now;
                return None;
            };
            if start > now {
                self.elapsed = now;
                return None;
            }
            self.elapsed = if plant::on(Plant::WheelCascadesLate) { now } else { start.max(self.elapsed) };
            // Place the slot's timers again from the new `elapsed`: lower, or due.
            let mut at = core::mem::replace(self.heads.get_mut(list)?, NONE);
            *self.occupied.get_mut(list / SLOTS)? &= !(1 << (list % SLOTS));
            while at != NONE {
                let (next, deadline) = {
                    let entry = self.entries.get(blaze_int::idx(at))?;
                    (entry.next, entry.deadline)
                };
                let to = self.place(deadline);
                self.link(at, to)?;
                at = next;
            }
        }
    }

    /// Drops every timer, the room kept; their handles name nothing after (the entries stay,
    /// free, with their generations raised).
    pub fn clear(&mut self) {
        // Complete each transition before dropping T, even if its destructor unwinds.
        for list in 0..=DUE {
            while let Some(&at) = self.heads.get(list) {
                if at == NONE {
                    break;
                }
                if self.unlink(at).is_none() {
                    return;
                }
                drop(self.release(at));
            }
        }
    }
}
