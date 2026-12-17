//! The wheel as it was before its timers moved onto a `blaze_mem::Slab`: links and values in
//! two `Vec`s with a free list of their own. Kept only as the reference the slab-backed wheel
//! is compared with.

use blaze_own::LenIdx as _;

const BITS: u32 = 6;
const SLOTS: usize = 1 << BITS;
const LEVELS: usize = 11;
const NIL: u32 = u32::MAX;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) struct Handle {
    index: u32,
    generation: u32,
}

#[derive(Clone, Copy)]
struct Link {
    deadline: u64,
    prev: u32,
    next: u32,
    generation: u32,
    slot: u32,
}

#[derive(Clone, Copy)]
struct List {
    head: u32,
    tail: u32,
}

const EMPTY: List = List { head: NIL, tail: NIL };

pub(super) struct Wheel<T> {
    now: u64,
    occupied: [u64; LEVELS],
    slots: Box<[List; LEVELS * SLOTS]>,
    links: Vec<Link>,
    values: Vec<Option<T>>,
    free: u32,
    len: usize,
    soonest: Option<u64>,
}

impl<T> Wheel<T> {
    pub(super) fn new() -> Wheel<T> {
        Wheel {
            now: 0,
            occupied: [0; LEVELS],
            // alloc: the old wheel, kept only as the differential test's oracle.
            slots: Box::new([EMPTY; LEVELS * SLOTS]), // alloc: the test oracle's.
            links: Vec::new(),                        // alloc: the test oracle's.
            values: Vec::new(),
            free: NIL,
            len: 0,
            soonest: None,
        }
    }

    pub(super) fn len(&self) -> usize {
        self.len
    }

    pub(super) fn now(&self) -> u64 {
        self.now
    }

    pub(super) fn insert(&mut self, deadline: u64, value: T) -> Handle {
        let deadline = deadline.max(self.now);
        let index = match self.free {
            NIL => {
                let index = u32::try_from(self.links.len()).expect("fewer than 2^32 timers");
                self.links.push(Link { deadline, prev: NIL, next: NIL, generation: 0, slot: NIL });
                self.values.push(Some(value));
                index
            }
            index => {
                self.free = self.links[index.to_usize()].next;
                self.links[index.to_usize()].deadline = deadline;
                self.values[index.to_usize()] = Some(value);
                index
            }
        };
        self.place(index);
        self.len += 1;
        self.soonest = match (self.len, self.soonest) {
            (1, _) => Some(deadline),
            (_, Some(soonest)) => Some(soonest.min(deadline)),
            (_, None) => None,
        };
        Handle { index, generation: self.links[index.to_usize()].generation }
    }

    pub(super) fn deadline(&self, handle: Handle) -> Option<u64> {
        self.live(handle).then(|| self.links[handle.index.to_usize()].deadline)
    }

    pub(super) fn cancel(&mut self, handle: Handle) -> Option<T> {
        if !self.live(handle) {
            return None;
        }
        let index = handle.index;
        let deadline = self.links[index.to_usize()].deadline;
        self.unlink(index);
        if self.soonest == Some(deadline) {
            self.soonest = None;
        }
        Some(self.release(index))
    }

    pub(super) fn next_deadline(&mut self) -> Option<u64> {
        if self.len == 0 {
            return None;
        }
        if let Some(soonest) = self.soonest {
            return Some(soonest);
        }
        let (level, slot) = self.first().expect("a timer is in the wheel");
        let soonest = match level {
            0 => self.start(0, slot),
            _ => {
                let mut soonest = u64::MAX;
                let mut at = self.slots[level * SLOTS + slot].head;
                while at != NIL {
                    let link = &self.links[at.to_usize()];
                    soonest = soonest.min(link.deadline);
                    at = link.next;
                }
                soonest
            }
        };
        self.soonest = Some(soonest);
        Some(soonest)
    }

    pub(super) fn advance(&mut self, to: u64, mut fire: impl FnMut(u64, T)) {
        while let Some((level, slot)) = self.first() {
            let start = self.start(level, slot);
            if start > to {
                break;
            }
            self.now = start;
            let list = core::mem::replace(&mut self.slots[level * SLOTS + slot], EMPTY);
            self.occupied[level] &= !(1 << slot);
            let mut at = list.head;
            while at != NIL {
                let next = self.links[at.to_usize()].next;
                match level {
                    0 => {
                        let deadline = self.links[at.to_usize()].deadline;
                        if self.soonest.is_some_and(|it| it <= deadline) {
                            self.soonest = None;
                        }
                        let value = self.release(at);
                        fire(deadline, value);
                    }
                    _ => self.place(at),
                }
                at = next;
            }
        }
        self.now = self.now.max(to);
    }

    fn live(&self, handle: Handle) -> bool {
        self.links
            .get(handle.index.to_usize())
            .is_some_and(|it| it.generation == handle.generation && it.slot != NIL)
    }

    fn first(&self) -> Option<(usize, usize)> {
        let level = self.occupied.iter().position(|&it| it != 0)?;
        Some((level, self.occupied[level].trailing_zeros().to_usize()))
    }

    fn start(&self, level: usize, slot: usize) -> u64 {
        let shift = BITS * u32::try_from(level).expect("eleven levels");
        let above = u64::MAX.checked_shl(shift + BITS).unwrap_or(0);
        (self.now & above) | (u64::try_from(slot).expect("64 slots") << shift)
    }

    fn place(&mut self, index: u32) {
        let deadline = self.links[index.to_usize()].deadline;
        let mask = (1u64 << BITS) - 1;
        let differ = (self.now ^ deadline) | mask;
        let level = (63 - differ.leading_zeros()) / BITS;
        let slot = usize::try_from((deadline >> (BITS * level)) & mask).expect("six-bit slot");
        let level = level.to_usize();
        let at = level * SLOTS + slot;
        let tail = self.slots[at].tail;
        let link = &mut self.links[index.to_usize()];
        link.prev = tail;
        link.next = NIL;
        link.slot = u32::try_from(at).expect("eleven levels of 64 slots");
        match tail {
            NIL => self.slots[at].head = index,
            tail => self.links[tail.to_usize()].next = index,
        }
        self.slots[at].tail = index;
        self.occupied[level] |= 1 << slot;
    }

    fn unlink(&mut self, index: u32) {
        let Link { prev, next, slot, .. } = self.links[index.to_usize()];
        let list = &mut self.slots[slot.to_usize()];
        match prev {
            NIL => list.head = next,
            prev => self.links[prev.to_usize()].next = next,
        }
        match next {
            NIL => list.tail = prev,
            next => self.links[next.to_usize()].prev = prev,
        }
        if list.head == NIL {
            self.occupied[slot.to_usize() / SLOTS] &= !(1 << (slot.to_usize() % SLOTS));
        }
    }

    fn release(&mut self, index: u32) -> T {
        let link = &mut self.links[index.to_usize()];
        link.slot = NIL;
        link.generation = link.generation.wrapping_add(1);
        link.next = self.free;
        self.free = index;
        self.len -= 1;
        self.values[index.to_usize()].take().expect("a timer in the wheel has its value")
    }
}
