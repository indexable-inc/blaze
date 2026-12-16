//! The unbounded queue: a linked list of blocks of `CAP` slots.
//!
//! The head and the tail are each a position, an index and the block it is in. An index
//! counts slots in steps of `1 << SHIFT`, `LAP = CAP + 1` steps a block: offset `CAP` of a
//! lap is no slot but the moment a push installs the next block, which the others wait out.
//! The head's low bit (`HAS_NEXT`) says the head's block is not the last, so a pop need not
//! read the tail to know the queue is not empty.
//!
//! A slot's state is three bits: `WRITE` once its push wrote the value, `READ` once its pop
//! read it, `DESTROY` once the block's freeing reached it while it was still being read. The
//! pop of a block's last slot starts the free (block by block, readers finish in any order):
//! it walks the other slots, and the first it finds unread is marked `DESTROY` and left to
//! finish the free when its reader sets `READ`.

use alloc::alloc::Global;
use core::alloc::{Allocator, Layout};
use core::{cell::UnsafeCell, fmt, marker::PhantomData, mem::MaybeUninit, ptr};

use blaze_own::{
    Box,
    planted::{NoPlant, Planted},
};
use blaze_spin::SpinWait;

use crate::{
    Padded, QueuePlant,
    sync::{
        self,
        atomic::{self, AtomicPtr, AtomicUsize, Ordering},
    },
};

const WRITE: usize = 1;
const READ: usize = 2;
const DESTROY: usize = 4;

/// The head's bit that says its block is not the last.
const HAS_NEXT: usize = 1;
/// An index's steps are this far apart, below them the head's `HAS_NEXT`.
const SHIFT: usize = 1;

struct Slot<T> {
    value: UnsafeCell<MaybeUninit<T>>,
    state: AtomicUsize,
}

impl<T> Slot<T> {
    fn wait_write(&self) {
        SpinWait::until("a value a SegQueue push is writing", || {
            self.state.load(Ordering::Acquire) & WRITE != 0
        });
    }
}

struct Block<T, const CAP: usize> {
    next: AtomicPtr<Block<T, CAP>>,
    slots: [Slot<T>; CAP],
}

impl<T, const CAP: usize> Block<T, CAP> {
    /// A block of empty slots, in `alloc`.
    fn new_in<A: Allocator>(alloc: A) -> Box<Block<T, CAP>, A> {
        // A caller-selected CAP can put the whole block beyond the stack limit.
        let layout = Layout::new::<Self>();
        let block = match alloc.allocate(layout) {
            Ok(bytes) => bytes.cast::<Self>(),
            Err(_) => panic!("blaze_queue: allocation refused for SegQueue block {layout:?}"),
        };
        // Own the allocation even during initialization. Both atomic constructors
        // are const, and no payload is initialized or needs dropping here.
        // SAFETY: MaybeUninit has the block's layout and permits the fresh bytes.
        let mut storage = unsafe { Box::from_non_null_in(block.cast::<MaybeUninit<Self>>(), alloc) };
        let raw = MaybeUninit::as_mut_ptr(&mut *storage);
        // SAFETY: fresh, aligned storage for this exact block. Initialize each
        // atomic in place without forming a reference to an uninitialized block.
        // UnsafeCell<MaybeUninit<T>> permits uninitialized payload bytes.
        unsafe {
            ptr::addr_of_mut!((*raw).next).write(AtomicPtr::new(ptr::null_mut()));
            for at in 0..CAP {
                ptr::addr_of_mut!((*raw).slots[at].state).write(AtomicUsize::new(0));
            }
            let (initialized, alloc) = Box::into_raw_with_allocator(storage);
            Box::from_raw_in(initialized.cast::<Self>(), alloc)
        }
    }

    /// The next block, which the push that filled this one's last slot is installing.
    fn wait_next(&self) -> *mut Block<T, CAP> {
        let mut next = ptr::null_mut();
        SpinWait::until("the next block a SegQueue push is linking", || {
            next = self.next.load(Ordering::Acquire);
            !next.is_null()
        });
        next
    }

    /// Frees `this` once every slot from `start` has been read, else leaves the first unread
    /// one marked to free it when its reader is done.
    ///
    /// # Safety
    ///
    /// `this` is a block every slot below `start` of which has been read, its last slot's
    /// pop has started its free, and no push reaches it again; it was allocated in `alloc`
    /// (the queue's allocator).
    unsafe fn destroy<A: Allocator>(
        this: *mut Block<T, CAP>,
        start: usize,
        alloc: A,
        plant: impl Planted<QueuePlant>,
    ) {
        let ask = !plant.has(QueuePlant::FreeUnasked);
        // The last slot is the one whose pop started this: it is read.
        if ask {
            for at in start..CAP - 1 {
                // SAFETY: the block is not freed yet: its free is this call's.
                let slot = unsafe { &(*this).slots[at] };
                // Not read yet: its reader frees the block when done.
                if slot.state.load(Ordering::Acquire) & READ == 0
                    && slot.state.fetch_or(DESTROY, Ordering::AcqRel) & READ == 0
                {
                    return;
                }
            }
        }
        for at in 0..CAP {
            // SAFETY: storage is still live. The plant may have concurrent readers,
            // so obtain only the address, without claiming exclusive ownership.
            let cell = unsafe { ptr::addr_of_mut!((*this).slots[at].value) };
            sync::freed(UnsafeCell::raw_get(cell));
        }
        // The plant's free is the model's alone: the bytes stay, so what the model reports is
        // the read after it, not a crash of the test. (`ask` is always true under `NoPlant`.)
        if !ask {
            return;
        }
        // SAFETY: every slot has been read and this is the block's one free.
        drop(unsafe { Box::from_raw_in(this, alloc) });
    }
}

/// A position: an index and the block it is in.
struct Position<T, const CAP: usize> {
    snapshots: crate::Snapshots,
    index: AtomicUsize,
    block: AtomicPtr<Block<T, CAP>>,
}

/// An unbounded queue of `T` that any number of threads push to and pop from, in blocks of
/// `CAP` slots (a test's model uses a small one, so its executions reach a block's end), each
/// block in `A` (no default: D170 C1). Shared between threads, `A` is `Send + Sync` (a
/// `SharedAlloc`).
pub struct SegQueue<T, A: Allocator, const CAP: usize = 31> {
    head: Padded<Position<T, CAP>>,
    tail: Padded<Position<T, CAP>>,
    alloc: A,
    _values: PhantomData<T>,
}

// SAFETY: a value moves from the thread that pushed it to the thread that pops it (`T: Send`),
// and each slot is reached by its one push and then its one pop, as its state orders; blocks
// are made and freed in `A` by any thread that pushes or pops (`A: Send + Sync`).
unsafe impl<T: Send, A: Allocator + Send, const CAP: usize> Send for SegQueue<T, A, CAP> {}
// SAFETY: as above: a `&SegQueue` allocates and frees blocks through `&A` from any thread.
unsafe impl<T: Send, A: Allocator + Sync, const CAP: usize> Sync for SegQueue<T, A, CAP> {}

impl<T, const CAP: usize> SegQueue<T, Global, CAP> {
    /// An empty queue on the global heap.
    ///
    /// Deprecated: the global heap is an ambient allocator (D170 C1). Use
    /// [`SegQueue::new_in`] with the caller's allocator. Kept for this wave's callers alone
    /// (the module doc of the crate lists them).
    pub const fn new() -> SegQueue<T, Global, CAP> {
        SegQueue::new_in(Global)
    }
}

impl<T, A: Allocator, const CAP: usize> SegQueue<T, A, CAP> {
    /// An empty queue whose blocks come from `alloc`. Its first block is allocated by its
    /// first push. Panics if the block cannot contain a slot and a representable sentinel.
    pub const fn new_in(alloc: A) -> SegQueue<T, A, CAP> {
        assert!(CAP > 0 && CAP < (usize::MAX >> SHIFT), "invalid SegQueue block capacity");
        SegQueue {
            head: Padded(Position {
                snapshots: crate::Snapshots::new(),
                index: AtomicUsize::new(0),
                block: AtomicPtr::new(ptr::null_mut()),
            }),
            tail: Padded(Position {
                snapshots: crate::Snapshots::new(),
                index: AtomicUsize::new(0),
                block: AtomicPtr::new(ptr::null_mut()),
            }),
            alloc,
            _values: PhantomData,
        }
    }
}

// Every block is made and freed through `&A` (the queue's own allocator, borrowed), so nothing
// here asks `A: Clone`, and `Drop` frees the same way.
impl<T, A: Allocator, const CAP: usize> SegQueue<T, A, CAP> {
    const LAP: usize = CAP + 1;
    // Only complete blocks fit in the counter. A machine-word wrap in the
    // middle of a block would give the same slot to two different pushes.
    const STEPS: usize = ((usize::MAX >> SHIFT) + 1) / Self::LAP * Self::LAP;

    fn advance(index: usize) -> usize {
        if index >> SHIFT == Self::STEPS - 1 {
            index & HAS_NEXT
        } else {
            index + (1 << SHIFT)
        }
    }

    // At a sentinel the last slot is already counted, just as at the
    // following block's start. Convert both to the same logical position.
    fn position(index: usize) -> usize {
        let step = index >> SHIFT;
        if step == Self::STEPS - 1 { 0 } else { step - step / Self::LAP }
    }

    /// Pushes `value`, allocating a block in the queue's allocator when the last is full.
    ///
    /// # Panics
    ///
    /// When the allocator refuses a block (blaze-own's rule for a method without `try_`).
    pub fn push(&self, value: T) {
        let mut next_block = None;
        loop {
            let mut pin = self.tail.snapshots.pin();
            let tail = self.tail.index.load(Ordering::Acquire);
            let block = self.tail.block.load(Ordering::Acquire);
            let offset = (tail >> SHIFT) % Self::LAP;
            if offset == CAP {
                // Another push is installing the next block.
                drop(pin);
                SpinWait::until("the next block a SegQueue push is installing", || {
                    self.tail.index.load(Ordering::Acquire) != tail
                });
                continue;
            }
            // This push may fill the block: have the next one ready before taking the slot,
            // so the others wait for a store and not an allocation.
            if offset + 1 == CAP && next_block.is_none() {
                drop(pin);
                next_block = Some(Block::<T, CAP>::new_in(&self.alloc));
                continue;
            }
            if block.is_null() {
                drop(pin);
                // The first push: install the first block.
                let (new, _) =
                    Box::into_raw_with_allocator(Block::<T, CAP>::new_in(&self.alloc));
                if self
                    .tail
                    .block
                    .compare_exchange(block, new, Ordering::Release, Ordering::Relaxed)
                    .is_ok()
                {
                    self.head.block.store(new, Ordering::Release);
                } else {
                    // SAFETY: `new` is this push's, published nowhere: keep it for the next.
                    next_block = Some(unsafe { Box::from_raw_in(new, &self.alloc) });
                }
                continue;
            }
            let new_tail = Self::advance(tail);
            if new_tail >> SHIFT == Self::STEPS - 1 && !pin.try_close() {
                continue;
            }
            match self.tail.index.compare_exchange_weak(
                tail,
                new_tail,
                Ordering::SeqCst,
                Ordering::Acquire,
            ) {
                Ok(_) => {
                    if offset + 1 == CAP {
                        // The block is full: install the next and skip the lap's last step.
                        let (next, _) =
                            Box::into_raw_with_allocator(next_block.take().expect("made above"));
                        self.tail.block.store(next, Ordering::Release);
                        self.tail.index.store(Self::advance(new_tail), Ordering::SeqCst);
                        // SAFETY: `block` is not freed before its last slot is read, which
                        // is not before the value below is written.
                        unsafe { (*block).next.store(next, Ordering::Release) };
                    }
                    // SAFETY: the tail's step at `offset` of `block` is this push's: its slot
                    // is written by no one else and read by no pop before `WRITE` is set.
                    let slot = unsafe { &(*block).slots[offset] };
                    let at = slot.value.get();
                    sync::wrote(at);
                    // SAFETY: as above.
                    unsafe { at.write(MaybeUninit::new(value)) };
                    slot.state.fetch_or(WRITE, Ordering::Release);
                    return;
                }
                Err(_) => continue,
            }
        }
    }

    pub fn pop(&self) -> Option<T> {
        self.pop_with(NoPlant)
    }

    /// [`SegQueue::pop`] with a plant (`NoPlant` outside the model tests).
    pub(crate) fn pop_with(&self, plant: impl Planted<QueuePlant>) -> Option<T> {
        loop {
            let mut pin = self.head.snapshots.pin();
            let head = self.head.index.load(Ordering::Acquire);
            let block = self.head.block.load(Ordering::Acquire);
            let offset = (head >> SHIFT) % Self::LAP;
            // A block switch holds the admission gate across both stores.
            let mut new_head = Self::advance(head);
            if new_head & HAS_NEXT == 0 {
                atomic::fence(Ordering::SeqCst);
                let tail = self.tail.index.load(Ordering::Relaxed);
                if head >> SHIFT == tail >> SHIFT {
                    if self.head.index.load(Ordering::SeqCst) == head {
                        return None;
                    }
                    continue;
                }
                // Head and tail in different blocks: the head's is not the last.
                if (head >> SHIFT) / Self::LAP != (tail >> SHIFT) / Self::LAP {
                    new_head |= HAS_NEXT;
                }
            }
            if block.is_null() {
                // The first push has taken the tail but not yet published its block.
                drop(pin);
                SpinWait::until("the first block of a SegQueue", || {
                    !self.head.block.load(Ordering::Acquire).is_null()
                });
                continue;
            }
            // Wait before claiming anything: a timeout must leave the item
            // reachable and the head outside the transition sentinel.
            // SAFETY: retiring this block requires draining all head snapshots.
            let slot = unsafe { &(*block).slots[offset] };
            slot.wait_write();
            let next = if offset + 1 == CAP {
                if !pin.try_close() {
                    continue;
                }
                // SAFETY: still pinned. WRITE follows publication of this link.
                unsafe { (*block).wait_next() }
            } else {
                ptr::null_mut()
            };
            match self.head.index.compare_exchange_weak(
                head,
                new_head,
                Ordering::SeqCst,
                Ordering::Acquire,
            ) {
                Ok(_) => {
                    if offset + 1 == CAP {
                        let mut next_index = Self::advance(new_head & !HAS_NEXT);
                        // SAFETY: `next` is the head's block from here: freed only after its
                        // own last slot is read, which is after this.
                        if !unsafe { (*next).next.load(Ordering::Relaxed) }.is_null() {
                            next_index |= HAS_NEXT;
                        }
                        self.head.block.store(next, Ordering::Release);
                        self.head.index.store(next_index, Ordering::SeqCst);
                    }
                    drop(pin);
                    // SAFETY: the head's step at `offset` of `block` is this pop's: no other
                    // pop takes the slot, and the block is freed only once it is read.
                    let at = slot.value.get();
                    sync::read(at);
                    // SAFETY: `WRITE` (acquired above) says the push wrote it.
                    let value = unsafe { at.read().assume_init() };
                    if offset + 1 == CAP {
                        // SAFETY: the last slot read: the block's free starts here.
                        unsafe { Block::destroy(block, 0, &self.alloc, plant) };
                    } else if slot.state.fetch_or(READ, Ordering::AcqRel) & DESTROY != 0 {
                        // The free reached this slot while it was read: go on with it.
                        // SAFETY: every slot below has been read (the free passed them).
                        unsafe { Block::destroy(block, offset + 1, &self.alloc, plant) };
                    }
                    return Some(value);
                }
                Err(_) => continue,
            }
        }
    }

    /// Whether it held nothing at one moment.
    #[inline]
    #[blaze::max_complexity(O(1))]
    pub fn is_empty(&self) -> bool {
        let _pin = self.head.snapshots.pin();
        let head = self.head.index.load(Ordering::SeqCst);
        let tail = self.tail.index.load(Ordering::SeqCst);
        Self::position(head) == Self::position(tail) && self.head.index.load(Ordering::SeqCst) == head
    }

    /// The values in it at one moment: a tail read twice the same around a head.
    pub fn len(&self) -> usize {
        let mut spin = SpinWait::new();
        loop {
            let pin = self.tail.snapshots.pin();
            let tail = self.tail.index.load(Ordering::SeqCst);
            let head = self.head.index.load(Ordering::SeqCst);
            if self.tail.index.load(Ordering::SeqCst) == tail {
                let first = Self::position(head);
                let last = Self::position(tail);
                let period = Self::STEPS / Self::LAP * CAP;
                return if first <= last { last - first } else { period - first + last };
            }
            // The tail moved between the two looks: back off before the next.
            drop(pin);
            spin.relax();
        }
    }
}

/// Deprecated with [`SegQueue::new`] (the global heap is ambient): kept for this wave's callers.
impl<T, const CAP: usize> Default for SegQueue<T, Global, CAP> {
    fn default() -> SegQueue<T, Global, CAP> {
        SegQueue::new()
    }
}

impl<T, A: Allocator, const CAP: usize> Drop for SegQueue<T, A, CAP> {
    fn drop(&mut self) {
        let mut block = self.head.block.load(Ordering::Relaxed);
        // Under `&mut self`, when `T` needs no drop (outside the model checker), walk and free
        // only the linked blocks (O(N / CAP)) instead of stepping every slot individually.
        #[cfg(not(blaze_check))]
        if !core::mem::needs_drop::<T>() {
            crate::drain_on_unwind(|| {
                while !block.is_null() {
                    let old = block;
                    // SAFETY: exclusive access to the linked blocks through `&mut self`.
                    block = unsafe { (*old).next.load(Ordering::Relaxed) };
                    // SAFETY: this block was allocated through `&self.alloc` and is unlinked.
                    drop(unsafe { Box::from_raw_in(old, &self.alloc) });
                }
            });
            return;
        }
        let mut head = self.head.index.load(Ordering::Relaxed) & !((1 << SHIFT) - 1);
        let tail = self.tail.index.load(Ordering::Relaxed) & !((1 << SHIFT) - 1);
        // `&mut self`: no push or pop is under way, so every slot from the head to the tail
        // holds a written value, and every block from the head's on is this queue's alone.
        crate::drain_on_unwind(|| {
            while head != tail {
                let offset = (head >> SHIFT) % Self::LAP;
                // Advance before running a destructor so unwinding resumes at the next slot.
                head = Self::advance(head);
                if offset < CAP {
                    // SAFETY: as above.
                    let at = unsafe { (*block).slots[offset].value.get() };
                    sync::read(at);
                    // SAFETY: as above.
                    unsafe { (*at).assume_init_drop() };
                } else {
                    let old = block;
                    // SAFETY: as above.
                    block = unsafe { (*old).next.load(Ordering::Relaxed) };
                    // SAFETY: as above; the block was made through `&self.alloc`.
                    drop(unsafe { Box::from_raw_in(old, &self.alloc) });
                }
            }
            if !block.is_null() {
                let last = core::mem::replace(&mut block, ptr::null_mut());
                // SAFETY: as above.
                drop(unsafe { Box::from_raw_in(last, &self.alloc) });
            }
        });
    }
}

impl<T, A: Allocator, const CAP: usize> fmt::Debug for SegQueue<T, A, CAP> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SegQueue").field("len", &self.len()).finish()
    }
}

/// The values of a [`SegQueue`] taken by value, in order: what is left of it when it ends.
pub struct IntoIter<T, A: Allocator, const CAP: usize = 31>(SegQueue<T, A, CAP>);

impl<T, A: Allocator, const CAP: usize> IntoIterator for SegQueue<T, A, CAP> {
    type Item = T;
    type IntoIter = IntoIter<T, A, CAP>;

    fn into_iter(self) -> IntoIter<T, A, CAP> {
        IntoIter(self)
    }
}

impl<T, A: Allocator, const CAP: usize> Iterator for IntoIter<T, A, CAP> {
    type Item = T;

    fn next(&mut self) -> Option<T> {
        self.0.pop()
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let len = self.0.len();
        (len, Some(len))
    }
}

impl<T, A: Allocator, const CAP: usize> ExactSizeIterator for IntoIter<T, A, CAP> {}

impl<T, A: Allocator, const CAP: usize> fmt::Debug for IntoIter<T, A, CAP> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("IntoIter").field(&self.0).finish()
    }
}

#[cfg(all(test, not(blaze_check)))]
#[test]
fn non_power_of_two_lap_wraps_only_between_blocks() {
    let queue = SegQueue::<usize, _, 2>::new_in(blaze_own::testing::heap().shared());
    let steps = ((usize::MAX >> SHIFT) + 1) / 3 * 3;
    let start = (steps - 3) << SHIFT;
    queue.head.index.store(start, Ordering::Relaxed);
    queue.tail.index.store(start, Ordering::Relaxed);
    for value in 0..5 {
        queue.push(value);
        assert_eq!(queue.len(), value + 1);
    }
    for value in 0..5 {
        assert_eq!(queue.pop(), Some(value));
        assert_eq!(queue.len(), 4 - value);
    }
    assert!(queue.is_empty());
}

#[cfg(all(test, blaze_check))]
#[test]
fn model_competing_pushes_and_pops_at_rollover() {
    use blaze_check::{model, sync::Arc, thread};
    model(|| {
        let queue = Arc::new(SegQueue::<u32, _, 2>::new_in(blaze_own::testing::heap().shared()));
        let steps = ((usize::MAX >> SHIFT) + 1) / 3 * 3;
        let start = (steps - 3) << SHIFT;
        queue.head.index.store(start, Ordering::Relaxed);
        queue.tail.index.store(start, Ordering::Relaxed);
        queue.push(0);
        let other = queue.clone();
        let worker = thread::spawn(move || {
            other.push(1);
            other.pop()
        });
        queue.push(2);
        let mut got = [queue.pop(), worker.join().unwrap(), queue.pop()];
        got.sort_unstable();
        assert_eq!(got, [Some(0), Some(1), Some(2)]);
        assert!(queue.is_empty());
    });
}

#[cfg(all(test, not(blaze_check)))]
#[test]
#[should_panic(expected = "invalid SegQueue block capacity")]
fn zero_capacity_has_no_writable_slot() {
    let _queue = SegQueue::<(), _, 0>::new_in(blaze_own::testing::heap().shared());
}

#[cfg(all(test, not(blaze_check)))]
#[test]
fn large_blocks_are_initialized_in_the_allocator() {
    let queue = SegQueue::<u64, _, 262144>::new_in(blaze_own::testing::heap().shared());
    queue.push(42);
    assert_eq!(queue.pop(), Some(42));
}
