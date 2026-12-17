//! Thread-local parser buffers for builds without the memory runtime.

use core::{
    cell::RefCell,
    fmt, mem,
    ops::{Deref, DerefMut},
};

/// Keeps enough buffers for four simultaneous lexings, each with two u32 columns.
pub(crate) const DEPTH: usize = 8;

/// A thread's buffers of one kind, up to `DEPTH` (the nesting depth kept warm): what a
/// [`Shelved`] implementation keeps in its `thread_local!`, as
/// `const { RefCell::new(Shelf::new()) }`.
struct Shelf<B> {
    /// `buffers[..free]` are on the shelf; the rest are `None`, lent out or never made.
    buffers: [Option<B>; DEPTH],
    free: usize,
}

impl<B: Shelved> Shelf<B> {
    /// An empty shelf: buffers join it as they come back.
    const fn new() -> Self {
        Shelf { buffers: [const { None }; DEPTH], free: 0 }
    }

    /// The top buffer, if the shelf has one.
    fn take(&mut self) -> Option<B> {
        if self.free == 0 {
            return None;
        }
        self.free -= 1;
        self.buffers[self.free].take()
    }

    /// Shelves `buffer` on top. A full shelf (a buffer lent on another thread coming back
    /// here) keeps its `DEPTH` largest and frees the smallest.
    fn give(&mut self, buffer: B) {
        if self.free < DEPTH {
            self.buffers[self.free] = Some(buffer);
            self.free += 1;
            return;
        }
        let held = |slot: &Option<B>| slot.as_ref().map_or(0, Shelved::held);
        if let Some(smallest) = self.buffers.iter_mut().min_by_key(|slot| held(slot)) {
            if buffer.held() > held(smallest) {
                *smallest = Some(buffer);
            }
        }
    }
}

/// A kind of buffer each thread keeps a shelf of.
pub(crate) trait Shelved: Default + 'static {
    /// Empties it, keeping its capacity.
    fn empty(&mut self);

    /// What it has room for without growing.
    fn held(&self) -> usize;

    /// One of the calling thread's buffers of this kind, if its shelf has one.
    fn unshelve() -> Option<Self>;

    /// Puts it on the calling thread's shelf; it is freed when the shelf is full or the thread
    /// is ending.
    fn shelve(self);
}

/// Lends the calling thread's buffer of kind `B`, empty, for `f`.
pub(crate) fn with<B: Shelved, R>(f: impl FnOnce(&mut B) -> R) -> R {
    let mut buffer = B::unshelve().unwrap_or_default();
    buffer.empty();
    let result = f(&mut buffer);
    buffer.empty();
    buffer.shelve();
    result
}

/// Lends the calling thread's buffer of kind `B`, empty, until the [`Lent`] is dropped.
pub(crate) fn lend<B: Shelved>() -> Lent<B> {
    let mut buffer = B::unshelve().unwrap_or_default();
    buffer.empty();
    Lent { buffer }
}

/// A buffer lent from a thread's shelf. Dropping it empties it and puts it on the shelf of the
/// thread it is dropped on. `Send` when the buffer is.
pub(crate) struct Lent<B: Shelved> {
    buffer: B,
}

impl<B: Shelved> Deref for Lent<B> {
    type Target = B;

    fn deref(&self) -> &B {
        &self.buffer
    }
}

impl<B: Shelved> DerefMut for Lent<B> {
    fn deref_mut(&mut self) -> &mut B {
        &mut self.buffer
    }
}

impl<B: Shelved> Drop for Lent<B> {
    fn drop(&mut self) {
        let mut buffer = mem::take(&mut self.buffer);
        // A buffer with no room is not worth a place on the shelf.
        if buffer.held() != 0 {
            buffer.empty();
            buffer.shelve();
        }
    }
}

impl<B: Shelved + fmt::Debug> fmt::Debug for Lent<B> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.buffer, f)
    }
}

#[expect(
    blaze::process_static,
    reason = "per-thread shelves of at most DEPTH emptied buffers each; a buffer's capacity is uncapped"
)]
thread_local! {
    static U32S: RefCell<Shelf<Vec<u32>>> = const { RefCell::new(Shelf::new()) };
    static U64S: RefCell<Shelf<Vec<u64>>> = const { RefCell::new(Shelf::new()) };
}

type ColumnShelf<T> = &'static std::thread::LocalKey<RefCell<Shelf<Vec<T>>>>;

trait Column: Sized + 'static {
    const SHELF: ColumnShelf<Self>;
}

impl Column for u32 {
    const SHELF: ColumnShelf<Self> = &U32S;
}

impl Column for u64 {
    const SHELF: ColumnShelf<Self> = &U64S;
}

impl<T: Column> Shelved for Vec<T> {
    fn empty(&mut self) {
        self.clear();
    }

    fn held(&self) -> usize {
        self.capacity()
    }

    fn unshelve() -> Option<Self> {
        match T::SHELF.try_with(|shelf| shelf.borrow_mut().take()) {
            Ok(buffer) => buffer,
            Err(_thread_ending) => None,
        }
    }

    fn shelve(self) {
        let Ok(()) = T::SHELF.try_with(|shelf| shelf.borrow_mut().give(self)) else {
            // TLS teardown: dropping the uncalled closure frees the buffer.
            return;
        };
    }
}

/// Lends an empty u32 buffer until the returned [`Lent`] is dropped on any thread.
pub(crate) fn lend_u32s() -> Lent<Vec<u32>> {
    lend()
}

/// Lends an empty u64 buffer until the returned [`Lent`] is dropped on any thread.
pub(crate) fn lend_u64s() -> Lent<Vec<u64>> {
    lend()
}

pub(crate) fn with_u32s<R>(f: impl FnOnce(&mut Vec<u32>) -> R) -> R {
    with(f)
}
