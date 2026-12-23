//! The one-thread types, and the mark each carries (docs/plan/design/bottom.md, "Fibers and
//! `Send`"): a value meant for one thread checks, in a debug build, that it ends on the thread
//! that made it.
//!
//! Why: rustc checks `Send` across an `.await` and not across a fiber's wait, so a one-thread
//! value held by a task that resumed on another thread would be a race rustc accepts. bstd's
//! answer as rustc builds it is that a started task never changes its thread
//! ([`crate::task`]); this mark is that rule's check on the values it protects. A value that
//! moved threads by plain Rust (a `RefCell` is `Send`) trips it too, which is the point: these
//! types are meant to stay. Built by blaze, a task may move at a wait (blaze refuses a value
//! that is not `Send` live across one), so the mark checks nothing there.
//!
//! The wrappers dereference to the `core::cell` type they hold, so every call of it is theirs.
//! bstd has no thread-local storage: what would be one is a value passed down
//! (std.md, "What replaces a thread-local").

use core::{
    cell::{LazyCell, OnceCell, RefCell},
    fmt,
    ops::Deref,
};

/// Where a one-thread value was made: in a debug build of rustc's, the OS thread, checked when
/// the value ends; otherwise nothing.
pub(crate) struct OneThread {
    #[cfg(all(debug_assertions, not(blaze)))]
    made_on: crate::rt::ThreadMark,
}

impl OneThread {
    /// The calling thread.
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub(crate) fn here() -> OneThread {
        OneThread {
            #[cfg(all(debug_assertions, not(blaze)))]
            made_on: crate::rt::thread_mark(),
        }
    }
}

impl Drop for OneThread {
    fn drop(&mut self) {
        #[cfg(all(debug_assertions, not(blaze)))]
        if !crate::rt::panicking() && crate::rt::thread_mark() != self.made_on {
            panic!(
                "bstd::sync a one-thread value ended on another thread than the one that made it \
                 (bottom.md, \"Fibers and `Send`\": a started task never changes its thread)"
            );
        }
    }
}

impl fmt::Debug for OneThread {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("OneThread")
    }
}

/// `core::cell::RefCell`, for one thread: borrowed with `borrow` and `borrow_mut`, which
/// panic where a `Lock` would wait.
pub struct LocalLock<T> {
    cell: RefCell<T>,
    home: OneThread,
}

impl<T> LocalLock<T> {
    /// Associate this cell with the calling thread.
    pub fn from_cell(cell: RefCell<T>) -> Self {
        Self { cell, home: OneThread::here() }
    }

    /// Recover the cell on its original thread.
    pub fn into_cell(self) -> RefCell<T> {
        drop(self.home);
        self.cell
    }
}

impl<T> Deref for LocalLock<T> {
    type Target = RefCell<T>;

    fn deref(&self) -> &Self::Target {
        &self.cell
    }
}

impl<T> fmt::Debug for LocalLock<T>
where
    RefCell<T>: fmt::Debug,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.cell, f)
    }
}

/// `core::cell::OnceCell`, for one thread: set once, read many.
pub struct LocalOnce<T> {
    cell: OnceCell<T>,
    home: OneThread,
}

impl<T> LocalOnce<T> {
    /// Associate this cell with the calling thread.
    pub fn from_cell(cell: OnceCell<T>) -> Self {
        Self { cell, home: OneThread::here() }
    }

    /// Recover the cell on its original thread.
    pub fn into_cell(self) -> OnceCell<T> {
        drop(self.home);
        self.cell
    }
}

impl<T> Deref for LocalOnce<T> {
    type Target = OnceCell<T>;

    fn deref(&self) -> &Self::Target {
        &self.cell
    }
}

impl<T> fmt::Debug for LocalOnce<T>
where
    OnceCell<T>: fmt::Debug,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.cell, f)
    }
}

/// `core::cell::LazyCell`, for one thread: made on first use.
pub struct LocalLazy<T, F = fn() -> T> {
    cell: LazyCell<T, F>,
    home: OneThread,
}

impl<T, F> LocalLazy<T, F> {
    /// Associate this cell with the calling thread.
    pub fn from_cell(cell: LazyCell<T, F>) -> Self {
        Self { cell, home: OneThread::here() }
    }

    /// Recover the cell on its original thread.
    pub fn into_cell(self) -> LazyCell<T, F> {
        drop(self.home);
        self.cell
    }
}

impl<T, F> Deref for LocalLazy<T, F> {
    type Target = LazyCell<T, F>;

    fn deref(&self) -> &Self::Target {
        &self.cell
    }
}

impl<T, F> fmt::Debug for LocalLazy<T, F>
where
    LazyCell<T, F>: fmt::Debug,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.cell, f)
    }
}

impl<T> LocalLock<T> {
    pub fn new(value: T) -> LocalLock<T> {
        LocalLock::from_cell(RefCell::new(value))
    }

    /// The value, the lock consumed.
    pub fn into_inner(self) -> T {
        self.into_cell().into_inner()
    }

    /// The value, through the only reference: no borrow flag.
    pub fn get_mut(&mut self) -> &mut T {
        self.cell.get_mut()
    }
}

impl<T> LocalOnce<T> {
    pub fn new() -> LocalOnce<T> {
        LocalOnce::from_cell(OnceCell::new())
    }
}

impl<T> Default for LocalOnce<T> {
    fn default() -> LocalOnce<T> {
        LocalOnce::new()
    }
}

impl<T, F: FnOnce() -> T> LocalLazy<T, F> {
    pub fn new(make: F) -> LocalLazy<T, F> {
        LocalLazy::from_cell(LazyCell::new(make))
    }

    /// The value, made now if it was not yet.
    pub fn force(this: &LocalLazy<T, F>) -> &T {
        LazyCell::force(&this.cell)
    }
}
