//! `UnsafeCell` with loom's `with`/`with_mut`: in a model each is a tracked non-atomic read or
//! write, and one that happens-before does not order with another thread's write (or a write
//! with another thread's read) is a data race, a finding. Accesses are not schedule points:
//! whether two race depends only on the clocks the atomics gave each thread.

use core::{panic::Location, sync::atomic::AtomicU64 as Id};

use crate::rt::{
    self, At, Object,
    memory::{self, Bytes},
};

#[track_caller]
fn bytes(ptr: *const u8, len: usize, kind: Bytes) {
    let at = Location::caller();
    let checked = rt::with(|rt| {
        rt.note(at, "tracked bytes");
        rt.bytes_access(ptr as usize, len, at, kind)
    });
    if let Some(Err(found)) = checked {
        rt::stop(found);
    }
}

/// A tracked non-atomic read of the `len` raw bytes at `ptr` (a buffer no `UnsafeCell` holds):
/// in a model, the last write of each byte must happen before it, and none of them may be
/// freed. Outside a model, nothing. A crate's `std` twin is an `#[inline(always)]` no-op.
#[track_caller]
pub fn read(ptr: *const u8, len: usize) {
    bytes(ptr, len, Bytes::Read);
}

/// A tracked non-atomic write of the `len` raw bytes at `ptr`: in a model, every earlier read
/// and write of each byte must happen before it. A write over freed bytes starts a new
/// allocation there.
#[track_caller]
pub fn write(ptr: *const u8, len: usize) {
    bytes(ptr, len, Bytes::Write);
}

/// The `len` raw bytes at `ptr` are freed: checked as a write (every read of them must happen
/// before the free: a reader still holding them is a use after reclaim), then a later read is a
/// use after free and a later free a double free. Every tracked buffer's free must say so here,
/// or a new allocation at its address inherits its shadow.
#[track_caller]
pub fn free(ptr: *const u8, len: usize) {
    bytes(ptr, len, Bytes::Free);
}

/// `std::cell::UnsafeCell`, reached through [`UnsafeCell::with`] and [`UnsafeCell::with_mut`]
/// so the model sees each access. A crate's `std` twin of it (its `sync.rs`) has the same two
/// methods, calling the closure on `get()`.
pub struct UnsafeCell<T: ?Sized> {
    id: Id,
    data: core::cell::UnsafeCell<T>,
}

impl<T> UnsafeCell<T> {
    pub const fn new(value: T) -> UnsafeCell<T> {
        UnsafeCell { id: Id::new(0), data: core::cell::UnsafeCell::new(value) }
    }

    #[track_caller]
    pub fn into_inner(self) -> T {
        drop(self.access(Location::caller(), false));
        self.data.into_inner()
    }
}

/// A callback may synchronize with another thread while it still holds the pointer.
/// Keep it active until return and record the end clock even when the callback unwinds.
struct Access {
    obj: u32,
    at: At,
    write: bool,
}

impl Drop for Access {
    fn drop(&mut self) {
        let checked = rt::with(|rt| {
            let me = rt.current();
            let (reads, writes) = rt.cell_mut(self.obj)?.active.get_mut(me)
                .ok_or_else(|| format!("blaze-check: invalid cell owner {me} at {}", self.at))?;
            if self.write {
                *writes = writes.checked_sub(1).ok_or("blaze-check: unmatched cell write")?;
                rt.cell_write(self.obj, self.at)
            } else {
                *reads = reads.checked_sub(1).ok_or("blaze-check: unmatched cell read")?;
                rt.cell_read(self.obj, self.at)
            }
        });
        if let Some(Err(found)) = checked {
            rt::stop(found);
        }
    }
}

impl<T: ?Sized> UnsafeCell<T> {
    fn access(&self, at: At, write: bool) -> Option<Access> {
        let checked = rt::with(|rt| {
            let obj = rt.object(&self.id, |_| Object::Cell(memory::Cell::new()));
            let me = rt.current();
            for (other, &(reads, writes)) in rt.cell_mut(obj)?.active.iter().enumerate() {
                if other != me && (writes != 0 || (write && reads != 0)) {
                    return Err(format!(
                        "data race: an UnsafeCell access at {at} by thread {me} overlaps \
                         an active callback in thread {other}"
                    ));
                }
            }
            if write {
                rt.cell_write(obj, at)?;
            } else {
                rt.cell_read(obj, at)?;
            }
            let (reads, writes) = rt.cell_mut(obj)?.active.get_mut(me)
                .ok_or_else(|| format!("blaze-check: invalid cell owner {me} at {at}"))?;
            let count = if write { writes } else { reads };
            *count = count.checked_add(1).ok_or_else(|| {
                format!("blaze-check: cell callback count exhausted at {at} by thread {me}")
            })?;
            Ok(Access { obj, at, write })
        })?;
        match checked {
            Ok(access) => Some(access),
            Err(found) => rt::stop(found),
        }
    }

    /// A read through `*const T`, for as long as `f` runs.
    #[track_caller]
    pub fn with<R>(&self, f: impl FnOnce(*const T) -> R) -> R {
        let _access = self.access(Location::caller(), false);
        f(self.data.get())
    }

    /// A write through `*mut T`, for as long as `f` runs.
    #[track_caller]
    pub fn with_mut<R>(&self, f: impl FnOnce(*mut T) -> R) -> R {
        let _access = self.access(Location::caller(), true);
        f(self.data.get())
    }

    #[track_caller]
    pub fn get_mut(&mut self) -> &mut T {
        drop(self.access(Location::caller(), true));
        self.data.get_mut()
    }
}

impl<T: Default> Default for UnsafeCell<T> {
    fn default() -> UnsafeCell<T> {
        UnsafeCell::new(T::default())
    }
}

impl<T> From<T> for UnsafeCell<T> {
    fn from(value: T) -> UnsafeCell<T> {
        UnsafeCell::new(value)
    }
}
