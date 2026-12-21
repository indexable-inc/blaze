#![forbid(unsafe_op_in_unsafe_fn)]

use crate::cell::UnsafeCell;

#[repr(transparent)]
pub struct Mutex {
    inner: UnsafeCell<libc::os_unfair_lock>,
}

// SAFETY: An idle lock has no thread affinity. Darwin synchronizes all
// concurrent access to the lock word, and only the owner may unlock it.
unsafe impl Send for Mutex {}
unsafe impl Sync for Mutex {}

impl Mutex {
    #[inline]
    pub const fn new() -> Self {
        Self { inner: UnsafeCell::new(libc::OS_UNFAIR_LOCK_INIT) }
    }

    #[inline]
    #[cfg_attr(not(test), rustc_diagnostic_item = "sys_mutex_lock")]
    pub fn lock(&self) {
        // SAFETY: The lock is initialized and stays at this address throughout the call.
        unsafe { libc::os_unfair_lock_lock(self.inner.get()) }
    }

    #[inline]
    #[cfg_attr(not(test), rustc_diagnostic_item = "sys_mutex_try_lock")]
    pub fn try_lock(&self) -> bool {
        // SAFETY: As in lock.
        unsafe { libc::os_unfair_lock_trylock(self.inner.get()) }
    }

    /// # Safety
    /// The current thread must hold this lock at this address.
    #[inline]
    #[cfg_attr(not(test), rustc_diagnostic_item = "sys_mutex_unlock")]
    pub unsafe fn unlock(&self) {
        // SAFETY: The caller guarantees ownership of the lock.
        unsafe { libc::os_unfair_lock_unlock(self.inner.get()) }
    }
}
