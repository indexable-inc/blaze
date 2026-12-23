//! Non-poisoning mutex over `std::sync::Mutex`: a panic in one request fails that request alone
//! (`daemon.rs`), never poisoning the daemon's locks for the next request.

pub use std::sync::MutexGuard;

/// A mutual exclusion lock that never poisons on panic: after an unwind, the next caller recovers
/// the inner value with `into_inner()`.
pub struct Mutex<T: ?Sized>(std::sync::Mutex<T>);

impl<T> Mutex<T> {
    #[inline]
    pub const fn new(value: T) -> Self {
        Self(std::sync::Mutex::new(value))
    }
}

impl<T: ?Sized> Mutex<T> {
    #[inline]
    pub fn lock(&self) -> MutexGuard<'_, T> {
        self.0.lock().unwrap_or_else(|e| e.into_inner())
    }
}

impl<T: Default> Default for Mutex<T> {
    #[inline]
    fn default() -> Self {
        Self::new(T::default())
    }
}
