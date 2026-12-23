//! Scoped cleanup, bounded retries and contiguous runs of equal keys.
#![forbid(unsafe_code)]

use core::iter::FusedIterator;
use core::mem::DropGuard;
use core::ops::{Deref, DerefMut};

use super::SliceSafeExt;

/// Pass the final value to the cleanup callback on drop unless defused.
#[must_use = "dropping the guard immediately runs cleanup"]
pub struct ScopeGuard<T, F: FnOnce(T)>(DropGuard<T, F>);

impl<T, F: FnOnce(T)> ScopeGuard<T, F> {
    pub fn new(val: T, on_drop: F) -> Self {
        Self(DropGuard::new(val, on_drop))
    }

    /// Recover the value without calling the cleanup callback.
    pub fn defuse(self) -> T {
        DropGuard::dismiss(self.0)
    }
}

impl<T, F: FnOnce(T)> Deref for ScopeGuard<T, F> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.0
    }
}

impl<T, F: FnOnce(T)> DerefMut for ScopeGuard<T, F> {
    fn deref_mut(&mut self) -> &mut T {
        &mut self.0
    }
}

/// Retry only interrupted operations. The budget includes the first call,
/// and zero still allows one attempt. Return the last result on exhaustion.
///
/// **Never wrap `close()`.** After EINTR the descriptor state can be
/// unspecified. Linux already releases it, so retrying can close a reused fd.
pub fn eintr_retry<T, E>(
    max_attempts: usize,
    mut f: impl FnMut() -> Result<T, E>,
    is_eintr: impl Fn(&E) -> bool,
) -> Result<T, E> {
    let mut retries = max_attempts.saturating_sub(1);
    loop {
        match f() {
            Err(error) if retries > 0 && is_eintr(&error) => retries -= 1,
            Err(error) => return Err(error),
            Ok(value) => return Ok(value),
        }
    }
}

/// Borrow maximal consecutive runs with equal adjacent keys. Sorted input
/// gives one run per distinct key. Each element's key is computed once.
pub struct KeyRuns<'a, T, K, F> {
    rest: &'a [T],
    key: F,
    first_key: Option<K>,
}

impl<'a, T, K: PartialEq, F: FnMut(&'a T) -> K> KeyRuns<'a, T, K, F> {
    pub fn new(slice: &'a [T], key: F) -> Self {
        Self { rest: slice, key, first_key: None }
    }
}

/// Group a slice by key without copying elements or allocating.
pub fn key_runs<'a, T, K: PartialEq, F: FnMut(&'a T) -> K>(
    slice: &'a [T],
    key: F,
) -> KeyRuns<'a, T, K, F> {
    KeyRuns::new(slice, key)
}

impl<'a, T, K: PartialEq, F: FnMut(&'a T) -> K> Iterator for KeyRuns<'a, T, K, F> {
    type Item = &'a [T];

    fn next(&mut self) -> Option<Self::Item> {
        let rest = self.rest;
        let first = rest.first()?;
        let mut previous = self.first_key.take().unwrap_or_else(|| (self.key)(first));
        for (index, item) in rest.iter().enumerate().skip(1) {
            let next = (self.key)(item);
            if previous != next {
                let (run, tail) = rest.try_split(index)?;
                self.rest = tail;
                self.first_key = Some(next);
                return Some(run);
            }
            previous = next;
        }
        self.rest = &[];
        Some(rest)
    }
}

impl<'a, T, K: PartialEq, F: FnMut(&'a T) -> K> FusedIterator for KeyRuns<'a, T, K, F> {}

#[cfg(test)]
mod tests {
    use super::{ScopeGuard, eintr_retry};
    use core::cell::Cell;
    use core::panic::AssertUnwindSafe;
    use std::panic::catch_unwind;

    #[test]
    fn unwind_runs_only_armed_guards_once() {
        let total = Cell::new(0);
        let add = |value| total.set(total.get() + value);
        let result = catch_unwind(AssertUnwindSafe(|| {
            let mut armed = ScopeGuard::new(1, add);
            *armed += ScopeGuard::new(2, add).defuse();
            panic!("leave scope");
        }));
        assert!(result.is_err());
        assert_eq!(total.get(), 3);
    }

    #[test]
    fn cleanup_panic_still_drops_the_payload_once() {
        let drops = Cell::new(0);
        let payload = ScopeGuard::new((), |()| drops.set(drops.get() + 1));
        let result = catch_unwind(AssertUnwindSafe(|| {
            drop(ScopeGuard::new(payload, |_owned| panic!("cleanup failed")));
        }));
        assert!(result.is_err());
        assert_eq!(drops.get(), 1);
    }

    #[test]
    fn maximum_retry_budget_stops_on_the_first_terminal_result() {
        for terminal in [Ok(7), Err("permanent")] {
            let mut calls = 0;
            let result = eintr_retry(
                usize::MAX,
                || {
                    calls += 1;
                    assert_eq!(calls, 1);
                    terminal
                },
                |err| *err == "interrupted",
            );
            assert_eq!(result, terminal);
            assert_eq!(calls, 1);
        }
    }
}
