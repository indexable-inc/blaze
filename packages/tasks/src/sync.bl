//! Hosted channels for futures. Testing readiness and parking share the same
//! lock. A cancelled wait removes just its own registration and consumes no item.
use core::future::poll_fn;
use core::sync::atomic::{AtomicUsize, Ordering};
use core::task::{Poll, Waker};
use std::sync::{Arc, Condvar, Mutex, MutexGuard};

pub mod broadcast;
pub mod mpsc;
pub mod watch;

struct State<T> {
    data: T,
    closed: bool,
    waiters: Vec<(Arc<()>, Waker)>,
}

struct Shared<T> {
    state: Mutex<State<T>>,
    ready: Condvar,
}

// Only senders hold this extra reference. Its destructor closes the channel
// exactly once, even if two senders disappear concurrently.
struct Publisher<T>(Arc<Shared<T>>);

impl<T> Drop for Publisher<T> {
    fn drop(&mut self) {
        let mut state = self.0.lock();
        state.closed = true;
        self.0.notify(state);
    }
}

impl<T> Shared<T> {
    fn new(data: T) -> Arc<Self> {
        Arc::new(Self {
            state: Mutex::new(State { data, closed: false, waiters: Vec::new() }),
            ready: Condvar::new(),
        })
    }

    fn lock(&self) -> MutexGuard<'_, State<T>> {
        self.state.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn notify(&self, mut state: MutexGuard<'_, State<T>>) {
        let waiting = core::mem::take(&mut state.waiters);
        drop(state);
        self.ready.notify_all();
        for (_, waker) in waiting {
            waker.wake();
        }
    }

    async fn wait<R>(&self, mut attempt: impl FnMut(&mut T, bool) -> Option<R>) -> R {
        let mut registration = Registration { shared: self, key: None };
        poll_fn(|cx| {
            // A user-supplied waker may invoke arbitrary code on clone/drop.
            let mut incoming = cx.waker().clone();
            let mut state = self.lock();
            let closed = state.closed;
            if let Some(result) = attempt(&mut state.data, closed) {
                return Poll::Ready(result);
            }
            let key = registration.key.get_or_insert_with(|| Arc::new(()));
            if let Some((_, waker)) = state.waiters.iter_mut().find(|(id, _)| Arc::ptr_eq(id, key)) {
                core::mem::swap(waker, &mut incoming);
            } else {
                state.waiters.push((key.clone(), incoming));
            }
            Poll::Pending
        }).await
    }
}

struct Registration<'a, T> {
    shared: &'a Shared<T>,
    key: Option<Arc<()>>,
}

impl<T> Drop for Registration<'_, T> {
    fn drop(&mut self) {
        if let Some(key) = &self.key {
            let mut state = self.shared.lock();
            if let Some(i) = state.waiters.iter().position(|(id, _)| Arc::ptr_eq(id, key)) {
                let removed = state.waiters.swap_remove(i);
                drop(state);
                drop(removed);
            }
        }
    }
}

pub struct Semaphore(AtomicUsize);

#[must_use]
pub struct OwnedPermit(Arc<Semaphore>);

impl Semaphore {
    pub fn new(capacity: usize) -> Self {
        Self(AtomicUsize::new(capacity))
    }

    pub fn try_acquire_owned(self: Arc<Self>) -> Result<OwnedPermit, &'static str> {
        self.0.fetch_update(Ordering::Acquire, Ordering::Relaxed, |n| n.checked_sub(1))
            .map_err(|_| "no permits available")?;
        Ok(OwnedPermit(self))
    }
}

impl Drop for OwnedPermit {
    fn drop(&mut self) {
        self.0.0.fetch_add(1, Ordering::Release);
    }
}

#[cfg(test)]
mod tests;
