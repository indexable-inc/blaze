//! Monotonic timers. A dropped timer removes its waker, including when
//! another branch wins a race or a long timeout loses to a quick operation.

use crate::runtime::{Handle, Queue};
use std::future::{Future, poll_fn};
use std::pin::Pin;
use std::sync::Weak;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::task::{Context, Poll};
use std::time::{Duration, Instant};

pub struct Sleep {
    deadline: Option<Instant>,
    id: usize,
    queue: Weak<Queue>,
}

impl Sleep {
    fn until(deadline: Option<Instant>) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        Self { deadline, id: NEXT.fetch_add(1, Ordering::Relaxed), queue: Weak::new() }
    }
}

impl Future for Sleep {
    type Output = ();

    fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<()> {
        // Deadlines past the clock's representable range cannot arrive.
        let Some(deadline) = self.deadline else { return Poll::Pending };
        if Instant::now() >= deadline {
            return Poll::Ready(());
        }
        if let Ok(handle) = Handle::try_current() {
            let key = (deadline, self.id);
            let queue = std::sync::Arc::downgrade(&handle.0);
            if !queue.ptr_eq(&self.queue) {
                if let Some(previous) = self.queue.upgrade() {
                    previous.unregister(key);
                }
                self.queue = queue;
            }
            handle.0.register(key, cx.waker().clone());
        } else {
            // A foreign executor has no timer queue to register with.
            cx.waker().wake_by_ref();
        }
        Poll::Pending
    }
}

impl Drop for Sleep {
    fn drop(&mut self) {
        if let (Some(queue), Some(deadline)) = (self.queue.upgrade(), self.deadline) {
            queue.unregister((deadline, self.id));
        }
    }
}

pub fn sleep(duration: Duration) -> Sleep {
    Sleep::until(Instant::now().checked_add(duration))
}

#[derive(Debug, PartialEq, Eq)]
pub struct Elapsed;

pub async fn timeout<F: Future>(duration: Duration, future: F) -> Result<F::Output, Elapsed> {
    let mut future = std::pin::pin!(future);
    let mut delay = sleep(duration);
    poll_fn(|cx| {
        if let Poll::Ready(output) = future.as_mut().poll(cx) {
            return Poll::Ready(Ok(output));
        }
        Pin::new(&mut delay).poll(cx).map(|()| Err(Elapsed))
    }).await
}

pub struct Interval {
    next: Option<Instant>,
    period: Duration,
}

pub fn interval(period: Duration) -> Interval {
    Interval { next: Some(Instant::now()), period }
}

impl Interval {
    /// Tick immediately, then at fixed offsets from creation. Dropping a
    /// pending tick leaves the next deadline unchanged.
    pub async fn tick(&mut self) {
        Sleep::until(self.next).await;
        self.next = self.next.and_then(|when| when.checked_add(self.period));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ready_wins_ties_and_pending_expires() {
        crate::runtime::Runtime::new().unwrap().block_on(async {
            assert_eq!(timeout(Duration::ZERO, async { 7 }).await, Ok(7));
            let start = Instant::now();
            let wait = Duration::from_millis(2);
            assert_eq!(timeout(wait, std::future::pending::<()>()).await, Err(Elapsed));
            assert!(start.elapsed() >= wait);
        });
    }

    #[test]
    fn cancelled_tick_keeps_deadline() {
        crate::runtime::Runtime::new().unwrap().block_on(async {
            let mut ticks = interval(Duration::from_secs(60));
            ticks.tick().await;
            let deadline = ticks.next;
            assert_eq!(timeout(Duration::ZERO, ticks.tick()).await, Err(Elapsed));
            assert_eq!(ticks.next, deadline);
        });
    }
}
