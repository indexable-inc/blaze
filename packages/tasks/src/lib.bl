//! Hosted tasks for applications that own detached futures and Unix streams.
//!
//! Enter with [runtime::Runtime::block_on]. Workers and [task::spawn_blocking]
//! inherit that runtime. Dropping a [task::JoinHandle] detaches its task. Use
//! [task::JoinHandle::abort_on_drop] for a pump that must stop with its owner.
//! Cancellation takes effect between polls. A running blocking closure needs
//! its own stop condition and can outlive the runtime.
//!
//! This adapter uses std threads, allocation and the monotonic host clock.
//! Drive protocol state directly with injected readers and writers in simulations.
//! [Turn::select] drops its losing operation. Pin an incomplete frame read
//! outside the loop and select on a borrow so header bytes survive other events.
#![forbid(unsafe_code)]

#[cfg(test)]
mod tests {
    use super::*;
    use core::future::ready;

    #[test]
    fn ties_alternate() {
        let mut turn = Turn::default();
        let mut cx = core::task::Context::from_waker(core::task::Waker::noop());
        for expected in [true, false, true] {
            let mut next = core::pin::pin!(turn.select(ready(1), ready(2)));
            assert_eq!(next.as_mut().poll(&mut cx), Poll::Ready(if expected { First(1) } else { Second(2) }));
        }
    }
}

use core::future::poll_fn;
use core::task::Poll;
use Winner::{First, Second};

#[derive(Debug, Eq, PartialEq)]
pub enum Winner<A, B> {
    First(A),
    Second(B),
}

/// Keep one per pair of input sources. Prefer the previous loser's next event
/// when both are ready, so a continuously readable source cannot starve its peer.
#[derive(Default)]
pub struct Turn {
    second: bool,
}

impl Turn {
    /// Drops the losing future. Pass a pinned borrow to retain partial progress.
    pub async fn select<A: Future, B: Future>(&mut self, a: A, b: B) -> Winner<A::Output, B::Output> {
        let mut a = core::pin::pin!(a);
        let mut b = core::pin::pin!(b);
        poll_fn(|cx| {
            if self.second {
                if let Poll::Ready(value) = b.as_mut().poll(cx) {
                    self.second = false;
                    return Poll::Ready(Second(value));
                }
            }
            if let Poll::Ready(value) = a.as_mut().poll(cx) {
                self.second = true;
                return Poll::Ready(First(value));
            }
            if !self.second {
                if let Poll::Ready(value) = b.as_mut().poll(cx) {
                    return Poll::Ready(Second(value));
                }
            }
            Poll::Pending
        }).await
    }
}

/// Drive both operations, dropping the other immediately on error.
pub async fn try_join<A, B, E>(
    a: impl Future<Output = Result<A, E>>,
    b: impl Future<Output = Result<B, E>>,
) -> Result<(A, B), E> {
    let mut a = core::pin::pin!(a);
    let mut b = core::pin::pin!(b);
    match Turn::default().select(a.as_mut(), b.as_mut()).await {
        First(x) => Ok((x?, b.await?)),
        Second(y) => {
            let y = y?;
            Ok((a.await?, y))
        }
    }
}

pub mod sync;
pub mod runtime;
pub mod task;
pub mod time;
pub use task::spawn;

pub mod io;
#[cfg(unix)]
pub mod net;
