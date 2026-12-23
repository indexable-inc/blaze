//! Driver: the handles' side of the drivers ([`crate::driver`], and h3's under `h3`), on
//! blaze-core's channel, lock and waker: what an asker on another thread hands a driver's
//! loop, and how it waits for the loop's answer. No future, waker or executor is under it: a
//! driver's thread runs a plain blocking loop over its sans-IO machine, and an asker makes one
//! timed receive. It names no `std`: a latch's shared value is a blaze-own [`Arc`] in the
//! allocator its maker hands [`latch`] (a `SharedAlloc`: it crosses threads), and
//! [`Inbox::take`] fills the caller's [`Scratch`] buffer. It reads no clock or
//! environment: every wait takes how long it may last from its caller.
//!
//! - [`Inbox`]: the asks a driver's thread drains at the top of each turn, posted from any
//!   thread on blaze-core's one channel ([`blaze_core::chan`], rule standard-structures), each
//!   post then waking the thread's driver ([`blaze_core::Waker`]).
//! - The loop's answers go back on blaze-core's channel too, and an asker waits for one with
//!   [`answer`]: a receive that takes how long it may wait, so no asker's wait is open (rules
//!   bounded-progress, deadline-waits), and one that passes is [`Unanswered::TimedOut`] naming
//!   what it waited for (rule every-wait-says-what).
//! - [`latch`]: a value set once and read by any number of waiters (how a session ended, a
//!   stream's stop): the value under a named lock, beside a channel that never carries one
//!   whose one sender the set drops, so every waiter's timed receive ends at the set.

use core::{
    convert::Infallible,
    sync::atomic::{AtomicBool, Ordering},
    time::Duration,
};

use blaze_core::{
    chan::{self, Receiver, RecvTimeoutError, Sender, TrySendError},
    lock::Lock,
};
use blaze_own::{AllocFailure, Arc, SharedAlloc};

use crate::Scratch;

/// Why an asker's wait for the loop ended with no answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unanswered {
    /// `within` passed while it waited for `what`, the loop still running.
    TimedOut { what: &'static str, within: Duration },
}

impl core::fmt::Display for Unanswered {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Unanswered::TimedOut { what, within } => {
                write!(f, "waiting for {what}: no answer in {within:?} (rule bounded-progress)")
            }
        }
    }
}

impl core::error::Error for Unanswered {}

/// A caller can time out before its reply arrives. Release any handles it would have owned.
pub(crate) fn deliver<T>(to: &Sender<T>, value: T) {
    if let Err(disconnected) = to.send(value) {
        drop(disconnected.into_inner());
    }
}

/// Best-effort notifications must never block the driver, even when the queue fills.
pub(crate) fn try_deliver<T>(to: &Sender<T>, value: T) {
    match to.try_send(value) {
        Ok(()) => {}
        Err(TrySendError::Full(value) | TrySendError::Disconnected(value)) => drop(value),
    }
}

/// The next item of `from` within `within`, waiting for `what`: `Ok(None)` once every sender is
/// gone and every item read (the loop stopped, or it said all it will).
pub fn answer<T>(what: &'static str, from: &Receiver<T>, within: Duration) -> Result<Option<T>, Unanswered> {
    match from.recv_timeout_named(what, within) {
        Ok(item) => Ok(Some(item)),
        Err(RecvTimeoutError::Disconnected) => Ok(None),
        Err(RecvTimeoutError::Timeout) => Err(Unanswered::TimedOut { what, within }),
    }
}

/// A latch's one setter: [`Setter::set`] spends it; dropped unset, its waiters read `None`.
pub struct Setter<'a, T> {
    value: Arc<Lock<Option<T>>, SharedAlloc<'a>>,
    /// Never sends: its drop, after the value is in, is what ends every waiter's receive.
    _open: Sender<Infallible>,
}

/// A latch's waiters' side, cloned to each.
pub struct Latch<'a, T> {
    value: Arc<Lock<Option<T>>, SharedAlloc<'a>>,
    set: Receiver<Infallible>,
}

/// A value set once, read by every waiter; the value's cell is in `alloc`.
pub fn latch<'a, T>(alloc: SharedAlloc<'a>) -> (Setter<'a, T>, Latch<'a, T>) {
    let (open, set) = chan::bounded(1);
    let value = Arc::new_in(Lock::new("http.mailbox.latch", None), alloc);
    (Setter { value: Arc::clone(&value), _open: open }, Latch { value, set })
}

impl<T> Setter<'_, T> {
    /// Sets the value, then (as the setter drops) wakes every waiter: the value is in before
    /// any waiter's receive ends.
    pub fn set(self, value: T) {
        *self.value.lock() = Some(value);
    }
}

impl<'a, T> Clone for Latch<'a, T> {
    fn clone(&self) -> Latch<'a, T> {
        Latch { value: Arc::clone(&self.value), set: self.set.clone() }
    }
}

impl<T: Clone> Latch<'_, T> {
    /// The value once it is set, waiting at most `within` for `what`; `Ok(None)` when its
    /// setter went away unset.
    pub fn wait(&self, what: &'static str, within: Duration) -> Result<Option<T>, Unanswered> {
        match self.set.recv_timeout_named(what, within) {
            Ok(never) => match never {},
            Err(RecvTimeoutError::Disconnected) => Ok(self.get()),
            Err(RecvTimeoutError::Timeout) => Err(Unanswered::TimedOut { what, within }),
        }
    }

    /// The value, if it is set.
    pub fn get(&self) -> Option<T> {
        self.value.lock().clone() // clone: each waiter reads its own
    }
}

pub(crate) const INBOX_LIMIT: usize = 4096;

/// A driver thread's inbox. Posts can come from Drop, including on the driver thread.
/// They cannot block. Losing a cancel or close makes further routing unreliable, so
/// overload ends the loop and disconnects the waiting handles.
pub struct Inbox<M> {
    to: Sender<M>,
    from: Receiver<M>,
    waker: blaze_core::Waker,
    overloaded: AtomicBool,
    stopped: AtomicBool,
}

impl<M> Inbox<M> {
    /// An inbox whose posts wake the driver `waker` is of ([`blaze_core::Driver::waker`]).
    pub fn new(waker: blaze_core::Waker) -> Inbox<M> {
        let (to, from) = chan::bounded(INBOX_LIMIT);
        Inbox { to, from, waker, overloaded: AtomicBool::new(false), stopped: AtomicBool::new(false) }
    }

    /// Posts `message`, then wakes the driver: the order that loses no wake.
    pub fn post(&self, message: M) {
        if self.overloaded() || self.stopped.load(Ordering::Acquire) {
            return;
        }
        if let Err(refused) = self.to.try_send(message) {
            self.overloaded.store(true, Ordering::Release);
            drop(refused);
        }
        // Shutdown may have drained the channel just before this post.
        if self.stopped.load(Ordering::Acquire) {
            self.stop();
        }
        self.waker.wake();
    }

    /// Whether a post or drain failed. Drivers must stop after observing this.
    pub(crate) fn overloaded(&self) -> bool {
        self.overloaded.load(Ordering::Acquire)
    }

    /// Release reply senders even when handles outlive the driver.
    pub(crate) fn stop(&self) {
        self.stopped.store(true, Ordering::Release);
        for pending in self.from.try_iter().take(INBOX_LIMIT) {
            drop(pending);
        }
    }

    /// Appends queued messages in FIFO order. A failed reservation leaves both
    /// the inbox and the destination unchanged.
    pub fn take(&self, into: &mut Scratch<'_, M>) -> Result<(), AllocFailure> {
        // Bound the turn even when producers keep posting. Reserve before the first receive.
        let posted = self.from.len();
        into.try_reserve(posted)?;
        into.try_extend_from_iter(self.from.try_iter().take(posted))
    }

    /// Take a whole turn before dispatching. A dispatch can itself post to this inbox.
    pub(crate) fn take_batch(&self, batch: &mut Scratch<'_, M>) {
        match self.take(batch) {
            // Drivers pop in FIFO order while retaining the allocation for the next turn.
            Ok(()) => batch.as_mut_slice().reverse(),
            Err(_failure) => self.overloaded.store(true, Ordering::Release),
        }
    }
}

#[cfg(test)]
mod tests {
    use core::time::Duration;

    use blaze_core::Driver;
    use blaze_own::{Erased, testing::{FailAt, heap}};

    use super::{AllocFailure, Inbox, Scratch, Unanswered, answer, chan, latch};

    /// How long a test's wait for something already there may take: never reached.
    const THERE: Duration = Duration::from_secs(5);
    /// How long a test waits for what never comes.
    const NEVER: Duration = Duration::from_millis(5);

    /// What the loop sends comes to the asker in order; once every sender is gone the asker
    /// reads `None`; with a sender alive and nothing sent, the wait ends at `within` in the
    /// typed timeout naming what it waited for. Prints nothing; a wrong `answer` fails with
    /// `left: Err(TimedOut { what: "the test's items", .. })` or the like.
    #[test]
    fn an_answer_comes_in_order_ends_with_its_senders_and_times_out_naming_what() {
        let (tx, rx) = chan::unbounded();
        let other = tx.clone();
        assert!(tx.send(1).is_ok());
        assert!(other.send(2).is_ok());
        let alive = other.clone();
        drop((tx, other));
        assert_eq!(answer("the test's items", &rx, THERE), Ok(Some(1)));
        assert_eq!(answer("the test's items", &rx, THERE), Ok(Some(2)));
        assert_eq!(answer("the test's items", &rx, NEVER), Err(Unanswered::TimedOut { what: "the test's items", within: NEVER }));
        drop(alive);
        assert_eq!(answer("the test's items", &rx, THERE), Ok(None));
    }

    /// A latch is read by every waiter once it is set; as `None` once its setter went away
    /// unset; and while it is neither, a wait ends at `within` in the typed timeout.
    #[test]
    fn a_latch_is_read_by_every_waiter() {
        let (set, latch) = latch(heap().shared());
        let other = latch.clone();
        assert_eq!(latch.wait("the test's latch", NEVER), Err(Unanswered::TimedOut { what: "the test's latch", within: NEVER }));
        set.set(4);
        assert_eq!((latch.wait("the test's latch", THERE), other.wait("the test's latch", THERE)), (Ok(Some(4)), Ok(Some(4))));
        let (set, latch) = super::latch::<u8>(heap().shared());
        drop(set);
        assert_eq!(latch.wait("the test's latch", THERE), Ok(None));
    }

    /// Everything posted to an inbox is taken in order at the next turn, and each post wakes
    /// the driver: a post after the take is there at the turn after.
    #[test]
    fn an_inbox_hands_every_post_to_the_next_take_in_order() -> Result<(), AllocFailure> {
        let mut sim = blaze_core::sim::Sim::new(1, blaze_core::sim::Faults::default());
        sim.give_wakers();
        let Some(waker) = sim.waker() else { panic!("Sim::give_wakers gave no waker") };
        let inbox = Inbox::new(waker);
        inbox.post(1);
        inbox.post(2);
        let mut taken = Scratch::try_from_slice_in(&[0], heap().shared())?;
        inbox.take(&mut taken)?;
        assert_eq!(taken.as_slice(), &[0, 1, 2]);
        inbox.post(3);
        taken.clear();
        inbox.take(&mut taken)?;
        assert_eq!(taken.as_slice(), &[3]);
        Ok(())
    }

    #[test]
    fn a_refused_reservation_preserves_the_turn_for_fifo_dispatch() {
        let mut sim = blaze_core::sim::Sim::new(1, blaze_core::sim::Faults::default());
        sim.give_wakers();
        let Some(waker) = sim.waker() else { panic!("Sim::give_wakers gave no waker") };
        let inbox = Inbox::new(waker);
        inbox.post(1);
        inbox.post(2);
        let grant = Erased::new(FailAt::at(heap().shared(), 0));
        let mut batch = Scratch::new(grant.shared());
        assert!(matches!(inbox.take(&mut batch), Err(AllocFailure::Refused { .. })));
        assert!(batch.is_empty());
        inbox.take_batch(&mut batch);
        assert!(!inbox.overloaded());
        assert_eq!(batch.pop(), Some(1));
        assert_eq!(batch.pop(), Some(2));
        assert!(batch.is_empty());
    }
}
