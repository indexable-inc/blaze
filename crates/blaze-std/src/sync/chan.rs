//! Channels, bounded only (std.md, "Concurrency: what to reach for"). Each has a capacity, its
//! ring of that many slots is allocated when it is made, and no unbounded form exists: a
//! producer faster than its consumer waits, by its deadline, instead of growing memory without
//! a bound (rule bounded-progress). Two kinds, by what a message may be:
//!
//! - **[`bounded`]: flat messages, the default.** A [`Chan`] of `T: Flat` ([`crate::flat`]):
//!   a send copies the value's bytes into a slot of the ring and a receive copies them out;
//!   nothing is allocated per message and nothing is counted. A flat message holds no address,
//!   so sender and receiver share no memory through it and no mutable state by accident, and
//!   the same message can cross to another process or a remote worker unchanged.
//! - **[`owned`]: owned values, moved.** An [`OwnedChan`] of any `T`: a `Box`, a `Vec` filled
//!   in the sender's allocator, a [`crate::sync::Shared`] handle, a narrowed capability. The
//!   receiver takes over what the value owns, in this process only. It is the right one when
//!   the receiver must own memory or authority the sender made, and handing it over beats
//!   copying it: a large buffer, a capability given to a worker task. A message that is a
//!   handle to shared data is shared state between the two tasks; prefer sending a flat key or
//!   index and borrowing the data from the scope, which costs no count.
//!
//! ```text
//! let jobs = chan::bounded::<Job, _>("bstd.jobs", NonZeroUsize::new(64).unwrap(), cx.frame());
//! scope.must_overlap("produce", TASK_FRAME, |cx| { for job in work { jobs.send(cx, job)?; } jobs.close(); Ok(()) })?;
//! loop { match jobs.recv(cx) { Ok(job) => run(job), Err(RecvError::Closed { .. }) => break, Err(e) => return Err(e) } }
//! ```
//!
//! - [`Chan::send`] and [`Chan::recv`] take `cx`: each waits until it can go on or the deadline
//!   or cancellation stops it, the outcome typed ([`SendError`], [`RecvError`]); a send that
//!   stopped gives its value back. [`Chan::try_send`] and [`Chan::try_recv`] never wait.
//! - [`Chan::close`] never waits: later sends get their value back as [`Closed`], and receivers
//!   drain what is left before they see it.
//! - Values come out in the order they went in, each once.
//! - The ring (`Queue`) is a lock-free bounded Vyukov MPMC atomic ring buffer (per-slot `AtomicUsize`
//!   sequence number with `2 * pos` / `2 * pos + 1` encoding supporting any `NonZeroUsize` capacity
//!   including 1, cache-line-padded `head`/`tail` cursors with `CLOSED_BIT` packed into `tail` for
//!   linearizable close). The final ticket (after `usize::MAX >> 1` successful sends) closes
//!   the channel automatically. Receivers can drain all accepted values before observing close.
//!   Fast-path `send`/`recv`/`try_send`/`try_recv` never acquire a lock. The
//!   slow-path `Signal` pair (`not_empty`/`not_full`) is touched only when the ring is full/empty
//!   or a waiter is parked. Both kinds are this one type, told apart by its [`Messages`] parameter
//!   (rule strategy-is-a-type-parameter): only the constructors differ.
//! - Cost: one allocation of `capacity` slots when made; an uncontended send or receive is one
//!   CAS, a copy/move of the value into or out of its slot, and an atomic load of the waiter count.

use core::alloc::Allocator;
use core::{
    cell::UnsafeCell,
    fmt,
    marker::PhantomData,
    mem::MaybeUninit,
    num::NonZeroUsize,
};
#[cfg(blaze_check)]
use blaze_check::sync::atomic::{AtomicUsize, Ordering, fence};
#[cfg(not(blaze_check))]
use core::sync::atomic::{AtomicUsize, Ordering, fence};

use blaze_own::Vec;

use crate::{
    Plant, Stopped,
    cx::Cx,
    flat::Flat,
    sync::{CachePadded, Lock, Signal, SpinWait, wait_ready},
};

/// What a channel's messages may be: [`Copies`] (flat values, from [`bounded`]) or [`Moves`]
/// (owned values, from [`owned`]).
pub trait Messages {
    /// What its errors and its `Debug` call the kind.
    const KIND: &'static str;
}

/// Flat messages: their bytes are copied in and out ([`bounded`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Copies;

/// Owned values, moved to the receiver in this process ([`owned`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Moves;

impl Messages for Copies {
    const KIND: &'static str = "flat";
}

impl Messages for Moves {
    const KIND: &'static str = "owned";
}

/// A bounded lock-free MPMC channel. See the module's doc. Made by [`bounded`] (flat messages,
/// the default `M`) or [`owned`] ([`OwnedChan`]).
pub struct Chan<T, A: Allocator, M: Messages = Copies> {
    name: &'static str,
    queue: Queue<T, A>,
    send_waiters: CachePadded<AtomicUsize>,
    recv_waiters: CachePadded<AtomicUsize>,
    not_empty: Signal,
    not_full: Signal,
    messages: PhantomData<M>,
}

/// A bounded channel of owned values, from [`owned`]: what it is for is in the module's doc.
pub type OwnedChan<T, A> = Chan<T, A, Moves>;

/// A channel named `name` of flat messages, holding at most `capacity`, its ring allocated now
/// in `alloc`. There is no constructor without a capacity.
///
/// Built by rustc, `Flat` holds of every type, so the walk is asserted here for `T` as this is
/// compiled: a message type with an address inside does not compile ([`crate::flat`]'s
/// `compile_fail` example). Built by blaze, the bound itself is the walk.
pub fn bounded<T: Flat, A: Allocator>(name: &'static str, capacity: NonZeroUsize, alloc: A) -> Chan<T, A> {
    #[cfg(not(blaze))]
    let () = const { assert!(crate::flat::is_flat::<T>()) };
    Chan::made(name, capacity, alloc, Plant::None, Slip::None)
}

/// A channel named `name` of owned values, holding at most `capacity`, its ring allocated now
/// in `alloc`. Prefer [`bounded`] when the message can be flat (the module's doc says when it
/// cannot).
pub fn owned<T, A: Allocator>(name: &'static str, capacity: NonZeroUsize, alloc: A) -> OwnedChan<T, A> {
    Chan::made(name, capacity, alloc, Plant::None, Slip::None)
}

/// The channel was closed: the value a send gave back.
#[derive(PartialEq, Eq, Debug)]
pub struct Closed<T> {
    pub chan: &'static str,
    pub value: T,
}

/// Why a send did not deliver its value, which it gives back.
#[derive(PartialEq, Eq, Debug)]
pub enum SendError<T> {
    /// The channel is closed.
    Closed(Closed<T>),
    /// No back slot could be claimed immediately ([`Chan::try_send`] only).
    Full { chan: &'static str, value: T },
    /// The wait for room stopped so.
    Stopped { value: T, stopped: Stopped },
}

/// Why a receive gave no value.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub enum RecvError {
    /// The channel is closed and empty.
    Closed { chan: &'static str },
    /// No front value could be claimed immediately ([`Chan::try_recv`] only).
    Empty { chan: &'static str },
    /// The wait for a value stopped so.
    Stopped(Stopped),
}

/// A planted bug in the ring's index arithmetic, for its test's control (skill `testing`):
/// always [`Slip::None`] outside this crate's tests.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[cfg_attr(not(test), expect(dead_code, reason = "the planted slip is made by the tests only"))]
pub(crate) enum Slip {
    None,
    /// The back of the ring is found from the count alone, as if the front never moved.
    BackForgetsFront,
}

/// Bit 0 of [`Queue::tail`] marks a closed channel so `close()` linearizes atomically against
/// concurrent producer `tail` CASes without a lock.
const CLOSED_BIT: usize = 1;

/// One slot of the Vyukov bounded MPMC ring.
///
/// Sequence invariant (`seq` starts at `2 * i` for slot `i`):
/// - `seq == 2 * pos`: slot is empty and ready for producer `pos` to claim and write.
/// - `seq == 2 * pos + 1`: slot holds an initialized `T` ready for consumer `pos` to claim and read.
/// - After consumer `pos` reads `val`, it stores `seq = 2 * (pos + slots.len())` with `Release`.
///
/// Using `2 * pos` / `2 * pos + 1` keeps write-ready and read-ready sequence numbers disjoint even
/// when `capacity == 1`.
struct Slot<T> {
    seq: AtomicUsize,
    val: UnsafeCell<MaybeUninit<T>>,
}

/// Lock-free bounded Vyukov MPMC ring buffer.
///
/// Invariants: `slots.len()` never changes after construction; `tail >> 1` is the next producer
/// ticket (bit 0 = [`CLOSED_BIT`]); `head` is the next consumer ticket; at most one thread owns
/// `slot.val` at any instant, synchronized by Acquire/Release on `slot.seq`.
pub(crate) struct Queue<T, A: Allocator> {
    slots: Vec<Slot<T>, A>,
    /// `slots.len() - 1` when `slots.len()` is a power of two, `usize::MAX` otherwise.
    mask: usize,
    tail: CachePadded<AtomicUsize>,
    head: CachePadded<AtomicUsize>,
    #[cfg(test)]
    slip: Slip,
}

// SAFETY: `Queue` transfers ownership of `T` between threads strictly via per-slot Acquire/Release
// sequence numbers so at most one thread accesses `slot.val` at a time. `slots` is never
// reallocated after construction and `alloc` is used only on drop.
#[expect(unsafe_code, reason = "Vyukov MPMC ring enforces exclusive slot access via atomic sequence numbers")]
unsafe impl<T: Send, A: Allocator + Send> Send for Queue<T, A> {}
#[expect(unsafe_code, reason = "Vyukov MPMC ring enforces exclusive slot access via atomic sequence numbers")]
unsafe impl<T: Send, A: Allocator + Send> Sync for Queue<T, A> {}

impl<T, A: Allocator> Drop for Queue<T, A> {
    fn drop(&mut self) {
        if !core::mem::needs_drop::<T>() {
            return;
        }
        let head = self.head.load(Ordering::Relaxed);
        let tail = self.tail.load(Ordering::Relaxed) >> 1;
        for pos in head..tail {
            let idx = self.slot_index(pos);
            let Some(slot) = self.slots.get(idx) else {
                continue;
            };
            if slot.seq.load(Ordering::Relaxed) == pos.wrapping_mul(2).wrapping_add(1) {
                // SAFETY: `seq == 2*pos + 1` means this slot holds an initialized `T` that was
                // never popped, and `&mut self` guarantees exclusive ownership on drop.
                #[expect(unsafe_code, reason = "dropping unread initialized Vyukov ring slot on Queue drop")]
                unsafe {
                    (*slot.val.get()).assume_init_drop();
                }
            }
        }
    }
}

/// Why [`Queue::offer`] refused a value.
pub(crate) enum Offer<T> {
    Full(T),
    Closed(T),
}

/// Why [`Queue::try_pop`] had none.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Take {
    Empty,
    /// The front is reserved but unpublished, or another receiver won the race.
    Pending,
    Closed,
}

impl<T, A: Allocator> Queue<T, A> {
    #[cfg(test)]
    pub(crate) fn new_in(capacity: NonZeroUsize, alloc: A, plant: Plant) -> Queue<T, A> {
        Queue::slipped(capacity, alloc, plant, Slip::None)
    }

    pub(crate) fn slipped(capacity: NonZeroUsize, alloc: A, plant: Plant, slip: Slip) -> Queue<T, A> {
        let cap = match plant {
            Plant::ChanPassesCapacity => capacity.get().saturating_add(1),
            Plant::None | Plant::SubdirKeepsParent | Plant::OpenCreates | Plant::LexicalParent | Plant::WaitIgnoresDeadline | Plant::UntilWidens | Plant::WaitIgnoresCancel | Plant::ArenaUnlimited | Plant::SyncSkipped | Plant::EnvOnlyReplaces | Plant::CancelSkipsWait | Plant::CloseSkipsSync | Plant::JoinDropsFailure | Plant::OffersIgnored | Plant::OnlyWidens | Plant::KvPutUnsynced | Plant::LocalDropsChunk | Plant::HttpOnlyIgnored | Plant::BudgetCheckedAfter | Plant::KeyIgnoresLast | Plant::MemoNeverEvicts | Plant::MemoSharesPoints | Plant::NestedUnderGrandparent | Plant::PublishBeforeRename | Plant::DurableSkipsNameSync | Plant::UnsyncedRenameSyncs | Plant::FlushedBeforeFlush | Plant::StaleFlushedCloned | Plant::ParJoinsInRunOrder | Plant::FreezeLeaks | Plant::SwapFreesAtOnce | Plant::FlightComputesTwice | Plant::PublishOnceOverwrites | Plant::OrderTokenTwice | Plant::TaskMigrates | Plant::AncestorsUnbounded | Plant::SharedTemporary | Plant::ReplaceOnPublish => capacity.get(),
        };
        let mut slots = Vec::with_capacity_in(cap, alloc);
        for i in 0..cap {
            slots.push(Slot {
                seq: AtomicUsize::new(i.wrapping_mul(2)),
                val: UnsafeCell::new(MaybeUninit::uninit()),
            });
        }
        let mask = if cap.is_power_of_two() { cap - 1 } else { usize::MAX };
        #[cfg(not(test))]
        let _ = slip;
        Queue {
            slots,
            mask,
            tail: CachePadded::new(AtomicUsize::new(0)),
            head: CachePadded::new(AtomicUsize::new(0)),
            #[cfg(test)]
            slip,
        }
    }

    #[inline]
    fn slot_index(&self, pos: usize) -> usize {
        if self.mask != usize::MAX {
            pos & self.mask
        } else {
            pos % self.slots.len()
        }
    }

    #[inline]
    fn push_slot_index(&self, pos: usize) -> usize {
        #[cfg(test)]
        if self.slip == Slip::BackForgetsFront {
            let head = self.head.load(Ordering::Relaxed);
            return self.slot_index(pos.wrapping_sub(head));
        }
        self.slot_index(pos)
    }

    /// Lock-free MPMC enqueue: writes `value` into the next free slot if open and not full.
    pub(crate) fn try_push(&self, value: T) -> Result<(), Offer<T>> {
        let mut raw_tail = self.tail.load(Ordering::Relaxed);
        let mut spin = SpinWait::new();
        loop {
            if (raw_tail & CLOSED_BIT) != 0 {
                return Err(Offer::Closed(value));
            }
            let pos = raw_tail >> 1;
            let idx = self.push_slot_index(pos);
            let Some(slot) = self.slots.get(idx) else {
                return Err(Offer::Full(value));
            };
            let seq = slot.seq.load(Ordering::Acquire);
            let want = pos.wrapping_mul(2);
            let diff = isize::from_ne_bytes(seq.wrapping_sub(want).to_ne_bytes());
            if diff == 0 {
                // Reserve the final representable ticket and close in the same CAS.
                // Reusing a ticket could let a suspended producer claim a stale slot,
                // and a wrapped tail would no longer agree with head on drain.
                let next_raw = if raw_tail >= usize::MAX - 3 { usize::MAX } else { raw_tail + 2 };
                match self.tail.compare_exchange(
                    raw_tail,
                    next_raw,
                    Ordering::AcqRel,
                    Ordering::Relaxed,
                ) {
                    Ok(_) => {
                        // SAFETY: winning `tail` CAS grants exclusive write access to `slot` for
                        // ticket `pos`; `Acquire` on `slot.seq` synchronized with the prior
                        // consumer's `Release` store.
                        #[expect(unsafe_code, reason = "exclusive write to claimed Vyukov ring slot")]
                        unsafe {
                            (*slot.val.get()).write(value);
                        }
                        slot.seq.store(want.wrapping_add(1), Ordering::Release);
                        return Ok(());
                    }
                    Err(observed) => raw_tail = observed,
                }
            } else if diff < 0 {
                let now_tail = self.tail.load(Ordering::Acquire);
                if (now_tail & CLOSED_BIT) != 0 {
                    return Err(Offer::Closed(value));
                }
                if now_tail == raw_tail {
                    return Err(Offer::Full(value));
                }
                raw_tail = now_tail;
            } else {
                let now_tail = self.tail.load(Ordering::Relaxed);
                #[cfg(test)]
                if self.slip == Slip::BackForgetsFront && now_tail == raw_tail {
                    return Err(Offer::Full(value));
                }
                raw_tail = now_tail;
            }
            // Competing producers must not keep a sender inside this attempt
            // indefinitely, bypassing its deadline and cancellation checks.
            if raw_tail & CLOSED_BIT != 0 {
                return Err(Offer::Closed(value));
            }
            if !spin.pause() {
                return Err(Offer::Full(value));
            }
        }
    }

    /// Never wait for a producer. A successful tail CAS commits to publishing the slot
    /// even across close, so only a closed tail equal to the head proves a full drain.
    pub(crate) fn try_pop(&self) -> Result<T, Take> {
        let mut pos = self.head.load(Ordering::Acquire);
        let mut spin = SpinWait::new();
        loop {
            let idx = self.slot_index(pos);
            let Some(slot) = self.slots.get(idx) else {
                return Err(Take::Empty);
            };
            let seq = slot.seq.load(Ordering::Acquire);
            let want = pos.wrapping_mul(2).wrapping_add(1);
            if seq == want {
                let next_pos = pos.wrapping_add(1);
                match self.head.compare_exchange(
                    pos,
                    next_pos,
                    Ordering::AcqRel,
                    Ordering::Acquire,
                ) {
                    Ok(_) => {
                        // SAFETY: winning `head` CAS grants exclusive read access to `slot` for
                        // ticket `pos`; `Acquire` on `slot.seq` synchronized with the producer's
                        // `Release` store after writing `val`.
                        #[expect(unsafe_code, reason = "exclusive read from claimed Vyukov ring slot")]
                        let value = unsafe { (*slot.val.get()).assume_init_read() };
                        let next_seq = pos.wrapping_add(self.slots.len()).wrapping_mul(2);
                        slot.seq.store(next_seq, Ordering::Release);
                        return Ok(value);
                    }
                    Err(observed) => pos = observed,
                }
            } else {
                let raw_tail = self.tail.load(Ordering::Acquire);
                let now_head = self.head.load(Ordering::Acquire);
                if now_head == pos {
                    if raw_tail >> 1 != pos {
                        return Err(Take::Pending);
                    }
                    return Err(if raw_tail & CLOSED_BIT != 0 { Take::Closed } else { Take::Empty });
                }
                pos = now_head;
            }
            // Bound retries even under continuous competing head advances.
            if !spin.pause() {
                return Err(Take::Pending);
            }
        }
    }

    /// Marks the ring closed atomically so all subsequent pushes fail with [`Offer::Closed`].
    pub(crate) fn close_concurrent(&self) {
        self.tail.fetch_or(CLOSED_BIT, Ordering::AcqRel);
    }

    /// `value` in at the back, if there is room and the queue is open.
    #[cfg(test)]
    pub(crate) fn offer(&mut self, value: T) -> Result<(), Offer<T>> {
        self.try_push(value)
    }

    /// The value at the front: once the queue is closed, what is left, then `Closed`.
    #[cfg(test)]
    pub(crate) fn take(&mut self) -> Result<T, Take> {
        self.try_pop()
    }

    #[cfg(test)]
    pub(crate) fn close(&mut self) {
        self.close_concurrent();
    }

    pub(crate) fn len(&self) -> usize {
        let tail = self.tail.load(Ordering::Acquire) >> 1;
        let head = self.head.load(Ordering::Acquire);
        tail.saturating_sub(head).min(self.slots.len())
    }
}

/// Decrements a parked waiter counter on every exit path (including cancellation, deadline, or
/// unwind) so `send_waiters` / `recv_waiters` never leak.
struct WaiterGuard<'a>(&'a AtomicUsize);

impl Drop for WaiterGuard<'_> {
    #[inline]
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::SeqCst);
    }
}

impl<T, A: Allocator, M: Messages> Chan<T, A, M> {
    fn made(name: &'static str, capacity: NonZeroUsize, alloc: A, plant: Plant, slip: Slip) -> Chan<T, A, M> {
        Chan {
            name,
            queue: Queue::slipped(capacity, alloc, plant, slip),
            send_waiters: CachePadded::new(AtomicUsize::new(0)),
            recv_waiters: CachePadded::new(AtomicUsize::new(0)),
            not_empty: Signal::new(name),
            not_full: Signal::new(name),
            messages: PhantomData,
        }
    }

    /// A channel with a planted bug, for this crate's tests.
    #[cfg(test)]
    pub(crate) fn planted(name: &'static str, capacity: NonZeroUsize, alloc: A, plant: Plant) -> Chan<T, A, M> {
        Chan::made(name, capacity, alloc, plant, Slip::None)
    }

    /// A channel whose ring has a planted slip, for this crate's tests.
    #[cfg(test)]
    pub(crate) fn slipped(name: &'static str, capacity: NonZeroUsize, alloc: A, slip: Slip) -> Chan<T, A, M> {
        Chan::made(name, capacity, alloc, Plant::None, slip)
    }

    /// The channel's name: what its errors and its waits' spans say.
    pub fn name(&self) -> &'static str {
        self.name
    }

    // Each waiter uses a private lock so neither notification nor Signal's lock
    // reacquisition can block behind a producer suspended inside try_push.
    // The Release slot store and paired fences protect registration.
    // If a notify races the final predicate check and entry to Signal::wait_for,
    // wait_ready rechecks the slot within the same bounded cancellation slice.
    #[inline]
    fn wake_receiver_if_waiting(&self) {
        fence(Ordering::SeqCst);
        if self.queue.tail.load(Ordering::Acquire) & CLOSED_BIT != 0 {
            // A late publication or the last representable ticket can complete a drain.
            self.not_empty.notify_all();
            self.not_full.notify_all();
        } else if self.recv_waiters.load(Ordering::Relaxed) > 0 {
            self.not_empty.notify_one();
        }
    }

    #[inline]
    fn wake_sender_if_waiting(&self) {
        fence(Ordering::SeqCst);
        if self.send_waiters.load(Ordering::Relaxed) > 0 {
            self.not_full.notify_one();
        }
    }

    /// Sends `value`, waiting for room until `cx`'s deadline or cancellation; a send that does
    /// not deliver gives `value` back. Lock-free on the fast path.
    pub fn send(&self, cx: &Cx, value: T) -> Result<(), SendError<T>> {
        let chan = self.name();
        if let Err(stopped) = cx.check() {
            return Err(SendError::Stopped { value, stopped });
        }
        // Fast path: 100% lock-free Vyukov CAS.
        let mut held = match self.queue.try_push(value) {
            Ok(()) => {
                self.wake_receiver_if_waiting();
                return Ok(());
            }
            Err(Offer::Closed(value)) => return Err(SendError::Closed(Closed { chan, value })),
            Err(Offer::Full(value)) => Some(value),
        };
        let io = cx.io();
        if io.with_sim(|_| ()).is_some() {
            let sent = cx.wait_for(io, || {
                let value = held.take()?;
                match self.queue.try_push(value) {
                    Ok(()) => Some(Ok(())),
                    Err(Offer::Closed(value)) => Some(Err(value)),
                    Err(Offer::Full(value)) => {
                        held = Some(value);
                        None
                    }
                }
            });
            return match (sent, held) {
                (Ok(Ok(())), _) => {
                    self.wake_receiver_if_waiting();
                    Ok(())
                }
                (Ok(Err(value)), _) => Err(SendError::Closed(Closed { chan, value })),
                (Err(stopped), Some(value)) => Err(SendError::Stopped { value, stopped }),
                (Err(stopped), None) => unreachable!("bstd::sync::chan {chan}: a stopped send kept its value ({stopped})"),
            };
        }
        // Brief bounded spin before parking to catch tight producer/consumer handoffs lock-free.
        let mut spin = SpinWait::new();
        while spin.pause() {
            if let Some(value) = held.take() {
                match self.queue.try_push(value) {
                    Ok(()) => {
                        self.wake_receiver_if_waiting();
                        return Ok(());
                    }
                    Err(Offer::Closed(value)) => return Err(SendError::Closed(Closed { chan, value })),
                    Err(Offer::Full(value)) => held = Some(value),
                }
            }
            if let Err(stopped) = cx.stopped(io) {
                let value = match held {
                    Some(v) => v,
                    None => unreachable!("bstd::sync::chan {chan}: a stopped send kept its value ({stopped})"),
                };
                return Err(SendError::Stopped { value, stopped });
            }
        }
        // Slow path: Dekker waiter registration + condition wait on `not_full`.
        self.send_waiters.fetch_add(1, Ordering::SeqCst);
        let waiter = WaiterGuard(&self.send_waiters);
        fence(Ordering::SeqCst);
        let sent = wait_ready(cx, &Lock::new(chan, ()), &self.not_full, |_| {
            let value = held.take()?;
            match self.queue.try_push(value) {
                Ok(()) => Some(Ok(())),
                Err(Offer::Closed(value)) => Some(Err(value)),
                Err(Offer::Full(value)) => {
                    held = Some(value);
                    None
                }
            }
        });
        drop(waiter);
        match (sent, held) {
            (Ok(Ok(())), _) => {
                self.wake_receiver_if_waiting();
                Ok(())
            }
            (Ok(Err(value)), _) => Err(SendError::Closed(Closed { chan, value })),
            (Err(stopped), Some(value)) => Err(SendError::Stopped { value, stopped }),
            (Err(stopped), None) => unreachable!("bstd::sync::chan {chan}: a stopped send kept its value ({stopped})"),
        }
    }

    /// Sends `value` if there is room now; never waits and never locks.
    pub fn try_send(&self, value: T) -> Result<(), SendError<T>> {
        let chan = self.name();
        match self.queue.try_push(value) {
            Ok(()) => {
                self.wake_receiver_if_waiting();
                Ok(())
            }
            Err(Offer::Full(value)) => Err(SendError::Full { chan, value }),
            Err(Offer::Closed(value)) => Err(SendError::Closed(Closed { chan, value })),
        }
    }

    /// The next value, waiting for one until `cx`'s deadline or cancellation; once the channel
    /// is closed, what is left, then [`RecvError::Closed`]. Lock-free on the fast path.
    pub fn recv(&self, cx: &Cx) -> Result<T, RecvError> {
        let chan = self.name();
        cx.check().map_err(RecvError::Stopped)?;
        // Fast path: 100% lock-free Vyukov CAS.
        match self.queue.try_pop() {
            Ok(value) => {
                self.wake_sender_if_waiting();
                return Ok(value);
            }
            Err(Take::Closed) => return Err(RecvError::Closed { chan }),
            Err(Take::Empty | Take::Pending) => {}
        }
        let io = cx.io();
        if io.with_sim(|_| ()).is_some() {
            let got = cx.wait_for(io, || match self.queue.try_pop() {
                Ok(value) => Some(Ok(value)),
                Err(Take::Closed) => Some(Err(RecvError::Closed { chan })),
                Err(Take::Empty | Take::Pending) => None,
            });
            return match got {
                Ok(Ok(value)) => {
                    self.wake_sender_if_waiting();
                    Ok(value)
                }
                Ok(Err(closed)) => Err(closed),
                Err(stopped) => Err(RecvError::Stopped(stopped)),
            };
        }
        // Brief bounded spin before parking to catch tight producer/consumer handoffs lock-free.
        let mut spin = SpinWait::new();
        while spin.pause() {
            cx.stopped(io).map_err(RecvError::Stopped)?;
            match self.queue.try_pop() {
                Ok(value) => {
                    self.wake_sender_if_waiting();
                    return Ok(value);
                }
                Err(Take::Closed) => return Err(RecvError::Closed { chan }),
                Err(Take::Empty | Take::Pending) => {}
            }
        }
        // Slow path: Dekker waiter registration + condition wait on `not_empty`.
        self.recv_waiters.fetch_add(1, Ordering::SeqCst);
        let waiter = WaiterGuard(&self.recv_waiters);
        fence(Ordering::SeqCst);
        let got = wait_ready(cx, &Lock::new(chan, ()), &self.not_empty, |_| match self.queue.try_pop() {
            Ok(value) => Some(Ok(value)),
            Err(Take::Closed) => Some(Err(RecvError::Closed { chan })),
            Err(Take::Empty | Take::Pending) => None,
        });
        drop(waiter);
        match got {
            Ok(Ok(value)) => {
                self.wake_sender_if_waiting();
                Ok(value)
            }
            Ok(Err(closed)) => Err(closed),
            Err(stopped) => Err(RecvError::Stopped(stopped)),
        }
    }

    /// The next value if there is one now; never waits and never locks.
    pub fn try_recv(&self) -> Result<T, RecvError> {
        let chan = self.name();
        match self.queue.try_pop() {
            Ok(value) => {
                self.wake_sender_if_waiting();
                Ok(value)
            }
            Err(Take::Empty | Take::Pending) => Err(RecvError::Empty { chan }),
            Err(Take::Closed) => Err(RecvError::Closed { chan }),
        }
    }

    /// Closes the channel atomically and wakes every parked sender and receiver.
    pub fn close(&self) {
        self.queue.close_concurrent();
        fence(Ordering::SeqCst);
        self.not_empty.notify_all();
        self.not_full.notify_all();
    }

    /// How many values wait in it now.
    pub fn len(&self) -> usize {
        self.queue.len()
    }

    /// Whether none waits in it now.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

impl<T> fmt::Display for SendError<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SendError::Closed(Closed { chan, .. }) => write!(f, "bstd::sync::chan {chan}: closed, the value given back"),
            SendError::Full { chan, .. } => write!(f, "bstd::sync::chan {chan}: full, the value given back"),
            SendError::Stopped { stopped, .. } => write!(f, "bstd::sync::chan: a send stopped waiting for room: {stopped}"),
        }
    }
}

impl<T: fmt::Debug> core::error::Error for SendError<T> {}

impl fmt::Display for RecvError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RecvError::Closed { chan } => write!(f, "bstd::sync::chan {chan}: closed and empty"),
            RecvError::Empty { chan } => write!(f, "bstd::sync::chan {chan}: empty"),
            RecvError::Stopped(stopped) => write!(f, "bstd::sync::chan: a receive stopped waiting: {stopped}"),
        }
    }
}

impl core::error::Error for RecvError {}

impl<T, A: Allocator, M: Messages> fmt::Debug for Chan<T, A, M> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Chan").field("name", &self.name()).field("messages", &M::KIND).finish()
    }
}

#[cfg(test)]
mod vyukov_tests {
    use core::{
        num::NonZeroUsize,
        sync::atomic::{AtomicUsize as CoreAtomicUsize, Ordering as CoreOrd},
    };

    use blaze_own::testing::TestHeap;

    use super::*;

    /// Pause the first producer immediately after its successful tail CAS.
    #[cfg(not(blaze_check))]
    fn pending_front() -> OwnedChan<u32, TestHeap> {
        let chan = owned("test.pending", NonZeroUsize::new(2).expect("two"), TestHeap);
        assert_eq!(chan.queue.tail.compare_exchange(0, 2, Ordering::AcqRel, Ordering::Relaxed), Ok(0));
        chan
    }

    #[cfg(not(blaze_check))]
    #[test]
    fn reserved_front_is_pending_across_close_and_drains_in_order() {
        let mut chan = pending_front();
        let empty = Err(RecvError::Empty { chan: chan.name() });
        assert_eq!(chan.queue.try_pop(), Err(Take::Pending));
        assert_eq!(chan.try_recv(), empty);
        chan.try_send(22).expect("second producer publishes first");
        chan.close();
        assert_eq!(chan.queue.try_pop(), Err(Take::Pending));
        assert_eq!(chan.try_recv(), empty);
        assert!(matches!(chan.try_send(33), Err(SendError::Closed(Closed { value: 33, .. }))));

        let io = crate::io::Io::sim(7);
        let cx = io.cx(core::time::Duration::from_millis(5), crate::mem::TASK_FRAME).expect("context");
        cx.stopped(cx.io()).expect("deadline starts in the future");
        assert!(matches!(chan.recv(&cx), Err(RecvError::Stopped(Stopped::Deadline { .. }))));

        let slot = chan.queue.slots.first_mut().expect("reserved front");
        slot.val.get_mut().write(11);
        slot.seq.store(1, Ordering::Release);
        assert_eq!(chan.try_recv(), Ok(11));
        assert_eq!(chan.try_recv(), Ok(22));
        assert_eq!(chan.try_recv(), Err(RecvError::Closed { chan: chan.name() }));
    }

    #[cfg(not(blaze_check))]
    #[test]
    fn cancellation_interrupts_a_parked_receiver_after_close() {
        use crate::{
            cx::CancelSource,
            mem::TASK_FRAME,
            task::tests::{all_parked, flat, native, root_on, stopped},
        };

        let chan = pending_front();
        chan.close();
        let running = flat(2);
        let io = native();
        let cx = root_on(&io, running.pool());
        all_parked(running.pool());
        let cancel = CancelSource::new();
        let scope = cx.scope();
        let task = scope.must_overlap("pending.recv", TASK_FRAME, |worker| {
            Ok::<_, &'static str>(chan.recv(&worker.with_cancel_token(&cancel.token())))
        }).expect("receiver");
        while chan.recv_waiters.load(Ordering::Acquire) == 0 {
            cx.stopped(cx.io()).expect("receiver registers before the root deadline");
            std::thread::yield_now();
        }
        cancel.cancel();
        assert!(matches!(task.join(&cx), Ok(Err(RecvError::Stopped(Stopped::Cancelled { .. })))));
        assert_eq!(scope.join(&cx), Ok(()));
        assert_eq!(chan.recv_waiters.load(Ordering::Acquire), 0);
        drop(cx);
        stopped(running);
    }

    #[cfg(not(blaze_check))]
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct Tagged {
        producer: u16,
        seq: u32,
    }

    /// Multi-producer / multi-consumer contention stress across capacities including 1 and
    /// non-powers-of-two (1, 2, 3, 7, 16, 64): verifies exact delivery (zero loss, zero
    /// duplication), strict per-producer FIFO order, and clean `close()` wakeups across blocking
    /// `send`/`recv`.
    #[cfg(not(blaze_check))]
    #[test]
    fn vyukov_mpmc_concurrent_fifo_no_loss_no_dup_and_clean_close() {
        use crate::{
            mem::TASK_FRAME,
            task::tests::{all_parked, flat, native, root_on, stopped},
        };

        const PRODUCERS: usize = 4;
        const CONSUMERS: usize = 4;
        const PER_PRODUCER: u32 = 400;

        // `Scope::must_overlap` reserves 1 worker budget slot for the spawner (4 producers + 4 consumers + spawner = 9).
        let running = flat(9);
        let io = native();
        let cx = root_on(&io, running.pool());

        for cap in [1usize, 2, 3, 7, 16, 64] {
            all_parked(running.pool());
            let chan = bounded::<Tagged, TestHeap>(
                "test.vyukov.mpmc",
                NonZeroUsize::new(cap).expect("nonzero"),
                TestHeap,
            );
            let producers_done = CoreAtomicUsize::new(0);
            let scope = cx.scope();

            let mut p_tasks = Vec::with_capacity_in(PRODUCERS, TestHeap);
            for pid in 0..PRODUCERS {
                let chan_ref = &chan;
                let done_ref = &producers_done;
                p_tasks.push(
                    scope
                        .must_overlap("vyukov.prod", TASK_FRAME, move |cx| -> Result<(), &'static str> {
                            for seq in 0..PER_PRODUCER {
                                chan_ref
                                    .send(cx, Tagged { producer: u16::try_from(pid).expect("pid"), seq })
                                    .expect("send");
                            }
                            if done_ref.fetch_add(1, CoreOrd::AcqRel) + 1 == PRODUCERS {
                                chan_ref.close();
                            }
                            Ok(())
                        })
                        .expect("producer task"),
                );
            }

            let mut c_tasks = Vec::with_capacity_in(CONSUMERS, TestHeap);
            for _ in 0..CONSUMERS {
                let chan_ref = &chan;
                c_tasks.push(
                    scope
                        .must_overlap("vyukov.cons", TASK_FRAME, move |cx| -> Result<Vec<Tagged, TestHeap>, &'static str> {
                            let mut got = Vec::new_in(TestHeap);
                            loop {
                                match chan_ref.recv(cx) {
                                    Ok(msg) => got.push(msg),
                                    Err(RecvError::Closed { .. }) => break,
                                    Err(other) => panic!("cap={cap}: unexpected recv error: {other:?}"),
                                }
                            }
                            Ok(got)
                        })
                        .expect("consumer task"),
                );
            }

            while let Some(task) = p_tasks.pop() {
                assert_eq!(task.join(&cx), Ok(()));
            }
            let per_prod = usize::try_from(PER_PRODUCER).expect("per_prod");
            let mut seen = Vec::with_capacity_in(PRODUCERS * per_prod, TestHeap);
            seen.resize(PRODUCERS * per_prod, 0u32);
            let mut total = 0usize;
            while let Some(task) = c_tasks.pop() {
                let items = task.join(&cx).expect("consumer");
                // Within each single consumer's stream, any two messages from the same producer
                // must arrive in strictly increasing sequence order (FIFO).
                let mut last_seq = [None::<u32>; PRODUCERS];
                for msg in items {
                    let p = usize::from(msg.producer);
                    if let Some(prev) = last_seq[p] {
                        assert!(
                            msg.seq > prev,
                            "cap={cap}: FIFO violation for producer {p}: {} after {prev}",
                            msg.seq
                        );
                    }
                    last_seq[p] = Some(msg.seq);
                    let seq_idx = usize::try_from(msg.seq).expect("seq");
                    seen[p * per_prod + seq_idx] += 1;
                    total += 1;
                }
            }
            assert_eq!(scope.join(&cx), Ok(()));
            assert_eq!(total, PRODUCERS * per_prod, "cap={cap}: total received");
            for p in 0..PRODUCERS {
                for seq in 0..per_prod {
                    let count = seen[p * per_prod + seq];
                    assert_eq!(count, 1, "cap={cap}: producer {p} seq {seq} received {count} times");
                }
            }
            assert!(chan.is_empty());
        }

        drop(cx);
        stopped(running);
    }

    /// Mid-flight `close()` race under concurrent MPMC traffic: every `Ok(())` send MUST be
    /// received exactly once, every `Err(SendError::Closed)` MUST return its value, and every
    /// owned `Drop` item MUST drop exactly once (zero double-drops, zero leaks).
    #[cfg(not(blaze_check))]
    #[test]
    fn vyukov_concurrent_close_race_preserves_every_sent_and_rejected_owned_item() {
        use crate::{
            mem::TASK_FRAME,
            task::tests::{all_parked, flat, native, root_on, stopped},
        };

        #[derive(Debug)]
        struct DropTrack<'a> {
            id: usize,
            drops: &'a CoreAtomicUsize,
        }
        impl Drop for DropTrack<'_> {
            fn drop(&mut self) {
                self.drops.fetch_add(1, CoreOrd::Relaxed);
            }
        }

        // `Scope::must_overlap` reserves 1 worker budget slot for the spawner (4 producers + 2 consumers + 1 closer + spawner = 8).
        let running = flat(8);
        let io = native();
        let cx = root_on(&io, running.pool());

        for cap in [1usize, 3, 8] {
            all_parked(running.pool());
            let drops = CoreAtomicUsize::new(0);
            let chan = owned::<DropTrack<'_>, TestHeap>(
                "test.vyukov.close_race",
                NonZeroUsize::new(cap).expect("nonzero"),
                TestHeap,
            );
            let sent_ok = CoreAtomicUsize::new(0);
            let rejected = CoreAtomicUsize::new(0);
            let created = CoreAtomicUsize::new(0);

            let scope = cx.scope();
            let mut p_tasks = Vec::with_capacity_in(4, TestHeap);
            for pid in 0..4usize {
                let chan_ref = &chan;
                let drops_ref = &drops;
                let sent_ref = &sent_ok;
                let rej_ref = &rejected;
                let created_ref = &created;
                p_tasks.push(
                    scope
                        .must_overlap("vyukov.race.p", TASK_FRAME, move |cx| -> Result<(), &'static str> {
                            for seq in 0..250usize {
                                let id = pid * 1000 + seq;
                                created_ref.fetch_add(1, CoreOrd::Relaxed);
                                let item = DropTrack { id, drops: drops_ref };
                                let res = if seq % 3 == 0 {
                                    chan_ref.try_send(item)
                                } else {
                                    chan_ref.send(cx, item)
                                };
                                match res {
                                    Ok(()) => {
                                        sent_ref.fetch_add(1, CoreOrd::Relaxed);
                                    }
                                    Err(SendError::Closed(Closed { value, .. })) => {
                                        assert_eq!(value.id, id);
                                        rej_ref.fetch_add(1, CoreOrd::Relaxed);
                                        break;
                                    }
                                    Err(SendError::Full { value, .. }) => {
                                        assert_eq!(value.id, id);
                                        rej_ref.fetch_add(1, CoreOrd::Relaxed);
                                    }
                                    Err(other) => panic!("unexpected send error: {other:?}"),
                                }
                            }
                            Ok(())
                        })
                        .expect("producer"),
                );
            }

            let mut c_tasks = Vec::with_capacity_in(2, TestHeap);
            for _ in 0..2usize {
                let chan_ref = &chan;
                c_tasks.push(
                    scope
                        .must_overlap("vyukov.race.c", TASK_FRAME, move |cx| -> Result<usize, &'static str> {
                            let mut count = 0usize;
                            loop {
                                match chan_ref.recv(cx) {
                                    Ok(_item) => count += 1,
                                    Err(RecvError::Closed { .. }) => break,
                                    Err(other) => panic!("unexpected recv error: {other:?}"),
                                }
                            }
                            Ok(count)
                        })
                        .expect("consumer"),
                );
            }

            // Close mid-flight while producers and consumers are actively racing.
            let closer = {
                let chan_ref = &chan;
                scope
                    .must_overlap("vyukov.race.close", TASK_FRAME, move |_| -> Result<(), &'static str> {
                        for _ in 0..100 {
                            core::hint::spin_loop();
                        }
                        chan_ref.close();
                        Ok(())
                    })
                    .expect("closer")
            };

            assert_eq!(closer.join(&cx), Ok(()));
            let mut received = 0usize;
            while let Some(task) = c_tasks.pop() {
                received += task.join(&cx).expect("consumer");
            }
            while let Some(task) = p_tasks.pop() {
                assert_eq!(task.join(&cx), Ok(()));
            }
            assert_eq!(scope.join(&cx), Ok(()));
            assert_eq!(
                received,
                sent_ok.load(CoreOrd::Acquire),
                "cap={cap}: every accepted send must be received before Closed"
            );
            assert_eq!(
                sent_ok.load(CoreOrd::Acquire) + rejected.load(CoreOrd::Acquire),
                created.load(CoreOrd::Acquire),
                "cap={cap}: every item accounted for"
            );
            drop(chan);
            assert_eq!(
                drops.load(CoreOrd::Acquire),
                created.load(CoreOrd::Acquire),
                "cap={cap}: every owned item dropped exactly once"
            );
        }

        drop(cx);
        stopped(running);
    }

    /// Dropping a non-empty `OwnedChan` after wrap-around drops every unread slot exactly once.
    #[test]
    fn vyukov_drop_with_unread_wrapped_items_drops_each_once() {
        #[derive(Debug)]
        struct CountDrop<'a>(&'a CoreAtomicUsize);
        impl Drop for CountDrop<'_> {
            fn drop(&mut self) {
                self.0.fetch_add(1, CoreOrd::Relaxed);
            }
        }

        for cap in [1usize, 3, 4] {
            let drops = CoreAtomicUsize::new(0);
            let chan = owned::<CountDrop<'_>, TestHeap>(
                "test.vyukov.drop",
                NonZeroUsize::new(cap).expect("nonzero"),
                TestHeap,
            );
            // Wrap cursors around several times first.
            for _ in 0..(cap * 3 + 1) {
                chan.try_send(CountDrop(&drops)).expect("push");
                let _ = chan.try_recv().expect("pop");
            }
            // Now fill to capacity and drop unread.
            for _ in 0..cap {
                chan.try_send(CountDrop(&drops)).expect("push unread");
            }
            let expected = cap * 3 + 1 + cap;
            drop(chan);
            assert_eq!(drops.load(CoreOrd::Acquire), expected, "cap={cap}: exact drop count");
        }
    }

    /// Exhaustive `blaze-check` atomic interleaving model test (Rule 43): 2 producers, 1 consumer,
    /// and a concurrent closer over a capacity-1 Vyukov `Queue`, verifying zero loss, zero
    /// duplication, and clean close under every atomic schedule.
    #[cfg(blaze_check)]
    #[test]
    fn vyukov_model_check_mpmc_and_close_interleavings() {
        use blaze_check::thread::{spawn as model_spawn, yield_now as model_yield};
        blaze_check::model(|| {
            let q = blaze_own::Arc::new_in(
                Queue::<u32, TestHeap>::new_in(
                    NonZeroUsize::new(1).expect("1"),
                    TestHeap,
                    Plant::None,
                ),
                TestHeap,
            );
            let q1 = blaze_own::Arc::clone(&q);
            let q2 = blaze_own::Arc::clone(&q);
            let p1 = model_spawn(move || {
                let mut sent = 0u32;
                for v in [10u32, 11] {
                    loop {
                        match q1.try_push(v) {
                            Ok(()) => {
                                sent += 1;
                                break;
                            }
                            Err(Offer::Closed(_)) => return sent,
                            Err(Offer::Full(_)) => model_yield(),
                        }
                    }
                }
                sent
            });
            let p2 = model_spawn(move || {
                let mut sent = 0u32;
                for v in [20u32] {
                    loop {
                        match q2.try_push(v) {
                            Ok(()) => {
                                sent += 1;
                                break;
                            }
                            Err(Offer::Closed(_)) => return sent,
                            Err(Offer::Full(_)) => model_yield(),
                        }
                    }
                }
                q2.close_concurrent();
                sent
            });
            let mut got = Vec::new_in(TestHeap);
            loop {
                match q.try_pop() {
                    Ok(v) => got.push(v),
                    Err(Take::Closed) => break,
                    Err(Take::Empty | Take::Pending) => model_yield(),
                }
            }
            let s1 = p1.join().expect("p1");
            let s2 = p2.join().expect("p2");
            assert_eq!(u32::try_from(got.len()).expect("len"), s1 + s2, "exact conservation under all schedules");
        });
    }
}
