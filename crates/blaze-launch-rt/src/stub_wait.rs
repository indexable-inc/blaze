//! A stub's wait for its slot's code, with no allocation, no lock and a deadline
//! (THREADS.md design D6).
//!
//! A program thread that calls a function whose code has not come yet runs the slot's stub,
//! which lands in `table::resolve`. That thread may be any thread, at any point of its life:
//! inside a signal handler (signal-hook's registry calls registered closures from one), while
//! its thread-locals are being destroyed, or holding `malloc`'s lock in the frame it
//! interrupted. So the stub's path calls only what POSIX lets a handler call: atomics, the
//! kernel's address wait (`os_sync_wait_on_address_with_deadline` on macOS, `futex` on Linux),
//! `write` and `_exit`. It allocates nothing and takes no lock.
//!
//! **The table.** [`Waiters`] is `most_waiters` [`Row`]s and a ring of row indices, reserved
//! once at the launcher's start with one `mmap`. A stub:
//! 1. claims a free row by compare-and-swap ([`Waiters::claim`]): FREE to WAITING;
//! 2. writes its slot and thread into the row;
//! 3. pushes the row's index onto the ring (a bounded lock-free queue: Vyukov's sequence
//!    cells), whose release publishes the row's fields;
//! 4. rings the control thread (`Shared::ring`: a counter word the control thread waits on);
//! 5. waits on the row's `state` word ([`Waiters::wait`]) to a deadline: the stub bound
//!    ([`STUB_BOUND`], FirstCall's `ask_bound` plus one second, on the monotonic clock);
//! 6. reads the answer and frees the row ([`Waiters::release`]).
//!
//! The control thread pops row indices ([`Waiters::popped`]), and answers each row once
//! ([`Waiters::answer`]): a store of BOUND, REFUSED or LOST and a wake of the word. A refusal's
//! words are said by the control thread itself ([`say_no_code`]) before it answers: the
//! waiter has nothing to read but the state, and on REFUSED or LOST ends the process.
//!
//! **Capacity.** A row is pushed once per claim and popped before it is answered, and it is
//! freed only after its answer: so the ring never holds more indices than there are rows, and
//! a ring of `most_waiters` cells never refuses a push of a claimed row.
//!
//! **Stops.** No free row ([`Full`]) and no answer by the deadline ([`Overran`]) stop the
//! process (rule 18) with one `write` of a line built on the stack and `_exit(101)`.
//!
//! **Proof.** stub_wait_tests.rs (threads on the real kernel wait, the deadline, and the
//! allocation count of the stub's path) and stub_wait_model.rs (the claim, ring and answer
//! under the interleaving checker, `--cfg blaze_check`, with the planted bug
//! [`Plant::PushBeforeSlot`] its oracle catches). Under `blaze_check` the atomics are the
//! checker's and the kernel wait is a yield loop to the same deadline: the model checks the
//! order of the stores and loads; the kernel's compare-and-block is the one step it does not.

#[cfg(blaze_check)]
use blaze_check::sync::atomic::{AtomicU32, AtomicU64, Ordering};
#[cfg(not(blaze_check))]
use core::sync::atomic::{AtomicU32, AtomicU64, Ordering};
use core::{num::NonZeroU32, ptr, time::Duration};

use blaze_core::wait::{Clock, Deadline, Waited};
#[cfg(unix)]
use blaze_core::wait::{wait_shared, wake_shared};
#[cfg(unix)]
use blaze_sys::Fd;
#[cfg(unix)]
use blaze_sys::posix::io::{MapFlags, Prot, mmap, munmap, write};
#[cfg(unix)]
use blaze_sys::posix::signal::exit_now;

use crate::sys::SysError;

/// The error of [`wait_word`] on Unix (`blaze_core::wait::WaitError`) or Windows (`WinError`).
pub(crate) struct WordWaitError {
    #[cfg(unix)]
    inner: blaze_core::wait::WaitError,
    #[cfg(windows)]
    what: &'static str,
    #[cfg(windows)]
    win: blaze_sys::windows::WinError,
}

impl WordWaitError {
    pub(crate) fn raw_os_error(&self) -> Option<i32> {
        #[cfg(unix)]
        {
            self.inner.io_error().and_then(|error| error.raw_os_error())
        }
        #[cfg(windows)]
        {
            Some(self.win.code().cast_signed())
        }
    }
}

impl core::fmt::Display for WordWaitError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        #[cfg(unix)]
        {
            core::fmt::Display::fmt(&self.inner, f)
        }
        #[cfg(windows)]
        {
            write!(f, "{}: WaitOnAddress failed with Win32 error {}", self.what, self.win.code())
        }
    }
}

/// Unix compares the low 32 bits in `wait_shared`. Windows compares the full word in
/// `WaitOnAddress`. Table bells remain native atomics even when modelling the ring.
pub(crate) fn wait_word(
    what: &'static str,
    word: &core::sync::atomic::AtomicU64,
    expected: u64,
    deadline: Deadline,
    clock: &impl Clock,
) -> Result<Waited<()>, WordWaitError> {
    #[cfg(unix)]
    {
        let [a, b, c, d, ..] = expected.to_le_bytes();
        let expected = u32::from_le_bytes([a, b, c, d]);
        wait_shared(what, word, expected, deadline, clock).map_err(|inner| WordWaitError { inner })
    }
    #[cfg(windows)]
    {
        // Match the width of concurrent atomic stores. A change in either half between
        // this load and the kernel comparison is a valid early wake.
        let observed = word.load(core::sync::atomic::Ordering::Acquire);
        if observed != expected {
            return Ok(Waited::Ready(()));
        }
        let left = deadline.left(clock.now());
        if left.is_zero() {
            return Ok(Waited::Deadline);
        }
        let clamped = left.as_millis().clamp(1, u128::from(u32::MAX - 1));
        let [b0, b1, b2, b3, ..] = clamped.to_le_bytes();
        let ms = u32::from_le_bytes([b0, b1, b2, b3]);
        // SAFETY: both arguments are live, aligned eight-byte words for this synchronous
        // comparison. Only the first is shared and Windows waits on its full atomic width.
        let woke = unsafe {
            blaze_sys::windows::threading::WaitOnAddress(
                word.as_ptr().cast(),
                ptr::from_ref(&observed).cast(),
                size_of::<u64>(),
                ms,
            )
        };
        if woke.is_true() {
            return Ok(Waited::Ready(()));
        }
        let win = blaze_sys::windows::WinError::last();
        if win.code() != blaze_sys::windows::foundation::ERROR_TIMEOUT {
            return Err(WordWaitError { what, win });
        }
        Ok(if deadline.passed(clock.now()) { Waited::Deadline } else { Waited::Ready(()) })
    }
}

/// Wakes threads parked in [`wait_word`] on `word`.
pub(crate) fn wake_word(word: &core::sync::atomic::AtomicU64) {
    #[cfg(unix)]
    wake_shared(word);
    #[cfg(windows)]
    {
        // SAFETY: the same live address used for WaitOnAddress. Wake retains no pointer.
        unsafe { blaze_sys::windows::threading::WakeByAddressAll(word.as_ptr().cast()) }
    }
}

/// A row no stub holds.
pub const FREE: u64 = 0;
/// A stub waits in the row for its answer.
pub const WAITING: u64 = 1;
/// The slot's word names code: the stub calls through it.
pub const BOUND: u64 = 2;
/// The function does not compile: the control thread said why; the process stops.
pub const REFUSED: u64 = 3;
/// No code can come (the parent or daemon is gone): the control thread said why; the process
/// stops.
pub const LOST: u64 = 4;

/// The most threads waiting in stubs at once (shared single source of truth with `run_mode`).
pub const MOST_WAITERS_COUNT: u32 = 1 << 12;

/// How long an ask may go unanswered before its waiters fail, in nanoseconds (rule 18).
pub const ASK_BOUND_NS: u64 = 300_000_000_000;

/// The most threads waiting in stubs at once: run mode's FirstCall `Config::most_waiters`,
/// for the old daemon path's driver too.
pub const MOST_WAITERS: NonZeroU32 = NonZeroU32::MIN.saturating_add(MOST_WAITERS_COUNT - 1);

/// How long a stub waits for its code before the process stops (rule 18): FirstCall's
/// `ask_bound` (after which the control thread fails the ask itself)
/// and one second more, so the control thread's own answer comes first when it can.
pub const STUB_BOUND: Duration = Duration::from_nanos(ASK_BOUND_NS.saturating_add(1_000_000_000));

/// What [`Waiters::wait`] names as the wait it is (rule 15).
#[cfg(not(blaze_check))]
const WHAT: &str = "a stub's wait for its slot's code (stub_wait::Waiters::wait)";

/// The status the process ends with when a stub stops it.
const STOPPED: i32 = 101;

/// One waiting thread's row: its own cache line, so two stubs' waits never share one.
#[repr(C, align(64))]
pub struct Row {
    /// [`FREE`], [`WAITING`], [`BOUND`], [`REFUSED`] or [`LOST`]. The word the stub's thread
    /// sleeps on (Unix compares its low half, Windows compares the whole word).
    state: AtomicU64,
    /// The slot whose code the thread waits for. Written by the claimer before the push.
    slot: AtomicU32,
    /// The launcher's id of the thread (0 for a thread that is not a mutator).
    thread: AtomicU64,
}

impl Row {
    fn new() -> Row {
        Row { state: AtomicU64::new(FREE), slot: AtomicU32::new(0), thread: AtomicU64::new(0) }
    }
}

/// One cell of the ring: Vyukov's bounded queue. `seq` is the position the cell is next
/// written at (free) or that plus one (full); `row` is the index it holds.
struct Cell {
    seq: AtomicU64,
    row: AtomicU32,
}

impl Cell {
    // A different row may have freed this cell. Acquiring our row does not
    // order that pop, so a stale lap alone cannot prove the ring full.
    // An RMW reads the immediate predecessor in modification order.
    fn confirm_sequence(&self, pos: u64, observed: u64) -> u64 {
        if observed < pos {
            self.seq.fetch_add(0, Ordering::Acquire)
        } else {
            observed
        }
    }
}

/// A disjoint part of the waiters mapping. Only Waiters::reserve constructs these,
/// and Waiters::drop destroys both parts before releasing the single mapping.
struct Mapped<T>(ptr::NonNull<[T]>);

// SAFETY: moving the owner transfers its exclusive teardown rights and leaves T in place.
unsafe impl<T: Send> Send for Mapped<T> {}
// SAFETY: shared access exposes only a shared slice and keeps the owner borrowed.
unsafe impl<T: Sync> Sync for Mapped<T> {}

impl<T> core::ops::Deref for Mapped<T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        // SAFETY: reserve initialized this aligned slice in a single mapping. The borrow
        // prevents teardown and all mutations are through the elements' atomic fields.
        unsafe { self.0.as_ref() }
    }
}

/// A fixed-capacity lock-free queue of row indices: any thread pushes, the control thread
/// pops (any number may: a pop claims its position by compare-and-swap). No allocation: its
/// cells are in the [`Waiters`]' mapping.
pub struct Ring {
    cells: Mapped<Cell>,
    /// The next position to pop.
    head: AtomicU64,
    /// The next position to push.
    tail: AtomicU64,
}

/// The most compare-and-swap races one push or pop may lose before it says so (rule 18): each
/// lost race is another thread's finished step, and there are at most `most_waiters` pushers.
const RACES: u32 = 1 << 20;

/// A push refused for a full ring, exhausted sequence space or too many races.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct RingRefused;

impl Ring {
    fn capacity(&self) -> u64 {
        crate::wide(self.cells.len())
    }

    /// The cell of position `pos`.
    fn cell(&self, pos: u64) -> &Cell {
        // `capacity` is not zero (a `NonZeroU32` of rows), and the remainder is below it.
        match self.cells.get(usize::from_ne_bytes((pos % self.capacity()).to_ne_bytes())) {
            Some(cell) => cell,
            None => Line::new().text("blaze: invalid waiter ring position ").number(pos).text("\n").stop(),
        }
    }

    fn push(&self, row: u32) -> Result<(), RingRefused> {
        let mut pos = self.tail.load(Ordering::Relaxed);
        for _ in 0..RACES {
            // A pop must be able to publish the next lap without wrapping. With arbitrary
            // capacity, wrapping the position can select a different cell.
            if pos > u64::MAX - self.capacity() {
                return Err(RingRefused);
            }
            let cell = self.cell(pos);
            let seq = cell.confirm_sequence(pos, cell.seq.load(Ordering::Acquire));
            match seq.wrapping_sub(pos).cast_signed() {
                0 => match self.tail.compare_exchange_weak(pos, pos + 1, Ordering::Relaxed, Ordering::Relaxed) {
                    Ok(_) => {
                        cell.row.store(row, Ordering::Relaxed);
                        // Publishes the index, and with it every store this thread made before
                        // the push (the row's slot and thread): the pop's acquire of `seq`.
                        cell.seq.store(pos + 1, Ordering::Release);
                        return Ok(());
                    }
                    Err(now) => pos = now,
                },
                // The cell still holds the index pushed a lap ago: the ring is full.
                behind if behind < 0 => return Err(RingRefused),
                // Another pusher took `pos`: look at the tail again.
                _ => pos = self.tail.load(Ordering::Relaxed),
            }
        }
        Err(RingRefused)
    }

    fn pop(&self) -> Option<u32> {
        let mut pos = self.head.load(Ordering::Relaxed);
        for _ in 0..RACES {
            if pos > u64::MAX - self.capacity() {
                // No producer can publish here. Earlier positions have been claimed.
                return None;
            }
            let cell = self.cell(pos);
            let seq = cell.seq.load(Ordering::Acquire);
            match seq.wrapping_sub(pos.wrapping_add(1)).cast_signed() {
                0 => match self.head.compare_exchange_weak(pos, pos + 1, Ordering::Relaxed, Ordering::Relaxed) {
                    Ok(_) => {
                        let row = cell.row.load(Ordering::Relaxed);
                        // The cell is free for the push a lap later.
                        cell.seq.store(pos + self.capacity(), Ordering::Release);
                        return Some(row);
                    }
                    Err(now) => pos = now,
                },
                // Not yet published (a pusher between its tail and its `seq` store), or empty:
                // the pusher rings the control thread after it publishes.
                behind if behind < 0 => return None,
                _ => pos = self.head.load(Ordering::Relaxed),
            }
        }
        // A pop that lost every race: others popped; this one finds nothing now.
        None
    }
}

/// A row the control thread popped: which, and what its thread waits for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Waiting {
    pub row: u32,
    pub slot: u32,
    pub thread: u64,
}

/// What a stub's wait ended with.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Answer {
    /// The slot's word names code.
    Bound,
    /// The function does not compile; the control thread said why.
    Refused,
    /// No code can come; the control thread said why.
    Lost,
}

impl Answer {
    fn state(self) -> u64 {
        match self {
            Answer::Bound => BOUND,
            Answer::Refused => REFUSED,
            Answer::Lost => LOST,
        }
    }
}

/// No free row: more than `most` threads wait for code at once.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Full {
    pub slot: u32,
    pub most: u32,
}

impl Full {
    /// Ends the process, saying why: one `write` and `_exit` (async-signal-safe).
    pub fn stop(&self) -> ! {
        let mut line = Line::new();
        line.text("blaze: the function of slot ")
            .number(u64::from(self.slot))
            .text(" was called and more than ")
            .number(u64::from(self.most))
            .text(" threads wait for code at once (most_waiters, rule 18)\n");
        line.stop()
    }
}

/// A stub's wait that ended with no answer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Overran {
    /// The deadline passed: `bound` is how long the wait was given.
    Deadline { slot: u32, bound: Duration },
    /// The kernel's wait failed, with its `errno` when it gave one.
    Failed { slot: u32, errno: Option<i32> },
}

impl Overran {
    /// Ends the process, saying why: one `write` and `_exit` (async-signal-safe).
    pub fn stop(&self) -> ! {
        let mut line = Line::new();
        match *self {
            Overran::Deadline { slot, bound } => {
                line.text("blaze: the function of slot ")
                    .number(u64::from(slot))
                    .text(" was called and its code did not come within ")
                    .number(u64::try_from(bound.as_millis()).unwrap_or(u64::MAX))
                    .text(" ms (rule 18)\n");
            }
            Overran::Failed { slot, errno } => {
                line.text("blaze: the function of slot ")
                    .number(u64::from(slot))
                    .text(" was called and its wait for the code failed in the kernel");
                if let Some(errno) = errno {
                    line.text(" with errno ").number(u64::from(errno.unsigned_abs()));
                }
                line.text(" (rule 18)\n");
            }
        }
        line.stop()
    }
}

/// Where a stub's claim is wrong on purpose: the model test's control (rule 53).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Plant {
    None,
    /// The row's index is pushed before its slot and thread are written: the control thread
    /// can pop it and answer BOUND for a slot the row does not hold yet.
    #[cfg_attr(not(all(test, blaze_check)), expect(dead_code, reason = "the claim's planted-bug control (stub_wait_model.rs)"))]
    PushBeforeSlot,
}

/// The rows and the ring: see the module's documentation.
pub struct Waiters {
    most: NonZeroU32,
    rows: Mapped<Row>,
    next_probe: AtomicU32,
    ring: Ring,
}

impl Waiters {
    /// The bytes of the mapping for `most` rows and as many cells.
    fn bytes(most: usize) -> usize {
        most * size_of::<Row>() + most * size_of::<Cell>()
    }

    /// Reserves `most` rows and a ring of `most` cells with one anonymous `mmap`: what the
    /// launcher does once, at its start.
    ///
    /// # Errors
    ///
    /// The mapping exceeds pointer-offset limits or the OS refused the allocation.
    pub fn reserve(most: NonZeroU32) -> Result<Waiters, SysError> {
        let count = blaze_own::blaze_int::idx(most.get());
        const {
            assert!(align_of::<Row>() <= 4096);
            assert!(align_of::<Cell>() <= align_of::<Row>());
        }
        if count > isize::MAX.cast_unsigned() / (size_of::<Row>() + size_of::<Cell>()) {
            return Err(SysError { call: "stub waiters mapping exceeds isize::MAX", errno: 0, at: 0, len: count });
        }
        let len = Waiters::bytes(count);
        #[cfg(unix)]
        let at = {
            // SAFETY: an anonymous private mapping of `len` bytes, at an address the kernel picks;
            // nothing else is named or changed.
            unsafe { mmap(None, len, Prot::READ | Prot::WRITE, MapFlags::PRIVATE | MapFlags::ANONYMOUS, None, 0) }
                .map_err(|error| SysError { call: "mmap (the stub waiters' rows)", errno: i32::from(error.raw()), at: 0, len })?
        };
        #[cfg(windows)]
        let at = {
            use blaze_sys::windows::memory::{Allocation, Protect, virtual_alloc};
            // SAFETY: null base allocates a fresh committed RW reservation for the waiters table.
            unsafe {
                virtual_alloc(
                    core::ptr::null_mut(),
                    len,
                    Allocation::RESERVE | Allocation::COMMIT,
                    Protect::ReadWrite,
                )
            }
            .map_err(|error| SysError {
                call: "VirtualAlloc (the stub waiters' rows)",
                errno: error.code().cast_signed(),
                at: 0,
                len,
            })?
            .cast::<u8>()
        };
        let rows = at.cast::<Row>();
        // SAFETY: the checked mapping fits both arrays. The row stride is a multiple
        // of the cell alignment, so the first address after the rows is aligned for cells.
        let cells = unsafe { at.add(count * size_of::<Row>()) }.cast::<Cell>();
        for index in 0..count {
            // SAFETY: `index` < `count`: each write is to a row's or a cell's own bytes in the
            // fresh mapping (page aligned, so aligned for both), which holds no value yet.
            unsafe {
                rows.add(index).write(Row::new());
                cells.add(index).write(Cell { seq: AtomicU64::new(crate::wide(index)), row: AtomicU32::new(0) });
            }
        }
        // Keep the original writable provenance for destruction. No borrow outlives its owner.
        let rows = Mapped(ptr::NonNull::slice_from_raw_parts(rows, count));
        let cells = Mapped(ptr::NonNull::slice_from_raw_parts(cells, count));
        Ok(Waiters {
            most,
            rows,
            next_probe: AtomicU32::new(0),
            ring: Ring { cells, head: AtomicU64::new(0), tail: AtomicU64::new(0) },
        })
    }

    /// How many rows there are: `most_waiters`.
    pub fn most(&self) -> u32 {
        // At most a `NonZeroU32`'s value (`reserve`).
        self.most.get()
    }

    /// Claims a free row for a thread that waits for `slot`'s code, writes the slot and the
    /// thread into it and pushes its index onto the ring. The caller then rings the control
    /// thread (`Shared::ring`) and [`Waiters::wait`]s. Allocates nothing, takes no lock.
    ///
    /// # Errors
    ///
    /// Every row is claimed: [`Full`], which the stub stops the process with.
    pub fn claim(&self, slot: u32, thread: u64) -> Result<u32, Full> {
        self.claim_with(slot, thread, Plant::None)
    }

    /// [`Waiters::claim`], with `plant` for the model test's control.
    pub(crate) fn claim_with(&self, slot: u32, thread: u64, plant: Plant) -> Result<u32, Full> {
        let full = Full { slot, most: self.most() };
        // Spread a burst across distinct cache lines instead of contending on
        // every occupied prefix. The ticket is only a hint, even when it wraps.
        let start = self.next_probe.fetch_add(1, Ordering::Relaxed) % full.most;
        for index in (start..full.most).chain(0..start) {
            let row = self.row(index);
            // Acquire: the row's last holder released it after reading its answer.
            if row.state.compare_exchange(FREE, WAITING, Ordering::Acquire, Ordering::Relaxed).is_err() {
                continue;
            }
            let pushed = match plant {
                Plant::None => {
                    row.slot.store(slot, Ordering::Relaxed);
                    row.thread.store(thread, Ordering::Relaxed);
                    self.ring.push(index)
                }
                Plant::PushBeforeSlot => {
                    let pushed = self.ring.push(index);
                    row.slot.store(slot, Ordering::Relaxed);
                    row.thread.store(thread, Ordering::Relaxed);
                    pushed
                }
            };
            // A ring that refuses a claimed row's index is past the capacity the module's
            // "Capacity" proves: as full as no free row, and named the same way.
            return match pushed {
                Ok(()) => Ok(index),
                Err(RingRefused) => {
                    // No index was published, so only this claimer can see the row.
                    row.state.store(FREE, Ordering::Release);
                    Err(full)
                }
            };
        }
        Err(full)
    }

    /// The next row a stub pushed, with its slot and thread: the control thread's look.
    pub fn popped(&self) -> Option<Waiting> {
        let row = self.ring.pop()?;
        let at = self.row(row);
        // Relaxed: the ring's acquire of the cell's `seq` ordered these after the claimer's
        // stores (`Ring::push`).
        Some(Waiting { row, slot: at.slot.load(Ordering::Relaxed), thread: at.thread.load(Ordering::Relaxed) })
    }

    /// Sleeps until row `row` is answered or `deadline` passes on `clock`: the stub's one
    /// wait, on the kernel's address wait of the row's state word (blaze-core's direct
    /// driver on Linux: the launcher chooses it at its start). Allocates nothing on its way
    /// to an answer or the deadline.
    ///
    /// # Errors
    ///
    /// [`Overran`]: no answer by the deadline, or the kernel's wait failed.
    pub fn wait(&self, row: u32, deadline: Deadline, clock: &impl Clock) -> Result<Answer, Overran> {
        let at = self.row(row);
        let slot = at.slot.load(Ordering::Relaxed);
        let bound = deadline.left(clock.now());
        #[cfg(not(blaze_check))]
        loop {
            // Acquire: the control thread's answer released what it did before (the word's
            // store, for BOUND).
            let state = at.state.load(Ordering::Acquire);
            if state != WAITING {
                return Ok(answered(row, state));
            }
            match wait_word(WHAT, &at.state, WAITING, deadline, clock) {
                // Woken, or the word moved: look again.
                Ok(Waited::Ready(())) => {}
                Ok(Waited::Deadline) => {
                    // An answer stored as the deadline passed is still the answer.
                    let state = at.state.load(Ordering::Acquire);
                    return match state {
                        WAITING => Err(Overran::Deadline { slot, bound }),
                        state => Ok(answered(row, state)),
                    };
                }
                Err(why) => {
                    let errno = why.raw_os_error();
                    return Err(Overran::Failed { slot, errno });
                }
            }
        }
        #[cfg(blaze_check)]
        loop {
            let state = at.state.load(Ordering::Acquire);
            if state != WAITING {
                return Ok(answered(row, state));
            }
            if deadline.passed(clock.now()) {
                return Err(Overran::Deadline { slot, bound });
            }
            blaze_check::thread::yield_now();
        }
    }

    /// Answers row `row`: stores the answer, then wakes its thread. The control thread's call,
    /// once per pushed row; for [`Answer::Refused`] and [`Answer::Lost`] after it said why
    /// ([`say_no_code`]). Allocates nothing.
    pub fn answer(&self, row: u32, answer: Answer) {
        let at = self.row(row);
        // Release: the waiter's acquire sees what the control thread did before (the slot's
        // word stored, for BOUND).
        if let Err(was) = at.state.compare_exchange(WAITING, answer.state(), Ordering::Release, Ordering::Relaxed) {
            fault(row, "was answered while no thread waited in it", was);
        }
        #[cfg(not(blaze_check))]
        wake_word(&at.state);
    }

    /// Frees row `row` once its thread read the answer: the stub's last step.
    pub fn release(&self, row: u32) {
        let at = self.row(row);
        match at.state.load(Ordering::Relaxed) {
            BOUND | REFUSED | LOST => at.state.store(FREE, Ordering::Release),
            was => fault(row, "was released before it was answered", was),
        }
    }

    /// Row `row`: one the table has, or the process stops naming it.
    fn row(&self, row: u32) -> &Row {
        match self.rows.get(blaze_own::blaze_int::idx(row)) {
            Some(at) => at,
            None => fault(row, "is past the table's end", u64::from(self.most())),
        }
    }
}

impl Drop for Waiters {
    fn drop(&mut self) {
        let at = self.rows.0.cast::<u8>();
        // SAFETY: reserve initialized both nonoverlapping slices. Our exclusive borrow
        // excludes every slice loan, and both pointers retain their writable provenance.
        unsafe {
            ptr::drop_in_place(self.rows.0.as_ptr());
            ptr::drop_in_place(self.ring.cells.0.as_ptr());
        }
        #[cfg(unix)]
        // SAFETY: original base and length, all elements destroyed, no remaining loans.
        let released = unsafe { munmap(at, Waiters::bytes(self.rows.0.len())) }
            .map_err(|error| u64::from(i32::from(error.raw()).unsigned_abs()));
        #[cfg(windows)]
        // SAFETY: original VirtualAlloc reservation base, all elements destroyed, no loans.
        let released = unsafe {
            blaze_sys::windows::memory::virtual_free(
                at.cast(),
                blaze_sys::windows::memory::MemFree::Release,
            )
        }
        .map_err(|error| u64::from(error.code()));
        if let Err(code) = released {
            Line::new().text("blaze: could not release stub waiters mapping, OS error ").number(code).text("\n").say();
        }
    }
}

/// The answer a state word holds, once it is not WAITING.
fn answered(row: u32, state: u64) -> Answer {
    match state {
        BOUND => Answer::Bound,
        REFUSED => Answer::Refused,
        LOST => Answer::Lost,
        was => fault(row, "was waited on while no stub held it", was),
    }
}

/// The launcher's own fault in the table's use: stops the process, naming the row.
fn fault(row: u32, what: &str, state: u64) -> ! {
    let mut line = Line::new();
    line.text("blaze: the stub waiters' row ")
        .number(u64::from(row))
        .text(" ")
        .text(what)
        .text(" (state ")
        .number(state)
        .text("): the launcher's own fault (stub_wait.rs)\n");
    line.stop()
}

/// What the control thread says before it answers a slot's rows REFUSED or LOST: the line
/// the process ends with. Built on the stack and written at once ([`Line::say`]).
pub fn say_no_code(slot: u32, why: &str) {
    let mut line = Line::new();
    line.text("blaze: the function of slot ")
        .number(u64::from(slot))
        .text(" was called and has no code: ")
        .text(why)
        .text("\n");
    // The process ends after this whether or not the words could be written.
    line.say();
}

/// Ends the process after the control thread said why a slot has no code ([`say_no_code`]):
/// the waiter's end on [`Answer::Refused`] or [`Answer::Lost`]. `_exit`, as a handler may.
pub fn stop_said() -> ! {
    exit_process_now(STOPPED)
}

fn exit_process_now(status: i32) -> ! {
    #[cfg(unix)]
    {
        exit_now(status)
    }
    #[cfg(windows)]
    {
        blaze_sys::windows::threading::exit_process(status.cast_unsigned())
    }
}

/// A line of text built on the stack, for a stop from a stub: no allocation, no lock, no
/// formatting machinery. Text past its end is cut at a marked end ("...\n").
pub(crate) struct Line {
    bytes: [u8; 512],
    len: usize,
}

impl Line {
    pub(crate) const fn new() -> Line {
        Line { bytes: [0; 512], len: 0 }
    }

    pub(crate) fn text(&mut self, text: &str) -> &mut Line {
        for &byte in text.as_bytes() {
            let Some(out) = self.bytes.get_mut(self.len) else {
                if let Some(end) = self.bytes.last_chunk_mut::<4>() {
                    *end = *b"...\n";
                }
                break;
            };
            *out = byte;
            self.len += 1;
        }
        self
    }

    pub(crate) fn number(&mut self, value: u64) -> &mut Line {
        let mut digits = [0u8; 20];
        let mut left = value;
        for digit in digits.iter_mut().rev() {
            let [units, ..] = (left % 10).to_le_bytes();
            *digit = b'0' + units;
            left /= 10;
            if left == 0 {
                break;
            }
        }
        for &digit in digits.iter().skip_while(|&&d| d == 0) {
            self.text(char::from(digit).encode_utf8(&mut [0; 4]));
        }
        self
    }

    /// Writes the line to descriptor 2 and ends the process with status 101.
    pub(crate) fn stop(&self) -> ! {
        self.say();
        exit_process_now(STOPPED)
    }

    /// Writes the line to descriptor 2: no lock, no allocation (a stop's last words, or a
    /// line the process goes on after). A failed or short-ended write is not tried again: the
    /// line is said once, and what could not be written is lost (descriptor 2 is gone).
    pub(crate) fn say(&self) {
        let mut done = 0;
        while let Some(chunk) = self.bytes.get(done..self.len) {
            if chunk.is_empty() {
                break;
            }
            let wrote = write_stderr_once(chunk);
            if wrote == 0 {
                break;
            }
            done += wrote;
        }
    }
}

fn write_stderr_once(chunk: &[u8]) -> usize {
    #[cfg(unix)]
    match write(Fd::STDERR, chunk) {
        Ok(wrote) => wrote,
        Err(err) => {
            // Stop-path best-effort write to fd 2 right before `_exit`: descriptor 2 is gone.
            core::mem::drop(err);
            0
        }
    }
    #[cfg(windows)]
    {
        use blaze_sys::windows::console::{StdStream, std_handle};
        let stderr = match std_handle(StdStream::Error) {
            Ok(Some(handle)) => handle,
            Ok(None) => return 0,
            Err(err) => {
                // Stop-path best-effort write to stderr right before `ExitProcess`.
                core::mem::drop(err);
                return 0;
            }
        };
        match blaze_sys::windows::fs::write_file_sync(stderr, chunk) {
            Ok(wrote) => wrote,
            Err(err) => {
                core::mem::drop(err);
                0
            }
        }
    }
}

/// A value's `Display` form into the line (`write!(line, "{why}")`), cut as [`Line::text`]
/// cuts: for an error type of another crate that has no other form yet. Never fails.
impl core::fmt::Write for Line {
    fn write_str(&mut self, text: &str) -> core::fmt::Result {
        self.text(text);
        Ok(())
    }
}

#[cfg(all(test, not(blaze_check)))]
#[path = "stub_wait_tests.rs"]
pub(crate) mod tests;

#[cfg(all(test, blaze_check))]
#[path = "stub_wait_model.rs"]
mod model;
