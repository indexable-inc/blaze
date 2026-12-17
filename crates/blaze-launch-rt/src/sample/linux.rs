//! The Linux sampler (D100 point 4): each program thread, at its start, makes a timer on its own
//! CPU clock (`timer_create(CLOCK_THREAD_CPUTIME_ID)`) whose signal goes to that thread alone
//! (`SIGEV_THREAD_ID`), so a thread is sampled in proportion to the CPU it uses. The signal's
//! handler, on the sampled thread itself, captures one entry from the interrupted context
//! ([`super::capture`]: the frame record's return address only inside the thread's stack bounds,
//! the code word only inside placed code) and pushes it into the thread's own [`Ring`] (the
//! thread is its slot's only producer).
//!
//! THE HANDLER uses atomics and raw gettid, getpid and process_vm_readv system calls. They
//! return errors in registers and leave libc's errno untouched. It takes no lock, never allocates or touches
//! a timer and cannot panic. It finds the table through one process-wide pointer, because a
//! signal's disposition is process-wide: [`Table::start`] sets it once, from a `&'static Table`,
//! so the handler can never read a freed table, and refuses a second start by name. The handler
//! stays installed after [`Table::stop`] and does nothing then, so a signal still pending when the
//! sampling stops is harmless.
//!
//! THE TIMERS stay private until armed. Whoever first takes a published timer out of its slot
//! deletes it (one swap), during registration, [`Table::end`] or [`Table::stop`]. The handler
//! checks the live registration's generation and thread (by `gettid`) before it pushes, so a
//! signal that arrives as a slot changes hands writes nowhere.

use core::alloc::Allocator;
use core::ffi::{c_int, c_void};
use core::ptr;
use core::sync::atomic::{AtomicBool, AtomicPtr, AtomicU32, AtomicU64, AtomicUsize, Ordering};

use blaze_sys::{Errno, Timespec};
use blaze_sys::linux::sample::{TimerId, timer_create_thread_cpu, timer_delete, timer_settime};
use blaze_sys::posix::signal;

use super::ring::Ring;
use super::{Bounds, CodeRange, Direct, Plan, Regs, SampleError, capture};

/// `<asm-generic/siginfo.h>`: a POSIX timer's signal.
const SI_TIMER: c_int = -2;

/// Registration claims FREE, initializes under WRITING and publishes LIVE.
/// End closes admission with WRITING before draining and releasing the slot.
const FREE: u32 = 0;
const WRITING: u32 = 1;
const LIVE: u32 = 2;

// Every kernel timer id occupies just the low 32 bits, including negative ids.
const NO_TIMER: u64 = u64::MAX;

fn encode_timer(timer: TimerId) -> u64 {
    u64::from(timer.0.cast_unsigned())
}

/// The started table, its type erased; set once by [`Table::start`] from a `&'static Table<A>`,
/// with the handler `on_tick::<A>` of the same `A`.
static STARTED: AtomicPtr<()> = AtomicPtr::new(ptr::null_mut());

// Reserve installation without exposing a table to either registration or the handler.
// A Table contains u64 atomics, so this unaligned sentinel cannot name one.
const INSTALLING: *mut () = ptr::without_provenance_mut(1);

fn install(
    started: &AtomicPtr<()>,
    table: *mut (),
    set_action: impl FnOnce() -> Result<(), SampleError>,
) -> Result<(), SampleError> {
    started.compare_exchange(ptr::null_mut(), INSTALLING, Ordering::AcqRel, Ordering::Acquire)
        .map_err(|_| SampleError::AlreadyStarted)?;
    let result = set_action();
    started.store(if result.is_ok() { table } else { ptr::null_mut() }, Ordering::Release);
    result
}

struct Slot<A: Allocator> {
    phase: AtomicU32,
    /// High half of the timer payload. A queued signal can outlive its timer.
    generation: AtomicU32,
    /// The thread's kernel id (`gettid`), as the handler compares it.
    tid: AtomicU32,
    /// The runtime's index of the thread.
    index: AtomicU32,
    low: AtomicU64,
    high: AtomicU64,
    /// Ticks this thread may still take.
    budget: AtomicU64,
    /// Brackets the final stop check, guest reads and ring publication.
    capturing: AtomicBool,
    /// Ownership of one armed timer, or NO_TIMER.
    timer: AtomicU64,
    /// This thread's entries; its handler is the only producer.
    ring: Ring<A>,
}

/// The program threads' sampling state: a fixed table, each slot with its ring, allocated once.
pub struct Table<A: Allocator> {
    slots: super::Slots<Slot<A>, A>,
    cursor: AtomicUsize,
    code: CodeRange,
    plan: Plan,
    signal: c_int,
    stopped: AtomicBool,
}

/// A registered thread's place in the table, given back by [`Table::end`].
#[must_use = "a registered thread ends its registration with `Table::end`"]
pub struct Ticket {
    slot: usize,
}

impl<A: Allocator + Clone + Sync + 'static> Table<A> {
    /// A table for at most `threads` live threads, each with a ring of `ring_capacity` entries,
    /// sampled at `plan` by the signal `signal` (one the program does not use), allocated now in
    /// `alloc`.
    pub fn try_new_in(
        threads: u32,
        ring_capacity: u32,
        code: CodeRange,
        plan: Plan,
        signal: c_int,
        alloc: A,
    ) -> Result<Table<A>, SampleError> {
        let plan = plan.checked()?;
        if threads == 0 {
            return Err(SampleError::Zero { what: "the sampler's thread table" });
        }
        let slots = super::Slots::try_new(threads, "the sampler's thread table", alloc.clone(), || {
            Ok(Slot {
                phase: AtomicU32::new(FREE),
                generation: AtomicU32::new(0),
                tid: AtomicU32::new(0),
                index: AtomicU32::new(0),
                low: AtomicU64::new(0),
                high: AtomicU64::new(0),
                budget: AtomicU64::new(0),
                capturing: AtomicBool::new(false),
                timer: AtomicU64::new(NO_TIMER),
                ring: Ring::try_new_in(ring_capacity, alloc.clone())?,
            })
        })?;
        Ok(Table { slots, cursor: AtomicUsize::new(0), code, plan, signal, stopped: AtomicBool::new(false) })
    }

    /// Installs the handler for the table's signal and makes this the process's started table.
    /// Refused by name when the signal already has a handler or a table was started before.
    pub fn start(&'static self) -> Result<(), SampleError> {
        // Model-checking ring atomics consult the scheduler. They cannot
        // run on an asynchronous kernel signal stack.
        if cfg!(blaze_check) {
            return Err(SampleError::NotStarted);
        }
        let old = signal::get_action(self.signal)
            .map_err(|error| SampleError::Kernel { call: "sigaction", code: i32::from(error.raw()), thread: u32::MAX })?;
        if old.sa_sigaction != signal::SIG_DFL && old.sa_sigaction != signal::SIG_IGN {
            return Err(SampleError::SignalTaken { signal: self.signal });
        }
        let me = ptr::from_ref(self).cast_mut().cast::<()>();
        let handler: unsafe extern "C" fn(c_int, *mut signal::siginfo_t, *mut c_void) = on_tick::<A>;
        let action = signal::sigaction {
            // SAFETY: handler is a thin C function pointer.
            sa_sigaction: unsafe { crate::fn_raw_ptr(handler) }.expose_provenance(),
            sa_flags: signal::SA_SIGINFO | signal::SA_RESTART | signal::SA_ONSTACK,
            ..signal::sigaction::DEFAULT
        };
        install(&STARTED, me, || {
            // SAFETY: SA_SIGINFO supplies both live kernel records to this C handler.
            // It uses only lock-free atomics and raw syscalls and ignores INSTALLING
            // until the static table of the same A is published for the process lifetime.
            unsafe { signal::set_action(self.signal, &action) }
                .map(|_| ())
                .map_err(|error| SampleError::Kernel { call: "sigaction", code: i32::from(error.raw()), thread: u32::MAX })
        })
    }

    /// Registers the calling thread, the runtime's thread `index`, and starts its CPU timer.
    /// Called by the thread itself at its start, after [`Table::start`].
    pub fn register_current(&self, index: u32) -> Result<Ticket, SampleError> {
        if self.stopped.load(Ordering::Acquire) {
            return Ok(Ticket { slot: usize::MAX });
        }
        if STARTED.load(Ordering::Acquire) != ptr::from_ref(self).cast_mut().cast::<()>() {
            return Err(SampleError::NotStarted);
        }
        let (low, high) = crate::sys::stack()
            .map_err(|error| SampleError::Kernel { call: error.call, code: error.errno, thread: index })?;
        let tid = gettid();
        let Some((at, slot)) = super::claim_slot(&self.slots, &self.cursor, |slot| {
            if slot.phase.compare_exchange(FREE, WRITING, Ordering::AcqRel, Ordering::Relaxed).is_err() {
                return false;
            }
            // Never recycle a payload, even at generation exhaustion.
            if slot.generation.load(Ordering::Relaxed) == u32::MAX {
                slot.phase.store(FREE, Ordering::Release);
                return false;
            }
            true
        }) else {
            return Err(self.slots.full());
        };
        let generation = slot.generation.load(Ordering::Relaxed) + 1;
        slot.generation.store(generation, Ordering::Relaxed);
        slot.tid.store(tid, Ordering::Relaxed);
        slot.index.store(index, Ordering::Relaxed);
        slot.low.store(crate::wide(low), Ordering::Relaxed);
        slot.high.store(crate::wide(high), Ordering::Relaxed);
        slot.budget.store(self.plan.ticks(), Ordering::Relaxed);
        let payload = usize::from_ne_bytes((u64::from(generation) << 32).to_ne_bytes()) | at;
        match self.arm(payload, slot, tid) {
            Ok(true) => Ok(Ticket { slot: at }),
            result @ (Ok(false) | Err(_)) => {
                slot.budget.store(0, Ordering::Relaxed);
                slot.phase.store(FREE, Ordering::Release);
                result.map(|_| Ticket { slot: usize::MAX })
            }
        }
    }

    /// Makes and arms the calling thread's timer for this registration.
    fn arm(&self, payload: usize, slot: &Slot<A>, tid: u32) -> Result<bool, SampleError> {
        let index = slot.index.load(Ordering::Relaxed);
        let timer = timer_create_thread_cpu(self.signal.cast_unsigned(), tid.cast_signed(), payload)
            .map_err(|error| SampleError::Kernel { call: "timer_create", code: i32::from(error.raw()), thread: index })?;
        let period = Timespec::from_duration(core::time::Duration::from_nanos(self.plan.period_ns));
        self.arm_with(slot, timer, |id| timer_settime(id, period), timer_delete)
    }

    fn arm_with(
        &self,
        slot: &Slot<A>,
        timer: TimerId,
        settime: impl FnOnce(TimerId) -> Result<(), Errno>,
        delete: impl FnOnce(TimerId) -> Result<(), Errno>,
    ) -> Result<bool, SampleError> {
        let index = slot.index.load(Ordering::Relaxed);
        // Keep the id private until settime finishes. A concurrent stop cannot
        // delete the id and let the kernel reuse it under this call.
        if self.stopped.load(Ordering::Acquire) {
            delete_with(timer, index, delete)?;
            return Ok(false);
        }
        if let Err(error) = settime(timer) {
            super::register::record_leave(delete_with(timer, index, delete));
            return Err(SampleError::Kernel { call: "timer_settime", code: i32::from(error.raw()), thread: index });
        }
        // In the SeqCst order either stop's swap sees the publication or this
        // load sees stop's store. Only the winning swap owns the deletion.
        slot.timer.store(encode_timer(timer), Ordering::SeqCst);
        if self.stopped.load(Ordering::SeqCst) {
            take_and_delete_with(slot, delete)?;
            return Ok(false);
        }
        slot.phase.store(LIVE, Ordering::SeqCst);
        Ok(true)
    }

    /// Ends the calling thread's registration: deletes its timer (unless `stop` did) and frees its
    /// slot. Entries it pushed stay in the slot's ring for the reader. Called by the thread itself.
    pub fn end(&self, ticket: Ticket) -> Result<(), SampleError> {
        if ticket.slot == usize::MAX {
            return Ok(());
        }
        // Only the one started table issues live tickets. A ticket may have
        // moved to another thread while its original thread was sampling.
        if STARTED.load(Ordering::Acquire) != ptr::from_ref(self).cast_mut().cast::<()>() {
            return Err(SampleError::WrongTable);
        }
        let Some(slot) = self.slots.get(ticket.slot) else { return Err(SampleError::WrongTable) };
        slot.phase.store(WRITING, Ordering::SeqCst);
        while slot.capturing.load(Ordering::SeqCst) {
            core::hint::spin_loop();
        }
        let deleted = take_and_delete_with(slot, timer_delete);
        slot.phase.store(FREE, Ordering::Release);
        deleted
    }

    /// Stops all sampling: no handler pushes from now on, every timer still in a slot is deleted.
    /// A registration still arming a private timer deletes it on publication.
    /// Any thread may call it. Returns the first failure after trying every timer.
    pub fn stop(&self) -> Result<(), SampleError> {
        self.stop_with(timer_delete)
    }

    fn stop_with(&self, delete: impl Fn(TimerId) -> Result<(), Errno>) -> Result<(), SampleError> {
        self.stopped.store(true, Ordering::SeqCst);
        let mut first = Ok(());
        for slot in self.slots.iter() {
            slot.budget.store(0, Ordering::Relaxed);
            let deleted = take_and_delete_with(slot, &delete);
            // A handler which saw stopped=false inside capture_if_running has
            // already raised this flag in the SeqCst order. Drain it before
            // returning the code mappings and rings to the caller.
            while slot.capturing.load(Ordering::SeqCst) {
                core::hint::spin_loop();
            }
            if first.is_ok() {
                first = deleted;
            }
        }
        first
    }

    /// Each slot's ring, for the reader (each ring's one consumer).
    pub fn rings(&self) -> impl Iterator<Item = &Ring<A>> {
        self.slots.iter().map(|slot| &slot.ring)
    }
}

/// Deletes the slot's timer if this call is the one that takes it out of the slot.
fn take_and_delete_with<A: Allocator>(
    slot: &Slot<A>,
    delete: impl FnOnce(TimerId) -> Result<(), Errno>,
) -> Result<(), SampleError> {
    let timer = slot.timer.swap(NO_TIMER, Ordering::SeqCst);
    if timer == NO_TIMER {
        return Ok(());
    }
    let index = slot.index.load(Ordering::Relaxed);
    let id = u32::try_from(timer).map_err(|_| SampleError::Kernel {
        call: "invalid timer id", code: i32::from(Errno::Inval.raw()), thread: index,
    })?;
    delete_with(TimerId(id.cast_signed()), index, delete)
}

fn delete_with(
    timer: TimerId,
    index: u32,
    delete: impl FnOnce(TimerId) -> Result<(), Errno>,
) -> Result<(), SampleError> {
    delete(timer)
        .map_err(|error| SampleError::Kernel { call: "timer_delete", code: i32::from(error.raw()), thread: index })
}

/// The calling thread's kernel id. A system call: async-signal-safe.
fn gettid() -> u32 {
    blaze_sys::linux::sample::gettid().cast_unsigned()
}

// SAFETY: only the kernel calls this handler, registered by Table<A>::start
// with SA_SIGINFO. Both records are aligned and live until signal return.
unsafe extern "C" fn on_tick<A: Allocator + Clone + Sync + 'static>(
    _signal: c_int,
    info: *mut signal::siginfo_t,
    context: *mut c_void,
) {
    let started = STARTED.load(Ordering::Acquire);
    if started.is_null() || started == INSTALLING || info.is_null() || context.is_null() {
        return;
    }
    // SAFETY: `STARTED` is set only by `Table::<A>::start` from a `&'static Table<A>`, the same `A`
    // this handler was installed for, and never cleared: the table lives for the process.
    let table = unsafe { &*started.cast_const().cast::<Table<A>>() };
    if table.stopped.load(Ordering::Acquire) {
        return;
    }
    // SAFETY: SA_SIGINFO supplies a live siginfo with the common header initialized.
    let code = unsafe { (*info).si_code };
    if code != SI_TIMER {
        return;
    }
    // SAFETY: a timer's siginfo carries the `sigev_value` given at `timer_create` (`SI_TIMER`
    // checked above).
    let value = unsafe { (*info).si_value() };
    let payload = crate::wide(value.sival_ptr.addr());
    let at = usize::from_ne_bytes((payload & u64::from(u32::MAX)).to_ne_bytes());
    let Some(slot) = table.slots.get(at) else { return };
    capture_if_running(&table.stopped, &slot.capturing, || {
        // End either sees our pin and drains it or we see the changed
        // phase/generation. Never spend a new registration's budget.
        if slot.phase.load(Ordering::SeqCst) != LIVE
            || u64::from(slot.generation.load(Ordering::Relaxed)) != (payload >> 32)
            || slot.tid.load(Ordering::Relaxed) != gettid()
            || slot.budget.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |left| left.checked_sub(1)).is_err()
        {
            return;
        }
        let context = context.cast::<signal::ucontext_t>();
        // Read just the saved integer registers. Reserved and extension
        // fields of the signal frame need not have been written.
        #[cfg(target_arch = "aarch64")]
        // SAFETY: Linux arm64 SA_SIGINFO initializes pc, x30, x29 and sp
        // in the inline machine context of this live, aligned frame.
        let (regs, sp) = unsafe {
            let machine = &raw const (*context).uc_mcontext;
            (Regs { pc: (*machine).pc, lr: (*machine).regs[30], fp: (*machine).regs[29] }, (*machine).sp)
        };
        #[cfg(target_arch = "x86_64")]
        // SAFETY: Linux x86-64 SA_SIGINFO initializes RIP, RBP and RSP
        // in the live gregs array. RSP is encoding 4. No fpregs pointer is followed.
        let (regs, sp) = unsafe {
            let gregs = &raw const (*context).uc_mcontext.gregs;
            let register = |index: c_int| {
                let Ok(at) = usize::try_from(index) else { return None };
                (&*gregs).get(at).map(|word| word.cast_unsigned())
            };
            let Some(pc) = register(signal::REG_RIP) else { return };
            let Some(fp) = register(signal::REG_RBP) else { return };
            let Some(sp) = register(signal::GREGS_BY_ENCODING[4]) else { return };
            (Regs { pc, lr: 0, fp }, sp)
        };
        let bounds = Bounds { low: slot.low.load(Ordering::Relaxed), high: slot.high.load(Ordering::Relaxed) };
        let thread = slot.index.load(Ordering::Relaxed);
        slot.ring.push(capture(regs, bounds.active(sp), table.code, thread, &Direct));
    });
}

fn capture_if_running(stopped: &AtomicBool, capturing: &AtomicBool, take: impl FnOnce()) {
    // A pending delivery on the previous owner may overlap a new one.
    // Never clear another handler's pin or wait inside a signal handler.
    if capturing.compare_exchange(false, true, Ordering::SeqCst, Ordering::Relaxed).is_err() {
        return;
    }
    if !stopped.load(Ordering::SeqCst) {
        take();
    }
    capturing.store(false, Ordering::SeqCst);
}

#[cfg(all(test, not(blaze_check)))]
mod timer_tests {
    use core::cell::Cell;
    use std::alloc::Global;

    use super::*;

    fn table() -> Table<Global> {
        let plan = Plan { period_ns: 10, deadline_ns: 100, max_samples: 10 };
        Table::try_new_in(1, 1, CodeRange::default(), plan, signal::SIGPROF, Global).expect("one slot")
    }

    #[test]
    fn failed_signal_install_never_exposes_table_and_allows_retry() {
        let started = AtomicPtr::new(ptr::null_mut());
        let table = table();
        let me = ptr::from_ref(&table).cast_mut().cast::<()>();
        let failure = SampleError::Kernel { call: "sigaction", code: 22, thread: u32::MAX };
        assert_eq!(install(&started, me, || {
            assert_eq!(started.load(Ordering::Acquire), INSTALLING);
            assert_eq!(install(&started, me, || Ok(())), Err(SampleError::AlreadyStarted));
            Err(failure)
        }), Err(failure));
        assert!(started.load(Ordering::Acquire).is_null());
        install(&started, me, || Ok(())).expect("retry");
        assert_eq!(started.load(Ordering::Acquire), me);
    }

    #[test]
    fn stop_drains_admitted_capture_and_rejects_late_ticks() {
        let table = table();
        let slot = table.slots.get(0).expect("slot");
        std::thread::scope(|scope| {
            capture_if_running(&table.stopped, &slot.capturing, || {
                scope.spawn(|| {
                    table.stop().expect("stop");
                    assert!(!slot.capturing.load(Ordering::SeqCst));
                });
                while !table.stopped.load(Ordering::SeqCst) {
                    std::thread::yield_now();
                }
                assert!(slot.capturing.load(Ordering::SeqCst));
            });
        });
        capture_if_running(&table.stopped, &slot.capturing, || panic!("capture after stop"));
    }

    #[test]
    fn stop_before_register_never_claims_a_slot() {
        let table = table();
        table.stop().expect("stop");
        let ticket = table.register_current(1).expect("inert registration");
        assert_eq!(ticket.slot, usize::MAX);
        let slot = table.slots.get(0).expect("slot");
        assert_eq!(slot.phase.load(Ordering::Acquire), FREE);
        assert_eq!(slot.timer.load(Ordering::SeqCst), NO_TIMER);
        table.end(ticket).expect("inert ticket");
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum StopAt {
        AfterCreate,
        AfterSettime,
        AfterPublish,
    }

    #[test]
    fn shutdown_deletes_each_created_timer_once() {
        use StopAt::{AfterCreate, AfterPublish, AfterSettime};

        for at in [AfterCreate, AfterSettime, AfterPublish] {
            let table = table();
            let slot = table.slots.get(0).expect("slot");
            let timer = TimerId(-1);
            let active = Cell::new(false);
            let deleted = Cell::new(false);
            let delete = |id| {
                assert_eq!(id, timer);
                assert!(!deleted.replace(true), "double delete at {at:?}");
                assert_eq!(active.replace(false), at != AfterCreate);
                Ok(())
            };
            let stop = || table.stop_with(delete).expect("stop");
            if at == AfterCreate {
                stop();
            }
            let settime = |id| {
                assert_eq!(id, timer);
                assert_ne!(at, AfterCreate);
                assert!(!deleted.get());
                active.set(true);
                if at == AfterSettime {
                    stop();
                }
                Ok(())
            };
            let armed = table.arm_with(slot, timer, settime, delete).expect("arm");
            assert_eq!(armed, at == AfterPublish);
            if at == AfterPublish {
                assert_eq!(slot.timer.load(Ordering::SeqCst), encode_timer(timer));
                stop();
            }
            assert!(deleted.get());
            assert!(!active.get());
            assert_eq!(slot.timer.load(Ordering::SeqCst), NO_TIMER);
            take_and_delete_with(slot, delete).expect("end after shutdown");
        }
    }

    #[test]
    fn settime_failure_deletes_unpublished_timer() {
        let table = table();
        let slot = table.slots.get(0).expect("slot");
        let deleted = Cell::new(None);
        let result = table.arm_with(slot, TimerId(0), |_| Err(Errno::Inval), |id| {
            deleted.set(Some(id));
            Ok(())
        });
        assert!(matches!(result, Err(SampleError::Kernel { call: "timer_settime", .. })));
        assert_eq!(deleted.get(), Some(TimerId(0)));
        assert_eq!(slot.timer.load(Ordering::SeqCst), NO_TIMER);
    }
}
