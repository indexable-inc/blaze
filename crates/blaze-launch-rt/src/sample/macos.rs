//! The macOS sampler (D100 point 4): the runtime's control thread, once a period, stops each
//! program thread in turn with `thread_suspend`, reads its native registers with
//! `thread_get_state`, captures one entry ([`super::capture`]: the frame
//! record's return address only inside the thread's stack bounds, the code word only inside placed
//! code), resumes the thread with `thread_resume`, then pushes into the one [`Ring`] (the control
//! thread is its only producer). No signal reaches the program, so no sleep or poll of its own
//! is interrupted (JavaScriptCore's sampler works the same way).
//!
//! BETWEEN THE SUSPEND AND THE RESUME nothing takes a lock, allocates, returns early or can panic:
//! the stopped thread may hold the allocator's lock (or any other), and a sampler that waited for
//! it would hang the program. The resume is unconditional after a successful suspend; a guard
//! resumes on unwinding too.
//!
//! THE THREAD TABLE is fixed and lock-free. A program thread registers itself at its start
//! ([`Threads::register_current`]: its Mach port, by `mach_thread_self`, whose user reference the
//! table then holds, and its stack bounds) and marks its slot ended at its end ([`Threads::end`]).
//! A pass pins each port before reading it. The last of the registration and the pin to
//! finish releases the reference, even when there will never be another sampling pass.
//!
//! Rule 45: each call below is a public Mach call, specific to macOS; [`SYMBOLS`] lists them with
//! why, and sample/tests.rs resolves each at run time. The launcher is an arm64 process, not
//! arm64e, so the registers `thread_get_state` gives carry no pointer signature.

use core::alloc::Allocator;
use core::ffi::{CStr, c_int};
use core::sync::atomic::{AtomicU32, AtomicU64, AtomicUsize, Ordering};

use blaze_sys::posix::thread::mach_task_self;

use super::clock::Clock;
use super::ring::Ring;
use super::{Bounds, CodeRange, Direct, Pace, Plan, Regs, Rotation, SampleError, Step, Stop, capture};

/// A Mach port name (`mach_port_t`, `thread_act_t`).
type Port = u32;

/// `<mach/kern_return.h>`.
const KERN_SUCCESS: c_int = 0;
const KERN_INVALID_ARGUMENT: c_int = 4;
const KERN_TERMINATED: c_int = 37;
/// `<mach/message.h>`: a send to a dead name.
const MACH_SEND_INVALID_DEST: c_int = 0x1000_0003;

// <mach/{arm,i386}/thread_status.h>. Mach counts 32-bit words. Store
// native 64-bit registers so the buffer also meets the required alignment.
#[cfg(target_arch = "aarch64")]
const STATE_FLAVOR: c_int = 6; // ARM_THREAD_STATE64
#[cfg(target_arch = "aarch64")]
type State = [u64; 34];
#[cfg(target_arch = "x86_64")]
const STATE_FLAVOR: c_int = 4; // x86_THREAD_STATE64
#[cfg(target_arch = "x86_64")]
type State = [u64; 21];

// SAFETY: these Darwin Mach declarations use 32-bit port names, counts
// and return codes, and 64-bit mach_vm_address_t and mach_vm_size_t.
unsafe extern "C" {
    /// `<mach/mach_init.h>`: the calling thread's port, with one more user reference the caller
    /// owns. A trap: it allocates nothing in the process.
    fn mach_thread_self() -> Port;
    /// `<mach/mach_port.h>`: gives one user reference of a right back.
    fn mach_port_deallocate(task: Port, name: Port) -> c_int;
    /// `<mach/thread_act.h>`: raises the thread's suspend count; it runs no user code until the
    /// count is back to zero.
    fn thread_suspend(thread: Port) -> c_int;
    /// `<mach/thread_act.h>`: lowers the suspend count.
    fn thread_resume(thread: Port) -> c_int;
    /// `<mach/thread_act.h>`: the thread's user register state of a flavor; for a suspended
    /// thread it waits until the suspension has taken effect.
    fn thread_get_state(thread: Port, flavor: c_int, state: *mut u32, count: *mut u32) -> c_int;
    /// `<mach/mach_vm.h>`: copy to existing storage without allocating a mapping.
    fn mach_vm_read_overwrite(task: Port, source: u64, size: u64, dest: u64, copied: *mut u64) -> c_int;
}

pub(crate) fn read_word<const N: usize>(at: u64) -> Option<[u8; N]> {
    let mut word = [0; N];
    let mut copied = 0;
    let size = crate::wide(N);
    let dest = crate::wide(word.as_mut_ptr().expose_provenance());
    // SAFETY: mach_task_self supplies a borrowed right. Mach validates the
    // source address and copies at most N bytes into the exclusive local
    // array. Both it and the aligned size output live until the trap returns.
    let status = unsafe {
        mach_vm_read_overwrite(mach_task_self(), at, size, dest, &mut copied)
    };
    (status == KERN_SUCCESS && copied == size).then_some(word)
}

/// The Mach calls this file makes, each with why (rule 45); `sample::tests` looks each up.
pub const SYMBOLS: [(&CStr, &str); 6] = [
    (c"mach_task_self_", "the task's borrowed send right when giving back a thread port"),
    (c"mach_thread_self", "a program thread's port, registered at its start"),
    (c"mach_port_deallocate", "gives back a thread's port once the thread has ended"),
    (c"thread_suspend", "stops one program thread for one sample, with no signal sent"),
    (c"thread_resume", "lets the sampled thread run on, on every path after its suspend"),
    (c"thread_get_state", "reads the stopped thread's pc, fp and lr"),
];

#[cfg(all(test, not(blaze_check)))]
pub(super) const READ_SYMBOL: (&CStr, &str) =
    (c"mach_vm_read_overwrite", "reads a sample word only if mapped and readable");

/// LIVE belongs to the registration, PINNED to both registration and sampler.
/// GONE transfers cleanup to the sampler if a pin was still outstanding.
const FREE: u32 = 0;
const WRITING: u32 = 1;
const LIVE: u32 = 2;
const GONE: u32 = 3;
const PINNED: u32 = 4;

// Tickets can outlive a table, including reuse of its allocation's address.
static NEXT_TABLE: AtomicU64 = AtomicU64::new(1);

struct Slot {
    phase: AtomicU32,
    /// The thread's port, holding one user reference until reaped.
    port: AtomicU32,
    /// The runtime's index of the thread.
    index: AtomicU32,
    low: AtomicU64,
    high: AtomicU64,
}

/// The program threads the control thread samples: a fixed table, allocated once.
pub struct Threads<A: Allocator> {
    id: u64,
    slots: super::Slots<Slot, A>,
    cursor: AtomicUsize,
}

/// A registered thread's place in the table, given back by [`Threads::end`].
#[must_use = "a registered thread ends its registration with `Threads::end`"]
pub struct Ticket {
    table: u64,
    slot: usize,
}

/// Acquire one send right for the caller. MACH_PORT_NULL and MACH_PORT_DEAD
/// cannot identify a thread or be used for the self-suspension check.
fn current_port(thread: u32) -> Result<Port, SampleError> {
    // SAFETY: this no-argument trap names the calling thread. The slot or
    // control pass takes ownership of the returned user reference.
    let port = unsafe { mach_thread_self() };
    if port == 0 || port == Port::MAX {
        return Err(SampleError::Kernel { call: "mach_thread_self", code: port.cast_signed(), thread });
    }
    Ok(port)
}

impl<A: Allocator> Threads<A> {
    /// A table for at most `capacity` live threads, allocated now in `alloc`.
    pub fn try_new_in(capacity: u32, alloc: A) -> Result<Threads<A>, SampleError> {
        if capacity == 0 {
            return Err(SampleError::Zero { what: "the sampler's thread table" });
        }
        let slots = super::Slots::try_new(capacity, "the sampler's thread table", alloc, || {
            Ok(Slot {
                phase: AtomicU32::new(FREE),
                port: AtomicU32::new(0),
                index: AtomicU32::new(0),
                low: AtomicU64::new(0),
                high: AtomicU64::new(0),
            })
        })?;
        let id = NEXT_TABLE.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |id| id.checked_add(1))
            .map_err(|_| SampleError::Alloc { what: "sampler table identities", count: 1 })?;
        Ok(Threads { id, slots, cursor: AtomicUsize::new(0) })
    }

    /// Registers the calling thread, the runtime's thread `index`: its port and its stack bounds.
    /// Called by the thread itself at its start, before it runs program code.
    pub fn register_current(&self, index: u32) -> Result<Ticket, SampleError> {
        let (low, high) = crate::sys::stack()
            .map_err(|error| SampleError::Kernel { call: error.call, code: error.errno, thread: index })?;
        let Some((at, slot)) = super::claim_slot(&self.slots, &self.cursor, |slot| {
            slot.phase.compare_exchange(FREE, WRITING, Ordering::Acquire, Ordering::Relaxed).is_ok()
        }) else {
            return Err(self.slots.full());
        };
        let port = current_port(index).inspect_err(|_| slot.phase.store(FREE, Ordering::Release))?;
        slot.port.store(port, Ordering::Relaxed);
        slot.index.store(index, Ordering::Relaxed);
        slot.low.store(crate::wide(low), Ordering::Relaxed);
        slot.high.store(crate::wide(high), Ordering::Relaxed);
        slot.phase.store(LIVE, Ordering::Release);
        Ok(Ticket { table: self.id, slot: at })
    }

    /// Ends the registration. A sampler using the port takes over cleanup.
    pub fn end(&self, ticket: Ticket) {
        super::register::record_leave(self.try_end(ticket));
    }

    pub(super) fn try_end(&self, ticket: Ticket) -> Result<(), SampleError> {
        if ticket.table != self.id {
            return Err(SampleError::WrongTable);
        }
        let Some(slot) = self.slots.get(ticket.slot) else { return Err(SampleError::WrongTable) };
        if slot.phase.swap(GONE, Ordering::AcqRel) == LIVE {
            self.reap(slot)?;
        }
        Ok(())
    }

    pub(super) fn with_pinned_port<T>(
        &self,
        at: usize,
        read: impl FnOnce(Port, Bounds, u32) -> Result<T, SampleError>,
    ) -> Result<Option<T>, SampleError> {
        let Some(slot) = self.slots.get(at) else { return Ok(None) };
        if slot.phase.compare_exchange(LIVE, PINNED, Ordering::Acquire, Ordering::Relaxed).is_err() {
            return Ok(None);
        }
        let bounds = Bounds { low: slot.low.load(Ordering::Relaxed), high: slot.high.load(Ordering::Relaxed) };
        let result = read(slot.port.load(Ordering::Relaxed), bounds, slot.index.load(Ordering::Relaxed));
        // Finish even on a failed suspend/read/resume. If end won the race, it
        // observed PINNED and left this reference for us to release.
        if slot.phase.compare_exchange(PINNED, LIVE, Ordering::AcqRel, Ordering::Acquire).is_err() {
            self.reap(slot)?;
        }
        result.map(Some)
    }

    /// Gives back an ended thread's port once neither owner can still use it.
    fn reap(&self, slot: &Slot) -> Result<(), SampleError> {
        let port = slot.port.load(Ordering::Relaxed);
        let index = slot.index.load(Ordering::Relaxed);
        // Only the last owner reaps the right, before another registration may reuse the slot.
        let result = release_port(port, index);
        slot.phase.store(FREE, Ordering::Release);
        result
    }
}

impl<A: Allocator> Drop for Threads<A> {
    fn drop(&mut self) {
        // Exclusive access rules out a concurrent pass or registration. A
        // ticket can outlive a non-static table, so reclaim live ports too.
        for slot in self.slots.iter() {
            if slot.phase.load(Ordering::Acquire) == LIVE {
                super::register::record_leave(self.reap(slot));
            }
        }
    }
}

/// What a run of the sampler did.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Summary {
    /// Entries taken (pushed, or counted as dropped by a full ring).
    pub taken: u64,
    /// Threads found ended at their suspend.
    pub ended: u64,
    pub stop: Stop,
}

fn release_port(port: Port, thread: u32) -> Result<(), SampleError> {
    // SAFETY: the last slot owner or the control pass returns its one
    // mach_thread_self user reference in this task.
    let given = unsafe { mach_port_deallocate(mach_task_self(), port) };
    if given != KERN_SUCCESS {
        return Err(SampleError::Kernel { call: "mach_port_deallocate", code: given, thread });
    }
    Ok(())
}

/// The caller-supplied clock can unwind while the control pass owns its right.
struct ControlPort(Port);

impl Drop for ControlPort {
    fn drop(&mut self) {
        super::register::record_leave(release_port(self.0, u32::MAX));
    }
}

/// The control thread's sampling: passes over `threads` at `plan`'s period, pushing into `ring`,
/// until `plan`'s deadline or maximum. Runs on the calling thread, which must not be registered in
/// `threads` (it is skipped by port if it is) and is `ring`'s only producer.
pub fn run<A: Allocator, R: Allocator, C: Clock>(
    threads: &Threads<A>,
    ring: &Ring<R>,
    code: CodeRange,
    plan: Plan,
    clock: &C,
) -> Result<Summary, SampleError> {
    let plan = plan.checked()?;
    let me = ControlPort(current_port(u32::MAX)?);
    let summary = passes(threads, ring, code, plan, clock, me.0)?;
    let port = me.0;
    core::mem::forget(me);
    release_port(port, u32::MAX)?;
    Ok(summary)
}

fn passes<A: Allocator, R: Allocator, C: Clock>(
    threads: &Threads<A>,
    ring: &Ring<R>,
    code: CodeRange,
    plan: Plan,
    clock: &C,
    me: Port,
) -> Result<Summary, SampleError> {
    let mut pace = Pace::new(plan, clock.now_ns()?);
    let mut rotation = Rotation::default();
    let mut ended = 0u64;
    loop {
        let now = clock.now_ns()?;
        match pace.step(now) {
            Step::Done(stop) => return Ok(Summary { taken: pace.taken(), ended, stop }),
            Step::Sleep { until_ns } => clock.sleep_until_ns(until_ns)?,
            Step::Sample { budget } => {
                let mut count = 0u64;
                for at in rotation.pass(threads.slots.len()) {
                    if count >= budget {
                        rotation.resume_at(at);
                        break;
                    }
                    let sampled = threads.with_pinned_port(at, |port, bounds, thread| {
                        if port == me {
                            return Ok(Sampled::SelfThread);
                        }
                        sample_one(port, bounds, code, thread, ring)
                    })?;
                    match sampled {
                        Some(Sampled::Taken) => count += 1,
                        Some(Sampled::Ended) => ended += 1,
                        Some(Sampled::SelfThread) | None => {}
                    }
                }
                pace.took(now, count);
            }
        }
    }
}

enum Sampled {
    Taken,
    Ended,
    SelfThread,
}

/// Whether a Mach call failed because its thread has ended (its port is a dead name or the thread
/// is terminating).
const fn gone(code: c_int) -> bool {
    matches!(code, KERN_TERMINATED | KERN_INVALID_ARGUMENT | MACH_SEND_INVALID_DEST)
}

/// A thread this control thread suspended: resumed by [`Stopped::resume`], or on unwinding by its
/// drop.
struct Stopped {
    port: Port,
}

impl Stopped {
    fn resume(self) -> c_int {
        let port = self.port;
        core::mem::forget(self);
        // SAFETY: `port` names the thread this guard suspended (see `sample_one`); one resume for
        // its one suspend.
        unsafe { thread_resume(port) }
    }
}

impl Drop for Stopped {
    fn drop(&mut self) {
        // SAFETY: only an outstanding suspension reaches Drop, since
        // resume consumes the guard. The sampler still pins the port.
        unsafe { thread_resume(self.port) };
    }
}

/// One sample of one thread: suspend, read, capture, resume, push.
fn sample_one<R: Allocator>(
    port: Port,
    bounds: Bounds,
    code: CodeRange,
    thread: u32,
    ring: &Ring<R>,
) -> Result<Sampled, SampleError> {
    let state_words = size_of::<State>() / size_of::<u32>();
    let Ok(words) = u32::try_from(state_words) else {
        return Err(SampleError::Alloc {
            what: "Mach thread state words",
            count: crate::wide(state_words),
        });
    };
    // SAFETY: `port` holds a user reference the table owns (taken at registration, given back only
    // after the sampler releases its pin), so it names that thread or a dead name, never another
    // thread; it is not this control thread (the caller compared it).
    let suspended = unsafe { thread_suspend(port) };
    if gone(suspended) {
        return Ok(Sampled::Ended);
    }
    if suspended != KERN_SUCCESS {
        return Err(SampleError::Kernel { call: "thread_suspend", code: suspended, thread });
    }
    // From here to the resume: no lock, no allocation, no early return, nothing that can panic.
    let stopped = Stopped { port };
    let mut state: State = [0; size_of::<State>() / size_of::<u64>()];
    let mut count = words;
    // SAFETY: the pinned port is suspended. The architecture's state flavor
    // writes at most count 32-bit words into our exclusive, 8-aligned buffer.
    // Count is a separate live in/out word. Both remain valid until return.
    let got = unsafe { thread_get_state(port, STATE_FLAVOR, state.as_mut_ptr().cast::<u32>(), &mut count) };
    let entry = if got == KERN_SUCCESS && count == words {
        #[cfg(target_arch = "aarch64")]
        let (regs, sp) = (Regs { pc: state[32], lr: state[30], fp: state[29] }, state[31]);
        #[cfg(target_arch = "x86_64")]
        let (regs, sp) = (Regs { pc: state[16], lr: 0, fp: state[6] }, state[7]);
        Some(capture(regs, bounds.active(sp), code, thread, &Direct))
    } else {
        None
    };
    let resumed = stopped.resume();
    if resumed != KERN_SUCCESS && !gone(resumed) {
        return Err(SampleError::Kernel { call: "thread_resume", code: resumed, thread });
    }
    if let Some(entry) = entry {
        ring.push(entry);
        return Ok(Sampled::Taken);
    }
    if got == KERN_SUCCESS {
        return Err(SampleError::Kernel { call: "thread_get_state word count", code: count.cast_signed(), thread });
    }
    if gone(got) {
        return Ok(Sampled::Ended);
    }
    Err(SampleError::Kernel { call: "thread_get_state", code: got, thread })
}
