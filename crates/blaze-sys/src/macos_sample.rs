//! The Mach thread calls bstd's sampler stops a worker with (D178), arm64 macOS, behind a safe
//! interface: [`enter`] on the worker's thread, [`sample`] on the sampler's. All calls are
//! PUBLIC: declared in the SDK's `<mach/thread_act.h>`, `<mach/mach_port.h>`, `<pthread.h>`
//! and `<mach-o/dyld.h>`; none is private.
//!
//! | call | header | what it is for |
//! |---|---|---|
//! | `pthread_self`, `pthread_mach_thread_np` | pthread.h | a worker's own Mach thread port |
//! | `mach_port_mod_refs(+1 send)`, `mach_port_deallocate` | mach/mach_port.h | retain a port name for the lifetime of the slot |
//! | `pthread_get_stackaddr_np`, `pthread_get_stacksize_np` | pthread.h | its stack's exact range, the walk's bounds |
//! | `thread_suspend`, `thread_resume` | mach/thread_act.h | stop the worker and let it go |
//! | `thread_get_state(ARM_THREAD_STATE64)` | mach/thread_act.h | the stopped thread's `pc`, `fp` (x29), `sp` |
//! | `mach_vm_read_overwrite` | mach/mach_vm.h | copy frame records without dereferencing untrusted frame pointers |
//! | `_dyld_get_image_vmaddr_slide(0)` | mach-o/dyld.h | the main image's slide, the symbolizer's input |
//!
//! macOS opens no kernel sampler to a process for itself (no perf; kperf needs root), and a
//! signal would interrupt the kernel wait a worker is in; stopping the thread reads one exact
//! instant with nothing running on it.
//!
//! The rule between `thread_suspend` and `thread_resume`: no lock, no allocation, nothing but
//! the slot's own ring (reserved before). The stopped worker may hold the allocator's lock or
//! any other. Use only direct Mach calls and the slot while stopped.

use core::mem::size_of;

use crate::{
    posix::thread::{_dyld_get_image_vmaddr_slide, mach_task_self, pthread_mach_thread_np, pthread_self, this_thread_stack},
    sample::{Regs, SamplePlant, Slot, Stack, take_records},
};

/// A Mach `kern_return_t` other than `KERN_SUCCESS`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Kern(pub i32);

/// `arm_thread_state64_t` (mach/arm/_structs.h): x0..x28, fp, lr, sp, pc, cpsr, pad.
#[repr(C)]
struct RawState {
    x: [u64; 29],
    fp: u64,
    lr: u64,
    sp: u64,
    pc: u64,
    cpsr: u32,
    pad: u32,
}

/// `ARM_THREAD_STATE64` (mach/arm/thread_status.h).
const ARM_THREAD_STATE64: i32 = 6;
/// `ARM_THREAD_STATE64_COUNT`: the state's size in `natural_t` words.
const STATE_COUNT: u32 = 68;
const _: () = assert!(size_of::<RawState>() == crate::u32_to_usize(STATE_COUNT) * size_of::<u32>());
/// `MACH_PORT_RIGHT_SEND` (mach/port.h).
const MACH_PORT_RIGHT_SEND: u32 = 0;
/// `KERN_FAILURE` (mach/kern_return.h) for a successful call with an incomplete answer.
const KERN_FAILURE: i32 = 5;

// SAFETY: mach/mach_port.h and mach/thread_act.h use 32-bit names, flavors,
// word counts and return codes. The state parameter points to natural_t words.
unsafe extern "C" {
    #[blaze::noalloc(trusted = "Mach C syscall")]
    #[blaze::nopanic(trusted = "Mach C syscall")]
    fn mach_port_mod_refs(task: u32, name: u32, right: u32, delta: i32) -> i32;
    #[blaze::noalloc(trusted = "Mach C syscall")]
    #[blaze::nopanic(trusted = "Mach C syscall")]
    fn thread_suspend(target: u32) -> i32;
    #[blaze::noalloc(trusted = "Mach C syscall")]
    #[blaze::nopanic(trusted = "Mach C syscall")]
    fn thread_resume(target: u32) -> i32;
    #[blaze::noalloc(trusted = "Mach C syscall")]
    #[blaze::nopanic(trusted = "Mach C syscall")]
    fn thread_get_state(target: u32, flavor: i32, state: *mut u32, count: *mut u32) -> i32;
}

impl Drop for Slot {
    fn drop(&mut self) {
        if self.entered() {
            // SAFETY: only a successful record_stack owns the +1 from enter.
            // Exclusive drop excludes samplers. Deallocate also handles a dead name.
            if unsafe { crate::macos_proc::mach_port_deallocate(mach_task_self(), self.marks().thread) } != 0 {
                // Drop cannot report the failure. Retrying could release a reused port name.
            }
        }
    }
}

/// The calling thread enters `slot`: its port (with one more send reference, held until the
/// slot drops, so the port's name stays this thread's: a dead thread's name is a dead name
/// that `thread_suspend` refuses, never another thread) and its stack's exact top. `false`
/// when the slot was entered already.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn enter(slot: &Slot) -> Result<bool, Kern> {
    if slot.entered() {
        return Ok(false);
    }
    // Darwin mach/error.h: unix_err(errno) = err_kern | err_sub(3) | errno.
    // Keep the pthread stack query's ERANGE distinct from Mach call failures.
    let stack = this_thread_stack().map_err(|errno| Kern((3 << 14) | i32::from(errno.raw())))?;
    // SAFETY: pthread_self identifies the calling thread, alive for the query.
    let port = unsafe { pthread_mach_thread_np(pthread_self()) };
    let task = mach_task_self();
    // SAFETY: pthread lends this task's thread send right. Retain one user reference.
    let said = unsafe { mach_port_mod_refs(task, port, MACH_PORT_RIGHT_SEND, 1) };
    if said != 0 {
        return Err(Kern(said));
    }
    if slot.record_stack(port, crate::usize_to_u64(stack.low), crate::usize_to_u64(stack.high)) {
        return Ok(true);
    }
    // Another thread claimed the slot after our first check. Only its reference
    // must outlive registration. Our thread and its port are still live here.
    // SAFETY: undo exactly the successful +1 above, on the same send right.
    let released = unsafe { mach_port_mod_refs(task, port, MACH_PORT_RIGHT_SEND, -1) };
    if released == 0 { Ok(false) } else { Err(Kern(released)) }
}

/// What one sample of a worker did.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Taken {
    /// The worker was walked (or counted parked, as its mark said while it was stopped).
    Sampled,
    /// Marked parked before the stop: counted, not stopped.
    Parked,
    /// Not entered yet, or its ring is closed or being written.
    Skipped,
}

/// One sample of the worker of `slot`, from the sampler thread, which must not be a thread that
/// entered a slot: stops it, reads its registers, walks its stack inside its recorded range, and
/// lets it go. The worker's mark is read while it is stopped, so a parked worker is counted
/// parked, never walked.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn sample(slot: &Slot, tick: u64) -> Result<Taken, Kern> {
    if !slot.entered() {
        return Ok(Taken::Skipped);
    }
    if slot.marks().parked {
        let counted = slot.write(|ring, _| ring.parked_tick());
        return Ok(if counted { Taken::Parked } else { Taken::Skipped });
    }
    let port = slot.marks().thread;
    let (low, high) = slot.stack();
    // SAFETY: pthread_self identifies the live calling thread for this query.
    if port == unsafe { pthread_mach_thread_np(pthread_self()) } {
        return Ok(Taken::Skipped);
    }
    // Resolve before suspension: the worker may be holding dyld's lock.
    let _resolved_read = crate::macos::cold::mach_vm_read_overwrite();
    // SAFETY: entered() acquired the send reference published by enter. The
    // slot borrow keeps its name reserved even if the worker has since exited.
    let said = unsafe { thread_suspend(port) };
    if said != 0 {
        return Err(Kern(said));
    }
    // From here to the resume: no lock, no allocation, only this slot's ring.
    let mut state = RawState { x: [0; 29], fp: 0, lr: 0, sp: 0, pc: 0, cpsr: 0, pad: 0 };
    let mut count = STATE_COUNT;
    // SAFETY: `state` is an `arm_thread_state64_t` of `count` words for the kernel to fill; the
    // thread is suspended, so the state is the instant it stopped at.
    let got = unsafe { thread_get_state(port, ARM_THREAD_STATE64, core::ptr::addr_of_mut!(state).cast(), &mut count) };
    let mut taken = Taken::Skipped;
    if got == 0 && count == STATE_COUNT {
        // On an alternate stack keep just the PC. Even an aligned, in-range FP
        // need not name initialized Rust memory. Let Mach copy each whole record
        // and let the walker record Stop::Bounds on a failed or short copy.
        let fp = if state.sp >= low && state.sp < high { state.fp } else { 0 };
        let regs = Regs { pc: state.pc, fp, sp: state.sp };
        let wrote = slot.write(|ring, marks| {
            let stack = Stack { low: state.sp, high };
            let read = |addr| crate::backtrace::read_frame(stack, addr);
            take_records(ring, marks.parked, regs, high, marks.span, tick, read, SamplePlant::None);
        });
        if wrote {
            taken = Taken::Sampled;
        }
    }
    // SAFETY: suspended above, not yet resumed: one suspend, one resume.
    let resumed = unsafe { thread_resume(port) };
    if resumed != 0 {
        return Err(Kern(resumed));
    }
    if got != 0 {
        return Err(Kern(got));
    }
    if count != STATE_COUNT {
        return Err(Kern(KERN_FAILURE));
    }
    Ok(taken)
}

/// The main executable's slide (`_dyld_get_image_vmaddr_slide(0)`): what ASLR added to every
/// address its symbol table names.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn main_image_slide() -> u64 {
    // SAFETY: index 0 is always loaded (the main executable); the call reads dyld's table.
    u64::from_ne_bytes(unsafe { _dyld_get_image_vmaddr_slide(0) }.to_ne_bytes())
}

/// Every symbol this sampler uses, for the test.
pub const SAMPLE_SYMBOLS: &[&core::ffi::CStr] = &[
    crate::cstr_from_nul(b"mach_task_self_\0"),
    crate::cstr_from_nul(b"pthread_self\0"),
    crate::cstr_from_nul(b"pthread_mach_thread_np\0"),
    crate::cstr_from_nul(b"pthread_get_stackaddr_np\0"),
    crate::cstr_from_nul(b"pthread_get_stacksize_np\0"),
    crate::cstr_from_nul(b"mach_port_mod_refs\0"),
    crate::cstr_from_nul(b"mach_port_deallocate\0"),
    crate::cstr_from_nul(b"mach_vm_read_overwrite\0"),
    crate::cstr_from_nul(b"thread_suspend\0"),
    crate::cstr_from_nul(b"thread_resume\0"),
    crate::cstr_from_nul(b"thread_get_state\0"),
    crate::cstr_from_nul(b"_dyld_get_image_vmaddr_slide\0"),
];

#[cfg(test)]
mod tests {
    use crate::sample::Slot;

    // SAFETY: mach/mach_port.h uses natural_t (u32) for names, right and user references.
    unsafe extern "C" {
        fn mach_port_get_refs(task: u32, name: u32, right: u32, refs: *mut u32) -> i32;
    }

    #[test]
    fn duplicate_entry_keeps_one_send_reference() {
        let slot = std::boxed::Box::new(Slot::new());
        assert_eq!(super::enter(&slot), Ok(true));
        let port = slot.marks().thread;
        let refs = || {
            let mut count = 0;
            // SAFETY: pthread keeps the current thread's port live even after slot
            // drop. The call writes one natural_t into the exclusive count local.
            let status = unsafe {
                mach_port_get_refs(super::mach_task_self(), port, super::MACH_PORT_RIGHT_SEND, &raw mut count)
            };
            assert_eq!(status, 0);
            count
        };
        let before = refs();
        assert_eq!(super::enter(&slot), Ok(false));
        assert_eq!(refs(), before);
        drop(slot);
        assert_eq!(refs() + 1, before);
    }

    #[test]
    fn every_sample_symbol_exists() {
        for name in super::SAMPLE_SYMBOLS {
            let at = crate::macos::cold::lookup(name);
            assert!(!at.is_null(), "{name:?}, which bstd's sampler stops workers with, is gone from this macOS");
        }
    }

    #[test]
    fn a_worker_is_sampled_from_another_thread() {
        let slot = std::boxed::Box::new(Slot::new());
        let slot = std::sync::Arc::<Slot>::from(slot);
        let worker_slot = slot.clone();
        let stop = std::sync::Arc::new(core::sync::atomic::AtomicBool::new(false));
        let stop2 = stop.clone();
        let worker = std::thread::spawn(move || {
            assert_eq!(super::enter(&worker_slot), Ok(true));
            let mut n = 0u64;
            while !stop2.load(core::sync::atomic::Ordering::Relaxed) {
                n = n.wrapping_mul(31).wrapping_add(1);
                core::hint::black_box(n);
            }
        });
        let mut sampled = 0;
        for tick in 0..2000u64 {
            if super::sample(&slot, tick) == Ok(super::Taken::Sampled) {
                sampled += 1;
            }
            if sampled >= 20 {
                break;
            }
            std::thread::yield_now();
        }
        stop.store(true, core::sync::atomic::Ordering::Relaxed);
        worker.join().expect("the worker thread");
        assert_eq!(slot.close(1 << 16), Ok(()));
        let ring = slot.ring().expect("the closed ring");
        assert!(sampled >= 20 && ring.seen() >= 20, "{sampled} samples taken");
        assert!(ring.samples().iter().all(|s| s.pc != 0));
    }
}
