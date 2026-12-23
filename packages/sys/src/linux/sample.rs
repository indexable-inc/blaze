//! The calls of bstd's Linux sampler (D178): a per-thread CPU-time timer whose signal is
//! delivered to that thread (`timer_create(CLOCK_THREAD_CPUTIME_ID, SIGEV_THREAD_ID)`), the
//! signal's handler installed with `SA_SIGINFO`, and the interrupted registers read from the
//! kernel's `ucontext`. A CPU-time clock advances only while its thread runs, so a parked
//! worker is never signalled: the samples are on-CPU by construction.
//!
//! The numbers and layouts are the kernel's own (`include/uapi/asm-generic/unistd.h`,
//! `arch/x86/entry/syscalls/syscall_64.tbl`, `include/uapi/asm-generic/siginfo.h`,
//! `arch/arm64/include/uapi/asm/{sigcontext,ucontext}.h`, `arch/x86/include/uapi/asm/sigcontext.h`).
//! They are kept here, not in `nr.rs`'s table, only because this file was written beside it;
//! moving the four numbers into the table (and its libc check) is the table owner's line.

use core::mem::size_of;
use core::{
    ffi::c_void,
    sync::atomic::{AtomicBool, AtomicPtr, AtomicUsize, Ordering},
};

use super::raw;
use crate::{
    Errno, Path, Timespec,
    sample::{Regs, SamplePlant, Slot, Stack, take_records},
};

/// `SIGPROF`: 27 on both architectures.
pub const SIGPROF: u32 = 27;

#[cfg(target_arch = "x86_64")]
mod numbers {
    pub(super) const TIMER_CREATE: usize = 222;
    pub(super) const TIMER_SETTIME: usize = 223;
    pub(super) const TIMER_DELETE: usize = 226;
    pub(super) const GETTID: usize = 186;
}
#[cfg(target_arch = "aarch64")]
mod numbers {
    pub(super) const TIMER_CREATE: usize = 107;
    pub(super) const TIMER_SETTIME: usize = 110;
    pub(super) const TIMER_DELETE: usize = 111;
    pub(super) const GETTID: usize = 178;
}

const CLOCK_THREAD_CPUTIME_ID: usize = 3;
const SIGEV_THREAD_ID: i32 = 4;
const SA_SIGINFO: core::ffi::c_int = 0x4;
const SA_RESTART: core::ffi::c_int = 0x1000_0000;

/// A kernel timer's id.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TimerId(pub i32);

/// `gettid`: the calling thread's id.
/// replaces libc::syscall(libc::SYS_gettid) (as blaze_sys::linux::sample::gettid(); returns i32, cannot fail)
/// replaces libc::SYS_gettid
#[blaze::noalloc]
#[blaze::nopanic]
#[blaze::nonblocking]
pub fn gettid() -> i32 {
    // SAFETY: `gettid` takes nothing, cannot fail, and reads `current->pid` without blocking.
    let word = unsafe { raw::syscall0_nonblocking(numbers::GETTID) };
    // The kernel returns a pid_t in the low 32 bits of the syscall register.
    let [a, b, c, d, ..] = word.to_le_bytes();
    i32::from_le_bytes([a, b, c, d])
}

/// The handler a sampling signal runs: the signal, its `siginfo_t`, its `ucontext_t`.
pub type Handler = extern "C" fn(signal: i32, info: *mut c_void, context: *mut c_void);

/// The kernel's `struct sigevent` (64 bytes) for `SIGEV_THREAD_ID`.
#[repr(C)]
struct SigEvent {
    value: usize,
    signo: i32,
    notify: i32,
    tid: i32,
    pad: [i32; 11],
}

const _: () = {
    assert!(size_of::<SigEvent>() == 64);
    assert!(core::mem::offset_of!(SigEvent, tid) == 16);
    assert!(size_of::<ItimerSpec>() == 32);
    assert!(core::mem::offset_of!(ItimerSpec, value) == 16);
};

/// A CPU-time timer of the calling thread that, on each expiry, sends `signal` to thread `tid`
/// (the calling thread's [`gettid`]) with `value` in its `si_value`. Not armed: see
/// [`timer_settime`].
#[blaze::noalloc]
#[blaze::nopanic]
pub fn timer_create_thread_cpu(signal: u32, tid: i32, value: usize) -> Result<TimerId, Errno> {
    let signo = i32::from_ne_bytes(signal.to_ne_bytes());
    if signo < 0 {
        return Err(Errno::Inval);
    }
    let event = SigEvent { value, signo, notify: SIGEV_THREAD_ID, tid, pad: [0; 11] };
    let mut id: i32 = 0;
    // SAFETY: `event` is a live `sigevent` the kernel reads; `id` a live `timer_t` it writes.
    raw::check(unsafe {
        raw::syscall3(numbers::TIMER_CREATE, CLOCK_THREAD_CPUTIME_ID, core::ptr::addr_of!(event).expose_provenance(), core::ptr::addr_of_mut!(id).expose_provenance())
    })?;
    Ok(TimerId(id))
}

/// The kernel's `struct itimerspec`.
#[repr(C)]
struct ItimerSpec {
    interval: Timespec,
    value: Timespec,
}

/// `timer_settime(id, 0, every, every)`: expires after `every` of the thread's CPU time and
/// every `every` after; `Timespec::ZERO` disarms it. Async-signal-safe (one system call): the
/// handler may call it to lengthen the period.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn timer_settime(id: TimerId, every: Timespec) -> Result<(), Errno> {
    let spec = ItimerSpec { interval: every, value: every };
    // SAFETY: `spec` is a live `itimerspec` the kernel reads; no old value is asked for.
    raw::check(unsafe { raw::syscall4(numbers::TIMER_SETTIME, raw::signed(id.0), 0, core::ptr::addr_of!(spec).expose_provenance(), 0) }).map(|_| ())
}

/// `timer_delete(id)`.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn timer_delete(id: TimerId) -> Result<(), Errno> {
    // SAFETY: `timer_delete` reads nothing of this process's memory.
    raw::check(unsafe { raw::syscall1(numbers::TIMER_DELETE, raw::signed(id.0)) }).map(|_| ())
}

/// The `si_value` of a timer's `siginfo_t` (offset 24: `si_signo`, `si_errno`, `si_code`, a
/// pad, then `_timer`'s `_tid`, `_overrun`, `_sigval`).
///
/// # Safety
///
/// `info` is the `siginfo_t` the kernel handed a `SA_SIGINFO` handler, for a timer's signal.
#[blaze::noalloc]
#[blaze::nopanic]
// SAFETY: only called after the handler checked SI_TIMER on the live siginfo.
unsafe fn siginfo_value(info: *const c_void) -> usize {
    // SAFETY: the caller's: `info` is a live, aligned `siginfo_t` of 128 bytes.
    unsafe { info.cast::<u8>().add(24).cast::<usize>().read() }
}

/// The registers a sample reads of the interrupted thread.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Interrupted {
    pub pc: u64,
    /// The frame pointer: x29 on aarch64, `rbp` on x86-64.
    pub fp: u64,
    pub sp: u64,
}

/// The interrupted thread's program counter, frame pointer and stack pointer, from its
/// `ucontext_t`.
///
/// aarch64: `uc_mcontext` at 176 (after `uc_flags`, `uc_link`, `uc_stack`, `uc_sigmask` and
/// its pad to 1024 bits, aligned 16): `fault_address`, then `regs[31]` from 184 (x29 at 416),
/// `sp` at 432, `pc` at 440. x86-64: `uc_mcontext.gregs` at 40: `rbp` (10) at 120, `rsp` (15)
/// at 160, `rip` (16) at 168.
///
/// # Safety
///
/// `context` is the `ucontext_t` the kernel handed a `SA_SIGINFO` handler.
#[blaze::noalloc]
#[blaze::nopanic]
// SAFETY: the SA_SIGINFO handler supplies its kernel-built context before returning.
unsafe fn interrupted(context: *const c_void) -> Interrupted {
    #[cfg(target_arch = "aarch64")]
    let (pc_at, fp_at, sp_at) = (440usize, 416usize, 432usize);
    #[cfg(target_arch = "x86_64")]
    let (pc_at, fp_at, sp_at) = (168usize, 120usize, 160usize);
    let base = context.cast::<u8>();
    // SAFETY: the caller's: a live kernel `ucontext_t`, 8-aligned at these offsets.
    unsafe {
        Interrupted {
            pc: base.add(pc_at).cast::<u64>().read(),
            fp: base.add(fp_at).cast::<u64>().read(),
            sp: base.add(sp_at).cast::<u64>().read(),
        }
    }
}

/// Whether the interrupted code ran on an alternate signal stack: `uc_stack.ss_flags` (offset
/// 24 on both: `uc_flags` 8, `uc_link` 8, then `stack_t`'s `ss_sp` 8 and `ss_flags`) has
/// `SS_ONSTACK` (1).
///
/// # Safety
///
/// As [`interrupted`].
#[blaze::noalloc]
#[blaze::nopanic]
// SAFETY: the handler lends its live ucontext, including the saved stack_t.
unsafe fn on_alternate_stack(context: *const c_void) -> bool {
    // SAFETY: the caller's: a live kernel `ucontext_t`; `ss_flags` is an aligned `int`.
    let flags = unsafe { context.cast::<u8>().add(24).cast::<i32>().read() };
    flags & 1 != 0
}

// ---- The safe interface bstd's Linux driver calls -------------------------------------------
//
// [`install`] once; [`enter`] on each worker's thread as it starts (records its tid and stack,
// registers its `&'static Slot`, arms its timer); [`stop`] for each slot before the fold reads
// it ([`Slot::close`] after). si_value packs a generation and registry index. Never
// dereference signal data, even for SI_TIMER.

/// The slots one process may register: one per worker, more than any machine's cores.
pub const SLOTS: usize = 1024;

// Kernel timer IDs can be recycled. Never reuse a token, even after a failed arm.
static NEXT_TOKEN: AtomicUsize = AtomicUsize::new(0);

/// `si_code` of a POSIX timer's signal.
const SI_TIMER: i32 = -2;

/// Null → reserved → a static slot → null. Only a committed pointer is readable
/// by the signal handler. Address 1 is deliberately misaligned for Slot.
#[inline]
#[blaze::noalloc]
#[blaze::nopanic]
fn reserved_slot() -> *mut Slot {
    // Stage-0 lowers without_provenance_mut only at runtime.
    core::ptr::without_provenance_mut(1)
}

static REGISTERED: [AtomicPtr<Slot>; SLOTS] = [const { AtomicPtr::new(core::ptr::null_mut()) }; SLOTS];

// Linux kernel timer IDs are nonnegative. Serialize registration and teardown without
// exposing a timer to deletion while it is being armed.
const IDLE: i32 = -1;
const BUSY: i32 = -2;

static INSTALLED: AtomicBool = AtomicBool::new(false);

/// What the safe interface refused.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SampleError {
    /// A system call failed: which, and its errno.
    Call { call: &'static str, errno: Errno },
    /// The slot was entered already.
    Entered,
    /// [`SLOTS`] slots are registered.
    Full,
    /// No readable mapping of `/proc/self/maps` holds the calling thread's stack.
    NoStack,
    /// [`enter`] before [`install`].
    NotInstalled,
}

/// The handler on `SIGPROF`, process-wide. A second call does nothing. `SIGPROF` is the
/// sampler's from then on: nothing else in blaze installs or sends it.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn install() -> Result<(), SampleError> {
    if INSTALLED.load(Ordering::Acquire) {
        return Ok(());
    }
    let handler: Handler = on_tick;
    let action = super::signal::SigAction {
        sa_sigaction: (handler as *const ()).expose_provenance(),
        sa_flags: SA_SIGINFO | SA_RESTART,
        ..super::signal::SigAction::DEFAULT
    };
    // SAFETY: on_tick has the three-argument SA_SIGINFO ABI and lives for the
    // process. It uses only atomics, the slot's nonwaiting writer and raw
    // gettid/getpid/process_vm_readv calls that leave libc errno untouched.
    if let Err(errno) = unsafe { super::signal::set_action(SIGPROF, &action) } {
        return Err(SampleError::Call { call: "rt_sigaction", errno });
    }
    INSTALLED.store(true, Ordering::Release);
    Ok(())
}

/// The calling thread enters `slot` and its CPU-time timer is armed at `every`: its tid, its
/// stack (the readable mapping of `/proc/self/maps` that holds a local of this function: the
/// kernel gives no thread's stack range without libc; for a pthread it is the stack above its
/// guard page, with the thread's TLS at its top, all mapped while the thread lives), and its
/// slot's index. `every` of [`Timespec::ZERO`] records the thread and arms nothing.
#[blaze::noalloc]
pub fn enter(slot: &'static Slot, every: Timespec) -> Result<(), SampleError> {
    if !INSTALLED.load(Ordering::Acquire) {
        return Err(SampleError::NotInstalled);
    }
    let here = core::hint::black_box(0u8);
    let local = raw::wide(core::ptr::addr_of!(here).addr());
    let Some((low, high)) = mapping_of(local)? else {
        return Err(SampleError::NoStack);
    };
    register(&REGISTERED, slot, gettid(), (low, high), every, timer_create_thread_cpu, timer_settime, timer_delete)
}

#[blaze::noalloc]
fn register<
    #[blaze::noalloc] C: FnOnce(u32, i32, usize) -> Result<TimerId, Errno>,
    #[blaze::noalloc] A: FnOnce(TimerId, Timespec) -> Result<(), Errno>,
    #[blaze::noalloc] D: FnOnce(TimerId) -> Result<(), Errno>,
>(
    registry: &[AtomicPtr<Slot>],
    slot: &'static Slot,
    tid: i32,
    (low, high): (u64, u64),
    every: Timespec,
    create: C,
    arm: A,
    delete: D,
) -> Result<(), SampleError> {
    let thread = u32::try_from(tid).map_err(raw::overflow)
        .map_err(|errno| SampleError::Call { call: "gettid", errno })?;
    if slot.timer.compare_exchange(IDLE, BUSY, Ordering::AcqRel, Ordering::Acquire).is_err() {
        return Err(SampleError::Entered);
    }
    // record_stack is irreversible. Defer it until all fallible timer work has succeeded.
    if slot.entered() || every == Timespec::ZERO {
        let recorded = every == Timespec::ZERO && slot.record_stack(thread, low, high);
        slot.timer.store(IDLE, Ordering::Release);
        return if recorded { Ok(()) } else { Err(SampleError::Entered) };
    }
    for (index, cell) in registry.iter().enumerate() {
        if cell.compare_exchange(core::ptr::null_mut(), reserved_slot(), Ordering::AcqRel, Ordering::Acquire).is_err() {
            continue;
        }
        // Only uniqueness is required here. The cell's release store publishes the slot.
        let mut base = NEXT_TOKEN.load(Ordering::Relaxed);
        loop {
            let Some(next) = base.checked_add(SLOTS) else {
                cell.store(core::ptr::null_mut(), Ordering::Release);
                slot.timer.store(IDLE, Ordering::Release);
                return Err(SampleError::Full);
            };
            match NEXT_TOKEN.compare_exchange_weak(base, next, Ordering::Relaxed, Ordering::Relaxed) {
                Ok(_) => break,
                Err(actual) => base = actual,
            }
        }
        let token = base | index;
        let timer = match create(SIGPROF, tid, token) {
            Ok(timer) => timer,
            Err(errno) => {
                cell.store(core::ptr::null_mut(), Ordering::Release);
                slot.timer.store(IDLE, Ordering::Release);
                return Err(SampleError::Call { call: "timer_create", errno });
            }
        };
        let failure = match arm(timer, every) {
            Err(errno) => SampleError::Call { call: "timer_settime", errno },
            Ok(()) => {
                if slot.record_stack(thread, low, high) {
                    slot.timer_token.store(raw::wide(token), Ordering::Relaxed);
                    cell.store(core::ptr::from_ref(slot).cast_mut(), Ordering::Release);
                    slot.timer.store(timer.0, Ordering::Release);
                    return Ok(());
                }
                SampleError::Entered
            }
        };
        cell.store(core::ptr::null_mut(), Ordering::Release);
        return match delete(timer) {
            Ok(()) => {
                slot.timer.store(IDLE, Ordering::Release);
                Err(failure)
            }
            Err(errno) => {
                // Keep the only handle for a subsequent stop, even after a failed arm.
                slot.timer.store(timer.0, Ordering::Release);
                Err(SampleError::Call { call: "timer_delete during registration rollback", errno })
            }
        };
    }
    slot.timer.store(IDLE, Ordering::Release);
    Err(SampleError::Full)
}

/// The slot's timer deleted: no tick is sent for it from now on (one in flight may still run;
/// [`Slot::close`] waits it out).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn stop(slot: &Slot) -> Result<(), SampleError> {
    unregister(&REGISTERED, slot, timer_delete)
}

#[blaze::noalloc]
#[blaze::nopanic]
fn unregister<#[blaze::noalloc] #[blaze::nopanic] D: FnOnce(TimerId) -> Result<(), Errno>>(
    registry: &[AtomicPtr<Slot>],
    slot: &Slot,
    delete: D,
) -> Result<(), SampleError> {
    let timer = slot.timer.load(Ordering::Acquire);
    if timer == IDLE {
        return Ok(());
    }
    if timer == BUSY || slot.timer.compare_exchange(timer, BUSY, Ordering::AcqRel, Ordering::Acquire).is_err() {
        return Err(SampleError::Call { call: "sampler stop", errno: Errno::Busy });
    }
    if let Err(errno) = delete(TimerId(timer)) {
        slot.timer.store(timer, Ordering::Release);
        return Err(SampleError::Call { call: "timer_delete", errno });
    }
    let me = core::ptr::from_ref(slot).cast_mut();
    for cell in registry {
        if cell.load(Ordering::Acquire) == me {
            // Only this owner can remove the slot while its timer is BUSY.
            cell.store(core::ptr::null_mut(), Ordering::Release);
            break;
        }
    }
    slot.timer.store(IDLE, Ordering::Release);
    Ok(())
}

/// The readable mapping of `/proc/self/maps` that holds `address`, as `(start, end)`: read
/// through a 4 KiB buffer, one line's fields parsed as they stream past.
#[blaze::noalloc]
fn mapping_of(address: u64) -> Result<Option<(u64, u64)>, SampleError> {
    let flags = super::OpenFlags::READ | super::OpenFlags::CLOSE_ON_EXEC;
    let path = Path::new(const { crate::cstr_from_nul(b"/proc/self/maps\0") });
    let file = super::retry_intr(|| super::openat(super::CWD, path, flags, 0))
        .map_err(|errno| SampleError::Call { call: "openat /proc/self/maps", errno })?;
    let mut buf = [0u8; 4096];
    // Phase 0: the start's hex; 1: the end's; 2: the first permission; 3: the rest of the line.
    let (mut start, mut end, mut phase, mut readable) = (0u64, 0u64, 0u8, false);
    let mut has_digit = false;
    let invalid = SampleError::Call { call: "parse /proc/self/maps", errno: Errno::Inval };
    loop {
        let n = super::retry_intr(|| super::read(file.fd(), &mut buf))
            .map_err(|errno| SampleError::Call { call: "read /proc/self/maps", errno })?;
        if n == 0 {
            if phase != 0 || has_digit {
                return Err(invalid);
            }
            return Ok(None);
        }
        let bytes = buf.get(..n).ok_or(SampleError::Call { call: "read /proc/self/maps", errno: Errno::Overflow })?;
        for &byte in bytes {
            match (phase, byte) {
                (3, b'\n') => {
                    if readable && start <= address && address < end {
                        return Ok(Some((start, end)));
                    }
                    (start, end, phase, readable) = (0, 0, 0, false);
                    has_digit = false;
                }
                (_, b'\n') => return Err(invalid),
                (0, b'-') if has_digit => {
                    phase = 1;
                    has_digit = false;
                }
                (1, b' ') if has_digit && start < end => phase = 2,
                (0 | 1, _) => {
                    let digit = hex(byte).ok_or(invalid)?;
                    let field = if phase == 0 { &mut start } else { &mut end };
                    *field = field.checked_mul(16).ok_or(SampleError::Call {
                        call: "parse /proc/self/maps",
                        errno: Errno::Overflow,
                    })? | digit;
                    has_digit = true;
                }
                (2, _) => {
                    readable = byte == b'r';
                    phase = 3;
                }
                _ => {}
            }
        }
    }
}

fn hex(byte: u8) -> Option<u64> {
    match byte {
        b'0'..=b'9' => Some(u64::from(byte - b'0')),
        b'a'..=b'f' => Some(u64::from(byte - b'a' + 10)),
        _ => None,
    }
}

/// The handler: on the worker the timer belongs to, at an instant it was running.
extern "C" fn on_tick(signal: i32, info: *mut c_void, context: *mut c_void) {
    if u32::try_from(signal) != Ok(SIGPROF) {
        return;
    }
    // SAFETY: a `SA_SIGINFO` handler's `info` is the kernel's live `siginfo_t`; `si_code` is
    // the `int` at offset 8.
    let code = unsafe { info.cast::<u8>().add(8).cast::<i32>().read() };
    if code != SI_TIMER {
        return;
    }
    // SAFETY: as above, for a timer's signal (`si_code` checked).
    let token = unsafe { siginfo_value(info) };
    let index = token % SLOTS;
    let Some(cell) = REGISTERED.get(index) else {
        return;
    };
    let registered = cell.load(Ordering::Acquire);
    if registered.is_null() || registered == reserved_slot() {
        return;
    }
    // SAFETY: the acquire load saw a released pointer derived from a static
    // shared Slot. Removal cannot free it, though its stack mapping can expire.
    let slot: &'static Slot = unsafe { &*registered };
    // SAFETY: SI_TIMER's _tid (kernel timer ID) is at offset 16 on both targets.
    let timer = unsafe { info.cast::<u8>().add(16).cast::<i32>().read() };
    if timer < 0 || slot.timer.load(Ordering::Acquire) != timer || slot.timer_token.load(Ordering::Relaxed) != raw::wide(token) {
        return;
    }
    let Ok(me) = u32::try_from(gettid()) else { return };
    // SAFETY: the kernel's `ucontext_t` for this delivery.
    let at = unsafe { interrupted(context) };
    // SAFETY: the same live kernel context includes the saved alternate stack flags.
    let alternate = unsafe { on_alternate_stack(context) };
    let (low, top) = slot.stack();
    slot.write(|ring, marks| {
        if marks.thread != me {
            // A signal for another slot's thread (only a forged one): nothing of this stack
            // is that slot's.
            return;
        }
        let tick = ring.seen();
        // Off the recorded stack, report the PC alone. Bound kernel copies
        // to the interrupted thread's live frames.
        let fp = if alternate || at.sp < low || at.sp >= top { 0 } else { at.fp };
        let regs = Regs { pc: at.pc, fp, sp: at.sp };
        let stack = Stack { low: at.sp, high: top };
        let read = |addr| crate::backtrace::read_frame(stack, addr);
        take_records(ring, marks.parked, regs, top, marks.span, tick, read, SamplePlant::None);
    });
}

#[cfg(test)]
mod tests {
    use super::{
        AtomicPtr, Errno, Ordering, SampleError, Slot, TimerId, Timespec, register, reserved_slot,
        unregister,
    };

    const PERIOD: Timespec = Timespec { sec: 0, nsec: 1 };

    #[test]
    fn registration_failures_leave_the_same_slot_and_index_reusable() {
        static SLOT: Slot = Slot::new();
        let registry = [AtomicPtr::new(core::ptr::null_mut())];
        let mut deleted = None;
        let mut reserved = false;
        let create = |_, _, _| Ok(TimerId(7));
        let arm = |_, _| Ok(());
        let delete = |id| {
            deleted = Some(id);
            Ok(())
        };
        assert_eq!(
            register(&registry, &SLOT, 1, (8, 16), PERIOD, |_, _, _| Err(Errno::Again), arm, delete),
            Err(SampleError::Call { call: "timer_create", errno: Errno::Again })
        );
        assert_eq!(deleted, None);
        assert!(!SLOT.entered());
        assert!(registry[0].load(Ordering::Acquire).is_null());
        let fail_arm = |_, _| {
            reserved = registry[0].load(Ordering::Acquire) == reserved_slot() && !SLOT.entered();
            Err(Errno::Inval)
        };
        assert_eq!(
            register(&registry, &SLOT, 2, (16, 32), PERIOD, create, fail_arm, |id| {
                deleted = Some(id);
                Ok(())
            }),
            Err(SampleError::Call { call: "timer_settime", errno: Errno::Inval })
        );
        assert!(reserved);
        assert_eq!(deleted, Some(TimerId(7)));
        assert!(!SLOT.entered());
        assert!(registry[0].load(Ordering::Acquire).is_null());
        let delete = |_| Ok(());
        assert_eq!(register(&registry, &SLOT, 3, (32, 64), PERIOD, create, arm, delete), Ok(()));
        assert_eq!(SLOT.marks().thread, 3);
        assert_eq!(SLOT.stack(), (32, 64));
        assert_eq!(registry[0].load(Ordering::Acquire), core::ptr::from_ref(&SLOT).cast_mut());
        assert_eq!(unregister(&registry, &SLOT, |_| Err(Errno::Perm)), Err(SampleError::Call { call: "timer_delete", errno: Errno::Perm }));
        assert_eq!(SLOT.timer.load(Ordering::Acquire), 7);
        assert_eq!(unregister(&registry, &SLOT, delete), Ok(()));
        assert!(registry[0].load(Ordering::Acquire).is_null());
        assert_eq!(register(&registry, &SLOT, 4, (64, 128), PERIOD, create, arm, delete), Err(SampleError::Entered));
    }

    #[test]
    fn full_registry_and_failed_rollback_do_not_lose_ownership() {
        static SLOT: Slot = Slot::new();
        let registry = [AtomicPtr::new(reserved_slot())];
        let create = |_, _, _| Ok(TimerId(0));
        let arm = |_, _| Err(Errno::Inval);
        let delete = |_| Err(Errno::Perm);
        assert_eq!(register(&registry, &SLOT, 1, (8, 16), PERIOD, create, arm, delete), Err(SampleError::Full));
        assert!(!SLOT.entered());
        registry[0].store(core::ptr::null_mut(), Ordering::Release);
        assert_eq!(
            register(&registry, &SLOT, 1, (8, 16), PERIOD, create, arm, delete),
            Err(SampleError::Call { call: "timer_delete during registration rollback", errno: Errno::Perm })
        );
        assert!(registry[0].load(Ordering::Acquire).is_null());
        assert!(!SLOT.entered());
        assert_eq!(SLOT.timer.load(Ordering::Acquire), 0);
        assert_eq!(unregister(&registry, &SLOT, |_| Ok(())), Ok(()));
        assert_eq!(register(&registry, &SLOT, 1, (8, 16), Timespec::ZERO, create, arm, delete), Ok(()));
        assert!(SLOT.entered());
        assert!(registry[0].load(Ordering::Acquire).is_null());
    }
}
