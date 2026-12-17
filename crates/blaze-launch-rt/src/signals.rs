//! The launcher's fault handler, installed before the program's first instruction and chained
//! to the program's own (THREADS.md D4), and the one table of symbols the launcher defines for
//! a placed program (D5).
//!
//! Why the program's `sigaction` and `signal` are the launcher's: the pinned library's std
//! installs its SIGSEGV/SIGBUS handler only `if action.sa_sigaction == SIG_DFL` (LIB
//! std/src/sys/pal/unix/stack_overflow/handler_signal.rs, `init`, lines 117-145), and only then
//! sets `NEED_ALTSTACK`, so each thread it spawns gets an alternate stack. A placed program
//! shares the process with the launcher, whose own std already installed one, so the program's
//! std would see a handler, install nothing, and never print "thread '<name>' has overflowed its
//! stack". Here [`own`] binds the program's `sigaction` and `signal` to [`sigaction`] and
//! [`signal`]: for the owned signals (SIGSEGV, SIGBUS) they record the program's action in a
//! seqlocked row (`row.rs`) and report the program's last recorded one (SIG_DFL at first), so
//! the program's std "installs" exactly as in a linked build; every other signal goes to libc.
//!
//! [`install`] puts ONE handler, [`on_fault`], on both signals (SA_SIGINFO | SA_ONSTACK), after
//! capturing what was there (the launcher's std's) as `previous`. A fault:
//!
//! 1. at an address in the retired table goes to [`crate::fault::fault`], which reports and
//!    stops; at another address of the launcher's code area, the handler stops with its own
//!    one-line report (no program code lives there, so it is a blaze bug either way);
//! 2. else runs the program's recorded action: SA_SIGINFO -> `sa_sigaction(sig, info, ctx)`, a
//!    plain handler -> `handler(sig)` (each with the action's mask blocked around the call, as
//!    the kernel would), SIG_IGN -> return for a signal a process sent, the default for a fault
//!    (a synchronous fault cannot be ignored: returning would fault again forever);
//! 3. SIG_DFL: on a launcher thread ([`launcher_thread`]) the captured `previous` runs the same
//!    way; on a program thread SIG_DFL is put back with libc and the handler returns, so the
//!    fault repeats under the default and the OS reports the crash.
//!
//! Everything [`on_fault`] does is async-signal-safe: atomic loads, `pthread_self`,
//! `pthread_sigmask`, libc `sigaction`, `raise`, `write` and `_exit`; no lock, no allocation, no
//! `core::fmt`. A row read or write that does not settle in [`TRIES`] attempts writes one line
//! naming the signal and ends the process with status 70 (rule 18).

use core::ffi::{c_int, c_void};
use core::ops::Range;
use core::ptr;
use core::sync::atomic::{AtomicBool, AtomicPtr, AtomicUsize, Ordering};

use blaze_sys::posix::{io, signal as os};
use blaze_sys::posix::types::sighandler_t;
use blaze_sys::{Errno, Fd};

use crate::retired::Table;
use crate::sys::{self, SysError};

mod row;

#[cfg(all(test, blaze_check))]
mod row_model;

#[cfg(all(test, not(blaze_check)))]
#[path = "signals_tests.rs"]
mod tests;

use row::{Busy, Plant, Row, Value};

// The program calls the C library's ABI. macOS uses that same layout in blaze-sys;
// glibc's action and 1024-bit set are larger than the Linux kernel's forms.
#[cfg(target_os = "macos")]
pub type ProgramAction = os::sigaction;
#[cfg(target_os = "linux")]
pub type ProgramAction = crate::libc_interpose::LibcSigaction;
#[cfg(target_os = "macos")]
type ProgramMask = os::sigset_t;
#[cfg(target_os = "linux")]
type ProgramMask = crate::libc_interpose::LibcSigset;

/// Which placement path asks [`own`]: the launcher binary (`blaze-launcher`, where the program's
/// threads must be announced to the core), or the ladder's in-process shortcut (every function
/// bound before the entry runs, so no core needs to hear a thread's birth).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Path {
    Launcher,
    InProcess,
}

/// The symbols a placed program may name that the launcher itself defines, since no library
/// does (or since the launcher must stand between the program and the library's).
pub fn own(name: &str, path: Path) -> Option<u64> {
    match name {
        "__dso_handle" => Some(crate::wide((&raw const crate::native_lib::GUEST_DSO_HANDLE).expose_provenance())),
        // The program's threads are started through the launcher, which tells the core of
        // each before it runs (`threads`). In process nothing listens, so libc's is bound.
        "pthread_create" => match path {
            Path::Launcher => {
                let entry: unsafe extern "C" fn(_, _, _, _) -> c_int = crate::threads::create;
                // SAFETY: entry is typed as a thin C function pointer.
                Some(unsafe { crate::fn_address(entry) })
            }
            Path::InProcess => None,
        },
        // The images of the process, with the launcher's code as one more: where the
        // program's backtraces find the names of its own functions (`symbols`).
        #[cfg(target_os = "linux")]
        "dl_iterate_phdr" => {
            let entry: unsafe extern "C" fn(_, _) -> c_int = crate::symbols::iterate;
            // SAFETY: entry is typed as a thin C function pointer.
            Some(unsafe { crate::fn_address(entry) })
        }
        // The program's view of its SIGSEGV/SIGBUS actions (this module's doc).
        "sigaction" => {
            let entry: unsafe extern "C" fn(_, _, _) -> c_int = sigaction;
            // SAFETY: entry is typed as a thin C function pointer.
            Some(unsafe { crate::fn_address(entry) })
        }
        "signal" => {
            let entry: unsafe extern "C" fn(_, _) -> sighandler_t = signal;
            // SAFETY: entry is typed as a thin C function pointer.
            Some(unsafe { crate::fn_address(entry) })
        }
        // Dedicated runtime OSR poll page (starts PROT_READ, flipped to PROT_NONE when armed).
        "blaze_poll_page" => Some(crate::poll::poll_page_addr()),
        _ => None,
    }
}

/// The signals the launcher owns, in row order.
const OWNED: [c_int; 2] = [os::SIGSEGV, os::SIGBUS];

/// Attempts a row read or write makes before the process stops (rule 18).
pub const TRIES: u32 = 1 << 20;

/// Only the kernel mask is initialized by Linux sigset operations. The rest of
/// glibc's 128-byte storage must never become atomic words.
const MASK_WORDS: usize = core::mem::size_of::<os::sigset_t>().div_ceil(8);

/// Most launcher threads [`launcher_thread`] marks.
const LAUNCHER_THREADS: usize = 8;

/// The program's recorded action per owned signal (SIG_DFL until it records one).
static PROGRAM: [Row<MASK_WORDS>; 2] = [const { Row::new() }; 2];
/// The action that was installed before [`install`] put [`on_fault`] there: the launcher's.
static PREVIOUS: [Row<MASK_WORDS>; 2] = [const { Row::new() }; 2];
/// Whether [`install`] ran: a second call would capture [`on_fault`] itself as `previous`.
static INSTALLED: AtomicBool = AtomicBool::new(false);
/// The retired table given to [`install`], as an untyped pointer, and the monomorphic reader
/// of it ([`retired_at`] for the table's `N`). Both are stored before the handler is installed.
static TABLE: AtomicPtr<()> = AtomicPtr::new(ptr::null_mut());
static RETIRED_AT: AtomicPtr<()> = AtomicPtr::new(ptr::null_mut());
/// The launcher's code area, `start..end`.
static AREA_START: AtomicUsize = AtomicUsize::new(0);
static AREA_END: AtomicUsize = AtomicUsize::new(0);
/// The `pthread_t` of each launcher thread, 0 for an empty row.
static LAUNCHER: [AtomicUsize; LAUNCHER_THREADS] = [const { AtomicUsize::new(0) }; LAUNCHER_THREADS];

/// The row of `sig`, if the launcher owns it.
fn slot(sig: c_int) -> Option<(&'static Row<MASK_WORDS>, &'static Row<MASK_WORDS>)> {
    OWNED.iter().zip(PROGRAM.iter().zip(&PREVIOUS))
        .find_map(|(&owned, rows)| (owned == sig).then_some(rows))
}

/// Installs [`on_fault`] for SIGSEGV and SIGBUS, chained to whatever was there before, with
/// `table` as the retired table and `area` as the launcher's code area, and gives the calling
/// thread an alternate signal stack if it has none.
///
/// # Safety
///
/// Called once, before any program code runs and before any other thread of the launcher
/// installs a SIGSEGV or SIGBUS action. Chained actions must remain callable
/// with their recorded ABI for the lifetime of the launcher.
// SAFETY: installation is serialized with changes to the captured handlers by the caller.
pub unsafe fn install<const N: usize>(table: &'static Table<N>, area: Range<usize>) -> Result<(), SysError> {
    if INSTALLED.swap(true, Ordering::AcqRel) {
        return Err(SysError {
            call: "signals::install a second time (previous would be the launcher's own handler)",
            errno: i32::from(Errno::Already.raw()),
            at: 0,
            len: 0,
        });
    }
    // Publish the reader last so an acquiring call also sees both area bounds.
    TABLE.store(ptr::from_ref(table).cast_mut().cast(), Ordering::Release);
    AREA_START.store(area.start, Ordering::Release);
    AREA_END.store(area.end, Ordering::Release);
    let reader: unsafe fn(usize) = retired_at::<N>;
    // SAFETY: reader is a thin Rust function pointer.
    RETIRED_AT.store(unsafe { crate::fn_raw_ptr(reader) }.cast_mut(), Ordering::Release);
    alternate_stack()?;
    for (&sig, previous) in OWNED.iter().zip(&PREVIOUS) {
        let before = os::get_action(sig)
            .map_err(|error| failed("sigaction (reading the launcher's own SIGSEGV/SIGBUS action)", error))?;
        let mut mask = [0; MASK_WORDS];
        #[cfg(target_os = "linux")]
        { mask[0] = before.sa_mask.0; }
        #[cfg(target_os = "macos")]
        { mask[0] = u64::from(before.sa_mask); }
        let value = Value { handler: before.sa_sigaction, flags: flags_word(before.sa_flags), mask };
        if previous.replace(&value, TRIES, Plant::None).is_err() {
            // Only this call writes `PREVIOUS`, once: a busy row is a second writer.
            return Err(failed("signals::install (the previous-action row was busy)", Errno::Busy));
        }
        let mut ours = os::sigaction::DEFAULT;
        let handler: unsafe extern "C" fn(c_int, *mut os::siginfo_t, *mut c_void) = on_fault;
        // SAFETY: handler is a thin C function pointer.
        ours.sa_sigaction = unsafe { crate::fn_raw_ptr(handler) }.expose_provenance();
        ours.sa_flags = os::SA_SIGINFO | os::SA_ONSTACK;
        // SAFETY: `ours` names `on_fault`, which is async-signal-safe and lives as long as the
        // process (a function of this binary).
        unsafe { os::set_action(sig, &ours) }
            .map_err(|error| failed("sigaction (installing the launcher's fault handler)", error))?;
    }
    Ok(())
}

/// Marks the calling thread as the launcher's own: a fault on it with no program action runs
/// `previous` (the launcher's std handler, which names the launcher's thread) instead of the
/// default. Called first thing by each launcher thread (the control thread).
pub fn launcher_thread() -> Result<(), SysError> {
    let me = launcher_thread_key();
    for row in LAUNCHER.iter() {
        // AcqRel: the claim of an empty row; a handler's Acquire load then sees `me`.
        match row.compare_exchange(0, me, Ordering::AcqRel, Ordering::Acquire) {
            Ok(_) => return Ok(()),
            Err(held) if held == me => return Ok(()),
            Err(_) => {}
        }
    }
    Err(SysError {
        call: "signals::launcher_thread (every launcher-thread row is taken)",
        errno: i32::from(Errno::NoSpc.raw()),
        at: 0,
        len: LAUNCHER_THREADS,
    })
}

/// The program's `sigaction`: for SIGSEGV and SIGBUS the action is recorded in the program's
/// row and the row's previous value reported as `old`; every other signal is libc's.
///
/// # Safety
///
/// As libc's `sigaction`: a non-null `act` supplies the handler, flags and native
/// mask. A non-null `old` must be writable but need not be initialized. Both pointers
/// must be aligned and disjoint. Except for the special signal constants, handlers
/// must be signal-safe C functions matching SA_SIGINFO and stay live through all
/// in-flight deliveries, including those racing replacement. For the two owned
/// signals a SIG_ERR input is also permitted and returns EINVAL.
// SAFETY: the caller supplies the platform action layout and keeps recorded code live.
pub unsafe extern "C" fn sigaction(sig: c_int, act: *const ProgramAction, old: *mut ProgramAction) -> c_int {
    let Some((program, _)) = slot(sig) else {
        #[cfg(target_os = "macos")]
        // SAFETY: macOS uses the same C action layout. Both pointers satisfy the caller's contract.
        return unsafe { os::sigaction(sig, act, old) };
        #[cfg(target_os = "linux")]
        // SAFETY: the caller's pointers satisfy glibc `sigaction`'s contract.
        return unsafe { crate::libc_interpose::sigaction(sig, act, old) };
    };
    let current = if act.is_null() {
        match program.read(TRIES) {
            Ok(current) => current,
            Err(Busy) => stuck(sig),
        }
    } else {
        // SAFETY: the C caller initialized the action's public fields. Do not
        // borrow the whole struct, which can include an unset sa_restorer.
        let value = unsafe { value_of(act) };
        if let Some(flag) = refused_flag(c_int::from_ne_bytes(value.flags.to_ne_bytes())) {
            refuse(sig, flag);
            set_errno(i32::from(Errno::Inval.raw()));
            return -1;
        }
        if value.handler == os::SIG_ERR {
            set_errno(i32::from(Errno::Inval.raw()));
            return -1;
        }
        match record(sig, program, &value) {
            Ok(before) => before,
            Err(Busy) => stuck(sig),
        }
    };
    if !old.is_null() {
        // SAFETY: the caller provides writable, possibly uninitialized storage.
        unsafe { old.write(action_of(&current)) };
    }
    0
}

/// The program's `signal`: for SIGSEGV and SIGBUS the handler is recorded as BSD `signal`
/// records it (SA_RESTART, an empty mask) and the previous handler word is answered; every
/// other signal is libc's.
///
/// # Safety
///
/// As libc's `signal`: `handler` is SIG_DFL, SIG_IGN or a signal-safe C function
/// taking the signal number that stays live through every in-flight delivery.
// SAFETY: the caller owns the handler's ABI and lifetime across concurrent delivery.
pub unsafe extern "C" fn signal(sig: c_int, handler: sighandler_t) -> sighandler_t {
    let Some((program, _)) = slot(sig) else {
        #[cfg(target_os = "macos")]
        // SAFETY: the caller supplies SIG_DFL, SIG_IGN or a live one-argument C handler.
        return unsafe { os::signal(sig, handler) };
        #[cfg(target_os = "linux")]
        // SAFETY: the caller's handler satisfies glibc `signal`'s contract.
        return unsafe { crate::libc_interpose::signal(sig, handler) };
    };
    if handler == os::SIG_ERR {
        set_errno(i32::from(Errno::Inval.raw()));
        return os::SIG_ERR;
    }
    let value = Value { handler, flags: flags_word(os::SA_RESTART), mask: [0; MASK_WORDS] };
    match record(sig, program, &value) {
        Ok(before) => before.handler,
        Err(Busy) => stuck(sig),
    }
}

/// The handler on SIGSEGV and SIGBUS (this module's doc, steps 1 to 3). Async-signal-safe.
///
/// Saves the interrupted code's `errno` and puts it back before returning: [`dispatch`] calls
/// `pthread_sigmask` and `sigaction`, which may set it, and a program handler that resumes the
/// faulting code (a guard-page or write-barrier handler) would otherwise hand that code a
/// changed `errno` (POSIX, signal concepts: a handler that may return saves and restores it).
// SAFETY: only the SA_SIGINFO trampoline may enter with live kernel arguments.
unsafe extern "C" fn on_fault(sig: c_int, info: *mut os::siginfo_t, ctx: *mut c_void) {
    let saved = errno();
    // SAFETY: entered only by the SA_SIGINFO trampoline, with this delivery's live frame.
    unsafe { dispatch(sig, info, ctx) };
    set_errno(saved);
}

/// [`on_fault`]'s body.
// SAFETY: the caller must supply the kernel's live SA_SIGINFO arguments for this thread.
unsafe fn dispatch(sig: c_int, info: *mut os::siginfo_t, ctx: *mut c_void) {
    let Some((program, previous)) = slot(sig) else {
        // Installed for the owned signals only.
        return;
    };
    // SAFETY: the kernel hands an SA_SIGINFO handler a live `siginfo_t`.
    let from_fault = is_fault(unsafe { (*info).si_code });
    if from_fault {
        // SAFETY: this kernel delivery of SIGSEGV or SIGBUS carries a fault address.
        let address = unsafe { (*info).si_addr() }.addr();
        if crate::poll::is_poll_page_addr(address) {
            // SAFETY: this delivery owns the live kernel context until sigreturn.
            unsafe { handle_osr_poll_fault(ctx) };
            return;
        }
        let check = RETIRED_AT.load(Ordering::Acquire);
        if !check.is_null() {
            // SAFETY: `install` stored `retired_at::<N>` for its table's `N` in this word, and
            // nothing else stores it; the pointer is that function's.
            let check = unsafe { core::mem::transmute::<*mut (), unsafe fn(usize)>(check) };
            // SAFETY: acquiring the published reader also observes its matching
            // static table. We are still in the original signal delivery.
            unsafe { check(address) };
        }
        let (start, end) = (AREA_START.load(Ordering::Acquire), AREA_END.load(Ordering::Acquire));
        if start <= address && address < end {
            in_area(sig, address);
        }
    }
    let program = match program.read(TRIES) {
        Ok(program) => program,
        Err(Busy) => stuck(sig),
    };
    if program.handler != os::SIG_DFL {
        // SAFETY: the row read pairs the live handler with its original ABI
        // flags, and both arguments are the kernel's for this delivery.
        unsafe { run(sig, info, ctx, &program, from_fault) };
        return;
    }
    if is_launcher_thread() {
        let previous = match previous.read(TRIES) {
            Ok(previous) => previous,
            Err(Busy) => stuck(sig),
        };
        // SAFETY: install captured this handler with its matching flags and required
        // it to stay live. The kernel frame still belongs exclusively to this delivery.
        unsafe { run(sig, info, ctx, &previous, from_fault) };
        return;
    }
    default(sig, from_fault);
}

/// Async-signal-safe bounded stack view for [`crate::poll::apply`] during an OSR poll fault.
#[cfg(target_arch = "aarch64")]
struct SignalStack {
    new_sp: u64,
    sp: u64,
    fp: u64,
}

#[cfg(target_arch = "aarch64")]
impl SignalStack {
    fn usable(&self, alt: &os::stack_t) -> bool {
        if self.sp == 0
            || self.sp % 16 != 0
            || self.fp < self.sp
            || self.fp % 16 != 0
            || self.fp.checked_add(16).is_none()
        {
            return false;
        }
        if self.new_sp == self.sp {
            return true;
        }
        // Without an alternate stack the signal frame itself lives immediately
        // below sp. Never use any of it for the variant's outgoing arguments.
        self.can_spill(crate::wide(ptr::from_ref(self).addr()), alt)
    }

    fn can_spill(&self, handler: u64, alt: &os::stack_t) -> bool {
        let lo = crate::wide(alt.ss_sp.addr());
        let Some(hi) = lo.checked_add(crate::wide(alt.ss_size)) else { return false };
        // The interrupted stack is live at sp. Stay in its same 4 KiB
        // subpage (minimum AArch64 page size) to exclude a guard below it.
        lo != 0
            && alt.ss_flags & os::SS_DISABLE == 0
            && (lo..hi).contains(&handler)
            && (self.fp.checked_add(16).is_some_and(|end| end <= lo) || hi <= self.new_sp)
            && self.new_sp % 16 == 0
            && self.new_sp < self.sp
            && self.new_sp / 4096 == self.sp / 4096
    }
}

#[cfg(target_arch = "aarch64")]
impl crate::poll::StackMemory for SignalStack {
    fn read(&self, at: u64) -> Option<u64> {
        if at % 8 != 0 || at < self.sp || at.checked_add(8)? > self.fp {
            return None;
        }
        // SAFETY: a matched live poll's registered frame describes initialized
        // saved words and live cells. This whole aligned word lies within that
        // stopped frame, or within the test's initialized private array.
        Some(unsafe { core::ptr::read(ptr::with_exposed_provenance(usize::from_ne_bytes(at.to_ne_bytes()))) })
    }

    fn write(&mut self, at: u64, word: u64) -> Option<()> {
        if at % 8 != 0 || at < self.new_sp || at.checked_add(8)? > self.sp {
            return None;
        }
        // SAFETY: apply runs after usable() established that the outgoing
        // area shares the interrupted SP's writable page and is separate from
        // the handler. The fast poll reserves no live data below SP. The test
        // supplies a private array instead. This aligned word fits wholly inside.
        unsafe { core::ptr::write(ptr::with_exposed_provenance_mut(usize::from_ne_bytes(at.to_ne_bytes())), word) };
        Some(())
    }
}

/// Retrying the same load on a protected page would fault forever.
fn disarm_poll_page_or_stop() {
    disarm_poll_page_with(crate::poll::disarm_poll_page, poll_disarm_failed);
}

fn disarm_poll_page_with<R>(disarm: impl FnOnce() -> Result<(), SysError>, failed: impl FnOnce(SysError) -> R) {
    if let Err(err) = disarm() {
        failed(err);
    }
}

fn poll_disarm_failed(err: SysError) -> ! {
    poll_disarm_line(err).write();
    os::exit_now(134)
}

fn poll_disarm_line(err: SysError) -> Line {
    let mut line = Line::new();
    line.put(b"stopped: failed to disarm blaze_poll_page at ");
    line.hex(err.at);
    line.put(b" len=");
    line.hex(err.len);
    line.put(b" errno=");
    line.hex(usize::from_ne_bytes(i64::from(err.errno).to_ne_bytes()));
    line.put(b"\n");
    line
}

/// Handles a `SIGSEGV`/`SIGBUS` triggered by a fast-tier back-edge load from `blaze_poll_page`.
///
/// Async-signal-safe: zero locks, zero heap allocations, no `core::fmt`. On a matching OSR
/// variant, rewrites the thread's `ucontext_t` registers and stack arguments via
/// [`crate::poll::plan_poll_fault`] + [`crate::poll::apply`] so returning from the signal resumes
/// execution directly inside the compiled `Opt` loop-entry variant; otherwise disarms
/// `blaze_poll_page` back to `PROT_READ` so the load retries cleanly. If disarming fails,
/// reports the failed mapping and stops the process.
///
/// # Safety
///
/// `ctx` must point to the valid, aligned kernel `ucontext_t` for the current
/// synchronous poll-page fault. The caller must have exclusive access to it,
/// its saved machine state and the interrupted frame throughout this call.
#[inline(never)]
pub(crate) unsafe fn handle_osr_poll_fault(ctx: *mut c_void) {
    #[cfg(target_arch = "aarch64")]
    {
        let uc = ctx.cast::<os::ucontext_t>();
        if uc.is_null() || !uc.is_aligned() {
            disarm_poll_page_or_stop();
            return;
        }
        let mut regs = crate::poll::ThreadRegs::default();
        #[cfg(target_os = "macos")]
        let (mc, available) = {
            // SAFETY: the Darwin trampoline initializes these two fields of the
            // aligned context for this delivery. Do not borrow unused fields.
            let (mc, size) = unsafe { ((*uc).uc_mcontext, (*uc).uc_mcsize) };
            if mc.is_null() || !mc.is_aligned() || size < core::mem::size_of::<os::__darwin_mcontext64>() {
                disarm_poll_page_or_stop();
                return;
            }
            // SAFETY: the aligned kernel-saved extent covers both register banks.
            // Only read architectural registers, never __ss.__pad.
            unsafe {
                regs.x[..29].copy_from_slice(&(*mc).__ss.__x);
                regs.x[29] = (*mc).__ss.__fp;
                regs.x[30] = (*mc).__ss.__lr;
                regs.sp = (*mc).__ss.__sp;
                regs.pc = (*mc).__ss.__pc;
                for (dest, v) in regs.d.iter_mut().zip(&(*mc).__ns.__v) {
                    let [a, b, c, d, e, f, g, h, ..] = v.to_le_bytes();
                    *dest = u64::from_le_bytes([a, b, c, d, e, f, g, h]);
                }
            }
            (mc, crate::poll::RegisterSet::Full)
        };
        #[cfg(target_os = "linux")]
        let (mc, available) = {
            // SAFETY: Linux embeds the saved register state in the aligned
            // signal context. Its reserved extension area may be uninitialized.
            let mc = unsafe { &raw mut (*uc).uc_mcontext };
            // SAFETY: these fields are populated on every AArch64 signal delivery.
            unsafe {
                regs.x = (*mc).regs;
                regs.sp = (*mc).sp;
                regs.pc = (*mc).pc;
            }
            // This driver does not transfer Linux's separate FPSIMD context. Keep
            // the fast frame intact if the transition needs any FP register.
            (mc, crate::poll::RegisterSet::GeneralOnly)
        };

        let orig_sp = regs.sp;
        let orig_fp = regs.x[29];
        if let Ok(resume) =
            crate::poll::plan_poll_fault(regs.pc, &mut regs, crate::poll::global_osr_registry(), available)
        {
            let mut stack = SignalStack { new_sp: resume.sp, sp: orig_sp, fp: orig_fp };
            // Darwin's uc_stack can describe the signal frame. Query the
            // installed bounds with sigaltstack(NULL, &alt) before spilling.
            #[cfg(target_os = "macos")]
            let Ok(installed) = os::alt_stack() else {
                disarm_poll_page_or_stop();
                return;
            };
            #[cfg(target_os = "macos")]
            let alt = &installed;
            #[cfg(target_os = "linux")]
            // SAFETY: Linux saves the interrupted stack descriptor in this context.
            let alt = unsafe { &(*uc).uc_stack };
            if stack.usable(alt) && crate::poll::apply(&resume, &mut regs, &mut stack).is_ok() {
                #[cfg(target_os = "macos")]
                {
                    // SAFETY: the same checked Darwin context remains exclusive to
                    // this delivery. Preserve the high lanes and status registers.
                    unsafe {
                        (&mut (*mc).__ss.__x).copy_from_slice(&regs.x[..29]);
                        (*mc).__ss.__fp = regs.x[29];
                        (*mc).__ss.__lr = regs.x[30];
                        (*mc).__ss.__sp = regs.sp;
                        (*mc).__ss.__pc = regs.pc;
                        for (v, d) in (&mut (*mc).__ns.__v).iter_mut().zip(regs.d) {
                            *v = (*v & (!0u128 << 64)) | u128::from(d);
                        }
                    }
                }
                #[cfg(target_os = "linux")]
                {
                    // SAFETY: this delivery still exclusively owns the inline
                    // register image. Leave all extension records untouched.
                    unsafe {
                        (*mc).regs = regs.x;
                        (*mc).sp = regs.sp;
                        (*mc).pc = regs.pc;
                    }
                }
            }
        }
        // Disarm after either outcome. Without a transition the interrupted
        // load must be able to retry with the original registers.
        disarm_poll_page_or_stop();
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        let _ = ctx;
        disarm_poll_page_or_stop();
    }
}

/// Runs a recorded action for one delivery.
///
/// # Safety
///
/// `info` and `ctx` are the kernel's for this delivery; `action.handler`, when neither SIG_DFL
/// nor SIG_IGN, is a handler some `sigaction` or `signal` call was given.
// SAFETY: the caller pairs a live kernel frame with a coherent snapshot of a live C action.
unsafe fn run(sig: c_int, info: *mut os::siginfo_t, ctx: *mut c_void, action: &Value<MASK_WORDS>, from_fault: bool) {
    match action.handler {
        os::SIG_DFL => default(sig, from_fault),
        // A synchronous fault cannot be ignored (the kernel forces the default); a signal a
        // process sent can.
        os::SIG_IGN if from_fault => default(sig, from_fault),
        os::SIG_IGN => {}
        handler => {
            #[cfg(target_os = "linux")]
            let mask = blaze_sys::linux::SigSet(action.mask[0]);
            #[cfg(target_os = "macos")]
            let mask = set_of(&action.mask);
            with_blocked(sig, &mask, || {
                if action.flags & flags_word(os::SA_SIGINFO) != 0 {
                    // SAFETY: the action was recorded with SA_SIGINFO, so its word is a
                    // three-argument handler (the caller's contract).
                    let handler = unsafe {
                        core::mem::transmute::<usize, extern "C" fn(c_int, *mut os::siginfo_t, *mut c_void)>(handler)
                    };
                    handler(sig, info, ctx);
                } else {
                    // SAFETY: recorded without SA_SIGINFO: a one-argument handler.
                    let handler = unsafe { core::mem::transmute::<usize, extern "C" fn(c_int)>(handler) };
                    handler(sig);
                }
            });
        }
    }
}

/// Puts SIG_DFL back for `sig` with libc and lets the default act: a fault repeats when the
/// handler returns; a signal a process sent is raised again (it stays pending while the
/// handler runs, then the default ends the process).
fn default(sig: c_int, from_fault: bool) {
    required(sig, b"restoring default action", os::reset_default(sig));
    if !from_fault {
        required(sig, b"raising default signal", os::raise_signal(sig));
    }
}

/// A failed reset would retry a synchronous fault forever. A failed mask
/// change leaves no safe mask under which to run a guest handler or writer.
fn required<T>(sig: c_int, operation: &[u8], result: Result<T, Errno>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => {
            let mut line = Line::new();
            line.put(b"stopped: ");
            line.put(name(sig));
            line.put(b" failed while ");
            line.put(operation);
            line.put(b" errno=");
            line.hex(usize::from(error.raw()));
            line.put(b"\n");
            line.write();
            os::exit_now(70)
        }
    }
}

/// The retired-table reader for a table of `N` rows.
///
/// # Safety
///
/// Called from [`on_fault`] only, after `install::<N>` stored `TABLE`.
// SAFETY: only the reader published alongside the matching static Table<N> may run.
unsafe fn retired_at<const N: usize>(address: usize) {
    let table = TABLE.load(Ordering::Acquire).cast::<Table<N>>().cast_const();
    // SAFETY: `install` stored a `&'static Table<N>` here before it stored this function.
    if let Some(table) = unsafe { table.as_ref() } {
        // SAFETY: a signal handler's call with a table that lives as long as the process.
        unsafe { crate::fault::fault(table, address) };
    }
}

// pthread_self is a register or TSD read on macOS and glibc, safe in a signal handler
// though POSIX does not list it. Only compare the identity, never dereference it.
fn launcher_thread_key() -> usize {
    #[cfg(target_os = "macos")]
    let key = blaze_sys::posix::thread::pthread_self().addr();
    #[cfg(target_os = "linux")]
    let key = usize::from_ne_bytes(blaze_sys::posix::thread::pthread_self().to_ne_bytes());
    key
}

/// Whether the calling thread is one [`launcher_thread`] marked.
fn is_launcher_thread() -> bool {
    let me = launcher_thread_key();
    LAUNCHER.iter().any(|row| row.load(Ordering::Acquire) == me)
}

/// Whether `code` (`si_code`) is a fault's, not a signal a process sent with `kill`, `raise`
/// or `sigqueue`. Linux: a sent signal's code is at most 0 (`SI_FROMUSER`, include/uapi
/// asm-generic/siginfo.h). macOS: a sent signal's code is `SI_USER` (0x10001) to `SI_MESGQ`
/// (0x10005) (sys/signal.h); a fault's (`SEGV_*`, `BUS_*`) is below.
pub(crate) fn is_fault(code: c_int) -> bool {
    #[cfg(target_os = "linux")]
    {
        code > 0
    }
    #[cfg(target_os = "macos")]
    {
        !(0x10001..=0x10005).contains(&code)
    }
}

/// Any guest signal handler can call sigaction and spin on this thread's
/// own odd sequence. Block all catchable signals until publication.
fn record(sig: c_int, program: &Row<MASK_WORDS>, value: &Value<MASK_WORDS>) -> Result<Value<MASK_WORDS>, Busy> {
    with_blocked(sig, &os::full_set(), || program.replace(value, TRIES, Plant::None))
}

fn with_blocked<T>(sig: c_int, mask: &os::sigset_t, body: impl FnOnce() -> T) -> T {
    let before = required(sig, b"blocking signals", os::set_mask(os::SIG_BLOCK, mask));
    let result = body();
    required(sig, b"restoring signal mask", os::set_mask(os::SIG_SETMASK, &before));
    result
}

/// The flags this module does not carry out, refused by name: SA_RESETHAND (the row would have
/// to be reset from inside the handler) and SA_NODEFER (the handler runs with the signal
/// blocked).
fn refused_flag(flags: c_int) -> Option<&'static [u8]> {
    if flags & os::SA_RESETHAND != 0 {
        Some(b"SA_RESETHAND")
    } else if flags & os::SA_NODEFER != 0 {
        Some(b"SA_NODEFER")
    } else {
        None
    }
}

/// `flags` as the row's word: the same bits.
fn flags_word(flags: c_int) -> u32 {
    u32::from_ne_bytes(flags.to_ne_bytes())
}

/// # Safety
/// `act` points at a C action with handler, flags and native mask initialized.
// SAFETY: the caller guarantees aligned, readable public fields for this platform.
unsafe fn value_of(act: *const ProgramAction) -> Value<MASK_WORDS> {
    let mut mask = [0u64; MASK_WORDS];
    // SAFETY: only read the fields the caller initialized, including exactly
    // the native mask bytes at the start of the C signal set.
    unsafe {
        ptr::copy_nonoverlapping(
            (&raw const (*act).sa_mask).cast::<u8>(),
            mask.as_mut_ptr().cast::<u8>(),
            core::mem::size_of::<os::sigset_t>(),
        );
        Value { handler: (*act).sa_sigaction, flags: flags_word((*act).sa_flags), mask }
    }
}

fn set_of(mask: &[u64; MASK_WORDS]) -> ProgramMask {
    // SAFETY: an all-zero `sigset_t` is a valid value; overwritten below.
    let mut set: ProgramMask = unsafe { core::mem::zeroed() };
    // SAFETY: copies `size_of::<sigset_t>()` bytes, no more than `mask` holds, into the set.
    unsafe {
        ptr::copy_nonoverlapping(
            mask.as_ptr().cast::<u8>(),
            ptr::from_mut(&mut set).cast::<u8>(),
            core::mem::size_of::<os::sigset_t>(),
        )
    };
    set
}

fn action_of(value: &Value<MASK_WORDS>) -> ProgramAction {
    // SAFETY: an all-zero `sigaction` is a valid value of the C struct.
    let mut act: ProgramAction = unsafe { core::mem::zeroed() };
    act.sa_sigaction = value.handler;
    act.sa_flags = c_int::from_ne_bytes(value.flags.to_ne_bytes());
    act.sa_mask = set_of(&value.mask);
    act
}

/// Gives the calling thread an alternate signal stack when it has none:
/// `max(SIGSTKSZ, 64 KiB)` rounded to pages, with an inaccessible guard page below it.
fn alternate_stack() -> Result<(), SysError> {
    let current = os::alt_stack().map_err(|error| failed("sigaltstack (reading the thread's alternate stack)", error))?;
    if current.ss_flags & os::SS_DISABLE == 0 {
        return Ok(());
    }
    let page = sys::page()?;
    let whole = core::cmp::max(os::SIGSTKSZ, 64 << 10)
        .checked_next_multiple_of(page)
        .and_then(|size| size.checked_add(page))
        .ok_or_else(|| failed("alternate stack size including guard", Errno::Inval))?;
    let size = whole - page;
    // SAFETY: a fresh private anonymous mapping; nothing else names its range.
    let base = unsafe {
        io::mmap(None, whole, io::Prot::READ | io::Prot::WRITE, io::MapFlags::PRIVATE | io::MapFlags::ANONYMOUS, None, 0)
    }.map_err(|error| failed("mmap (an alternate signal stack)", error))?;
    let mut stack = os::stack_t::DISABLED;
    stack.ss_sp = base.as_ptr().wrapping_add(page).cast::<c_void>();
    stack.ss_size = size;
    stack.ss_flags = 0;
    // SAFETY: the mapping's first page is the guard below the stack.
    let installed = unsafe { io::mprotect(base, page, io::Prot::NONE) }
        .map_err(|error| failed("mprotect (the alternate stack's guard page)", error))
        .and_then(|()| {
            // SAFETY: the thread keeps the writable pages above the guard for its lifetime.
            unsafe { os::set_alt_stack(&stack) }
                .map_err(|error| failed("sigaltstack (installing the thread's alternate stack)", error))
        });
    finish_alt_stack(installed, || {
        // SAFETY: only reached if the kernel never took ownership of this mapping.
        unsafe { io::munmap(base, whole) }
    })
}

fn finish_alt_stack(installed: Result<(), SysError>, unmap: impl FnOnce() -> Result<(), Errno>) -> Result<(), SysError> {
    if installed.is_err() {
        unmap().map_err(|error| failed("munmap (uninstalled alternate stack)", error))?;
    }
    installed
}

fn failed(call: &'static str, error: Errno) -> SysError {
    SysError { call, errno: i32::from(error.raw()), at: 0, len: 0 }
}

pub(crate) fn errno() -> c_int {
    #[cfg(target_os = "macos")]
    // SAFETY: libSystem's __error has no preconditions and returns this thread's errno.
    let at = unsafe { (io::real().errno)() };
    #[cfg(target_os = "linux")]
    // SAFETY: `__errno_location()` returns the calling thread's live `errno` word.
    let at = unsafe { os::__errno_location() };
    // SAFETY: libc provides an initialized, aligned thread-local int. Observe
    // its value at the signal boundary even across an interrupted libc call.
    unsafe { at.read_volatile() }
}

pub(crate) fn set_errno(value: c_int) {
    #[cfg(target_os = "macos")]
    // SAFETY: libSystem's __error has no preconditions and returns this thread's errno.
    let at = unsafe { (io::real().errno)() };
    #[cfg(target_os = "linux")]
    // SAFETY: `__errno_location()` returns the calling thread's live `errno` word.
    let at = unsafe { os::__errno_location() };
    // SAFETY: libc grants this thread writable aligned storage for the int.
    unsafe { at.write_volatile(value) };
}

fn name(sig: c_int) -> &'static [u8] {
    if sig == os::SIGSEGV { b"SIGSEGV" } else { b"SIGBUS" }
}

/// A line of at most [`LINE_MAX`] bytes, built by copies only (async-signal-safe).
const LINE_MAX: usize = 192;

struct Line {
    bytes: [u8; LINE_MAX],
    at: usize,
}

impl Line {
    fn new() -> Line {
        Line { bytes: [0; LINE_MAX], at: 0 }
    }

    fn put(&mut self, text: &[u8]) {
        for &byte in text {
            if let Some(into) = self.bytes.get_mut(self.at) {
                *into = byte;
                self.at += 1;
            }
        }
    }

    fn hex(&mut self, value: usize) {
        self.put(b"0x");
        let mut started = false;
        for shift in (0..usize::BITS).step_by(4).rev() {
            let digit = (value >> shift) & 0xf;
            if digit != 0 || started || shift == 0 {
                started = true;
                let [nibble, ..] = digit.to_le_bytes();
                self.put(&[blaze_hex::digit(nibble)]);
            }
        }
    }

    /// Writes the line to descriptor 2.
    fn write(&self) {
        // A fault cannot safely retry a short write or report a failed stderr via stderr.
        let _ = io::write(Fd::STDERR, self.bytes.get(..self.at).unwrap_or(&self.bytes));
    }
}

/// A row that never settled: one line naming the signal, then the end (rule 18).
fn stuck(sig: c_int) -> ! {
    let mut line = Line::new();
    line.put(b"stopped: the launcher's ");
    line.put(name(sig));
    line.put(b" action row did not settle in 1048576 tries (signals.rs, rule 18)\n");
    line.write();
    os::exit_now(70)
}

/// A fault in the launcher's code area outside every retired body: no program code lives in
/// the area, so it is a blaze bug; one line, then the end with fault.rs's status.
fn in_area(sig: c_int, address: usize) -> ! {
    let mut line = Line::new();
    line.put(b"stopped: ");
    line.put(name(sig));
    line.put(b" at ");
    line.hex(address);
    line.put(b" in the launcher's code area, outside every retired body; this is a blaze bug\n");
    line.write();
    os::exit_now(134)
}

/// A flag the program asked for that this module does not carry out: one line naming it.
fn refuse(sig: c_int, flag: &[u8]) {
    let mut line = Line::new();
    line.put(b"refused: sigaction(");
    line.put(name(sig));
    line.put(b") with ");
    line.put(flag);
    line.put(b" is not carried out by blaze's launcher (signals.rs, rule 3)\n");
    line.write();
}

#[cfg(test)]
mod poll_disarm_tests {
    use super::{SysError, disarm_poll_page_with, poll_disarm_line};

    const ERROR: SysError = SysError { call: "mprotect", errno: 13, at: 0xabc000, len: 4096 };

    #[test]
    fn successful_disarm_returns_without_failure() {
        disarm_poll_page_with(|| Ok(()), |err| panic!("unexpected disarm failure: {err:?}"));
    }

    #[test]
    fn failed_disarm_forwards_the_original_error() {
        let mut failure = None;
        disarm_poll_page_with(|| Err(ERROR), |err| failure = Some(err));
        assert_eq!(failure, Some(ERROR));
    }

    #[test]
    fn diagnostic_names_the_page_extent_and_errno() {
        let line = poll_disarm_line(ERROR);
        assert_eq!(
            &line.bytes[..line.at],
            b"stopped: failed to disarm blaze_poll_page at 0xabc000 len=0x1000 errno=0xd\n"
        );
    }
}
