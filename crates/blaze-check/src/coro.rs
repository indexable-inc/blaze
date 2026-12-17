//! Stackful coroutines on the calling OS thread: a model's threads. [`Coroutine::resume`] runs
//! one until a coroutine calls [`suspend`] or its job ends. While coroutines run, a coroutine
//! may hand the OS thread straight to another one with a job ([`switch_to`]), so a thread
//! change at a schedule point is one switch; the explorer gets the thread back only at a
//! [`suspend`] (a finding, a new thread to start, the end of the execution) or a job's end.
//!
//! On x86-64 and aarch64 Linux and macOS a switch saves the callee-saved registers on the stack it leaves
//! and loads them from the one it enters, on stacks mapped with
//! a guard page below them. On Windows a coroutine is a fiber. A coroutine runs one job after
//! another on the same stack, so stacks are made once per model and reused by every execution.
//!
//! A job's panic is caught on its own stack and handed to the explorer: an unwind never crosses
//! a switch. A coroutine left suspended in the middle of a job (the explorer stopped at a
//! finding) is leaked whole, stack and all, so nothing its frames point to is freed under them.
//!
//! Every coroutine's [`Shared`] is touched only by the side that runs: the explorer while no
//! coroutine runs, and the running coroutine (its own, and the one it switches to) otherwise.
//! There is one OS thread, so that is one side at a time.

use core::{any::Any, cell::Cell, panic::AssertUnwindSafe, ptr};
use std::{panic, rc::Rc};

use crate::clock::MAX_THREADS;

/// What a coroutine runs.
pub(crate) enum Job {
    /// The model's closure, thread 0 of every execution: one `Rc` per model, so starting an
    /// execution allocates nothing.
    // dyn: the test's closure, made into this once per model.
    Main(Rc<dyn Fn()>),
    /// A spawned thread's body.
    // dyn: any closure the test spawns, boxed once per spawn, as `std::thread::spawn` does.
    Spawned(Box<dyn FnOnce()>),
}

impl Job {
    fn run(self) {
        match self {
            Job::Main(main) => main(),
            Job::Spawned(body) => body(),
        }
    }
}

// dyn: a panic's payload, as `catch_unwind` gives it.
pub(crate) type Panic = Box<dyn Any + Send>;

/// How a coroutine's run ended.
pub(crate) enum Ran {
    /// It called [`suspend`]; [`Coroutine::resume`] goes on from there.
    Suspended,
    /// Its job returned, or panicked with this.
    Finished(Result<(), Panic>),
}

/// What a coroutine and the other sides share. Made by [`Coroutine::new`] with
/// `Box::into_raw`, so its address is fixed for the coroutine's life.
struct Shared {
    job: Option<Job>,
    ended: Option<Result<(), Panic>>,
    ctx: arch::Context,
    /// Its index among the explorer's coroutines: the model thread it runs.
    index: usize,
    /// A job is queued or running. Only after `run_jobs` takes it are its frames live.
    busy: bool,
}

thread_local! {
    /// The coroutine running on this OS thread, if one is.
    static RUNNING: Cell<*mut Shared> = const { Cell::new(ptr::null_mut()) };
    /// The coroutines of the model running on this OS thread, by index, for [`switch_to`].
    static ALL: [Cell<*mut Shared>; MAX_THREADS] =
        const { [const { Cell::new(ptr::null_mut()) }; MAX_THREADS] };
}

#[cfg(test)]
thread_local! {
    /// Off: every thread change goes through the explorer, the reference the direct switches
    /// are tested against.
    pub(crate) static DIRECT: Cell<bool> = const { Cell::new(true) };
}

pub(crate) struct Coroutine {
    /// Owned: freed by `drop` unless suspended inside a job.
    shared: *mut Shared,
    stack: arch::Stack,
}

impl Coroutine {
    /// The coroutine that runs model thread `index`.
    pub(crate) fn new(stack_size: usize, index: usize) -> Result<Coroutine, String> {
        // Finish fallible stack/fiber setup before transferring ownership to a raw pointer.
        let stack = arch::Stack::new(stack_size)?;
        let mut ctx = arch::Context::default();
        ctx.prepare(&stack);
        ALL.with(|all| {
            let slot = all.get(index).ok_or_else(|| {
                format!("blaze-check: a coroutine past the {MAX_THREADS} a model has")
            })?;
            // alloc: a coroutine's shared state, once per model thread, kept across executions
            let shared = Box::into_raw(Box::new(Shared {
                job: None,
                ended: None,
                ctx,
                index,
                busy: false,
            }));
            slot.set(shared);
            Ok(Coroutine { shared, stack })
        })
    }

    /// Gives an idle coroutine its next job; it starts at the next [`Coroutine::resume`] or
    /// [`switch_to`] of it.
    pub(crate) fn start(&mut self, job: Job) -> Result<(), String> {
        // SAFETY: called by the explorer, so no coroutine runs (`Shared`'s rule); `shared` is
        // this coroutine's, alive while it is.
        let shared = unsafe { &mut *self.shared };
        if shared.busy {
            return Err(String::from("blaze-check: a coroutine given a job while it runs one"));
        }
        shared.job = Some(job);
        shared.busy = true;
        Ok(())
    }

    /// Runs this coroutine until one of the model's coroutines suspends or ends its job: which
    /// one (its index), and how.
    pub(crate) fn resume(&mut self) -> (usize, Ran) {
        let shared = self.shared;
        // SAFETY: called by the explorer, so no coroutine runs; `shared` is alive.
        let (index, busy) = unsafe { ((*shared).index, (*shared).busy) };
        if !busy {
            return (index, Ran::Finished(Err(Box::new("blaze-check: a coroutine resumed with no job"))));
        }
        if inside() {
            return (index, Ran::Finished(Err(Box::new("blaze-check: nested coroutine resume"))));
        }
        #[cfg(windows)]
        if arch::HOST.with(Cell::get).is_null() {
            return (index, Ran::Finished(Err(Box::new("blaze-check: a coroutine resumed outside a model"))));
        }
        RUNNING.with(|cell| cell.set(shared));
        // SAFETY: `shared` is this coroutine's, alive as long as it is (`self` holds it);
        // `ctx` holds the context it saved when it last switched out (or its first frame, made
        // by `prepare` on `self.stack`), which is still mapped: `self` owns the stack.
        unsafe { arch::resume(shared) };
        let last = RUNNING.with(|cell| cell.replace(ptr::null_mut()));
        // SAFETY: `last` is the coroutine that switched back to the explorer: `RUNNING` names
        // the running coroutine, set by `resume` and by `switch_to`, which only switch to
        // registered coroutines, alive while registered. It is switched out now.
        let last = unsafe { &mut *last };
        match last.ended.take() {
            Some(ended) => {
                last.busy = false;
                (last.index, Ran::Finished(ended))
            }
            None => (last.index, Ran::Suspended),
        }
    }
}

impl Drop for Coroutine {
    fn drop(&mut self) {
        // SAFETY: dropped by the explorer, so no coroutine runs; `shared` is alive.
        let shared = unsafe { &*self.shared };
        let index = shared.index;
        ALL.with(|all| {
            if let Some(slot) = all.get(index) {
                if slot.get() == self.shared {
                    slot.set(ptr::null_mut());
                }
            }
        });
        if shared.busy && shared.job.is_none() {
            // Frames of the unfinished job are on the stack and may be pointed into: keep both.
            self.stack.leak();
            return;
        }
        // SAFETY: sole owner from Box::into_raw, now unregistered. A queued job
        // has no frames yet, so both it and an idle stack can be dropped normally.
        drop(unsafe { Box::from_raw(self.shared) });
    }
}

/// Switches from the running coroutine back to the explorer; returns when it runs again.
pub(crate) fn suspend() {
    let shared = RUNNING.with(Cell::get);
    if shared.is_null() {
        crate::fail("blaze-check: suspend outside a coroutine");
    }
    // SAFETY: `RUNNING` is the coroutine running on this stack, set by `resume` or `switch_to`;
    // the explorer's frame waits in `arch::resume` for a switch to its saved context.
    unsafe { arch::suspend(shared) };
}

/// Switches from the running coroutine straight to coroutine `to`, when it has a job and is
/// not the running one, and returns when the running one runs again. `false`, having done
/// nothing, otherwise. The explorer's saved context goes with the switch, so `to`'s next
/// [`suspend`] reaches it as if the explorer had resumed `to` itself.
pub(crate) fn switch_to(to: usize) -> bool {
    #[cfg(test)]
    if !DIRECT.with(Cell::get) {
        return false;
    }
    let from = RUNNING.with(Cell::get);
    if from.is_null() {
        return false;
    }
    let target = ALL.with(|all| all.get(to).map_or(ptr::null_mut(), Cell::get));
    // SAFETY: a registered coroutine is alive (`Coroutine::drop` removes it first), and the
    // running coroutine may touch it (`Shared`'s rule).
    if target.is_null() || target == from || !unsafe { (*target).busy } {
        return false;
    }
    RUNNING.with(|cell| cell.set(target));
    // SAFETY: `from` runs on this stack; `target` is a live coroutine with a job, switched out,
    // whose context is the one it saved or its first frame.
    unsafe { arch::hand_over(from, target) };
    true
}

/// Whether the caller runs on a coroutine.
pub(crate) fn inside() -> bool {
    !RUNNING.with(Cell::get).is_null()
}

/// The loop every coroutine runs: a job, then back to the explorer, then the next job.
///
/// # Safety
///
/// Enter only on a fresh stack after publishing its live `Shared` in `RUNNING`.
unsafe fn run_jobs() -> ! {
    // Keep the original pointer across suspensions, never a borrow of the allocation.
    let shared = RUNNING.with(Cell::get);
    loop {
        // SAFETY: this coroutine runs, so it may touch its own `Shared` (`Shared`'s rule).
        let job = unsafe { (*shared).job.take() };
        let ended: Result<(), Panic> = match job {
            Some(job) => panic::catch_unwind(AssertUnwindSafe(|| job.run())),
            None => Err(Box::new("blaze-check: a coroutine resumed with no job")),
        };
        // SAFETY: the job has returned to its own stack. No borrow survives a switch.
        unsafe { (*shared).ended = Some(ended) };
        // SAFETY: `shared` is the coroutine running here.
        unsafe { arch::suspend(shared) };
    }
}

/// The coroutine's first Rust frame, called by `trampoline`.
#[cfg(all(
    any(target_os = "linux", target_os = "macos"),
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
extern "C" fn entry() -> ! {
    // SAFETY: both resume and switch_to install this stack's live Shared before entry.
    unsafe { run_jobs() }
}

#[cfg(all(
    any(target_os = "linux", target_os = "macos"),
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
mod arch {
    use core::ptr;
    use std::io::Write;

    use super::Shared;

    // Both switch routines save a full 64-bit stack register into a pointer slot.
    // The CPU architecture alone also matches ILP32 ABIs with four-byte slots.
    const _: () = assert!(core::mem::size_of::<*mut u8>() == 8);

    /// The stack pointers of the two sides of a switch.
    pub(super) struct Context {
        /// The coroutine's, while it is switched out.
        own: *mut u8,
        /// The resumer's, while the coroutine runs.
        back: *mut u8,
    }

    impl Default for Context {
        fn default() -> Context {
            Context { own: ptr::null_mut(), back: ptr::null_mut() }
        }
    }

    impl Context {
        pub(super) fn prepare(&mut self, stack: &Stack) {
            self.own = stack.first;
        }
    }

    /// # Safety
    ///
    /// `shared` is a live coroutine's, switched out, whose `own` is a context it saved or its
    /// first frame.
    pub(super) unsafe fn resume(shared: *mut Shared) {
        // SAFETY: the caller's contract; `back` is written before the coroutine reads it.
        unsafe { switch(&raw mut (*shared).ctx.back, (*shared).ctx.own) }
    }

    /// # Safety
    ///
    /// `shared` is the coroutine running on this stack, resumed by `resume`.
    pub(super) unsafe fn suspend(shared: *mut Shared) {
        // SAFETY: the caller's contract: `back` is the explorer's saved context.
        unsafe { switch(&raw mut (*shared).ctx.own, (*shared).ctx.back) }
    }

    /// # Safety
    ///
    /// `from` is the coroutine running on this stack; `to` is a live coroutine, switched out,
    /// whose `own` is a context it saved or its first frame.
    pub(super) unsafe fn hand_over(from: *mut Shared, to: *mut Shared) {
        // SAFETY: the caller's contract: both are live, and only the running side touches
        // them. `to` suspends to the context the explorer saved when it resumed `from`.
        unsafe { (*to).ctx.back = (*from).ctx.back };
        // SAFETY: the caller's contract: `to`'s `own` is a context to switch to.
        unsafe { switch(&raw mut (*from).ctx.own, (*to).ctx.own) }
    }

    /// A mapped stack with an inaccessible guard page below it.
    pub(super) struct Stack {
        base: ptr::NonNull<u8>,
        len: usize,
        /// The stack pointer of the first switch into it.
        first: *mut u8,
    }

    impl Stack {
        pub(super) fn new(size: usize) -> Result<Stack, String> {
            #[cfg(target_os = "macos")]
            let page = blaze_sys::facts::Aux::from_system()
                .map_err(|error| format!("blaze-check: reading page size: {error}"))?
                .page_size();
            #[cfg(target_os = "linux")]
            let page = match blaze_sys::linux::auxv::prctl_get_auxv(&mut []) {
                Ok(_) => blaze_sys::facts::Aux::from_prctl(),
                Err(blaze_sys::Errno::Inval) => blaze_sys::facts::Aux::from_proc(),
                Err(errno) => Err(blaze_sys::facts::AuxError::Prctl(errno)),
            }
            .map_err(|error| format!("blaze-check: reading page size: {error}"))?
            .page_size();
            if page < 16 || !page.is_power_of_two() {
                return Err(format!("blaze-check: invalid page size {page}"));
            }
            let len = size.max(64 << 10)
                .checked_add(page - 1)
                .map(|rounded| rounded & !(page - 1))
                .and_then(|usable| usable.checked_add(page))
                .filter(|len| *len <= isize::MAX as usize)
                .ok_or("blaze-check: coroutine stack size overflow")?;
            // SAFETY: this asks for a fresh private anonymous mapping at a kernel-chosen
            // address, and no references into the range exist before this call.
            let base = unsafe {
                blaze_sys::posix::io::mmap(
                    None,
                    len,
                    blaze_sys::posix::io::Prot::READ | blaze_sys::posix::io::Prot::WRITE,
                    blaze_sys::posix::io::MapFlags::PRIVATE | blaze_sys::posix::io::MapFlags::ANONYMOUS,
                    None,
                    0,
                )
            }
            .map_err(|error| format!("blaze-check: mapping a {len}-byte coroutine stack: {error}"))?;
            // Own the mapping before any further failure, including guard setup.
            let mut stack = Stack { base, len, first: ptr::null_mut() };
            // SAFETY: the first page belongs exclusively to this fresh, unused mapping.
            let guarded = unsafe {
                blaze_sys::posix::io::mprotect(base, page, blaze_sys::posix::io::Prot::NONE)
            };
            guarded.map_err(|error| format!("blaze-check: protecting a coroutine stack's guard page: {error}"))?;
            let top = base.as_ptr().wrapping_add(len);
            // SAFETY: both base and length are page-aligned, hence 16-aligned. The
            // final 64 KiB below this one-past pointer are writable and unaliased.
            stack.first = unsafe { first_frame(top) };
            Ok(stack)
        }

        pub(super) fn leak(&mut self) {
            self.len = 0;
        }
    }

    impl Drop for Stack {
        fn drop(&mut self) {
            if self.len != 0 {
                // SAFETY: the original whole mapping, either unused or idle. Drop of a
                // suspended job sets len to zero before this destructor runs.
                if let Err(error) = unsafe { blaze_sys::posix::io::munmap(self.base, self.len) } {
                    // A failed diagnostic must not panic during unwinding.
                    drop(writeln!(
                        std::io::stderr(),
                        "blaze-check: unmapping a {}-byte coroutine stack: {error}",
                        self.len
                    ));
                }
            }
        }
    }

    /// The frame `switch` pops on the first switch into a stack: it returns into `trampoline`
    /// with the entry in a callee-saved register.
    ///
    /// # Safety
    ///
    /// `top` is 16-aligned with at least 80 writable zero-filled bytes below it.
    #[cfg(target_arch = "x86_64")]
    unsafe fn first_frame(top: *mut u8) -> *mut u8 {
        let sp = top.wrapping_sub(80);
        // SAFETY: aligned first slot of the fresh frame, MXCSR then x87 control word.
        unsafe { sp.cast::<u64>().write(0x037F_0000_1F80) };
        // SAFETY: after the control slot, r15 and r14, switch pops r13 at byte 24.
        unsafe { sp.wrapping_add(24).cast::<*const ()>().write(super::entry as *const ()) };
        // SAFETY: after r12, rbx and rbp, ret consumes bytes 56..64, leaving rsp aligned.
        unsafe { sp.wrapping_add(56).cast::<*const ()>().write(trampoline as *const ()) };
        sp
    }

    /// # Safety
    ///
    /// `save` is where to keep the stack pointer of the side switched out; `to` is a stack
    /// pointer `switch` saved, or a frame `first_frame` made.
    #[cfg(target_arch = "x86_64")]
    #[unsafe(naked)]
    unsafe extern "C" fn switch(_save: *mut *mut u8, _to: *mut u8) {
        core::arch::naked_asm!(
            "push rbp",
            "push rbx",
            "push r12",
            "push r13",
            "push r14",
            "push r15",
            "sub rsp, 8",
            "stmxcsr dword ptr [rsp]",
            "fnstcw word ptr [rsp + 4]",
            "mov [rdi], rsp",
            "mov rsp, rsi",
            "ldmxcsr dword ptr [rsp]",
            "fldcw word ptr [rsp + 4]",
            "add rsp, 8",
            "pop r15",
            "pop r14",
            "pop r13",
            "pop r12",
            "pop rbx",
            "pop rbp",
            "ret",
        )
    }

    /// # Safety
    /// Enter via the initial frame with r13 holding entry and rsp aligned for a call.
    #[cfg(target_arch = "x86_64")]
    #[unsafe(naked)]
    unsafe extern "C" fn trampoline() {
        core::arch::naked_asm!("call r13", "ud2")
    }

    /// # Safety
    ///
    /// `top` is 16-aligned with at least 176 writable zero-filled bytes below it.
    #[cfg(target_arch = "aarch64")]
    unsafe fn first_frame(top: *mut u8) -> *mut u8 {
        let sp = top.wrapping_sub(176);
        // SAFETY: x20 is the second aligned slot in the fresh frame.
        unsafe { sp.wrapping_add(8).cast::<*const ()>().write(super::entry as *const ()) };
        // SAFETY: x30 follows x19..x29. d8..d15 and FPCR/FPSR start zeroed.
        unsafe { sp.wrapping_add(88).cast::<*const ()>().write(trampoline as *const ()) };
        sp
    }

    /// # Safety
    ///
    /// `save` is writable and `to` points to a live suspended or initial 176-byte frame.
    #[cfg(target_arch = "aarch64")]
    #[unsafe(naked)]
    unsafe extern "C" fn switch(_save: *mut *mut u8, _to: *mut u8) {
        core::arch::naked_asm!(
            "sub sp, sp, #176",
            "stp x19, x20, [sp, #0]",
            "stp x21, x22, [sp, #16]",
            "stp x23, x24, [sp, #32]",
            "stp x25, x26, [sp, #48]",
            "stp x27, x28, [sp, #64]",
            "stp x29, x30, [sp, #80]",
            "stp d8, d9, [sp, #96]",
            "stp d10, d11, [sp, #112]",
            "stp d12, d13, [sp, #128]",
            "stp d14, d15, [sp, #144]",
            "mrs x2, fpcr",
            "mrs x3, fpsr",
            "stp x2, x3, [sp, #160]",
            "mov x2, sp",
            "str x2, [x0]",
            "mov sp, x1",
            "ldp x19, x20, [sp, #0]",
            "ldp x21, x22, [sp, #16]",
            "ldp x23, x24, [sp, #32]",
            "ldp x25, x26, [sp, #48]",
            "ldp x27, x28, [sp, #64]",
            "ldp x29, x30, [sp, #80]",
            "ldp d8, d9, [sp, #96]",
            "ldp d10, d11, [sp, #112]",
            "ldp d12, d13, [sp, #128]",
            "ldp d14, d15, [sp, #144]",
            "ldp x2, x3, [sp, #160]",
            "msr fpcr, x2",
            "msr fpsr, x3",
            "add sp, sp, #176",
            "ret",
        )
    }

    /// # Safety
    /// Enter via the initial frame with x20 holding entry and sp aligned for a call.
    #[cfg(target_arch = "aarch64")]
    #[unsafe(naked)]
    unsafe extern "C" fn trampoline() {
        core::arch::naked_asm!("blr x20", "brk #1")
    }
}

#[cfg(windows)]
mod arch {
    use core::{cell::Cell, ffi::c_void, ptr};
    use std::io::Write;

    use blaze_sys::windows::WinError;
    use blaze_sys::windows::threading::{
        ConvertFiberToThread, ConvertThreadToFiberEx, CreateFiberEx, DeleteFiber, IsThreadAFiber,
        SwitchToFiber,
    };

    use super::Shared;

    /// `WindowsProgramming`'s `FIBER_FLAG_FLOAT_SWITCH`: the fiber's floating-point state is
    /// switched with it.
    const FIBER_FLAG_FLOAT_SWITCH: u32 = 1;

    thread_local! {
        /// The explorer's fiber: the OS thread, converted by [`Host::new`].
        pub(super) static HOST: Cell<*mut c_void> = const { Cell::new(ptr::null_mut()) };
    }

    pub(super) struct Context {
        fiber: *mut c_void,
    }

    impl Default for Context {
        fn default() -> Context {
            Context { fiber: ptr::null_mut() }
        }
    }

    impl Context {
        pub(super) fn prepare(&mut self, stack: &Stack) {
            self.fiber = stack.fiber;
        }
    }

    /// # Safety
    ///
    /// `shared` is a live coroutine's, switched out, and a [`super::Host`] is alive on this
    /// thread.
    pub(super) unsafe fn resume(shared: *mut Shared) {
        // SAFETY: the caller's contract: the fiber is live and not running.
        unsafe { SwitchToFiber((*shared).ctx.fiber) }
    }

    /// # Safety
    ///
    /// Called on the coroutine's fiber.
    pub(super) unsafe fn suspend(_: *mut Shared) {
        // SAFETY: the host fiber is live while a model runs (`Host`).
        unsafe { SwitchToFiber(HOST.with(Cell::get)) }
    }

    /// # Safety
    ///
    /// Called on `from`'s fiber; `to` is a live coroutine, switched out.
    pub(super) unsafe fn hand_over(_: *mut Shared, to: *mut Shared) {
        // SAFETY: the caller's contract: `to`'s fiber is live and not running. It suspends to
        // the host fiber, as `from` would have.
        unsafe { SwitchToFiber((*to).ctx.fiber) }
    }

    pub(super) struct Stack {
        fiber: *mut c_void,
    }

    /// # Safety
    /// Called only by Windows on the new fiber after resume or hand_over.
    unsafe extern "system" fn fiber_entry(_: *mut c_void) {
        // SAFETY: both paths install the fiber's live Shared in RUNNING before switching.
        unsafe { super::run_jobs() }
    }

    impl Stack {
        pub(super) fn new(size: usize) -> Result<Stack, String> {
            // SAFETY: the system-ABI callback ignores the null argument and cannot return.
            let fiber = unsafe {
                CreateFiberEx(0, size, FIBER_FLAG_FLOAT_SWITCH, Some(fiber_entry), ptr::null())
            };
            if fiber.is_null() {
                return Err(format!("blaze-check: making a coroutine fiber: {}", WinError::last()));
            }
            Ok(Stack { fiber })
        }

        pub(super) fn leak(&mut self) {
            self.fiber = ptr::null_mut();
        }
    }

    impl Drop for Stack {
        fn drop(&mut self) {
            if !self.fiber.is_null() {
                // SAFETY: an idle fiber this owns, not the running one.
                unsafe { DeleteFiber(self.fiber) };
            }
        }
    }

    /// The OS thread as a fiber for as long as a model runs on it.
    pub(crate) struct Host {
        _thread_bound: core::marker::PhantomData<*mut ()>,
    }

    impl Host {
        pub(crate) fn new() -> Result<Host, String> {
            // SAFETY: asks whether this thread is a fiber already.
            if unsafe { IsThreadAFiber() }.is_true() {
                return Err(String::from("blaze-check: a model runs on a thread that is already a fiber"));
            }
            // SAFETY: converts this thread, which is not a fiber, into one.
            let fiber = unsafe { ConvertThreadToFiberEx(ptr::null(), FIBER_FLAG_FLOAT_SWITCH) };
            if fiber.is_null() {
                return Err(format!("blaze-check: making the model's thread a fiber: {}", WinError::last()));
            }
            HOST.with(|cell| cell.set(fiber));
            Ok(Host { _thread_bound: core::marker::PhantomData })
        }
    }

    impl Drop for Host {
        fn drop(&mut self) {
            HOST.with(|cell| cell.set(ptr::null_mut()));
            // SAFETY: this non-Send guard owns the conversion and outlives all resumes.
            if !unsafe { ConvertFiberToThread() }.is_true() {
                let error = WinError::last();
                // A failed diagnostic must not panic during unwinding.
                drop(writeln!(
                    std::io::stderr(),
                    "blaze-check: restoring the model's thread: {error}"
                ));
            }
        }
    }
}

#[cfg(not(any(
    windows,
    all(
        any(target_os = "linux", target_os = "macos"),
        any(target_arch = "x86_64", target_arch = "aarch64")
    )
)))]
compile_error!(
    "blaze-check supports x86-64 and aarch64 Linux and macOS, and Windows"
);

/// What the OS thread needs while a model's coroutines run on it: nothing on Unix, its own fiber
/// on Windows.
#[cfg(windows)]
pub(crate) use arch::Host;

#[cfg(not(windows))]
pub(crate) struct Host;

#[cfg(not(windows))]
impl Host {
    pub(crate) fn new() -> Result<Host, String> {
        Ok(Host)
    }
}
