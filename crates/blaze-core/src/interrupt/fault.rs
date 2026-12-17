//! Async-signal-safe `SIGTRAP`/`SIGSEGV`/`SIGBUS`/`SIGILL` self-report guard for Blaze binaries.
//!
//! Installed once at process entry (via `bstd::rt::run_with_heap_at` / `run_io_with`), [`FaultReport`]
//! guarantees no Blaze binary can die silently with exit `133` (`SIGTRAP`) or `139` (`SIGSEGV`):
//! before restoring default disposition and re-raising so exit code `128 + sig` and core dumps work
//! identically, the handler writes one crisp stderr diagnostic with `pc`, `lr`, `sp`, `x0`, `si_addr`,
//! decoded AArch64 `brk #imm16` (all 11 codes from `crates/blaze-code/src/trap.rs`) or x86-64
//! `ud2`/`int3`, and up to [`MAX_FAULT_FRAMES`] frame-pointer return addresses.
//!
//! Strictly async-signal-safe: zero heap allocations, zero locks, `write(2)` only, `SA_SIGINFO | SA_RESETHAND`.

#[cfg(any(target_os = "linux", target_os = "macos"))]
use core::sync::atomic::{AtomicBool, Ordering};

/// Maximum frame-pointer return addresses printed per fatal signal report.
pub const MAX_FAULT_FRAMES: usize = 12;

/// Verified 1:1 mirror of `crates/blaze-code/src/trap.rs`, covering all 11 codes in
/// `Reason::ALL_KNOWN` and the `brk` mask `0xffe0_001f` and opcode `0xd420_0000`.
/// Kept local only because `blaze-core` does not yet depend on `blaze-code` in `Cargo.toml`.
pub const TRAP_ABORT: u32 = 0xfe00;
pub const TRAP_NO_MEMORY: u32 = 0xfe01;
pub const TRAP_SET_FAILED: u32 = 0xfe02;
pub const TRAP_BAD_ROW: u32 = 0xfe03;
pub const TRAP_KEY_CREATE_FAILED: u32 = 0xfe04;
pub const TRAP_ASYNC_RESUMED: u32 = 0xfe10;
pub const TRAP_NO_STATE: u32 = 0xfe11;
pub const TRAP_OUT_OF_FUEL: u32 = 0xfe12;
pub const TRAP_DIV_ZERO: u32 = 0xff00;
pub const TRAP_DIV_OVERFLOW: u32 = 0xff01;
pub const TRAP_UNREACHABLE: u32 = 0xff02;

/// Decodes an AArch64 `brk #imm16` instruction word (`0xd420_0000 | (imm16 << 5)`).
pub const fn decode_aarch64_brk(word: u32) -> Option<u32> {
    if (word & 0xffe0_001f) == 0xd420_0000 {
        Some((word >> 5) & 0xffff)
    } else {
        None
    }
}

/// Blaze trap reasons, preserving the raw immediate for unassigned codes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TrapCode {
    Abort,
    NoMemory,
    SetFailed,
    BadRow,
    KeyCreateFailed,
    AsyncResumed,
    NoState,
    OutOfFuel,
    DivZero,
    DivOverflow,
    Unreachable,
    Unknown(u32),
}

impl TrapCode {
    /// All assigned trap reasons in ascending code order.
    pub const ALL_KNOWN: [TrapCode; 11] = [
        Self::Abort,
        Self::NoMemory,
        Self::SetFailed,
        Self::BadRow,
        Self::KeyCreateFailed,
        Self::AsyncResumed,
        Self::NoState,
        Self::OutOfFuel,
        Self::DivZero,
        Self::DivOverflow,
        Self::Unreachable,
    ];

    pub const fn decode(code: u32) -> TrapCode {
        match code {
            TRAP_ABORT => Self::Abort,
            TRAP_NO_MEMORY => Self::NoMemory,
            TRAP_SET_FAILED => Self::SetFailed,
            TRAP_BAD_ROW => Self::BadRow,
            TRAP_KEY_CREATE_FAILED => Self::KeyCreateFailed,
            TRAP_ASYNC_RESUMED => Self::AsyncResumed,
            TRAP_NO_STATE => Self::NoState,
            TRAP_OUT_OF_FUEL => Self::OutOfFuel,
            TRAP_DIV_ZERO => Self::DivZero,
            TRAP_DIV_OVERFLOW => Self::DivOverflow,
            TRAP_UNREACHABLE => Self::Unreachable,
            other => Self::Unknown(other),
        }
    }

    pub const fn code(self) -> u32 {
        match self {
            Self::Abort => TRAP_ABORT,
            Self::NoMemory => TRAP_NO_MEMORY,
            Self::SetFailed => TRAP_SET_FAILED,
            Self::BadRow => TRAP_BAD_ROW,
            Self::KeyCreateFailed => TRAP_KEY_CREATE_FAILED,
            Self::AsyncResumed => TRAP_ASYNC_RESUMED,
            Self::NoState => TRAP_NO_STATE,
            Self::OutOfFuel => TRAP_OUT_OF_FUEL,
            Self::DivZero => TRAP_DIV_ZERO,
            Self::DivOverflow => TRAP_DIV_OVERFLOW,
            Self::Unreachable => TRAP_UNREACHABLE,
            Self::Unknown(code) => code,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::Abort => "ABORT",
            Self::NoMemory => "NO_MEMORY",
            Self::SetFailed => "SET_FAILED",
            Self::BadRow => "BAD_ROW",
            Self::KeyCreateFailed => "KEY_CREATE_FAILED",
            Self::AsyncResumed => "ASYNC_RESUMED",
            Self::NoState => "NO_STATE",
            Self::OutOfFuel => "OUT_OF_FUEL",
            Self::DivZero => "DIV_ZERO",
            Self::DivOverflow => "DIV_OVERFLOW",
            Self::Unreachable => "UNREACHABLE",
            Self::Unknown(_) => "OTHER",
        }
    }
}

// Reject duplicate or out-of-order assignments even in builds without tests.
const _: () = {
    let mut known: &[TrapCode] = &TrapCode::ALL_KNOWN;
    while let [first, rest @ ..] = known {
        if let [second, ..] = rest {
            assert!(first.code() < second.code());
        }
        known = rest;
    }
};

/// Short symbolic reason for an AArch64 `brk #imm16` code emitted by Blaze.
pub const fn trap_reason_name(code: u32) -> &'static str {
    TrapCode::decode(code).name()
}

/// Decoded x86-64 trap instruction at the faulting `rip`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum X86Trap {
    Ud2,
    Int3,
}

/// Decodes x86-64 `ud2` (`0x0f 0x0b`) or `int3` (`0xcc`) from instruction bytes.
pub const fn decode_x86_trap(bytes: [u8; 2]) -> Option<X86Trap> {
    if let [0x0f, 0x0b] = bytes {
        Some(X86Trap::Ud2)
    } else if let [0xcc, _] = bytes {
        Some(X86Trap::Int3)
    } else {
        None
    }
}

/// Linux advances RIP past `int3` for SIGTRAP but leaves it on `ud2` for SIGILL.
/// Read RIP lazily because the next instruction may be on an unmapped page.
#[cfg(any(test, all(target_arch = "x86_64", target_os = "linux")))]
fn decode_x86_signal_trap(
    is_sigtrap: bool,
    prev_byte: Option<u8>,
    at_pc: impl FnOnce() -> Option<[u8; 2]>,
) -> Option<X86Trap> {
    if is_sigtrap && prev_byte == Some(0xcc) {
        return Some(X86Trap::Int3);
    }
    let expected = if is_sigtrap { X86Trap::Int3 } else { X86Trap::Ud2 };
    at_pc().and_then(decode_x86_trap).filter(|trap| *trap == expected)
}

/// Decoded hardware trap instruction, if one was present at `pc`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DecodedTrap {
    Aarch64Brk { code: u32, reason: &'static str },
    X86(X86Trap),
}

/// Pure sans-IO snapshot of a fatal signal delivery formatted by [`format_fault_line`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FaultContext {
    pub sig_name: &'static [u8],
    pub pc: u64,
    pub lr: u64,
    pub sp: u64,
    pub x0: u64,
    pub si_addr: u64,
    pub trap: Option<DecodedTrap>,
    pub frame_count: usize,
    pub frames: [u64; MAX_FAULT_FRAMES],
}

/// Fixed stack buffer for formatting one fatal signal line with zero allocations.
pub struct FaultLine {
    bytes: [u8; 1024],
    len: usize,
}

impl FaultLine {
    pub const fn new() -> FaultLine {
        FaultLine { bytes: [0; 1024], len: 0 }
    }

    pub fn as_bytes(&self) -> &[u8] {
        self.bytes.get(..self.len).unwrap_or(&self.bytes)
    }

    fn put(&mut self, text: &[u8]) {
        for &byte in text {
            if let Some(slot) = self.bytes.get_mut(self.len) {
                *slot = byte;
                self.len += 1;
            }
        }
    }

    fn put_hex_u64(&mut self, value: u64) {
        self.put(b"0x");
        let mut started = false;
        let mut shift = 60u32;
        loop {
            let nibble = u8::try_from((value >> shift) & 0xf).unwrap_or(0);
            if nibble != 0 || started || shift == 0 {
                started = true;
                self.put(&[blaze_hex::digit(nibble)]);
            }
            if shift == 0 {
                break;
            }
            shift -= 4;
        }
    }

    fn put_hex_u16_padded(&mut self, value: u32) {
        self.put(b"0x");
        let mut shift = 12u32;
        loop {
            let nibble = u8::try_from((value >> shift) & 0xf).unwrap_or(0);
            self.put(&[blaze_hex::digit(nibble)]);
            if shift == 0 {
                break;
            }
            shift -= 4;
        }
    }
}

impl Default for FaultLine {
    fn default() -> FaultLine {
        FaultLine::new()
    }
}

/// Formats `ctx` into `line` (pure, zero allocation, async-signal-safe).
pub fn format_fault_line(line: &mut FaultLine, ctx: &FaultContext) {
    line.put(b"blaze fatal signal ");
    line.put(ctx.sig_name);
    line.put(b" pc=");
    line.put_hex_u64(ctx.pc);
    line.put(b" lr=");
    line.put_hex_u64(ctx.lr);
    line.put(b" sp=");
    line.put_hex_u64(ctx.sp);
    line.put(b" x0=");
    line.put_hex_u64(ctx.x0);
    line.put(b" si_addr=");
    line.put_hex_u64(ctx.si_addr);
    match ctx.trap {
        Some(DecodedTrap::Aarch64Brk { code, reason }) => {
            line.put(b" [brk #");
            line.put_hex_u16_padded(code);
            line.put(b" ");
            line.put(reason.as_bytes());
            line.put(b"]");
        }
        Some(DecodedTrap::X86(X86Trap::Ud2)) => {
            line.put(b" [ud2]");
        }
        Some(DecodedTrap::X86(X86Trap::Int3)) => {
            line.put(b" [int3]");
        }
        None => {}
    }
    let count = ctx.frame_count.min(MAX_FAULT_FRAMES);
    if count > 0 {
        line.put(b" frames=[");
        for (i, &frame) in ctx.frames.iter().take(count).enumerate() {
            if i > 0 {
                line.put(b", ");
            }
            line.put_hex_u64(frame);
        }
        line.put(b"]");
    }
    line.put(b"\n");
}

/// Pure bounded frame-pointer walk (`[fp]` = next fp, `[fp + 8]` = return address).
///
/// Only reads addresses strictly inside `bounds`, aligned to `align_mask`, and strictly ascending,
/// up to [`MAX_FAULT_FRAMES`], so a corrupted frame chain never loops or faults.
pub fn walk_fault_frames(
    fp: u64,
    bounds: Option<(u64, u64)>,
    align_mask: u64,
    read: &mut dyn FnMut(u64) -> Option<u64>,
) -> (usize, [u64; MAX_FAULT_FRAMES]) {
    let mut frames = [0u64; MAX_FAULT_FRAMES];
    let Some((lo, hi)) = bounds else {
        return (0, frames);
    };
    let mut cur = fp;
    let mut last: Option<u64> = None;
    let mut n = 0usize;
    for frame in &mut frames {
        if cur == 0 || (cur & align_mask) != 0 {
            break;
        }
        let inside = cur >= lo && cur.checked_add(16).is_some_and(|end| end <= hi);
        if !inside {
            break;
        }
        if last.is_some_and(|before| cur <= before) {
            break;
        }
        let (Some(next), Some(ret)) = (read(cur), read(cur + 8)) else {
            break;
        };
        if ret == 0 {
            break;
        }
        *frame = ret;
        n += 1;
        last = Some(cur);
        cur = next;
    }
    (n, frames)
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
struct FaultGlobal {
    installed: AtomicBool,
    in_handler: AtomicBool,
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl FaultGlobal {
    const fn new() -> FaultGlobal {
        FaultGlobal {
            installed: AtomicBool::new(false),
            in_handler: AtomicBool::new(false),
        }
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[expect(
    blaze::process_static,
    reason = "single process-wide async-signal-safe fault-report guard; POSIX signal handlers take no user pointer"
)]
static FAULT: FaultGlobal = FaultGlobal::new();

#[cfg(any(target_os = "linux", target_os = "macos"))]
mod native {
    use core::ffi::{c_int, c_void};
    use core::sync::atomic::Ordering;

    use blaze_sys::{
        Fd,
        posix::signal as sig,
    };

    #[cfg(target_arch = "aarch64")]
    use super::{decode_aarch64_brk, trap_reason_name};
    #[cfg(all(target_arch = "x86_64", target_os = "linux"))]
    use super::decode_x86_signal_trap;
    use super::{DecodedTrap, FAULT, FaultContext, FaultLine, format_fault_line, walk_fault_frames};
    use crate::interrupt::native::{reraise_default, write_all_async_safe};

    const FAULT_SIGNALS: [c_int; 4] = [sig::SIGTRAP, sig::SIGSEGV, sig::SIGBUS, sig::SIGILL];

    fn signal_name(signal: c_int) -> &'static [u8] {
        match signal {
            sig::SIGTRAP => b"SIGTRAP",
            sig::SIGSEGV => b"SIGSEGV",
            sig::SIGBUS => b"SIGBUS",
            sig::SIGILL => b"SIGILL",
            _ => b"UNKNOWN",
        }
    }

    #[derive(Clone, Copy)]
    struct RegSnapshot {
        pc: u64,
        lr: u64,
        sp: u64,
        x0: u64,
        fp: u64,
    }

    /// Reads `(pc, lr, sp, x0, fp)` from the kernel-provided `ucontext_t`.
    ///
    /// # Safety
    /// `ctx` must be null or a live `ucontext_t` handed by the kernel to an `SA_SIGINFO` handler.
    unsafe fn extract_regs(ctx: *mut c_void) -> RegSnapshot {
        if ctx.is_null() {
            return RegSnapshot { pc: 0, lr: 0, sp: 0, x0: 0, fp: 0 };
        }
        #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
        {
            // SAFETY: kernel handed a live macOS arm64 `ucontext_t`.
            let mc = unsafe { (*ctx.cast::<sig::ucontext_t>()).uc_mcontext };
            if mc.is_null() {
                return RegSnapshot { pc: 0, lr: 0, sp: 0, x0: 0, fp: 0 };
            }
            // SAFETY: `mc` is non-null and saved on the signal frame by XNU.
            let ss = unsafe { &(*mc).__ss };
            RegSnapshot {
                pc: ss.__pc,
                lr: ss.__lr,
                sp: ss.__sp,
                x0: ss.__x.first().copied().unwrap_or(0),
                fp: ss.__fp,
            }
        }
        #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
        {
            // SAFETY: kernel handed a live Linux aarch64 `ucontext_t`.
            let mc = unsafe { &(*ctx.cast::<sig::ucontext_t>()).uc_mcontext };
            RegSnapshot {
                pc: mc.pc,
                lr: mc.regs.get(30).copied().unwrap_or(0),
                sp: mc.sp,
                x0: mc.regs.get(0).copied().unwrap_or(0),
                fp: mc.regs.get(29).copied().unwrap_or(0),
            }
        }
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            // SAFETY: kernel handed a live Linux x86-64 `ucontext_t`.
            let mc = unsafe { &(*ctx.cast::<sig::ucontext_t>()).uc_mcontext };
            // `gregs` indices per arch/x86/include/uapi/asm/sigcontext.h:
            // REG_RBP = 10, REG_RAX = 13, REG_RSP = 15, REG_RIP = 16.
            let reg = |idx: usize| mc.gregs.get(idx).copied().map_or(0, |value| u64::from_ne_bytes(value.to_ne_bytes()));
            RegSnapshot {
                pc: reg(16),
                lr: 0,
                sp: reg(15),
                x0: reg(13),
                fp: reg(10),
            }
        }
        #[cfg(not(any(
            all(target_os = "macos", target_arch = "aarch64"),
            all(target_os = "linux", target_arch = "aarch64"),
            all(target_os = "linux", target_arch = "x86_64"),
        )))]
        {
            RegSnapshot { pc: 0, lr: 0, sp: 0, x0: 0, fp: 0 }
        }
    }

    #[cfg(target_os = "linux")]
    fn safe_read_bytes<const N: usize>(addr: u64) -> Option<[u8; N]> {
        use blaze_sys::linux::{
            IoSliceMut, getpid,
            task::{RemoteSlice, process_vm_readv},
        };
        let base = usize::try_from(addr).ok()?;
        let mut buf = [0u8; N];
        let remote = RemoteSlice { base, len: N };
        match process_vm_readv(getpid(), &mut [IoSliceMut::new(&mut buf)], &[remote]) {
            Ok(n) if n == N => Some(buf),
            Ok(_) | Err(_) => None,
        }
    }

    #[cfg(target_os = "linux")]
    fn stack_bounds(sp: u64) -> Option<(u64, u64)> {
        const LINUX_STACK_REACH: u64 = 8 << 20;
        Some((sp, sp.checked_add(LINUX_STACK_REACH)?))
    }

    #[cfg(target_os = "linux")]
    fn read_stack_word(at: u64) -> Option<u64> {
        safe_read_bytes::<8>(at).map(u64::from_ne_bytes)
    }

    #[cfg(target_os = "macos")]
    fn stack_bounds(sp: u64) -> Option<(u64, u64)> {
        let me = blaze_sys::posix::thread::pthread_self();
        // SAFETY: `me` is the faulting thread, live on macOS; both Darwin accessors are
        // lock-free reads of `pthread_t` warmed up at `FaultReport::install`.
        let (top, size) = unsafe {
            (
                crate::wide_len(blaze_sys::posix::thread::pthread_get_stackaddr_np(me).expose_provenance()),
                crate::wide_len(blaze_sys::posix::thread::pthread_get_stacksize_np(me)),
            )
        };
        let bottom = top.checked_sub(size)?;
        (sp >= bottom && sp < top).then_some((sp, top))
    }

    #[cfg(target_os = "macos")]
    fn read_stack_word(at: u64) -> Option<u64> {
        let addr = usize::try_from(at).ok()?;
        let ptr = core::ptr::with_exposed_provenance::<u64>(addr);
        // SAFETY: `walk_fault_frames` only calls `read_stack_word` inside `stack_bounds`
        // (`sp..top` of the calling thread's mapped stack) at 8-byte aligned addresses.
        Some(unsafe { core::ptr::read_volatile(ptr) })
    }

    fn decode_trap_at(signal: c_int, pc: u64) -> Option<DecodedTrap> {
        #[cfg(target_arch = "aarch64")]
        {
            if signal != sig::SIGTRAP || pc < 0x1000 || (pc & 3) != 0 {
                return None;
            }
            #[cfg(target_os = "linux")]
            let word = safe_read_bytes::<4>(pc).map(u32::from_le_bytes)?;
            #[cfg(target_os = "macos")]
            let word = {
                let addr = usize::try_from(pc).ok()?;
                let ptr = core::ptr::with_exposed_provenance::<u32>(addr);
                // SAFETY: `SIGTRAP` on AArch64 was just delivered by executing the instruction
                // at `pc`, `pc >= 0x1000`, and `pc` is 4-byte aligned, so the instruction word
                // is mapped and readable.
                unsafe { core::ptr::read_volatile(ptr) }
            };
            let code = decode_aarch64_brk(word)?;
            Some(DecodedTrap::Aarch64Brk {
                code,
                reason: trap_reason_name(code),
            })
        }
        #[cfg(target_arch = "x86_64")]
        {
            if (signal != sig::SIGTRAP && signal != sig::SIGILL) || pc < 0x1000 {
                return None;
            }
            #[cfg(target_os = "linux")]
            {
                let is_sigtrap = signal == sig::SIGTRAP;
                let prev_byte = if is_sigtrap && pc >= 0x1001 {
                    safe_read_bytes::<1>(pc - 1).map(|[byte]| byte)
                } else {
                    None
                };
                decode_x86_signal_trap(is_sigtrap, prev_byte, || safe_read_bytes::<2>(pc))
                    .map(DecodedTrap::X86)
            }
            #[cfg(not(target_os = "linux"))]
            {
                let _ = (signal, pc);
                None
            }
        }
        #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
        {
            let _ = (signal, pc);
            None
        }
    }

    extern "C" fn on_fault(signal: c_int, info: *mut sig::siginfo_t, ctx: *mut c_void) {
        if FAULT.in_handler.swap(true, Ordering::AcqRel) {
            reraise_default(signal);
        }
        let si_addr = if info.is_null() {
            0
        } else {
            // SAFETY: kernel passes a live `siginfo_t` to an `SA_SIGINFO` handler.
            crate::wide_len(unsafe { (*info).si_addr() }.addr())
        };
        // SAFETY: kernel passes a live `ucontext_t` to an `SA_SIGINFO` handler.
        let regs = unsafe { extract_regs(ctx) };
        let trap = decode_trap_at(signal, regs.pc);
        let align_mask: u64 = if cfg!(target_arch = "aarch64") { 15 } else { 7 };
        let (frame_count, frames) = walk_fault_frames(regs.fp, stack_bounds(regs.sp), align_mask, &mut read_stack_word);
        let report = FaultContext {
            sig_name: signal_name(signal),
            pc: regs.pc,
            lr: regs.lr,
            sp: regs.sp,
            x0: regs.x0,
            si_addr,
            trap,
            frame_count,
            frames,
        };
        let mut line = FaultLine::new();
        format_fault_line(&mut line, &report);
        write_all_async_safe(Fd::STDERR, line.as_bytes());
        reraise_default(signal);
    }

    /// Process-wide RAII guard that installs async-signal-safe fatal signal reporting on
    /// `SIGTRAP`, `SIGSEGV`, `SIGBUS`, and `SIGILL`, restoring prior dispositions on drop.
    pub struct FaultReport {
        installed: bool,
        prev: [Option<sig::sigaction>; 4],
    }

    impl FaultReport {
        /// Installs the fatal signal self-report handler if not already installed in this process.
        /// Idempotent and infallible: nested calls return an inert no-op guard.
        pub fn install() -> FaultReport {
            if FAULT
                .installed
                .compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
                .is_err()
            {
                return FaultReport { installed: false, prev: [None; 4] };
            }
            FAULT.in_handler.store(false, Ordering::Release);
            // Warm up Darwin's lazy `dlsym` stubs once at install time so `on_fault` never touches
            // the dynamic linker inside a signal handler.
            #[cfg(target_os = "macos")]
            {
                let _ = sig::errno_ptr();
                let me = blaze_sys::posix::thread::pthread_self();
                // SAFETY: `me` is the calling thread.
                let _ = unsafe {
                    (
                        blaze_sys::posix::thread::pthread_get_stackaddr_np(me),
                        blaze_sys::posix::thread::pthread_get_stacksize_np(me),
                    )
                };
                if sig::set_mask(sig::SIG_UNBLOCK, &sig::SIGSET_EMPTY).is_err() {}
            }
            let mut prev = [None; 4];
            let mut ours = sig::sigaction::DEFAULT;
            let handler: extern "C" fn(c_int, *mut sig::siginfo_t, *mut c_void) = on_fault;
            // SAFETY: an `extern "C"` function pointer has the same representation as `*const ()`,
            // and POSIX `sa_sigaction` expects its exposed address as `sighandler_t`.
            ours.sa_sigaction = unsafe {
                core::mem::transmute::<
                    extern "C" fn(c_int, *mut sig::siginfo_t, *mut c_void),
                    *const (),
                >(handler)
            }
            .expose_provenance();
            ours.sa_flags = sig::SA_SIGINFO | sig::SA_RESETHAND | sig::SA_ONSTACK;
            for (slot, &signal) in prev.iter_mut().zip(FAULT_SIGNALS.iter()) {
                if let Ok(before) = sig::get_action(signal) {
                    // SAFETY: `on_fault` is async-signal-safe and a function of this binary.
                    if unsafe { sig::set_action(signal, &ours) }.is_ok() {
                        *slot = Some(before);
                    }
                }
            }
            FaultReport { installed: true, prev }
        }
    }

    impl Drop for FaultReport {
        fn drop(&mut self) {
            if !self.installed {
                return;
            }
            for (slot, &signal) in self.prev.iter_mut().zip(FAULT_SIGNALS.iter()) {
                if let Some(before) = slot.take() {
                    crate::run_signals::put_back(signal, &before);
                }
            }
            FAULT.in_handler.store(false, Ordering::Release);
            FAULT.installed.store(false, Ordering::Release);
        }
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
pub use self::native::FaultReport;

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
pub struct FaultReport;

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
impl FaultReport {
    pub fn install() -> FaultReport {
        FaultReport
    }
}

#[cfg(test)]
mod tests {
    use super::{
        DecodedTrap, FaultContext, FaultLine, MAX_FAULT_FRAMES, TRAP_OUT_OF_FUEL, TRAP_UNREACHABLE,
        TrapCode, X86Trap, decode_aarch64_brk, decode_x86_signal_trap, decode_x86_trap,
        format_fault_line, trap_reason_name, walk_fault_frames,
    };

    #[cfg(target_os = "macos")]
    #[test]
    fn nested_fault_returns_restore_each_errno() {
        use crate::interrupt::native::SavedErrno;
        use blaze_sys::{Errno, posix::signal as sig};

        let cell = sig::errno_ptr();
        // SAFETY: all raw accesses use the calling thread's live errno cell.
        let original = unsafe { cell.read() };
        for value in [i32::from(Errno::Inval.raw()), -17, 0x1234_5678] {
            let _outer = SavedErrno::capture();
            // SAFETY: this thread alone writes its errno cell.
            unsafe { cell.write(value) };
            {
                let _inner = SavedErrno::capture();
                sig::set_errno(Errno::Again);
            }
            // SAFETY: read the same thread-local c_int without narrowing.
            assert_eq!(unsafe { cell.read() }, value);
        }
        // SAFETY: the cell remains live on this thread through both drops.
        assert_eq!(unsafe { cell.read() }, original);
    }

    #[test]
    fn decodes_all_aarch64_brk_codes_and_rejects_non_brk() {
        // Pin the producer's immediates independently of the local constants.
        let cases = [
            (0xfe00, "ABORT"),
            (0xfe01, "NO_MEMORY"),
            (0xfe02, "SET_FAILED"),
            (0xfe03, "BAD_ROW"),
            (0xfe04, "KEY_CREATE_FAILED"),
            (0xfe10, "ASYNC_RESUMED"),
            (0xfe11, "NO_STATE"),
            (0xfe12, "OUT_OF_FUEL"),
            (0xff00, "DIV_ZERO"),
            (0xff01, "DIV_OVERFLOW"),
            (0xff02, "UNREACHABLE"),
        ];
        assert_eq!(TrapCode::ALL_KNOWN.len(), cases.len());
        for (i, (&trap, expected)) in TrapCode::ALL_KNOWN.iter().zip(cases).enumerate() {
            let code = trap.code();
            let name = trap.name();
            assert_eq!((code, name), expected);
            assert_eq!(TrapCode::decode(code), trap);
            assert!(!name.is_empty());
            assert_ne!(name, "OTHER");
            assert!(TrapCode::ALL_KNOWN.iter().take(i).all(|prior| prior.name() != name));
            let word = 0xd420_0000 | (code << 5);
            assert_eq!(decode_aarch64_brk(word), Some(code));
            assert_eq!(trap_reason_name(code), name);
        }
        assert_eq!(decode_aarch64_brk(0xd420_0000 | (0x1234 << 5)), Some(0x1234));
        let unknown = TrapCode::decode(0x1234);
        assert_eq!(unknown, TrapCode::Unknown(0x1234));
        assert_eq!(unknown.code(), 0x1234);
        assert_eq!(unknown.name(), "OTHER");
        assert_eq!(trap_reason_name(0x1234), "OTHER");
        // `ret` and `nop` are not `brk`.
        assert_eq!(decode_aarch64_brk(0xd65f_03c0), None);
        assert_eq!(decode_aarch64_brk(0xd503_201f), None);
        // x86-64 `ud2` and `int3`.
        assert_eq!(decode_x86_trap([0x0f, 0x0b]), Some(X86Trap::Ud2));
        assert_eq!(decode_x86_trap([0xcc, 0x90]), Some(X86Trap::Int3));
        assert_eq!(decode_x86_trap([0x90, 0xc3]), None);
    }

    #[test]
    fn x86_signal_distinguishes_adjacent_int3_and_ud2() {
        let ud2 = || Some([0x0f, 0x0b]);
        let int3 = || Some([0xcc, 0x90]);
        assert_eq!(decode_x86_signal_trap(true, Some(0xcc), ud2), Some(X86Trap::Int3));
        assert_eq!(decode_x86_signal_trap(false, Some(0xcc), ud2), Some(X86Trap::Ud2));
        assert_eq!(decode_x86_signal_trap(true, None, ud2), None);
        assert_eq!(decode_x86_signal_trap(false, None, int3), None);
        assert_eq!(decode_x86_signal_trap(true, None, int3), Some(X86Trap::Int3));
        assert_eq!(
            decode_x86_signal_trap(true, Some(0xcc), || panic!("unexpected RIP read")),
            Some(X86Trap::Int3)
        );
    }

    #[test]
    fn formats_fault_line_with_brk_reason_and_frames_without_allocating() {
        let mut frames = [0u64; MAX_FAULT_FRAMES];
        frames[0] = 0x1_0000_4200;
        frames[1] = 0x1_0000_8800;
        let ctx = FaultContext {
            sig_name: b"SIGTRAP",
            pc: 0x1_0000_1234,
            lr: 0x1_0000_4200,
            sp: 0x1_6fd0_0000,
            x0: 0x2a,
            si_addr: 0x1_0000_1234,
            trap: Some(DecodedTrap::Aarch64Brk {
                code: TRAP_UNREACHABLE,
                reason: trap_reason_name(TRAP_UNREACHABLE),
            }),
            frame_count: 2,
            frames,
        };
        let mut line = FaultLine::new();
        format_fault_line(&mut line, &ctx);
        let text = crate::ok(core::str::from_utf8(line.as_bytes()));
        assert_eq!(
            text,
            "blaze fatal signal SIGTRAP pc=0x100001234 lr=0x100004200 sp=0x16fd00000 x0=0x2a si_addr=0x100001234 [brk #0xff02 UNREACHABLE] frames=[0x100004200, 0x100008800]\n"
        );
        let fuel = FaultContext {
            trap: Some(DecodedTrap::Aarch64Brk {
                code: TRAP_OUT_OF_FUEL,
                reason: trap_reason_name(TRAP_OUT_OF_FUEL),
            }),
            ..ctx
        };
        let mut line = FaultLine::new();
        format_fault_line(&mut line, &fuel);
        let text = crate::ok(core::str::from_utf8(line.as_bytes()));
        assert!(text.contains("[brk #0xfe12 OUT_OF_FUEL]"));
    }

    #[test]
    fn walks_bounded_ascending_aligned_frame_chain() {
        // Synthetic stack at 0x1000..0x2000 with 3 frames.
        let mut read = |addr: u64| -> Option<u64> {
            match addr {
                0x1100 => Some(0x1200),
                0x1108 => Some(0xaaaa),
                0x1200 => Some(0x1300),
                0x1208 => Some(0xbbbb),
                0x1300 => Some(0),
                0x1308 => Some(0xcccc),
                _ => None,
            }
        };
        let (n, frames) = walk_fault_frames(0x1100, Some((0x1000, 0x2000)), 15, &mut read);
        assert_eq!(n, 3);
        assert_eq!(&frames[..3], &[0xaaaa, 0xbbbb, 0xcccc]);
        // Unaligned or cyclic frame pointer stops immediately.
        let (n_unaligned, _) = walk_fault_frames(0x1108, Some((0x1000, 0x2000)), 15, &mut read);
        assert_eq!(n_unaligned, 0);
    }
}
