//! The raw system call, per architecture. Private to the layer: nothing outside `linux` can
//! make a call by number.
//!
//! | | instruction | number | arguments | result | clobbered |
//! |---|---|---|---|---|---|
//! | x86-64 | `syscall` | `rax` | `rdi`, `rsi`, `rdx`, `r10`, `r8`, `r9` | `rax` | `rcx` (the return address), `r11` (the flags) |
//! | aarch64 | `svc 0` | `x8` | `x0` to `x5` | `x0` | nothing else |
//!
//! The kernel keeps every other register, uses its own stack (`nostack`: the red zone is
//! untouched), and on x86-64 restores the flags from `r11` (`preserves_flags`). A result in
//! `-4095..=-1` is an error's number negated ([`check`]); every other value is the call's.

use core::arch::asm;

use crate::Errno;

// linux/mod.rs requires LP64. Keep register conversions const for syscall
// numbers and flags as well as arguments assembled at run time.
#[inline]
#[blaze::noalloc]
#[blaze::nopanic]
pub(super) const fn word(value: u64) -> usize {
    usize::from_ne_bytes(value.to_ne_bytes())
}

pub(super) use crate::{overflow, u32_to_usize as unsigned, usize_to_u64 as wide};

/// Sign-extend a kernel int, including negative completion errors.
#[inline]
#[blaze::noalloc]
#[blaze::nopanic]
pub(super) const fn signed(value: i32) -> usize {
    let [a, b, c, d] = value.to_le_bytes();
    let sign = if value < 0 { 0xff } else { 0 };
    usize::from_le_bytes([a, b, c, d, sign, sign, sign, sign])
}

/// An out-of-range socket or file argument is EINVAL.
#[inline]
#[blaze::noalloc]
#[blaze::nopanic]
pub(super) fn invalid(_: core::num::TryFromIntError) -> Errno {
    Errno::Inval
}

/// The largest result that is a value: the 4095 above it are errors on every architecture
/// (`IS_ERR_VALUE`). A constant, so the subtraction is done as the crate compiles and
/// [`check`] has no overflow check in it.
const LAST_VALUE: usize = usize::MAX - 4095;

/// The call's value, or the error its result names.
#[inline]
#[blaze::noalloc]
#[blaze::nopanic]
pub(super) fn check(result: usize) -> Result<usize, Errno> {
    if result > LAST_VALUE {
        // The range check above bounds the negated error to 1..=4095.
        let [lo, hi, ..] = result.wrapping_neg().to_le_bytes();
        Err(Errno::from_raw(u16::from_le_bytes([lo, hi])))
    } else {
        Ok(result)
    }
}

/// One system call.
///
/// # Safety
///
/// The caller upholds the kernel's contract for call `nr` with these arguments:
/// every pointer is valid for all kernel accesses, including retained
/// buffers. Any return must resume with the same stack and Rust execution
/// context, with no second return into a shared stack.
#[inline]
#[blaze::noalloc(trusted = "one system call instruction: the kernel runs on its own stack and calls no code of this process, so no allocator runs")]
#[blaze::nopanic(trusted = "one system call instruction: the kernel runs on its own stack and returns a register value, never unwinding or panicking")]
pub(super) unsafe fn syscall0(nr: usize) -> usize {
    let result: usize;
    // SAFETY: the instruction and registers of this architecture's system call
    // ABI (the table above); the kernel clobbers only what is declared, and the
    // caller answers for the call's own contract.
    #[cfg(target_arch = "x86_64")]
    unsafe {
        asm!(
            "syscall",
            inlateout("rax") nr => result,
            lateout("rcx") _,
            lateout("r11") _,
            options(nostack, preserves_flags),
        );
    }
    #[cfg(target_arch = "aarch64")]
    // SAFETY: Same caller contract, with x8 selecting the call and x0 returning its result.
    unsafe {
        asm!(
            "svc 0",
            in("x8") nr,
            lateout("x0") result,
            options(nostack),
        );
    }
    result
}

/// One system call.
///
/// # Safety
///
/// The caller upholds the kernel's contract for call `nr` with these arguments:
/// every pointer is valid for all kernel accesses, including retained
/// buffers. Any return must resume with the same stack and Rust execution
/// context, with no second return into a shared stack.
#[inline]
#[blaze::noalloc(trusted = "one system call instruction: the kernel runs on its own stack and calls no code of this process, so no allocator runs")]
#[blaze::nopanic(trusted = "one system call instruction: the kernel runs on its own stack and returns a register value, never unwinding or panicking")]
pub(super) unsafe fn syscall1(nr: usize, a: usize) -> usize {
    let result: usize;
    // SAFETY: the instruction and registers of this architecture's system call
    // ABI (the table above); the kernel clobbers only what is declared, and the
    // caller answers for the call's own contract.
    #[cfg(target_arch = "x86_64")]
    unsafe {
        asm!(
            "syscall",
            inlateout("rax") nr => result,
            in("rdi") a,
            lateout("rcx") _,
            lateout("r11") _,
            options(nostack, preserves_flags),
        );
    }
    #[cfg(target_arch = "aarch64")]
    // SAFETY: Same caller contract, with x8 selecting the call and x0 returning its result.
    unsafe {
        asm!(
            "svc 0",
            in("x8") nr,
            inlateout("x0") a => result,
            options(nostack),
        );
    }
    result
}

/// One system call.
///
/// # Safety
///
/// The caller upholds the kernel's contract for call `nr` with these arguments:
/// every pointer is valid for all kernel accesses, including retained
/// buffers. Any return must resume with the same stack and Rust execution
/// context, with no second return into a shared stack.
#[inline]
#[blaze::noalloc(trusted = "one system call instruction: the kernel runs on its own stack and calls no code of this process, so no allocator runs")]
#[blaze::nopanic(trusted = "one system call instruction: the kernel runs on its own stack and returns a register value, never unwinding or panicking")]
pub(super) unsafe fn syscall2(nr: usize, a: usize, b: usize) -> usize {
    let result: usize;
    // SAFETY: the instruction and registers of this architecture's system call
    // ABI (the table above); the kernel clobbers only what is declared, and the
    // caller answers for the call's own contract.
    #[cfg(target_arch = "x86_64")]
    unsafe {
        asm!(
            "syscall",
            inlateout("rax") nr => result,
            in("rdi") a,
            in("rsi") b,
            lateout("rcx") _,
            lateout("r11") _,
            options(nostack, preserves_flags),
        );
    }
    #[cfg(target_arch = "aarch64")]
    // SAFETY: Same caller contract, with x8 selecting the call and x0 returning its result.
    unsafe {
        asm!(
            "svc 0",
            in("x8") nr,
            inlateout("x0") a => result,
            in("x1") b,
            options(nostack),
        );
    }
    result
}

/// One system call.
///
/// # Safety
///
/// The caller upholds the kernel's contract for call `nr` with these arguments:
/// every pointer is valid for all kernel accesses, including retained
/// buffers. Any return must resume with the same stack and Rust execution
/// context, with no second return into a shared stack.
#[inline]
#[blaze::noalloc(trusted = "one system call instruction: the kernel runs on its own stack and calls no code of this process, so no allocator runs")]
#[blaze::nopanic(trusted = "one system call instruction: the kernel runs on its own stack and returns a register value, never unwinding or panicking")]
pub(super) unsafe fn syscall3(nr: usize, a: usize, b: usize, c: usize) -> usize {
    let result: usize;
    // SAFETY: the instruction and registers of this architecture's system call
    // ABI (the table above); the kernel clobbers only what is declared, and the
    // caller answers for the call's own contract.
    #[cfg(target_arch = "x86_64")]
    unsafe {
        asm!(
            "syscall",
            inlateout("rax") nr => result,
            in("rdi") a,
            in("rsi") b,
            in("rdx") c,
            lateout("rcx") _,
            lateout("r11") _,
            options(nostack, preserves_flags),
        );
    }
    #[cfg(target_arch = "aarch64")]
    // SAFETY: Same caller contract, with x8 selecting the call and x0 returning its result.
    unsafe {
        asm!(
            "svc 0",
            in("x8") nr,
            inlateout("x0") a => result,
            in("x1") b,
            in("x2") c,
            options(nostack),
        );
    }
    result
}

/// One system call.
///
/// # Safety
///
/// The caller upholds the kernel's contract for call `nr` with these arguments:
/// every pointer is valid for all kernel accesses, including retained
/// buffers. Any return must resume with the same stack and Rust execution
/// context, with no second return into a shared stack.
#[inline]
#[blaze::noalloc(trusted = "one system call instruction: the kernel runs on its own stack and calls no code of this process, so no allocator runs")]
#[blaze::nopanic(trusted = "one system call instruction: the kernel runs on its own stack and returns a register value, never unwinding or panicking")]
pub(super) unsafe fn syscall4(nr: usize, a: usize, b: usize, c: usize, d: usize) -> usize {
    let result: usize;
    // SAFETY: the instruction and registers of this architecture's system call
    // ABI (the table above); the kernel clobbers only what is declared, and the
    // caller answers for the call's own contract.
    #[cfg(target_arch = "x86_64")]
    unsafe {
        asm!(
            "syscall",
            inlateout("rax") nr => result,
            in("rdi") a,
            in("rsi") b,
            in("rdx") c,
            in("r10") d,
            lateout("rcx") _,
            lateout("r11") _,
            options(nostack, preserves_flags),
        );
    }
    #[cfg(target_arch = "aarch64")]
    // SAFETY: Same caller contract, with x8 selecting the call and x0 returning its result.
    unsafe {
        asm!(
            "svc 0",
            in("x8") nr,
            inlateout("x0") a => result,
            in("x1") b,
            in("x2") c,
            in("x3") d,
            options(nostack),
        );
    }
    result
}

/// One system call.
///
/// # Safety
///
/// The caller upholds the kernel's contract for call `nr` with these arguments:
/// every pointer is valid for all kernel accesses, including retained
/// buffers. Any return must resume with the same stack and Rust execution
/// context, with no second return into a shared stack.
#[inline]
#[blaze::noalloc(trusted = "one system call instruction: the kernel runs on its own stack and calls no code of this process, so no allocator runs")]
#[blaze::nopanic(trusted = "one system call instruction: the kernel runs on its own stack and returns a register value, never unwinding or panicking")]
pub(super) unsafe fn syscall5(nr: usize, a: usize, b: usize, c: usize, d: usize, e: usize) -> usize {
    let result: usize;
    // SAFETY: the instruction and registers of this architecture's system call
    // ABI (the table above); the kernel clobbers only what is declared, and the
    // caller answers for the call's own contract.
    #[cfg(target_arch = "x86_64")]
    unsafe {
        asm!(
            "syscall",
            inlateout("rax") nr => result,
            in("rdi") a,
            in("rsi") b,
            in("rdx") c,
            in("r10") d,
            in("r8") e,
            lateout("rcx") _,
            lateout("r11") _,
            options(nostack, preserves_flags),
        );
    }
    #[cfg(target_arch = "aarch64")]
    // SAFETY: Same caller contract, with x8 selecting the call and x0 returning its result.
    unsafe {
        asm!(
            "svc 0",
            in("x8") nr,
            inlateout("x0") a => result,
            in("x1") b,
            in("x2") c,
            in("x3") d,
            in("x4") e,
            options(nostack),
        );
    }
    result
}

/// One system call.
///
/// # Safety
///
/// The caller upholds the kernel's contract for call `nr` with these arguments:
/// every pointer is valid for all kernel accesses, including retained
/// buffers. Any return must resume with the same stack and Rust execution
/// context, with no second return into a shared stack.
#[inline]
#[blaze::noalloc(trusted = "one system call instruction: the kernel runs on its own stack and calls no code of this process, so no allocator runs")]
#[blaze::nopanic(trusted = "one system call instruction: the kernel runs on its own stack and returns a register value, never unwinding or panicking")]
pub(super) unsafe fn syscall6(nr: usize, a: usize, b: usize, c: usize, d: usize, e: usize, f: usize) -> usize {
    let result: usize;
    // SAFETY: the instruction and registers of this architecture's system call
    // ABI (the table above); the kernel clobbers only what is declared, and the
    // caller answers for the call's own contract.
    #[cfg(target_arch = "x86_64")]
    unsafe {
        asm!(
            "syscall",
            inlateout("rax") nr => result,
            in("rdi") a,
            in("rsi") b,
            in("rdx") c,
            in("r10") d,
            in("r8") e,
            in("r9") f,
            lateout("rcx") _,
            lateout("r11") _,
            options(nostack, preserves_flags),
        );
    }
    #[cfg(target_arch = "aarch64")]
    // SAFETY: Same caller contract, with x8 selecting the call and x0 returning its result.
    unsafe {
        asm!(
            "svc 0",
            in("x8") nr,
            inlateout("x0") a => result,
            in("x1") b,
            in("x2") c,
            in("x3") d,
            in("x4") e,
            in("x5") f,
            options(nostack),
        );
    }
    result
}

/// One non-blocking zero-argument system call (such as `getpid` or `gettid`).
///
/// # Safety
///
/// `nr` must name a zero-argument Linux system call that reads kernel state without
/// sleeping, blocking, or touching user memory.
#[inline]
#[blaze::noalloc(trusted = "one system call instruction: the kernel runs on its own stack and calls no code of this process, so no allocator runs")]
#[blaze::nopanic(trusted = "one system call instruction: the kernel runs on its own stack and returns a register value, never unwinding or panicking")]
#[blaze::nonblocking(trusted = "caller-verified non-blocking zero-arg kernel query (getpid/gettid) reads current task fields and never sleeps or blocks")]
pub(super) unsafe fn syscall0_nonblocking(nr: usize) -> usize {
    let result: usize;
    // SAFETY: the instruction and registers of this architecture's system call ABI;
    // the caller guarantees `nr` is a valid non-blocking zero-argument syscall.
    #[cfg(target_arch = "x86_64")]
    unsafe {
        asm!(
            "syscall",
            inlateout("rax") nr => result,
            lateout("rcx") _,
            lateout("r11") _,
            options(nostack, preserves_flags),
        );
    }
    #[cfg(target_arch = "aarch64")]
    // SAFETY: Same caller contract, with x8 selecting the call and x0 returning its result.
    unsafe {
        asm!(
            "svc 0",
            in("x8") nr,
            lateout("x0") result,
            options(nostack),
        );
    }
    result
}
