//! The POSIX surface blaze uses on the Unix systems, declared here so that no crate of blaze
//! names the `libc` crate (D180): the `#[repr(C)]` types, the constants per system and
//! architecture, and the calls (signals, file descriptors, sockets, processes, threads).
//!
//! On Linux every item is the kernel's own: a raw system call through [`crate::linux`]'s
//! `syscall`/`svc` wrapper, the error in the return value (no `errno` thread-local), and no
//! C-library symbol referenced at all. What has no kernel form (`dlsym`, `pthread_key_*`,
//! `getpwuid_r`, `localtime_r`) is not offered on Linux; the caller uses the kernel form, the
//! auxiliary vector, `/proc`, or the value it is handed.
//!
//! On macOS the floor is libSystem: Apple keeps no stable system call numbers and requires
//! every call to go through libSystem, which is always dynamically linked. blaze-sys declares
//! libSystem's functions itself, and the set it imports is the ratchet
//! `tools/ratchets/blaze-sys-libsystem.txt`, so a new import is a visible decision.
//!
//! Each item says what it replaces (`/// replaces libc::sigaction`), so a port greps
//! `replaces libc::<name>`. A `#[repr(C)]` type carries a const assertion of its size,
//! alignment and the offsets the tree reads; `tests` in each area compares them, and every
//! constant, with the `libc` crate's own, once, and goes with that dev-dependency.

pub mod io;
pub mod net;
pub mod proc;
pub mod signal;
pub mod thread;
pub mod types;

/// Retry restartable operations up to 16 attempts, returning EINTR under sustained
/// interruption. Never use this for close, which may already have released its fd.
#[blaze::noalloc]
#[blaze::nopanic]
pub(crate) fn retry_intr<T, #[blaze::noalloc] #[blaze::nopanic] F: FnMut() -> Result<T, crate::Errno>>(
    mut operation: F,
) -> Result<T, crate::Errno> {
    let mut retries = 15u8;
    loop {
        match operation() {
            Err(crate::Errno::Intr) if retries != 0 => retries = retries.wrapping_sub(1),
            Ok(value) => return Ok(value),
            Err(error) => return Err(error),
        }
    }
}

/// A signed C error number fits in a raw errno exactly when its high half is zero.
#[cfg(target_os = "macos")]
#[blaze::noalloc]
#[blaze::nopanic]
fn decode_errno(code: core::ffi::c_int) -> crate::Errno {
    if let [lo, hi, 0, 0] = code.to_le_bytes() {
        crate::Errno::from_raw(u16::from_le_bytes([lo, hi]))
    } else {
        crate::Errno::Overflow
    }
}

/// pthread and posix_spawn calls return the error number directly, without setting errno.
#[cfg(target_os = "macos")]
#[blaze::noalloc]
#[blaze::nopanic]
fn returned(code: core::ffi::c_int) -> Result<(), crate::Errno> {
    if code == 0 {
        return Ok(());
    }
    Err(decode_errno(code))
}

#[cfg(all(test, target_os = "macos"))]
#[test]
fn c_error_numbers_preserve_both_bytes_and_reject_overflow() {
    assert_eq!(returned(0), Ok(()));
    assert_eq!(decode_errno(0).raw(), 0);
    assert_eq!(decode_errno(0x1234).raw(), 0x1234);
    assert_eq!(decode_errno(65_535).raw(), u16::MAX);
    assert_eq!(returned(65_536), Err(crate::Errno::Overflow));
    assert_eq!(returned(-1), Err(crate::Errno::Overflow));
}

#[cfg(test)]
#[track_caller]
fn same_shape<A, B>() {
    assert_eq!(core::mem::size_of::<A>(), core::mem::size_of::<B>());
    assert_eq!(core::mem::align_of::<A>(), core::mem::align_of::<B>());
}

#[cfg(test)]
#[track_caller]
fn abi_number<T: TryInto<i64>>(value: T) -> i64 {
    match value.try_into() {
        Ok(number) => number,
        Err(_) => panic!("ABI constant outside i64"),
    }
}
