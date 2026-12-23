//! The kernel's randomness: `getrandom` on Linux, `getentropy` on both systems.

use crate::Errno;

/// replaces libc::getrandom (and its `GRND_NONBLOCK` as `RandomFlags::NONBLOCK`). Linux:
/// [`crate::linux::getrandom`].
/// replaces libc::GRND_NONBLOCK (blaze_sys::posix::io::RandomFlags::NONBLOCK; Linux only)
#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
pub use crate::linux::{RandomFlags, getrandom};

/// The most bytes one [`getentropy`] fills (`GETENTROPY_MAX`, 256 on both systems).
pub const GETENTROPY_MAX: usize = 256;

/// Fill an arbitrary-length slice from the kernel's CSPRNG in [`GETENTROPY_MAX`]-byte chunks.
/// Retry an interrupted chunk without repeating any completed chunks.
#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
#[blaze::noalloc]
#[blaze::nopanic]
pub fn fill_os_random(into: &mut [u8]) -> Result<(), Errno> {
    let mut offset = 0;
    while offset < into.len() {
        let end = offset.saturating_add(GETENTROPY_MAX).min(into.len());
        let chunk = into.get_mut(offset..end).ok_or(Errno::Io)?;
        crate::posix::retry_intr(|| getentropy(chunk))?;
        offset = end;
    }
    Ok(())
}

/// This target has no supported kernel random generator.
#[cfg(not(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
)))]
#[blaze::noalloc]
#[blaze::nopanic]
pub fn fill_os_random(_into: &mut [u8]) -> Result<(), Errno> {
    Err(Errno::NoSys)
}

/// `getentropy`: `into` filled whole from the kernel's generator, waiting for its seed at
/// boot; [`Errno::Inval`] for more than [`GETENTROPY_MAX`] bytes, and a short fill (which the
/// kernel does not make below that) is [`Errno::Io`], never a second call. Linux: one
/// `getrandom`; macOS: libSystem's `getentropy`. replaces libc::getentropy.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn getentropy(into: &mut [u8]) -> Result<(), Errno> {
    if into.len() > GETENTROPY_MAX {
        return Err(Errno::Inval);
    }
    #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
    {
        if !into.is_empty() && getrandom(into, RandomFlags::NONE)? != into.len() {
            return Err(Errno::Io);
        }
        Ok(())
    }
    #[cfg(target_os = "macos")]
    {
        if !into.is_empty() {
            // SAFETY: `into` is writable for the checked length of at most 256 bytes.
            super::said(unsafe { crate::macos::ffi::getentropy(into.as_mut_ptr().cast(), into.len()) })?;
        }
        Ok(())
    }
    #[cfg(not(any(
        target_os = "macos",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    )))]
    {
        Err(Errno::NoSys)
    }
}
