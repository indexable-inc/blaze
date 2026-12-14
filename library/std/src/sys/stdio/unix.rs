#[cfg(target_os = "hermit")]
use hermit_abi::{EBADF, STDERR_FILENO, STDIN_FILENO, STDOUT_FILENO};
#[cfg(any(target_family = "unix", target_os = "wasi"))]
use libc::{EBADF, STDERR_FILENO, STDIN_FILENO, STDOUT_FILENO};

use crate::io::{self, BorrowedCursor, IoSlice, IoSliceMut};
use crate::mem::ManuallyDrop;
use crate::os::fd::FromRawFd;
use crate::sys::fd::FileDesc;

pub struct Stdin;
pub struct Stdout;
pub struct Stderr;

impl Stdin {
    pub const fn new() -> Stdin {
        Stdin
    }
}

impl io::Read for Stdin {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        unsafe { ManuallyDrop::new(FileDesc::from_raw_fd(STDIN_FILENO)).read(buf) }
    }

    fn read_buf(&mut self, buf: BorrowedCursor<'_, u8>) -> io::Result<()> {
        unsafe { ManuallyDrop::new(FileDesc::from_raw_fd(STDIN_FILENO)).read_buf(buf) }
    }

    fn read_vectored(&mut self, bufs: &mut [IoSliceMut<'_>]) -> io::Result<usize> {
        unsafe { ManuallyDrop::new(FileDesc::from_raw_fd(STDIN_FILENO)).read_vectored(bufs) }
    }

    #[inline]
    fn is_read_vectored(&self) -> bool {
        true
    }
}

impl Stdout {
    pub const fn new() -> Stdout {
        Stdout
    }
}

impl io::Write for Stdout {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        if let crate::sys::provider::caps::HookOutcome::Handled(res) =
            crate::sys::provider::caps::stdout_write(buf)
        {
            return res;
        }
        unsafe { ManuallyDrop::new(FileDesc::from_raw_fd(STDOUT_FILENO)).write(buf) }
    }

    fn write_vectored(&mut self, bufs: &[IoSlice<'_>]) -> io::Result<usize> {
        let first = bufs.iter().find(|b| !b.is_empty()).map_or(&[][..], |b| &**b);
        if let crate::sys::provider::caps::HookOutcome::Handled(res) =
            crate::sys::provider::caps::stdout_write(first)
        {
            let mut total = res?;
            if total == first.len() && !first.is_empty() {
                let mut seen_first = false;
                for slice in bufs {
                    if slice.is_empty() {
                        continue;
                    }
                    if !seen_first {
                        seen_first = true;
                        continue;
                    }
                    match crate::sys::provider::caps::stdout_write(slice) {
                        crate::sys::provider::caps::HookOutcome::Handled(Ok(n)) => {
                            total += n;
                            if n < slice.len() {
                                break;
                            }
                        }
                        crate::sys::provider::caps::HookOutcome::Handled(Err(_))
                        | crate::sys::provider::caps::HookOutcome::Passthrough => break,
                    }
                }
            }
            return Ok(total);
        }
        unsafe { ManuallyDrop::new(FileDesc::from_raw_fd(STDOUT_FILENO)).write_vectored(bufs) }
    }

    #[inline]
    fn is_write_vectored(&self) -> bool {
        true
    }

    #[inline]
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

impl Stderr {
    pub const fn new() -> Stderr {
        Stderr
    }
}

impl io::Write for Stderr {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        if let crate::sys::provider::caps::HookOutcome::Handled(res) =
            crate::sys::provider::caps::stderr_write(buf)
        {
            return res;
        }
        unsafe { ManuallyDrop::new(FileDesc::from_raw_fd(STDERR_FILENO)).write(buf) }
    }

    fn write_vectored(&mut self, bufs: &[IoSlice<'_>]) -> io::Result<usize> {
        let first = bufs.iter().find(|b| !b.is_empty()).map_or(&[][..], |b| &**b);
        if let crate::sys::provider::caps::HookOutcome::Handled(res) =
            crate::sys::provider::caps::stderr_write(first)
        {
            let mut total = res?;
            if total == first.len() && !first.is_empty() {
                let mut seen_first = false;
                for slice in bufs {
                    if slice.is_empty() {
                        continue;
                    }
                    if !seen_first {
                        seen_first = true;
                        continue;
                    }
                    match crate::sys::provider::caps::stderr_write(slice) {
                        crate::sys::provider::caps::HookOutcome::Handled(Ok(n)) => {
                            total += n;
                            if n < slice.len() {
                                break;
                            }
                        }
                        crate::sys::provider::caps::HookOutcome::Handled(Err(_))
                        | crate::sys::provider::caps::HookOutcome::Passthrough => break,
                    }
                }
            }
            return Ok(total);
        }
        unsafe { ManuallyDrop::new(FileDesc::from_raw_fd(STDERR_FILENO)).write_vectored(bufs) }
    }

    #[inline]
    fn is_write_vectored(&self) -> bool {
        true
    }

    #[inline]
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

pub fn is_ebadf(err: &io::Error) -> bool {
    err.raw_os_error() == Some(EBADF as i32)
}

pub const STDIN_BUF_SIZE: usize = crate::sys::io::DEFAULT_BUF_SIZE;

pub fn panic_output() -> Option<impl io::Write> {
    Some(Stderr::new())
}
