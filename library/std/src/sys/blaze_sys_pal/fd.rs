//! Scalar descriptor I/O. Keep cursor capacity uninitialized until the OS reports progress.
use super::{Fd, io_error};
use crate::io::{self, BorrowedCursor};
use crate::os::fd::{IntoRawFd, OwnedFd};
use blaze_sys::posix::io as native;

pub(crate) fn close(fd: OwnedFd) {
    use crate::os::fd::AsRawFd;
    crate::sys::fs::debug_assert_fd_is_open(fd.as_raw_fd());
    // SAFETY: into_raw_fd relinquishes the sole obligation to close this descriptor.
    let fd = unsafe { native::OwnedFd::from_raw(fd.into_raw_fd()) };
    // Drop cannot report errors. Never retry close, even for EINTR.
    let _ = native::close(fd);
}

pub(crate) fn read(fd: i32, buf: &mut [u8], at: Option<u64>) -> io::Result<usize> {
    match at {
        None => native::read(Fd::new(fd), buf),
        Some(offset) => native::pread(Fd::new(fd), buf, offset),
    }
    .map_err(io_error)
}

pub(crate) fn read_buf(
    fd: i32,
    mut cursor: BorrowedCursor<'_, u8>,
    limit: usize,
    at: Option<u64>,
) -> io::Result<()> {
    let len = cursor.capacity().min(limit);
    // SAFETY: both calls write only bytes and preserve all initialized memory.
    let dst = &mut unsafe { cursor.as_mut() }[..len];
    let n = match at {
        None => native::read_uninit(Fd::new(fd), dst),
        Some(offset) => native::pread_uninit(Fd::new(fd), dst, offset),
    }
    .map_err(io_error)?;
    // SAFETY: the successful call initialized its reported prefix.
    unsafe { cursor.advance(n) };
    Ok(())
}

pub(crate) fn write(fd: i32, buf: &[u8], at: Option<u64>) -> io::Result<usize> {
    match at {
        None => native::write(Fd::new(fd), buf),
        Some(offset) => native::pwrite(Fd::new(fd), buf, offset),
    }
    .map_err(io_error)
}
