//! Darwin host calls after std's capability checks.

use super::{Fd, io_error};
use crate::ffi::CStr;
use crate::io;
use blaze_sys::Path;
use blaze_sys::posix::proc::{self, CloneFlags};
use core::num::NonZeroU64;
use core::sync::atomic::AtomicU32;

pub(in crate::sys) fn directory_batch(dir: i32, buffer: &mut [u8]) -> io::Result<usize> {
    proc::directory_batch(Fd::new(dir), buffer).map_err(io_error)
}

pub(in crate::sys) fn clonefileat(src_dir: i32, src: &CStr, dst_dir: i32, dst: &CStr) -> io::Result<()> {
    proc::clonefile_at(Fd::new(src_dir), Path::new(src), Fd::new(dst_dir), Path::new(dst), CloneFlags::NONE)
        .map_err(io_error)
}

pub(in crate::sys) fn fclonefileat(src: i32, dst_dir: i32, dst: &CStr) -> io::Result<()> {
    proc::fclonefile_at(Fd::new(src), Fd::new(dst_dir), Path::new(dst), CloneFlags::NONE)
        .map_err(io_error)
}

pub(in crate::sys) fn read_advise(fd: i32, offset: u64, count: u32) -> io::Result<()> {
    blaze_sys::posix::io::read_advise(Fd::new(fd), offset, count).map_err(io_error)
}

pub(in crate::sys) fn ulock_wait2(word: &AtomicU32, expected: u32, timeout_ns: NonZeroU64) -> io::Result<()> {
    proc::ulock_wait2(word, expected, timeout_ns).map_err(io_error)
}

pub(in crate::sys) fn ulock_wake(word: &AtomicU32) -> io::Result<bool> {
    proc::ulock_wake(word).map_err(io_error)
}
