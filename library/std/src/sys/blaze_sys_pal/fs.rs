//! Unix path operations after std's capability and option checks.

use super::{Errno, Fd, io_error};
use crate::ffi::CStr;
use crate::io;
use blaze_sys::Path;
use blaze_sys::posix::{io as fd, proc};

// Match cvt_r even under sustained signals. Only restart operations that std retries.
fn restart<T>(mut op: impl FnMut() -> Result<T, Errno>) -> io::Result<T> {
    loop {
        match op() {
            Err(Errno::Intr) => {}
            result => return result.map_err(io_error),
        }
    }
}

pub(in crate::sys) fn open(dir: i32, path: &CStr, flags: i32, mode: u32) -> io::Result<i32> {
    let flags = fd::OpenFlags::from_bits(flags.cast_unsigned());
    restart(|| fd::openat(Fd::new(dir), Path::new(path), flags, mode)).map(fd::OwnedFd::into_raw)
}

pub(in crate::sys) fn sync(raw: i32, data_only: bool) -> io::Result<()> {
    let file = Fd::new(raw);
    #[cfg(target_os = "linux")]
    return restart(|| if data_only { blaze_sys::linux::fdatasync(file) } else { fd::fsync(file) });
    #[cfg(target_os = "macos")]
    {
        // Both std sync operations require the drive cache to be flushed on Darwin.
        let _ = data_only;
        restart(|| fd::full_fsync(file))
    }
}

pub(in crate::sys) fn truncate(raw: i32, size: u64) -> io::Result<()> {
    restart(|| fd::ftruncate(Fd::new(raw), size))
}

pub(in crate::sys) fn mkdir(dir: i32, path: &CStr, mode: u32) -> io::Result<()> {
    fd::mkdirat(Fd::new(dir), Path::new(path), mode).map_err(io_error)
}

pub(in crate::sys) fn unlink(dir: i32, path: &CStr, directory: bool) -> io::Result<()> {
    let kind = if directory { proc::Unlink::Dir } else { proc::Unlink::File };
    proc::unlink_at(Fd::new(dir), Path::new(path), kind).map_err(io_error)
}

pub(in crate::sys) fn rename(a: i32, from: &CStr, b: i32, to: &CStr) -> io::Result<()> {
    proc::rename_at(Fd::new(a), Path::new(from), Fd::new(b), Path::new(to)).map_err(io_error)
}
