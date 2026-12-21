//! Unix process state and scheduling.
use crate::ffi::{CStr, OsString};
use crate::io;
use crate::os::fd::FromRawFd;
use crate::os::unix::ffi::OsStringExt;
use crate::path::PathBuf;
use crate::sys::fd::FileDesc;
use crate::time::{Duration, Instant};
use blaze_sys::{Errno, Timespec, posix};

pub fn getpid() -> u32 {
    posix::thread::getpid().cast_unsigned()
}

pub fn getcwd() -> io::Result<PathBuf> {
    let mut buf = vec![0; 512];
    loop {
        match posix::proc::getcwd(&mut buf) {
            Ok(len) => {
                buf.truncate(len);
                buf.shrink_to_fit();
                return Ok(PathBuf::from(OsString::from_vec(buf)));
            }
            Err(Errno::Range) => buf.resize(buf.len() * 2, 0),
            Err(error) => return Err(super::io_error(error)),
        }
    }
}

pub(crate) fn chdir(path: &CStr) -> io::Result<()> {
    posix::proc::change_dir(blaze_sys::Path::new(path)).map_err(super::io_error)
}

pub fn pipe() -> io::Result<(FileDesc, FileDesc)> {
    #[cfg(target_os = "linux")]
    let ends = blaze_sys::linux::pipe2(blaze_sys::linux::PipeFlags::CLOSE_ON_EXEC);
    #[cfg(target_os = "macos")]
    let ends = posix::io::pipe();
    let (reader, writer) = ends.map_err(super::io_error)?;
    #[cfg(target_os = "macos")]
    for end in [&reader, &writer] {
        posix::io::set_close_on_exec(end.fd(), true).map_err(super::io_error)?;
    }
    // SAFETY: each end is newly owned and into_raw transfers ownership exactly once.
    let (reader, writer) = unsafe {
        (FileDesc::from_raw_fd(reader.into_raw()), FileDesc::from_raw_fd(writer.into_raw()))
    };
    Ok((reader, writer))
}

pub fn yield_now() {
    let result = posix::proc::sched_yield();
    debug_assert_eq!(result, Ok(()));
}

pub fn sleep(mut remaining: Duration) {
    while !remaining.is_zero() {
        // nanosleep reports interruption without a remainder. Measure only this attempt.
        let span = remaining.min(Duration::from_secs(i64::MAX.cast_unsigned()));
        let start = Instant::now();
        match posix::io::nanosleep(Timespec::from_duration(span)) {
            Ok(()) => remaining -= span,
            Err(Errno::Intr) => remaining = remaining.saturating_sub(start.elapsed()),
            Err(error) => panic!("nanosleep failed: {error:?}"),
        }
    }
}

#[cfg(target_os = "linux")]
pub(crate) fn sleep_until(sec: i64, nsec: i64) {
    use blaze_sys::linux::{ClockId, clock_nanosleep_until};

    let deadline = Timespec { sec, nsec };
    loop {
        match clock_nanosleep_until(ClockId::Monotonic, deadline) {
            Ok(()) => return,
            Err(Errno::Intr) => {}
            Err(error) => panic!("clock_nanosleep failed: {error:?}"),
        }
    }
}
