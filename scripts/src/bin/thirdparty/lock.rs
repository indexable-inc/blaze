//! Hold a stable lock across a table's entire read-modify-rename operation.
//! Locking the data file itself would leave waiters on the replaced inode.
//! The OS releases the lock on close or process exit. Never unlink the sidecar.
use std::{
    fs::{File, TryLockError},
    io,
    path::Path,
    time::{Duration, Instant},
};

/// A FIFO can replace a directory or table between metadata and open.
/// Callers must still verify the opened handle before locking or reading.
#[cfg(unix)]
pub(crate) fn open_read(path: &Path) -> io::Result<File> {
    use std::os::unix::fs::OpenOptionsExt;

    // O_NONBLOCK from library/vendor/libc-0.2.191/src/unix.
    let nonblock = if cfg!(any(
        target_vendor = "apple", target_os = "freebsd", target_os = "dragonfly",
        target_os = "openbsd", target_os = "netbsd", target_os = "aix",
    )) {
        4
    } else if cfg!(any(
        target_os = "cygwin", target_env = "newlib",
        all(target_os = "linux", any(target_arch = "sparc", target_arch = "sparc64")),
    )) {
        0x4000
    } else if cfg!(any(
        target_os = "solaris", target_os = "illumos", target_os = "haiku", target_os = "nto",
        all(target_os = "linux", any(
            target_arch = "mips", target_arch = "mips64",
            target_arch = "mips32r6", target_arch = "mips64r6",
        )),
    )) {
        128
    } else if cfg!(any(target_os = "linux", target_os = "android")) {
        2048
    } else if cfg!(target_os = "hurd") {
        8
    } else if cfg!(target_os = "redox") {
        0x40000
    } else {
        return Err(io::Error::new(io::ErrorKind::Unsupported, "unknown nonblocking open flags for this Unix host"));
    };
    File::options().read(true).custom_flags(nonblock).open(path)
}

pub(crate) fn directory(dir: &Path) -> io::Result<File> {
    let dir = if dir.as_os_str().is_empty() { Path::new(".") } else { dir };
    let before = dir.metadata()?;
    if !before.is_dir() {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "expected a lock directory"));
    }
    #[cfg(unix)]
    let guard = {
        use std::os::unix::fs::MetadataExt;
        let file = open_read(dir)?;
        let opened = file.metadata()?;
        if !opened.is_dir() || before.dev() != opened.dev() || before.ino() != opened.ino() {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "lock directory changed during open"));
        }
        file
    };
    #[cfg(not(unix))]
    let guard = {
        let path = dir.join(".blaze-tables.lock");
        match path.symlink_metadata() {
            Ok(meta) if meta.is_file() => {}
            Ok(_) => return Err(io::Error::new(io::ErrorKind::InvalidInput, "expected a regular .blaze-tables.lock")),
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => return Err(e),
        }
        std::fs::OpenOptions::new().create(true).truncate(false).write(true).open(path)?
    };
    // A stopped writer can retain its lock indefinitely. Never steal it.
    let start = Instant::now();
    let limit = Duration::from_secs(30);
    loop {
        match guard.try_lock() {
            Ok(()) => return Ok(guard),
            Err(TryLockError::Error(e)) => return Err(e),
            Err(TryLockError::WouldBlock) => {
                let remaining = limit.saturating_sub(start.elapsed());
                if remaining.is_zero() {
                    return Err(io::Error::new(io::ErrorKind::TimedOut, format!("waited 30s for table lock in {}", dir.display())));
                }
                std::thread::sleep(remaining.min(Duration::from_millis(25)));
            }
        }
    }
}
