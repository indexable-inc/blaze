//! Hold a stable lock across a table's entire read-modify-rename operation.
//! Locking the data file itself would leave waiters on the replaced inode.
//! The OS releases the lock on close or process exit. Never unlink the sidecar.
use std::{fs::File, io, path::Path};

pub(crate) fn directory(dir: &Path) -> io::Result<File> {
    let dir = if dir.as_os_str().is_empty() { Path::new(".") } else { dir };
    // Opening a FIFO as a directory lock would block before reaching lock().
    if !dir.metadata()?.is_dir() {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "expected a lock directory"));
    }
    #[cfg(unix)]
    let guard = File::open(dir)?;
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
    guard.lock()?;
    Ok(guard)
}
