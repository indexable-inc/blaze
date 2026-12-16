//! Hold a stable lock across a table's entire read-modify-rename operation.
//! Locking the data file itself would leave waiters on the replaced inode.
use std::{fs::File, io, path::Path};

pub(crate) fn directory(dir: &Path) -> io::Result<File> {
    let dir = if dir.as_os_str().is_empty() { Path::new(".") } else { dir };
    #[cfg(unix)]
    let guard = File::open(dir)?;
    #[cfg(not(unix))]
    let guard = std::fs::OpenOptions::new().create(true).truncate(false).write(true).open(dir.join(".blaze-tables.lock"))?;
    guard.lock()?;
    Ok(guard)
}
