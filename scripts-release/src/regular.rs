#![forbid(unsafe_code)]

//! Bind a release input to the regular file seen during the directory walk.

use std::{fs, path::Path};

pub(crate) fn same_file(expected: &fs::Metadata, actual: &fs::Metadata) -> bool {
    if !expected.is_file() || !actual.is_file() || expected.len() != actual.len() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let identity = |m: &fs::Metadata| (m.dev(), m.ino(), m.ctime(), m.ctime_nsec(), m.mtime(), m.mtime_nsec());
        identity(expected) == identity(actual)
    }
    #[cfg(windows)]
    {
        // Stable Windows std exposes timestamps but no file index.
        use std::os::windows::fs::MetadataExt;
        let identity = |m: &fs::Metadata| (m.creation_time(), m.last_write_time(), m.file_attributes());
        identity(expected) == identity(actual)
    }
    #[cfg(not(any(unix, windows)))]
    {
        matches!((expected.modified(), actual.modified()), (Ok(a), Ok(b)) if a == b)
    }
}

pub(crate) fn open_regular(path: &Path, expected: &fs::Metadata) -> Result<fs::File, String> {
    if !expected.is_file() {
        return Err(format!("{}: expected a regular file", path.display()));
    }
    let mut options = fs::OpenOptions::new();
    options.read(true);
    // A replacement FIFO would block before we could inspect the descriptor.
    // O_NOFOLLOW | O_NONBLOCK from blaze-sys posix/io/fd.rs and linux/fs.rs.
    #[cfg(any(
        target_os = "macos",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    ))]
    {
        use std::os::unix::fs::OpenOptionsExt;
        #[cfg(target_os = "macos")]
        options.custom_flags(0x0100 | 0x0004);
        #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
        options.custom_flags(0o100000 | 0o4000);
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        options.custom_flags(0o400000 | 0o4000);
    }
    let file = options.open(path).map_err(|e| format!("opening {}: {e}", path.display()))?;
    let actual = file.metadata().map_err(|e| format!("stat open {}: {e}", path.display()))?;
    let current = fs::symlink_metadata(path).map_err(|e| format!("stat {}: {e}", path.display()))?;
    if !same_file(expected, &actual) || !same_file(&actual, &current) {
        return Err(format!("{}: file changed before opening", path.display()));
    }
    Ok(file)
}
