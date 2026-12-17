//! Publish a complete generated file with one same-directory rename or hard link.
//! Shared by the standalone scripts and their blaze_scripts modules.
use std::{
    fs::{self, OpenOptions},
    io::{self, Write},
    path::Path,
    sync::atomic::{AtomicUsize, Ordering},
};

/// Own the temporary name until rename or explicit error cleanup. During
/// unwinding there is no caller to return a second error to.
struct Pending<'a>(Option<&'a Path>);

impl Drop for Pending<'_> {
    fn drop(&mut self) {
        if let Some(path) = self.0.take() {
            if let Err(error) = fs::remove_file(path) {
                drop(writeln!(io::stderr().lock(), "removing {}: {error}", path.display()));
            }
        }
    }
}

pub(crate) fn write(path: &Path, bytes: &[u8]) -> io::Result<()> {
    write_with(path, |file| file.write_all(bytes))
}

/// Stream a generated file without buffering the entire output in memory.
/// A producer error leaves the destination untouched and triggers staging cleanup.
pub(crate) fn write_with(
    path: &Path,
    emit: impl FnOnce(&mut fs::File) -> io::Result<()>,
) -> io::Result<()> {
    publish_with(path, true, emit)
}

/// With replacement disabled, only the hard link can claim the destination.
/// Another writer may have won since the initial metadata lookup.
pub(crate) fn publish_with(
    path: &Path,
    replace: bool,
    emit: impl FnOnce(&mut fs::File) -> io::Result<()>,
) -> io::Result<()> {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    if path.file_name().is_none() {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "missing destination name"));
    }
    let permissions = match fs::symlink_metadata(path) {
        Ok(_) if !replace => return Err(io::Error::from(io::ErrorKind::AlreadyExists)),
        Ok(meta) if meta.is_file() && !meta.permissions().readonly() => Some(meta.permissions()),
        Ok(_) => return Err(io::Error::new(io::ErrorKind::PermissionDenied, "expected a writable regular file")),
        Err(e) if e.kind() == io::ErrorKind::NotFound => None,
        Err(e) => return Err(e),
    };
    // Stale names from a reused PID must not keep a table locked indefinitely.
    let mut attempts = 128;
    let (tmp, mut file) = loop {
        if attempts == 0 {
            // In first-snapshot mode AlreadyExists identifies the destination alone.
            let kind = if replace { io::ErrorKind::AlreadyExists } else { io::ErrorKind::Other };
            return Err(io::Error::new(kind, format!("no free temporary name after 128 attempts for {}", path.display())));
        }
        attempts -= 1;
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let tmp = path.with_file_name(format!(".blaze-write-{}-{id}", std::process::id()));
        if tmp == path {
            continue;
        }
        let mut options = OpenOptions::new();
        options.write(true).create_new(true);
        #[cfg(unix)]
        if permissions.is_some() {
            use std::os::unix::fs::OpenOptionsExt;
            options.mode(0o600);
        }
        match options.open(&tmp) {
            Ok(file) => break (tmp, file),
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e),
        }
    };
    let mut pending = Pending(Some(&tmp));
    let publish = || -> io::Result<()> {
        emit(&mut file)?;
        if let Some(mode) = permissions {
            file.set_permissions(mode)?;
        }
        file.sync_all()?;
        drop(file);
        if replace {
            fs::rename(&tmp, path)
        } else {
            fs::hard_link(&tmp, path)
        }
    };
    let result = publish();
    // Never retry removal by name after the path could have been reused.
    pending.0 = None;
    if let Err(e) = result {
        if let Err(cleanup) = fs::remove_file(&tmp) {
            return Err(io::Error::new(e.kind(), format!("{e}; removing {}: {cleanup}", tmp.display())));
        }
        return Err(e);
    }
    if !replace {
        fs::remove_file(&tmp).map_err(|e| io::Error::new(
            e.kind(),
            format!("published {} but failed to remove {}: {e}", path.display(), tmp.display()),
        ))?;
    }
    Ok(())
}
