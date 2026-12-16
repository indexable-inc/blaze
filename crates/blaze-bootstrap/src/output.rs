//! Filesystem boundary for the Stage-1 driver's linked image.

use std::fs;
use std::io;
use std::path::Path;

#[cfg(not(mblaze))]
pub fn write_executable(path: &Path, bytes: &[u8]) -> io::Result<()> {
    use core::sync::atomic::{AtomicUsize, Ordering};
    use std::io::Write as _;

    static TMP_SEQ: AtomicUsize = AtomicUsize::new(0);
    let (Some(parent), Some(_)) = (path.parent(), path.file_name()) else {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "missing executable filename"));
    };
    let (tmp, mut file) = loop {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp = parent.join(format!(".blaze-tmp.{}.{seq}", std::process::id()));
        if tmp == path {
            continue;
        }
        match fs::File::create_new(&tmp) {
            Ok(file) => break (tmp, file),
            Err(err) if err.kind() == io::ErrorKind::AlreadyExists => {}
            Err(err) => return Err(err),
        }
    };
    let written = file.write_all(bytes);
    #[cfg(unix)]
    let written = written.and_then(|()| {
        use std::os::unix::fs::PermissionsExt as _;
        file.set_permissions(fs::Permissions::from_mode(0o755))
    });
    drop(file);
    if let Err(err) = written.and_then(|()| fs::rename(&tmp, path)) {
        if let Err(cleanup) = fs::remove_file(&tmp) {
            if cleanup.kind() != io::ErrorKind::NotFound {
                return Err(io::Error::new(
                    err.kind(),
                    format!("{err}. Could not remove {} ({cleanup})", tmp.display()),
                ));
            }
        }
        return Err(err);
    }
    Ok(())
}

#[cfg(mblaze)]
pub fn write_executable(path: &Path, bytes: &[u8]) -> io::Result<()> {
    // Stage-0 lacks rename and create_new, so it must still unlink before writing.
    // A truncated Mach-O can retain the old vnode's cached signature on macOS.
    // Give each linked image its own inode, even when reusing the same -o path.
    match fs::remove_file(path) {
        Ok(()) => {}
        Err(err) if err.kind() == io::ErrorKind::NotFound => {}
        Err(err) => return Err(err),
    }
    fs::write(path, bytes)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        let mut perms = fs::metadata(path)?.permissions();
        perms.set_mode(0o755);
        fs::set_permissions(path, perms)?;
    }
    Ok(())
}

#[cfg(all(test, not(mblaze)))]
mod tests {
    use super::*;

    #[cfg(unix)]
    #[test]
    fn replacement_publishes_a_fresh_executable() -> io::Result<()> {
        use std::os::unix::fs::MetadataExt as _;

        let root = std::env::temp_dir().join(format!("bootstrap-output-{}", std::process::id()));
        fs::create_dir(&root)?;
        let path = root.join("app.debug.bin");
        fs::write(&path, b"old image")?;
        let old = fs::File::open(&path)?;
        write_executable(&path, b"new")?;
        let published = fs::metadata(&path)?;
        assert_eq!(fs::read(&path)?, b"new");
        assert_eq!(published.mode() & 0o7777, 0o755);
        assert_ne!(published.ino(), old.metadata()?.ino());
        fs::remove_file(&path)?;
        fs::remove_dir(root)
    }

    #[test]
    fn failed_rename_preserves_destination_and_removes_temporary_file() -> io::Result<()> {
        let root = std::env::temp_dir().join(format!("bootstrap-rename-{}", std::process::id()));
        fs::create_dir(&root)?;
        let path = root.join("app");
        fs::create_dir(&path)?;
        assert!(write_executable(&path, b"new").is_err());
        fs::remove_dir(&path)?;
        // This succeeds only if the sibling temporary file was removed.
        fs::remove_dir(root)
    }
}
