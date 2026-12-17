#![forbid(unsafe_code)]

//! Atomic replacement in a caller-controlled directory. Safe std has no
//! descriptor-relative rename, so the directory must stay under caller control.

use std::{
    fs,
    io::{self, Write},
    path::{Path, PathBuf},
    time::{SystemTime, UNIX_EPOCH},
};

use crate::regular::same_file;

fn parent(path: &Path) -> Result<&Path, String> {
    match path.parent() {
        Some(dir) if dir.as_os_str().is_empty() => Ok(Path::new(".")),
        Some(dir) => Ok(dir),
        None => Err(format!("{}: missing parent directory", path.display())),
    }
}

/// Directory fsync is available on Unix. Other hosts retain file sync and rename.
pub(crate) fn sync_dir(dir: &Path) -> Result<(), String> {
    #[cfg(unix)]
    fs::File::open(dir).and_then(|file| file.sync_all())
        .map_err(|e| format!("syncing directory {}: {e}", dir.display()))?;
    #[cfg(not(unix))]
    let _ = dir;
    Ok(())
}

/// Sync each new directory entry before placing anything below it.
pub(crate) fn create_dir_all(path: &Path) -> Result<(), String> {
    let mut missing = Vec::new();
    let mut dir = path;
    loop {
        match fs::symlink_metadata(dir) {
            Ok(meta) if meta.is_dir() => break,
            Ok(_) => return Err(format!("{}: expected a directory", dir.display())),
            Err(e) if e.kind() == io::ErrorKind::NotFound && dir.file_name().is_some() => {
                missing.push(dir);
                dir = parent(dir)?;
            }
            Err(e) => return Err(format!("stat {}: {e}", dir.display())),
        }
    }
    for child in missing.into_iter().rev() {
        if let Err(e) = fs::create_dir(child) {
            if e.kind() != io::ErrorKind::AlreadyExists {
                return Err(format!("creating {}: {e}", child.display()));
            }
            let meta = fs::symlink_metadata(child)
                .map_err(|stat| format!("creating {}: {e}; stat: {stat}", child.display()))?;
            if !meta.is_dir() {
                return Err(format!("{}: expected a directory", child.display()));
            }
        }
        sync_dir(parent(child)?)?;
    }
    Ok(())
}

fn destination(path: &Path) -> Result<(), String> {
    match fs::symlink_metadata(path) {
        Ok(meta) if meta.is_file() => Ok(()),
        Ok(_) => Err(format!("{}: refusing to replace non-regular file", path.display())),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(format!("stat {}: {e}", path.display())),
    }
}

#[must_use]
pub(crate) struct Staged {
    pending: Pending,
    synced: fs::Metadata,
}

struct Pending {
    file: fs::File,
    part: PathBuf,
    target: PathBuf,
    published: bool,
}

pub(crate) fn stage(
    path: &Path,
    write: impl FnOnce(&mut fs::File) -> Result<(), String>,
) -> Result<Staged, String> {
    let dir = parent(path)?;
    if !fs::symlink_metadata(dir).map_err(|e| format!("stat {}: {e}", dir.display()))?.is_dir() {
        return Err(format!("{}: expected a directory", dir.display()));
    }
    destination(path)?;
    let stamp = SystemTime::now().duration_since(UNIX_EPOCH)
        .map_err(|e| format!("temporary file timestamp: {e}"))?.as_nanos();
    for attempt in 0..64 {
        let part = path.with_extension(format!("{}.{stamp}.{attempt}.part", std::process::id()));
        match fs::OpenOptions::new().read(true).write(true).create_new(true).open(&part) {
            Ok(file) => {
                let mut pending = Pending { file, part, target: path.to_owned(), published: false };
                write(&mut pending.file)?;
                pending.file.sync_all().map_err(|e| format!("syncing {}: {e}", pending.part.display()))?;
                let synced = pending.verify_part()?;
                return Ok(Staged { pending, synced });
            }
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
            Err(e) => return Err(format!("creating {}: {e}", part.display())),
        }
    }
    Err(format!("{}: all temporary names occupied", path.display()))
}

impl Pending {
    fn verify_part(&self) -> Result<fs::Metadata, String> {
        let named = fs::symlink_metadata(&self.part).map_err(|e| format!("stat {}: {e}", self.part.display()))?;
        let held = self.file.metadata().map_err(|e| format!("stat staged file: {e}"))?;
        if !same_file(&held, &named) {
            return Err(format!("{}: temporary file replaced", self.part.display()));
        }
        Ok(named)
    }
}

impl Staged {
    pub(crate) fn publish(self) -> Result<(), String> {
        let Self { mut pending, synced } = self;
        destination(&pending.target)?;
        if !same_file(&synced, &pending.verify_part()?) {
            return Err(format!("{}: staged file changed", pending.part.display()));
        }
        fs::rename(&pending.part, &pending.target)
            .map_err(|e| format!("renaming {} to {}: {e}", pending.part.display(), pending.target.display()))?;
        pending.published = true;
        sync_dir(parent(&pending.target)?).map_err(|e| format!("{} published, {e}", pending.target.display()))
    }
}

impl Drop for Pending {
    fn drop(&mut self) {
        if self.published {
            return;
        }
        if let Err(error) = self.verify_part().and_then(|_| {
            fs::remove_file(&self.part).map_err(|e| format!("removing {}: {e}", self.part.display()))
        }) {
            let _ = writeln!(io::stderr(), "staging cleanup: {error}");
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{create_dir_all, fs, stage};
    use blaze_script::TempDir;
    use std::io::Write;

    #[test]
    fn simultaneous_stages_publish_or_clean_up_independently() -> Result<(), String> {
        let tmp = TempDir::new("release-stage").map_err(|e| e.to_string())?;
        let dir = tmp.path().join("a/b");
        create_dir_all(&dir)?;
        let path = dir.join("asset");
        let first = stage(&path, |file| file.write_all(b"one").map_err(|e| e.to_string()))?;
        let second = stage(&path, |file| file.write_all(b"two").map_err(|e| e.to_string()))?;
        assert_ne!(first.pending.part, second.pending.part);
        assert!(!path.exists());
        first.publish()?;
        drop(second);
        assert!(stage(&path, |_| Err("write failed".to_owned())).is_err());
        assert_eq!(fs::read(&path).map_err(|e| e.to_string())?, b"one");
        assert_eq!(fs::read_dir(dir).map_err(|e| e.to_string())?.count(), 1);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn refuses_replaced_stage_and_leaves_foreign_file_alone() -> Result<(), String> {
        let tmp = TempDir::new("release-replace").map_err(|e| e.to_string())?;
        let path = tmp.path().join("asset");
        let staged = stage(&path, |_| Ok(()))?;
        let part = staged.pending.part.clone();
        fs::remove_file(&part).map_err(|e| e.to_string())?;
        fs::write(&part, b"foreign").map_err(|e| e.to_string())?;
        assert!(staged.publish().is_err());
        assert!(!path.exists());
        assert_eq!(fs::read(part).map_err(|e| e.to_string())?, b"foreign");
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn revalidates_target_and_staged_bytes_before_rename() -> Result<(), String> {
        let tmp = TempDir::new("release-revalidate").map_err(|e| e.to_string())?;
        let path = tmp.path().join("asset");
        let staged = stage(&path, |_| Ok(()))?;
        fs::write(&staged.pending.part, b"changed").map_err(|e| e.to_string())?;
        assert!(staged.publish().is_err());
        assert!(!path.exists());

        let staged = stage(&path, |_| Ok(()))?;
        std::os::unix::fs::symlink("other", &path).map_err(|e| e.to_string())?;
        assert!(staged.publish().is_err());
        assert!(path.is_symlink());
        assert_eq!(fs::read_dir(tmp.path()).map_err(|e| e.to_string())?.count(), 1);
        Ok(())
    }
}
