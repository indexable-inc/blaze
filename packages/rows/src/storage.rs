//! Publish only complete files. Temporary names belong to the writer that created them.
use crate::Error;
use crate::files::{Disk, RealDisk, at};
use std::fs;
use std::io::{ErrorKind, Write};
use std::path::{Path, PathBuf};

pub trait Storage: Disk {
    fn load(&self, path: &Path) -> Result<Vec<u8>, Error>;
    /// Create exclusively. On failure leave no new file behind.
    fn create(&self, path: &Path, bytes: &[u8]) -> Result<(), Error>;
    fn rename(&self, from: &Path, to: &Path) -> Result<(), Error>;
    fn remove(&self, path: &Path) -> Result<(), Error>;
}

fn regular(path: &Path) -> Result<fs::Metadata, Error> {
    let info = fs::symlink_metadata(path)?;
    if !info.is_file() {
        return Err(Error::new(ErrorKind::InvalidInput, "expected a regular file"));
    }
    Ok(info)
}

impl Storage for RealDisk {
    fn load(&self, path: &Path) -> Result<Vec<u8>, Error> {
        regular(path)?;
        fs::read(path)
    }

    fn create(&self, path: &Path, bytes: &[u8]) -> Result<(), Error> {
        let mut options = fs::OpenOptions::new();
        options.write(true).create_new(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            options.mode(0o600);
        }
        let mut file = options.open(path)?;
        if let Err(error) = file.write_all(bytes).and_then(|_| file.sync_all()) {
            drop(file);
            self.remove(path)?;
            return Err(error);
        }
        Ok(())
    }

    fn rename(&self, from: &Path, to: &Path) -> Result<(), Error> {
        match regular(to) {
            Ok(info) => {
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt;
                    let mode = info.permissions().mode() & 0o777;
                    fs::File::open(from)?.set_permissions(fs::Permissions::from_mode(mode))?;
                }
            }
            Err(error) if error.kind() == ErrorKind::NotFound => {}
            Err(error) => return Err(error),
        }
        fs::rename(from, to)
    }

    fn remove(&self, path: &Path) -> Result<(), Error> {
        fs::remove_file(path)
    }
}

pub fn read(path: &str) -> Result<String, Error> {
    let path = Path::new(path);
    let bytes = RealDisk.load(path).map_err(|error| at(path, error))?;
    String::from_utf8(bytes)
        .map_err(|_| at(path, Error::new(ErrorKind::InvalidData, "expected UTF-8 text")))
}

pub fn write(path: &str, text: &str) -> Result<(), Error> {
    publish(&RealDisk, Path::new(path), None, text)
}

pub(crate) fn write_error(path: &Path, error: Error) -> Error {
    if error.kind() == ErrorKind::PermissionDenied {
        return at(
            path,
            Error::new(
                error.kind(),
                error.to_string()
                    + " (writing needs --grant fs=rw:PATH for the containing directory)",
            ),
        );
    }
    at(path, error)
}

pub(crate) fn verify(disk: &impl Storage, path: &Path, before: &str) -> Result<(), Error> {
    if disk.load(path)? != before.as_bytes() {
        return Err(Error::other("file changed since it was read"));
    }
    Ok(())
}

pub(crate) fn publish(
    disk: &impl Storage,
    path: &Path,
    expected: Option<&str>,
    text: &str,
) -> Result<(), Error> {
    let temp = stage(disk, path, text)?;
    let result = (|| {
        if let Some(before) = expected {
            verify(disk, path, before)?;
        }
        disk.rename(&temp, path)
    })();
    if let Err(error) = result {
        disk.remove(&temp).map_err(|cleanup| write_error(&temp, cleanup))?;
        return Err(write_error(path, error));
    }
    Ok(())
}

pub(crate) fn stage(disk: &impl Storage, path: &Path, text: &str) -> Result<PathBuf, Error> {
    let Some(name) = path.file_name() else {
        return Err(at(path, Error::new(ErrorKind::InvalidInput, "expected a file name")));
    };
    // Keep even a new destination distinct on case-insensitive filesystems.
    let prefix = if name.as_encoded_bytes().starts_with(b".") { "blaze-" } else { ".blaze-" };
    for index in 0..128 {
        let temp = path.with_file_name(String::from(prefix) + &index.to_string() + ".tmp");
        match disk.create(&temp, text.as_bytes()) {
            Err(error) if error.kind() == ErrorKind::AlreadyExists => continue,
            Err(error) => return Err(write_error(path, error)),
            Ok(()) => return Ok(temp),
        }
    }
    Err(at(path, Error::new(ErrorKind::AlreadyExists, "no free temporary file name")))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn refused_write_names_the_target_and_directory_grant() {
        let error = write_error(Path::new("a.txt"), ErrorKind::PermissionDenied.into());
        let text = error.to_string();
        assert!(text.contains("a.txt") && text.contains("--grant fs=rw:PATH"));
    }
}
