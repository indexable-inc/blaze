//! The process's files, as extensions.rs's [`Disk`]: a thin driver over std's file system.
//!
//! On std because bstd's `Fs`/`Dir` asks a `Cx` for every call and harness-browser's CEF callbacks have none (the
//! list is asked from the UI thread inside a CEF task). The bstd piece that would replace it is listed in the report
//! as a gap (`Fs::read_detached`).
use core::alloc::Allocator;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;

use blaze_own::AllocFailure;
use blaze_text::{Put, PutDisplay, Show, Writes};
use harness_proto::OwnedVec;

use crate::extensions::{Disk, Lossy};

/// The process's file system.
pub struct StdDisk;

/// Reading a path or copying its result into the caller's heap failed.
pub enum DiskError {
    Io { doing: &'static str, path: std::path::PathBuf, error: std::io::Error },
    Alloc { path: std::path::PathBuf, error: AllocFailure },
}

impl Show for DiskError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::Io { doing, path, error } => out.str(doing).str(" ").show(&Lossy(path.as_os_str().as_bytes())).str(": ").put_display(error),
            Self::Alloc { path, error } => out.str("copying results for ").show(&Lossy(path.as_os_str().as_bytes())).str(": ").put_display(error),
        };
    }
}

fn path(p: &[u8]) -> &Path {
    Path::new(std::ffi::OsStr::from_bytes(p))
}

fn failed(doing: &'static str, p: &[u8], error: std::io::Error) -> DiskError {
    DiskError::Io { doing, path: path(p).to_path_buf(), error }
}

impl<A: Allocator + Copy> Disk<A> for StdDisk {
    type Error = DiskError;

    fn read(&mut self, p: &[u8], alloc: A) -> Result<Option<OwnedVec<u8, A>>, DiskError> {
        match std::fs::read(path(p)) {
            Ok(b) => OwnedVec::try_from_slice_in(&b, alloc).map(Some).map_err(|error| DiskError::Alloc { path: path(p).to_path_buf(), error }),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(failed("reading", p, e)),
        }
    }

    fn names(&mut self, dir: &[u8], alloc: A) -> Result<Option<OwnedVec<OwnedVec<u8, A>, A>>, DiskError> {
        let rd = match std::fs::read_dir(path(dir)) {
            Ok(rd) => rd,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(failed("reading the directory", dir, e)),
        };
        let mut out = OwnedVec::new_in(alloc);
        let refused = |error| DiskError::Alloc { path: path(dir).to_path_buf(), error };
        for entry in rd {
            let entry = entry.map_err(|e| failed("reading the directory", dir, e))?;
            let name = OwnedVec::try_from_slice_in(entry.file_name().as_bytes(), alloc).map_err(refused)?;
            out.try_push(name).map_err(|r| refused(r.why))?;
        }
        Ok(Some(out))
    }

    fn is_file(&mut self, p: &[u8]) -> bool {
        path(p).is_file()
    }

    fn canonical(&mut self, p: &[u8], alloc: A) -> Result<OwnedVec<u8, A>, DiskError> {
        let abs = std::fs::canonicalize(path(p)).map_err(|e| failed("resolving", p, e))?;
        OwnedVec::try_from_slice_in(abs.as_os_str().as_bytes(), alloc)
            .map_err(|error| DiskError::Alloc { path: path(p).to_path_buf(), error })
    }
}
