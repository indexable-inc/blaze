//! The process's files, as extensions.rs's [`Disk`]: a thin driver over std's file system.
//!
//! On std because bstd's `Fs`/`Dir` asks a `Cx` for every call and harness-browser's CEF callbacks have none (the
//! list is asked from the UI thread inside a CEF task). The bstd piece that would replace it is listed in the report
//! as a gap (`Fs::read_detached`).
use std::os::unix::ffi::OsStrExt;
use std::path::Path;

use blaze_text::{Put, PutDisplay, Show, Writes};

use core::alloc::Allocator;
use harness_proto::OwnedVec;
use crate::extensions::{Disk, Lossy};

/// The process's file system.
pub struct StdDisk;

/// A file system call that failed: what was done, to which path, and the OS's error.
pub struct DiskError {
    pub doing: &'static str,
    pub path: std::path::PathBuf,
    pub error: std::io::Error,
}

impl Show for DiskError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str(self.doing).str(" ").show(&Lossy(self.path.as_os_str().as_bytes())).str(": ").put_display(&self.error);
    }
}

fn path(p: &[u8]) -> &Path {
    Path::new(std::ffi::OsStr::from_bytes(p))
}

fn failed(doing: &'static str, p: &[u8], error: std::io::Error) -> DiskError {
    DiskError { doing, path: path(p).to_path_buf(), error }
}

fn copy<A: Allocator + Copy>(b: &[u8], alloc: A) -> OwnedVec<u8, A> {
    let mut v = OwnedVec::with_capacity_in(b.len().min(64 * 1024), alloc);
    v.extend_from_slice(b);
    v
}

impl<A: Allocator + Copy> Disk<A> for StdDisk {
    type Error = DiskError;

    fn read(&mut self, p: &[u8], alloc: A) -> Result<Option<OwnedVec<u8, A>>, DiskError> {
        match std::fs::read(path(p)) {
            Ok(b) => Ok(Some(copy(&b, alloc))),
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
        for entry in rd {
            let entry = entry.map_err(|e| failed("reading the directory", dir, e))?;
            out.push(copy(entry.file_name().as_bytes(), alloc));
        }
        Ok(Some(out))
    }

    fn is_file(&mut self, p: &[u8]) -> bool {
        path(p).is_file()
    }

    fn canonical(&mut self, p: &[u8], alloc: A) -> Result<OwnedVec<u8, A>, DiskError> {
        let abs = std::fs::canonicalize(path(p)).map_err(|e| failed("resolving", p, e))?;
        Ok(copy(abs.as_os_str().as_bytes(), alloc))
    }
}
