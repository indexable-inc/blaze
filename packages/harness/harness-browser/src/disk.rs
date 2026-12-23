//! The process's files, as extensions.rs's [`Disk`]: a thin driver over std's file system.
//!
//! On std because bstd's `Fs`/`Dir` asks a `Cx` for every call and harness-browser's CEF callbacks have none (the
//! list is asked from the UI thread inside a CEF task). The bstd piece that would replace it is listed in the report
//! as a gap (`Fs::read_detached`).
use core::alloc::Allocator;
use std::io::Read;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;

use blaze_own::AllocFailure;
use blaze_text::{Put, PutDisplay, Show, Writes};
use harness_proto::OwnedVec;

use crate::extensions::{Disk, Lossy};

/// Maximum bytes read from a single profile preferences, manifest, or locale messages file (16 MiB).
pub const MAX_FILE_BYTES: usize = 16 << 20;
/// Maximum directory entries listed from an extensions directory.
pub const MAX_DIR_ENTRIES: usize = 1024;
/// Maximum consecutive EINTR retries during one bounded read.
const MAX_EINTR_RETRIES: usize = 10_000;

/// The process's file system.
pub struct StdDisk;

/// Reading a path or copying its result into the caller's heap failed.
pub enum DiskError {
    Nul { path: std::path::PathBuf },
    NotFile { path: std::path::PathBuf },
    TooLarge { path: std::path::PathBuf, limit: usize },
    TooManyEntries { path: std::path::PathBuf, limit: usize },
    Io { doing: &'static str, path: std::path::PathBuf, error: std::io::Error },
    Alloc { path: std::path::PathBuf, error: AllocFailure },
}

impl Show for DiskError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::Nul { path } => out.str("path ").show(&Lossy(path.as_os_str().as_bytes())).str(" contains a NUL byte"),
            Self::NotFile { path } => out.show(&Lossy(path.as_os_str().as_bytes())).str(" is not a regular file"),
            Self::TooLarge { path, limit } => out
                .show(&Lossy(path.as_os_str().as_bytes()))
                .str(" exceeds the ")
                .int(*limit)
                .str("-byte file read limit"),
            Self::TooManyEntries { path, limit } => out
                .str("directory ")
                .show(&Lossy(path.as_os_str().as_bytes()))
                .str(" exceeds ")
                .int(*limit)
                .str(" entries"),
            Self::Io { doing, path, error } => out.str(doing).str(" ").show(&Lossy(path.as_os_str().as_bytes())).str(": ").put_display(error),
            Self::Alloc { path, error } => out.str("copying results for ").show(&Lossy(path.as_os_str().as_bytes())).str(": ").put_display(error),
        };
    }
}

fn path(p: &[u8]) -> &Path {
    Path::new(std::ffi::OsStr::from_bytes(p))
}

fn check_no_nul(p: &[u8]) -> Result<(), DiskError> {
    if p.contains(&0) {
        return Err(DiskError::Nul { path: path(p).to_path_buf() });
    }
    Ok(())
}

fn failed(doing: &'static str, p: &[u8], error: std::io::Error) -> DiskError {
    DiskError::Io { doing, path: path(p).to_path_buf(), error }
}

/// Read at most `limit` bytes from `reader` into `alloc`, refusing oversized inputs before allocating them.
fn read_bounded<R: Read, A: Allocator>(reader: &mut R, p: &[u8], limit: usize, alloc: A) -> Result<OwnedVec<u8, A>, DiskError> {
    let mut out = OwnedVec::new_in(alloc);
    let mut buf = [0u8; 8192];
    let mut eintr = 0usize;
    loop {
        let n = match reader.read(&mut buf) {
            Ok(0) => return Ok(out),
            Ok(n) => {
                eintr = 0;
                n
            }
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {
                eintr = eintr.saturating_add(1);
                if eintr >= MAX_EINTR_RETRIES {
                    return Err(failed("reading", p, e));
                }
                continue;
            }
            Err(e) => return Err(failed("reading", p, e)),
        };
        let Some(slice) = buf.get(..n) else {
            return Err(failed("reading", p, std::io::ErrorKind::InvalidData.into()));
        };
        if out.len().checked_add(slice.len()).is_none_or(|total| total > limit) {
            return Err(DiskError::TooLarge { path: path(p).to_path_buf(), limit });
        }
        out.try_extend_from_slice(slice)
            .map_err(|error| DiskError::Alloc { path: path(p).to_path_buf(), error })?;
    }
}

impl<A: Allocator + Copy> Disk<A> for StdDisk {
    type Error = DiskError;

    fn read(&mut self, p: &[u8], alloc: A) -> Result<Option<OwnedVec<u8, A>>, DiskError> {
        check_no_nul(p)?;
        // O_NONBLOCK prevents blocking in open() if a malicious entry is a FIFO.
        let flags = i32::from_ne_bytes(blaze_sys::posix::io::OpenFlags::NONBLOCK.bits().to_ne_bytes());
        let mut file = match std::fs::OpenOptions::new().read(true).custom_flags(flags).open(path(p)) {
            Ok(f) => f,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(failed("reading", p, e)),
        };
        let meta = file.metadata().map_err(|e| failed("inspecting", p, e))?;
        if !meta.is_file() {
            return Err(DiskError::NotFile { path: path(p).to_path_buf() });
        }
        let max_u64 = u64::try_from(MAX_FILE_BYTES).unwrap_or(u64::MAX);
        if meta.len() > max_u64 {
            return Err(DiskError::TooLarge { path: path(p).to_path_buf(), limit: MAX_FILE_BYTES });
        }
        read_bounded(&mut file, p, MAX_FILE_BYTES, alloc).map(Some)
    }

    fn names(&mut self, dir: &[u8], alloc: A) -> Result<Option<OwnedVec<OwnedVec<u8, A>, A>>, DiskError> {
        check_no_nul(dir)?;
        let rd = match std::fs::read_dir(path(dir)) {
            Ok(rd) => rd,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(failed("reading the directory", dir, e)),
        };
        let mut out = OwnedVec::new_in(alloc);
        let refused = |error| DiskError::Alloc { path: path(dir).to_path_buf(), error };
        for entry in rd {
            if out.len() >= MAX_DIR_ENTRIES {
                return Err(DiskError::TooManyEntries { path: path(dir).to_path_buf(), limit: MAX_DIR_ENTRIES });
            }
            let entry = entry.map_err(|e| failed("reading the directory", dir, e))?;
            let name = OwnedVec::try_from_slice_in(entry.file_name().as_bytes(), alloc).map_err(refused)?;
            out.try_push(name).map_err(|r| refused(r.why))?;
        }
        Ok(Some(out))
    }

    fn is_file(&mut self, p: &[u8]) -> bool {
        !p.contains(&0) && path(p).is_file()
    }

    fn canonical(&mut self, p: &[u8], alloc: A) -> Result<OwnedVec<u8, A>, DiskError> {
        check_no_nul(p)?;
        let abs = std::fs::canonicalize(path(p)).map_err(|e| failed("resolving", p, e))?;
        OwnedVec::try_from_slice_in(abs.as_os_str().as_bytes(), alloc)
            .map_err(|error| DiskError::Alloc { path: path(p).to_path_buf(), error })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::testing::TestHeap;

    #[test]
    fn read_bounded_enforces_exact_limit_and_refuses_oversized() -> Result<(), blaze_text::Shown<DiskError>> {
        let exact = [b'a'; 64];
        let got = read_bounded(&mut &exact[..], b"/exact", 64, TestHeap).map_err(blaze_text::Shown)?;
        assert_eq!(got.as_slice(), &exact);

        let too_big = [b'b'; 65];
        assert!(matches!(
            read_bounded(&mut &too_big[..], b"/too_big", 64, TestHeap),
            Err(DiskError::TooLarge { limit: 64, .. })
        ));

        let mut infinite = std::io::repeat(b'z');
        assert!(matches!(
            read_bounded(&mut infinite, b"/dev/zero", 128, TestHeap),
            Err(DiskError::TooLarge { limit: 128, .. })
        ));
        Ok(())
    }

    #[test]
    fn nul_byte_paths_are_refused() {
        let mut d = StdDisk;
        assert!(matches!(d.read(b"/tmp/a\0b", TestHeap), Err(DiskError::Nul { .. })));
        assert!(matches!(d.names(b"/tmp/a\0b", TestHeap), Err(DiskError::Nul { .. })));
        assert!(matches!(d.canonical(b"/tmp/a\0b", TestHeap), Err(DiskError::Nul { .. })));
        assert!(!<StdDisk as Disk<TestHeap>>::is_file(&mut d, b"/tmp/a\0b"));
    }

    #[test]
    fn directory_read_is_refused_as_not_file() {
        let dir = std::env::temp_dir();
        let res = StdDisk.read(dir.as_os_str().as_bytes(), TestHeap);
        assert!(matches!(res, Err(DiskError::NotFile { .. })));
    }
}
