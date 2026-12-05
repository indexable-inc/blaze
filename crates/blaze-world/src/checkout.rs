//! A workspace's own files, read from a folder on disk as the names library asks for them (any
//! thread): the one reader of the three that does IO. Each file is read once and held, whole,
//! until the checkout is dropped; so is each read that failed for a reason other than the
//! file's absence, so its cause can cross the seam as a [`Unread`].

use std::boxed::Box as StdBox;
use std::io::ErrorKind;
use std::path::PathBuf;
use std::vec::Vec as StdVec;

use blaze_core::lock::Lock;
use blaze_own::found::{Found, Unread};

use crate::Tree;

/// The checkout at `root`: a path asked for is joined to it.
pub struct Checkout {
    root: PathBuf,
    /// Every file read, whole; a block is never moved or freed while the checkout lives.
    held: Lock<StdVec<StdBox<[u8]>>>,
    /// Every read that failed for a reason other than absence (a permission, the driver), with
    /// the path asked for; never moved or freed while the checkout lives, as `held`.
    failed: Lock<StdVec<StdBox<Failed>>>,
}

/// A read of `path` that failed with `error`.
struct Failed {
    path: StdBox<str>,
    error: std::io::Error,
}

impl Checkout {
    pub fn new(root: PathBuf) -> Checkout {
        Checkout {
            root,
            held: Lock::new("world.checkout.files", StdVec::new()),
            failed: Lock::new("world.checkout.failed", StdVec::new()),
        }
    }

    /// How many files were read, and their bytes.
    pub fn read_so_far(&self) -> (usize, usize) {
        let held = self.held.lock();
        (held.len(), held.iter().map(|b| b.len()).sum())
    }
}

impl Tree for Checkout {
    /// The file's bytes; `Absent` when nothing readable is there (not found, a directory, a
    /// path through a file, or a path with `.` or `..`, which the names library never hands and
    /// which would leave the root); `Unknown` with the OS's error for any other failure (EACCES,
    /// EIO), which is never read as "not in the tree".
    fn source(&self, path: &str) -> Found<&[u8], Unread<'_>> {
        if path.split('/').any(|part| part == ".." || part == ".") {
            return Found::Absent;
        }
        let full = self.root.join(path);
        let bytes: StdBox<[u8]> = match std::fs::read(&full) {
            Ok(bytes) => bytes.into_boxed_slice(),
            Err(error) => {
                return match error.kind() {
                    ErrorKind::NotFound | ErrorKind::IsADirectory | ErrorKind::NotADirectory => Found::Absent,
                    // On Windows, `CreateFileW` on a directory without `FILE_FLAG_BACKUP_SEMANTICS`
                    // returns `ERROR_ACCESS_DENIED` (`PermissionDenied`) rather than `IsADirectory`.
                    #[cfg(windows)]
                    ErrorKind::PermissionDenied if full.is_dir() => Found::Absent,
                    _ => {
                        let mut failed = self.failed.lock();
                        failed.push(StdBox::new(Failed { path: StdBox::from(path), error }));
                        let held: &Failed = failed.last().expect("pushed above");
                        // SAFETY: as for the bytes below: the `Failed` is a `Box` held in
                        // `self.failed` until `self` is dropped and never removed or written, so
                        // it stays at this address for the borrow of `self`.
                        let held: &Failed = unsafe { &*(held as *const Failed) };
                        Found::Unknown(Unread { path: &held.path, why: &held.error })
                    }
                };
            }
        };
        let mut held = self.held.lock();
        held.push(bytes);
        let block: &[u8] = held.last().expect("pushed above");
        // SAFETY: the block is a `Box<[u8]>` held in `self.held` until `self` is dropped and
        // never removed or written; a push may move the `Box` pointers but not the blocks they
        // own, so the bytes stay at this address for the borrow of `self`.
        Found::Known(unsafe { core::slice::from_raw_parts(block.as_ptr(), block.len()) })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A file the OS refuses to read is `Unknown`, never `Absent` (the `.ok()?` this replaced
    /// read it as "not in the tree"); a missing file and a directory stay `Absent`. Removing the
    /// `_ =>` arm's `Unknown` (reading every error as `Absent`) fails the first assertion.
    #[test]
    fn a_refused_read_is_unknown_not_absent() {
        let root = std::env::temp_dir().join(std::format!("blaze-world-checkout-{}", std::process::id()));
        std::fs::create_dir_all(root.join("dir")).expect("a temp folder");
        // The planted refusal is a name too long for the file system (ENAMETOOLONG): a
        // permission bit would not refuse a run as root. A real file system, because the
        // error's kind is the kernel's fact.
        let long: std::string::String = core::iter::repeat_n('x', 4096).collect();
        let checkout = Checkout::new(root.clone());
        assert!(matches!(checkout.source(&long), Found::Unknown(Unread { .. })), "a refused read is unknown");
        assert!(matches!(checkout.source("missing.rs"), Found::Absent));
        assert!(matches!(checkout.source("dir"), Found::Absent));
        assert!(matches!(checkout.source("../escape"), Found::Absent));
        std::fs::remove_dir_all(&root).expect("the temp folder removed");
    }
}
