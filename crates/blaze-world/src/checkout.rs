//! A workspace's own files. Every path has a single answer for the checkout's lifetime,
//! including absence and failed reads. Different files may be read concurrently.

use std::{
    boxed::Box as StdBox,
    collections::BTreeMap,
    io::{Error, ErrorKind},
    path::{Component, Path, PathBuf},
    sync::{Arc, OnceLock},
};

use blaze_core::lock::Lock;
use blaze_own::found::{Found, Unread};

use crate::Tree;

type Slot = OnceLock<Found<StdBox<[u8]>, Failed>>;

/// The checkout at `root`: a path asked for is joined to it.
pub struct Checkout {
    root: PathBuf,
    /// Append-only. The lock protects the index, never a disk read.
    held: Lock<BTreeMap<StdBox<str>, Arc<Slot>>>,
}

struct Failed {
    path: StdBox<str>,
    error: Error,
}

impl Checkout {
    pub fn new(root: PathBuf) -> Checkout {
        Checkout {
            root,
            held: Lock::new("world.checkout.files", BTreeMap::new()),
        }
    }

    /// How many files were read, and their bytes.
    pub fn read_so_far(&self) -> (usize, usize) {
        let held = self.held.lock();
        let mut count = 0;
        let mut total = 0;
        for slot in held.values() {
            if let Some(Found::Known(bytes)) = slot.get() {
                count += 1;
                total += bytes.len();
            }
        }
        (count, total)
    }

    fn slot(&self, path: &str) -> &Slot {
        let mut held = self.held.lock();
        let slot = match held.get(path) {
            Some(slot) => slot,
            None => held.entry(StdBox::from(path)).or_insert_with(|| Arc::new(OnceLock::new())),
        };
        // SAFETY: the index never removes or replaces an Arc. Its allocation therefore
        // lives as long as self even when the tree rebalances. Only shared access to the
        // OnceLock escapes the guard, and the OnceLock synchronizes publication.
        unsafe { &*Arc::as_ptr(slot) }
    }
}

impl Tree for Checkout {
    fn source(&self, path: &str) -> Found<&[u8], Unread<'_>> {
        // PathBuf::join replaces the root on absolute paths and Windows prefixes.
        if path.split('/').any(|part| part.is_empty() || part == ".." || part == ".")
            || Path::new(path).components().any(|part| !matches!(part, Component::Normal(_)))
        {
            return Found::Absent;
        }
        #[cfg(windows)]
        if path.contains('\\') {
            return Found::Absent;
        }
        let answer = self.slot(path).get_or_init(|| {
            let full = self.root.join(path);
            match std::fs::read(&full) {
                Ok(bytes) => Found::Known(bytes.into_boxed_slice()),
                Err(error) => match error.kind() {
                    ErrorKind::NotFound | ErrorKind::IsADirectory | ErrorKind::NotADirectory => Found::Absent,
                    #[cfg(windows)]
                    ErrorKind::PermissionDenied if full.is_dir() => Found::Absent,
                    _ => Found::Unknown(Failed { path: StdBox::from(path), error }),
                },
            }
        });
        match answer {
            Found::Known(bytes) => Found::Known(bytes.as_ref()),
            Found::Absent => Found::Absent,
            Found::Unknown(failed) => Found::Unknown(Unread { path: &failed.path, why: &failed.error }),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checkout_pins_first_answer_and_rejects_absolute_paths() {
        let root = std::env::temp_dir().join(std::format!("blaze-world-pinned-{}", std::process::id()));
        std::fs::create_dir_all(&root).expect("a temp folder");
        let file = root.join("lib.rs");
        std::fs::write(&file, b"first").expect("initial file");
        let checkout = Checkout::new(root.clone());
        assert!(matches!(checkout.source(file.to_str().expect("temp path")), Found::Absent));
        let first = checkout.source("lib.rs").known().unwrap().unwrap();
        std::fs::write(&file, b"changed").expect("replace file");
        assert_eq!(checkout.source("lib.rs").known().unwrap(), Some(first));
        assert_eq!(first, b"first");
        assert_eq!(checkout.read_so_far(), (1, 5));
        std::fs::remove_dir_all(&root).expect("remove temp folder");
    }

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
