//! A small file of `u64` words mapped shared by every process that opens it, with waits and
//! wakes on its words across processes: the driver of a ledger every blaze process of one user
//! counts in (`blaze_graph::shared_ledger`), with no daemon to own it.
//!
//! [`Shared::open_or_create`] opens the file, or makes it: the first process writes the whole
//! file (its header, then zeros) under a name of its own and links it into place, so every
//! process that opens the file sees it whole, and of two first processes one link wins and the
//! other opens the winner's. A file of another length, of another header identity (magic,
//! layout) or of another user is a typed error naming the file, and is never truncated or
//! written: a blaze of another layout keeps its own file (the layout is in the name), and a file
//! that is no ledger is for the person to remove.
//!
//! [`Shared::wait`] sleeps while a word's low 32 bits hold a value, until a [`Shared::wake_all`]
//! of that word from any process or a deadline, through the one deadline wait's shared-address
//! wait ([`crate::wait::wait_shared`] and [`crate::wait::wake_shared`], rule deadline-waits):
//! the futex or address wait without its private flag, keyed by the mapping, an absolute
//! deadline recomputed from the clock before every call. This module makes no wait of its own.

use std::{
    ffi::OsString,
    fmt,
    fs::{File, OpenOptions},
    io::{self, Write as _},
    os::unix::fs::{MetadataExt as _, OpenOptionsExt as _},
    path::{Path, PathBuf},
    ptr::NonNull,
    sync::atomic::AtomicU64,
};

use blaze_sys::posix::{io::{MapFlags, Prot, munmap}, thread::geteuid};
use crate::wait::{Clock, Deadline, WaitError, Waited};

#[cfg(not(target_endian = "little"))]
compile_error!("the shared file's words are little-endian, and a wait reads a word's low half at its address");

const WORD: usize = size_of::<u64>();

/// A file of words mapped shared: what every process that opened it reads and writes.
pub struct Shared {
    words: NonNull<AtomicU64>,
    layout: core::alloc::Layout,
    path: PathBuf,
}

// SAFETY: the mapping is the process's until `Drop` unmaps it, and the words are atomics: any
// thread may read and write them through `&self`.
unsafe impl Send for Shared {}
// SAFETY: as above.
unsafe impl Sync for Shared {}

impl Shared {
    /// Opens the file `path` of `len` words and maps it shared, or makes it: written whole under
    /// a name of this process's (`initial`, then zeros, mode 0600), then linked into place. Its
    /// first `identity` words must be `initial`'s, its length `len` words and its owner this
    /// user; otherwise a typed error names the file, which is left as it is.
    pub fn open_or_create(
        path: &Path,
        initial: &[u64],
        len: usize,
        identity: usize,
    ) -> Result<Shared, SharedError> {
        let error = |why| SharedError {
            // alloc: the path an error names, once an error
            path: path.to_path_buf(),
            why,
        };
        let io = |op: &'static str| move |source: io::Error| error(SharedWhy::Io { op, source });
        if len == 0 || initial.len() > len || identity > initial.len() {
            return Err(io("size the mapping")(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("a shared file of {len} words with {} initial and {identity} identity words", initial.len()),
            )));
        }
        // Check both multiplication and the isize::MAX bound of from_raw_parts
        // before creating a file or interpreting an existing one.
        let layout = core::alloc::Layout::array::<AtomicU64>(len).map_err(|_| {
            io("size the mapping")(io::Error::new(io::ErrorKind::InvalidInput, "too many shared words"))
        })?;
        let file = match open(path) {
            Ok(file) => file,
            Err(missing) if missing.kind() == io::ErrorKind::NotFound => {
                create(path, initial, layout).map_err(io("create"))?;
                open(path).map_err(io("open the file just made"))?
            }
            Err(other) => return Err(io("open")(other)),
        };
        let meta = file.metadata().map_err(io("stat"))?;
        let mine = geteuid();
        if meta.uid() != mine {
            return Err(error(SharedWhy::Owner { uid: meta.uid(), mine }));
        }
        let want = crate::wide_len(layout.size());
        if meta.len() != want {
            return Err(error(SharedWhy::Length { bytes: meta.len(), want }));
        }
        // alloc: the path the file's errors name, once it is opened
        let owned_path = path.to_path_buf();
        let words = map(&file, layout).map_err(io("mmap"))?;
        let shared = Shared { words, layout, path: owned_path };
        for (word, (&want, mapped)) in initial.iter().zip(shared.words()).take(identity).enumerate() {
            let found = mapped.load(core::sync::atomic::Ordering::SeqCst);
            if found != want {
                return Err(error(SharedWhy::Identity { word, found, want }));
            }
        }
        Ok(shared)
    }

    /// The mapped words.
    pub fn words(&self) -> &[AtomicU64] {
        // SAFETY: the checked array layout is mapped read/write until Drop, page aligned.
        unsafe { core::slice::from_raw_parts(self.words.as_ptr(), self.layout.size() / WORD) }
    }

    pub fn path(&self) -> &Path {
        &self.path
    }

    /// Sleeps while word `index`'s low 32 bits hold `expected`, until a [`Shared::wake_all`] of
    /// it from any process that mapped the file, or `deadline` on `clock`. `Ready` when woken or
    /// when the word no longer held `expected`; the caller looks at it again either way.
    pub fn wait(
        &self,
        what: &'static str,
        index: usize,
        expected: u32,
        deadline: Deadline,
        clock: &impl Clock,
    ) -> Result<Waited<()>, WaitError> {
        let word = self.words().get(index).ok_or_else(|| {
            WaitError::io(what, io::Error::new(io::ErrorKind::InvalidInput, "shared word index out of bounds"))
        })?;
        crate::wait::wait_shared(what, word, expected, deadline, clock)
    }

    /// Wakes every thread of every process sleeping on word `index`. An index
    /// outside this mapping has no waiters.
    pub fn wake_all(&self, index: usize) {
        if let Some(word) = self.words().get(index) {
            crate::wait::wake_shared(word);
        }
    }
}

impl Drop for Shared {
    fn drop(&mut self) {
        // SAFETY: the mapping `map` made, of this length, unmapped once; no `&` to its words
        // outlives `self`.
        _ = unsafe { munmap(self.words.cast(), self.layout.size()) };
    }
}

fn open(path: &Path) -> io::Result<File> {
    OpenOptions::new().read(true).write(true).open(path)
}

/// Writes the whole file under a name of this process's, then links it into place: a file at
/// `path` is never seen part-written. A link that finds one there lost the race to another
/// first process, whose file is the one.
fn create(path: &Path, initial: &[u64], layout: core::alloc::Layout) -> io::Result<()> {
    // Another thread can be creating the same file. Only clean up a name we
    // exclusively acquired, even if a previous process left one behind.
    let pid = blaze_sys::posix::thread::getpid();
    let mut attempt = 0u64;
    let (temp, mut file) = loop {
        let mut temp = OsString::from(path.as_os_str());
        // alloc: one candidate name per exclusive open
        temp.push(if attempt == 0 { format!(".{pid}.new") } else { format!(".{pid}.{attempt}.new") });
        let temp = PathBuf::from(temp);
        match OpenOptions::new().write(true).create_new(true).mode(0o600).open(&temp) {
            Ok(file) => break (temp, file),
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {
                attempt = attempt.checked_add(1).ok_or(error)?;
            }
            Err(error) => return Err(error),
        }
    };
    let written = (|| {
        // alloc: the file's bytes, once the file is made (a page)
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(layout.size()).map_err(io::Error::other)?;
        bytes.resize(layout.size(), 0u8);
        for (chunk, word) in bytes.chunks_exact_mut(WORD).zip(initial) {
            chunk.copy_from_slice(&word.to_le_bytes());
        }
        file.write_all(&bytes)?;
        match std::fs::hard_link(&temp, path) {
            Ok(()) => Ok(()),
            Err(raced) if raced.kind() == io::ErrorKind::AlreadyExists => Ok(()),
            Err(other) => Err(other),
        }
    })();
    let removed = std::fs::remove_file(&temp);
    written?;
    removed
}

fn map(file: &File, layout: core::alloc::Layout) -> io::Result<NonNull<AtomicU64>> {
    use std::os::fd::AsRawFd as _;
    // SAFETY: a new shared mapping of the whole file, readable and writable; the kernel picks
    // the address (no `FIXED`, so nothing is replaced). The descriptor may close after: the
    // mapping holds the file.
    let at = unsafe {
        blaze_sys::posix::io::mmap(
            None,
            layout.size(),
            Prot::READ | Prot::WRITE,
            MapFlags::SHARED,
            Some(blaze_sys::Fd::new(file.as_raw_fd())),
            0,
        )
    }
    .map_err(|errno| io::Error::from_raw_os_error(i32::from(errno.raw())))?;
    Ok(at.cast())
}

// --- Errors ----------------------------------------------------------------------------------

/// What went wrong with which shared file.
#[derive(Debug)]
pub struct SharedError {
    pub path: PathBuf,
    pub why: SharedWhy,
}

#[derive(Debug)]
pub enum SharedWhy {
    Io { op: &'static str, source: io::Error },
    /// The file is not the length asked: another layout's, or no ledger.
    Length { bytes: u64, want: u64 },
    /// A word of the header's identity (its magic, its layout) is not what was asked.
    Identity { word: usize, found: u64, want: u64 },
    /// Another user's file, where only this user's may be.
    Owner { uid: u32, mine: u32 },
}

impl fmt::Display for SharedError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let path = self.path.display();
        match &self.why {
            SharedWhy::Io { op, source } => write!(f, "the shared file {path}: {op}: {source}"),
            SharedWhy::Length { bytes, want } => write!(
                f,
                "the shared file {path} is {bytes} bytes, where it must be {want}: another \
                 layout's or another program's file, left as it is; once no blaze of this user \
                 runs, remove it"
            ),
            SharedWhy::Identity { word, found, want } => write!(
                f,
                "the shared file {path} holds {found:#018x} in its word {word}, where it must hold \
                 {want:#018x}: another layout's or another program's file, left as it is; once no \
                 blaze of this user runs, remove it"
            ),
            SharedWhy::Owner { uid, mine } => write!(
                f,
                "the shared file {path} belongs to user {uid}, and this process runs as {mine}: \
                 refused, as another user's file could count this user's processes wrong"
            ),
        }
    }
}

impl core::error::Error for SharedError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match &self.why {
            SharedWhy::Io { source, .. } => Some(source),
            SharedWhy::Length { .. } | SharedWhy::Identity { .. } | SharedWhy::Owner { .. } => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use std::{
        sync::{Arc, atomic::Ordering::SeqCst},
        time::Duration,
    };

    use super::{Shared, SharedWhy};
    use crate::wait::{Clock as _, Deadline, Monotonic, Waited};

    const LEN: usize = 16;
    const HEADER: [u64; 4] = [0x6e68_6361_6d7a_6c62, 1, 4096, 8];

    /// A directory of this test's own, removed when the guard drops: hold it for the test.
    fn dir(name: &str) -> crate::temp::TempDir {
        crate::temp::TempDir::for_test(&format!("blaze-shared-{name}-"))
    }

    /// Invariant: the first process stamps the header and zeros the rest, and a second
    /// mapping of the file sees it and the first's writes.
    #[test]
    fn the_first_process_stamps_the_header_and_others_see_it() {
        let held = dir("stamp");
        let path = held.join("machine.1");
        let first = Shared::open_or_create(&path, &HEADER, LEN, 2).expect("the file is made");
        let words: Vec<u64> = first.words().iter().map(|word| word.load(SeqCst)).collect();
        assert_eq!(&words[..4], &HEADER);
        assert!(words[4..].iter().all(|&word| word == 0), "{words:?}");
        assert_eq!(std::fs::metadata(&path).unwrap().len(), u64::try_from(LEN * 8).unwrap());
        // Another header asked: the file's stays, as only its identity is checked.
        let second = Shared::open_or_create(&path, &[HEADER[0], HEADER[1], 1, 1], LEN, 2)
            .expect("the file opens");
        assert_eq!(second.words()[2].load(SeqCst), HEADER[2]);
        first.words()[9].store(77, SeqCst);
        assert_eq!(second.words()[9].load(SeqCst), 77);
        let leftovers = std::fs::read_dir(path.parent().unwrap()).unwrap().count();
        assert_eq!(leftovers, 1, "the file made under a name of its own was left");
    }

    #[test]
    fn invalid_array_lengths_fail_before_file_creation() {
        let held = dir("oversize");
        let path = held.join("machine.1");
        for len in [(usize::MAX >> 1) / super::WORD + 1, usize::MAX / super::WORD + 2] {
            let Err(error) = Shared::open_or_create(&path, &HEADER, len, 2) else {
                panic!("mapped an invalid array of {len} words");
            };
            assert!(matches!(error.why, SharedWhy::Io { source, .. }
                if source.kind() == std::io::ErrorKind::InvalidInput));
            assert!(!path.try_exists().unwrap());
        }
    }

    #[test]
    fn a_competing_creator_keeps_its_unpublished_file() {
        let held = dir("race");
        let path = held.join("machine.1");
        let pid = blaze_sys::posix::thread::getpid();
        let other = held.join(format!("machine.1.{pid}.new"));
        std::fs::write(&other, b"unfinished").unwrap();
        let shared = Shared::open_or_create(&path, &HEADER, LEN, 2).unwrap();
        assert_eq!(shared.words()[0].load(SeqCst), HEADER[0]);
        assert_eq!(std::fs::read(other).unwrap(), b"unfinished");
        assert_eq!(std::fs::read_dir(held.path()).unwrap().count(), 2);
    }

    /// Invariant: a file of another length is refused naming it, and left as it is.
    #[test]
    fn a_file_of_another_length_is_refused_and_left_whole() {
        let held = dir("length");
        let path = held.join("machine.1");
        std::fs::write(&path, [7u8; 10]).unwrap();
        let Err(error) = Shared::open_or_create(&path, &HEADER, LEN, 2) else {
            panic!("a file of 10 bytes was mapped as {LEN} words");
        };
        assert!(matches!(error.why, SharedWhy::Length { bytes: 10, want: 128 }), "{error}");
        assert!(error.to_string().contains(&path.display().to_string()), "{error}");
        assert_eq!(std::fs::read(&path).unwrap(), [7u8; 10], "the file was changed");
    }

    /// Invariant: a file of another identity (another magic or layout) is refused naming the
    /// word.
    #[test]
    fn a_file_of_another_identity_is_refused() {
        let held = dir("identity");
        let path = held.join("machine.1");
        drop(Shared::open_or_create(&path, &HEADER, LEN, 2).expect("the file is made"));
        let Err(error) = Shared::open_or_create(&path, &[HEADER[0], 2], LEN, 2) else {
            panic!("a file of layout 1 was mapped as layout 2");
        };
        assert!(matches!(error.why, SharedWhy::Identity { word: 1, found: 1, want: 2 }), "{error}");
    }

    /// A wait on a word that holds what is expected, with no wake, ends at its deadline.
    #[test]
    fn a_wait_nobody_wakes_ends_at_its_deadline() {
        let held = dir("deadline");
        let path = held.join("machine.1");
        let shared = Shared::open_or_create(&path, &HEADER, LEN, 2).expect("the file is made");
        let clock = Monotonic::new();
        let wait = Duration::from_millis(30);
        let waited = shared
            .wait("a test's wait nobody wakes", 5, 0, Deadline::after(clock.now(), wait), &clock)
            .unwrap();
        assert_eq!(waited, Waited::Deadline);
        assert!(clock.now() >= wait);
    }

    /// Invariant: a thread asleep on a word through one mapping is woken by a wake through
    /// another mapping of the file (as another process's is), the word unchanged, long before
    /// its deadline.
    #[test]
    fn a_wait_is_woken_through_another_mapping() {
        let held = dir("wake");
        let path = held.join("machine.1");
        let waiter_side = Arc::new(Shared::open_or_create(&path, &HEADER, LEN, 2).unwrap());
        let waker_side = Shared::open_or_create(&path, &HEADER, LEN, 2).unwrap();
        let waiter = std::thread::Builder::new()
            .name("shared-wait-test".into())
            .spawn({
                let shared = waiter_side.clone();
                move || {
                    let clock = Monotonic::new();
                    let deadline = Deadline::after(clock.now(), Duration::from_secs(60));
                    let waited = shared.wait("a test's shared wait", 4, 0, deadline, &clock);
                    (waited, clock.now())
                }
            })
            .unwrap();
        let clock = Monotonic::new();
        while !waiter.is_finished() {
            waker_side.wake_all(4);
            let pause = Deadline::after(clock.now(), Duration::from_millis(5));
            crate::wait::sleep_until("a test's pause between wakes", pause, &clock).unwrap();
            assert!(clock.now() < Duration::from_secs(30), "the waiter was never woken");
        }
        let (waited, took) = waiter.join().unwrap();
        assert_eq!(waited.unwrap(), Waited::Ready(()));
        assert!(took < Duration::from_secs(30), "the wait took {took:?}");
        assert_eq!(waiter_side.words()[4].load(SeqCst), 0);
    }
}
