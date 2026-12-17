//! What a restart needs to know which files changed while blaze was down:
//! a [`Cursor`] into
//! the system's journal of changes (FSEvents' event IDs, NTFS's USN journal), the
//! [`Journaled`] batches an [`crate::Effect::Journal`] completes with, and the [`Stamp`]s of a
//! sweep ([`crate::Effect::Stamp`]) that compares what a file is now with what it was.

use core::fmt;

use blaze_own::{Alloc, AllocFailure, LenIdx as _, cap};

#[cfg(any(windows, test))]
pub(crate) mod barrier;

use crate::FileName;

/// The most names one [`crate::Effect::Stamp`] stamps: a million, whose stamps (40 bytes each)
/// its completion carries. A column longer is refused as a whole before any name is stamped.
pub const STAMP_MOST: usize = 1 << 20;

/// Refuse the whole stamp before any I/O if a row was invalid or the column is too long.
pub(crate) fn stamp_rows(names: &Names) -> std::io::Result<()> {
    if let Some((row, why)) = names.invalid {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("invalid stamp name at row {row}: {why}"),
        ));
    }
    match names.len() <= STAMP_MOST {
        true => Ok(()),
        false => Err(std::io::Error::other(format!(
            "a stamp of {} names: one stamp is at most STAMP_MOST, {STAMP_MOST}; split the column",
            names.len()
        ))),
    }
}

/// Many names under the driver's root in one buffer, for an effect over thousands of them:
/// each is a [`FileName`]'s text and a NUL, so a driver hands it to the system as it is, with
/// no allocation per name.
#[derive(Default, PartialEq, Eq, Debug)]
#[cfg_attr(test, derive(Clone))] // clone: a test stamps the same names twice; effects share them by `Arc`
pub struct Names {
    bytes: Vec<u8>,
    /// Where each name starts in `bytes`; it ends at the NUL before the next start.
    starts: Vec<u32>,
    /// Only offsets beyond 4 GiB need a wider index. Starts increase strictly.
    wide: Vec<usize>,
    /// The first rejected row from a caller that requires every row to be stamped.
    invalid: Option<(usize, crate::JoinError)>,
}

impl Names {
    pub fn with_capacity(names: usize, bytes: usize) -> Names {
        Names {
            bytes: Vec::with_capacity(bytes.min(1 << 20)),
            starts: Vec::with_capacity(names.min(STAMP_MOST)),
            wide: Vec::new(),
            invalid: None,
        }
    }

    pub fn push(&mut self, name: &FileName) {
        self.push_unchecked(name.as_str());
    }

    /// Adds `name` if it is a [`FileName`]'s text; `false`, adding nothing, if not.
    pub fn push_str(&mut self, name: &str) -> bool {
        let ok = FileName::is_valid(name);
        if ok {
            self.push_unchecked(name);
        }
        ok
    }

    /// Adds a required row. Invalid text never enters the column and causes the whole
    /// [`crate::Effect::Stamp`] to fail until [`Self::clear`].
    pub fn push_checked(&mut self, name: &str) {
        match FileName::validate(name) {
            Ok(()) => self.push_unchecked(name),
            Err(why) => {
                if self.invalid.is_none() {
                    self.invalid = Some((self.len(), why));
                }
            }
        }
    }

    /// Copy a column after checking that its offsets partition the bytes into valid
    /// NUL-terminated file names.
    pub fn from_checked(bytes: &[u8], starts: &[u32]) -> Option<Names> {
        if starts.is_empty() != bytes.is_empty() || starts.first().is_some_and(|&at| at != 0) {
            return None;
        }
        for (at, &start) in starts.iter().enumerate() {
            let end = starts.get(at + 1).map_or(bytes.len(), |&it| it.to_usize());
            let name = bytes.get(start.to_usize()..end)?.strip_suffix(&[0])?;
            if !core::str::from_utf8(name).is_ok_and(FileName::is_valid) {
                return None;
            }
        }
        // alloc: one copy of each column.
        Some(Names { bytes: bytes.to_vec(), starts: starts.to_vec(), ..Self::default() })
    }

    /// `dir`, a `/`, then `rest`, if that is a name.
    pub fn push_joined(&mut self, dir: &str, rest: &str) -> bool {
        let start = self.bytes.len();
        self.bytes.extend_from_slice(dir.as_bytes());
        if !dir.is_empty() {
            self.bytes.push(b'/');
        }
        self.bytes.extend_from_slice(rest.as_bytes());
        let ok = core::str::from_utf8(self.bytes.get(start..).unwrap_or_default())
            .is_ok_and(FileName::is_valid);
        if ok {
            self.bytes.push(0);
            self.record_start(start);
        } else {
            self.bytes.truncate(start);
        }
        ok
    }

    fn record_start(&mut self, start: usize) {
        match u32::try_from(start) {
            Ok(offset) => self.starts.push(offset),
            Err(_) => self.wide.push(start),
        }
    }

    fn push_unchecked(&mut self, name: &str) {
        let start = self.bytes.len();
        self.bytes.extend_from_slice(name.as_bytes());
        self.bytes.push(0);
        self.record_start(start);
    }

    pub fn len(&self) -> usize {
        self.starts.len() + self.wide.len()
    }

    pub fn is_empty(&self) -> bool {
        self.starts.is_empty() && self.wide.is_empty()
    }

    pub fn clear(&mut self) {
        self.bytes.clear();
        self.starts.clear();
        self.wide.clear();
        self.invalid = None;
    }

    /// The name at `at` with its NUL. An absent row is the empty C string,
    /// which cannot be a valid file name.
    pub fn with_nul(&self, at: usize) -> &[u8] {
        if at >= self.len() {
            return b"\0";
        }
        let offset = |i: usize| match self.starts.get(i) {
            Some(&start) => start.to_usize(),
            None => self.wide.get(i - self.starts.len()).copied().unwrap_or(self.bytes.len()),
        };
        let start = offset(at);
        let end = offset(at + 1);
        self.bytes.get(start..end).unwrap_or(b"\0")
    }

    /// The name at `at`, or the empty string for an absent row.
    pub fn get(&self, at: usize) -> &str {
        let bytes = self.with_nul(at);
        core::str::from_utf8(bytes.strip_suffix(b"\0").unwrap_or_default()).unwrap_or_default()
    }

    /// The name at `at` as a C string, or the empty C string for an absent row.
    pub fn c_str(&self, at: usize) -> &core::ffi::CStr {
        core::ffi::CStr::from_bytes_with_nul(self.with_nul(at)).unwrap_or_default()
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = &str> + '_ {
        (0..self.len()).map(|at| self.get(at))
    }
}

/// What a file is on disk, as much as a sweep compares: a file whose stamp is unchanged is
/// taken as unchanged and never read or hashed. `mode` is POSIX's `st_mode` (its type bits and
/// permissions; a driver for a system with none makes them: `0o040755` for a directory,
/// `0o100644` for a file, `0o120777` for a link); times are nanoseconds since the epoch, or
/// whatever the system counts in, as long as it moves when the file does.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default, Debug)]
#[repr(C)]
pub struct Stamp {
    /// The inode (NTFS: the file reference number): a file replaced by a rename has another.
    pub ino: u64,
    pub size: u64,
    pub mtime_ns: u64,
    /// The inode's change time (NTFS: `ChangeTime`): moves on a chmod, a rename or a link too.
    pub ctime_ns: u64,
    /// The device the inode is on, as [`crate::Meta::dev`] of the same driver says it
    /// (`st_dev`; Linux `makedev(stx_dev_major, stx_dev_minor)`; macOS `ATTR_CMN_DEVID`, an
    /// `i32` widened as `st_dev` is; 0 where the driver's `Meta` says 0: Windows and WASI): a
    /// file on another mount with the same inode number is another file. A batched stamp
    /// proves exactly what a stat's `Meta` does (blaze-cli sweep.rs, "batched looks").
    pub dev: u64,
    pub mode: u32,
}

const _: () = assert!(core::mem::size_of::<Stamp>() == 48);

pub const S_IFMT: u32 = 0o170000;
pub const S_IFDIR: u32 = 0o040000;
pub const S_IFREG: u32 = 0o100000;
pub const S_IFLNK: u32 = 0o120000;

/// Read one complete field from a journal or OS record, allowing unaligned offsets.
pub(crate) fn word<const N: usize>(bytes: &[u8], at: usize) -> Option<[u8; N]> {
    let Ok(field) = bytes.get(at..)?.get(..N)?.try_into() else { return None };
    Some(field)
}

impl Stamp {
    /// Of a name with nothing there.
    pub const GONE: Stamp = Stamp { ino: 0, size: 0, mtime_ns: 0, ctime_ns: 0, dev: 0, mode: 0 };

    /// Of a name the system would not say anything of (no permission, an I/O error): moved
    /// from any stamp a file had, so the asker looks at it and meets the error itself.
    pub const UNKNOWN: Stamp = Stamp {
        ino: u64::MAX,
        size: u64::MAX,
        mtime_ns: u64::MAX,
        ctime_ns: u64::MAX,
        dev: u64::MAX,
        mode: u32::MAX,
    };

    pub fn is_unknown(&self) -> bool {
        *self == Stamp::UNKNOWN
    }

    /// Bytes of one in [`Stamp::encode`].
    pub const BYTES: usize = 44;

    pub fn is_gone(&self) -> bool {
        self.mode == 0
    }

    pub fn is_dir(&self) -> bool {
        !self.is_unknown() && self.mode & S_IFMT == S_IFDIR
    }

    pub fn is_link(&self) -> bool {
        !self.is_unknown() && self.mode & S_IFMT == S_IFLNK
    }

    pub fn is_file(&self) -> bool {
        !self.is_unknown() && self.mode & S_IFMT == S_IFREG
    }

    pub fn executable(&self) -> bool {
        self.mode & 0o111 != 0
    }

    /// Whether the file changed between `self` and `now`: anything a write, a replace, a
    /// chmod, a rename over it or a removal moves.
    pub fn moved(&self, now: &Stamp) -> bool {
        self != now
    }

    /// Little-endian, `BYTES` long, as an image keeps it.
    pub fn encode(&self, out: &mut cap::Vec<u8>) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    {
        out.try_reserve(Self::BYTES)?;
        out.try_extend_from_slice(&self.ino.to_le_bytes())?;
        out.try_extend_from_slice(&self.size.to_le_bytes())?;
        out.try_extend_from_slice(&self.mtime_ns.to_le_bytes())?;
        out.try_extend_from_slice(&self.ctime_ns.to_le_bytes())?;
        out.try_extend_from_slice(&self.dev.to_le_bytes())?;
        out.try_extend_from_slice(&self.mode.to_le_bytes())
    }

    /// Of [`Stamp::encode`]'s bytes, read in place; `None` when fewer than `BYTES`.
    pub fn decode(bytes: &[u8]) -> Option<Stamp> {
        Some(Stamp {
            ino: u64::from_le_bytes(word(bytes, 0)?),
            size: u64::from_le_bytes(word(bytes, 8)?),
            mtime_ns: u64::from_le_bytes(word(bytes, 16)?),
            ctime_ns: u64::from_le_bytes(word(bytes, 24)?),
            dev: u64::from_le_bytes(word(bytes, 32)?),
            mode: u32::from_le_bytes(word(bytes, 40)?),
        })
    }
}

/// Where a system's journal of changes was: a later [`crate::Effect::Journal`] from it is told
/// every change made after it, or that they are [`Lost`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default, Debug)]
pub enum Cursor {
    /// No place: the watch starts now, and the asker looks at the whole directory itself.
    #[default]
    None,
    /// FSEvents: the last event ID taken, and the UUID of the volume's event store
    /// (`FSEventsCopyUUIDForDevice`), which changes when the store is reset and its IDs
    /// begin again.
    FsEvents { event: u64, volume: [u8; 16] },
    /// NTFS: the volume's serial number, its USN journal's ID (a new journal has a new one),
    /// and the next USN to read.
    Usn { volume: u64, journal: u64, next: i64 },
    /// The simulation's journal ([`crate::sim::Journal`]): its ID, and the next change.
    Sim { journal: u64, next: u64 },
}

impl Cursor {
    /// Bytes of one in [`Cursor::encode`].
    pub const BYTES: usize = 25;

    /// A kind byte and three words, little-endian, as an image keeps it.
    pub fn encode(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.to_bytes());
    }

    /// [`Cursor::encode`]'s bytes, with no allocation: the one encoder of the form (the
    /// journal helper's wire carries them opaque, blaze-watch helper.rs `JournalAt`).
    pub fn to_bytes(&self) -> [u8; Cursor::BYTES] {
        let mut out = [0u8; Cursor::BYTES];
        let [kind, payload @ ..] = &mut out;
        let mut rest = payload.iter_mut();
        let mut put = |bytes: &[u8]| {
            for (&src, dst) in bytes.iter().zip(rest.by_ref()) {
                *dst = src;
            }
        };
        match *self {
            Cursor::None => {}
            Cursor::FsEvents { event, volume } => {
                *kind = 1;
                put(&event.to_le_bytes());
                put(&volume);
            }
            Cursor::Usn { volume, journal, next } => {
                *kind = 2;
                put(&volume.to_le_bytes());
                put(&journal.to_le_bytes());
                put(&next.to_le_bytes());
            }
            Cursor::Sim { journal, next } => {
                *kind = 3;
                put(&journal.to_le_bytes());
                put(&next.to_le_bytes());
            }
        }
        out
    }

    /// Of [`Cursor::encode`]'s bytes; `None` for fewer than `BYTES` or an unknown kind.
    pub fn decode(bytes: &[u8]) -> Option<Cursor> {
        let bytes = bytes.get(..Self::BYTES)?;
        let first = u64::from_le_bytes(word(bytes, 1)?);
        let second = u64::from_le_bytes(word(bytes, 9)?);
        Some(match *bytes.first()? {
            0 => Cursor::None,
            1 => Cursor::FsEvents { event: first, volume: word(bytes, 9)? },
            2 => Cursor::Usn {
                volume: first,
                journal: second,
                next: i64::from_le_bytes(word(bytes, 17)?),
            },
            3 => Cursor::Sim { journal: first, next: second },
            _ => return None,
        })
    }
}

/// Why changes under a directory are not all named: whoever watches looks at that subtree
/// again (its stamps, and the entries of each directory whose stamp moved), and nothing else;
/// for [`Lost::Unnamed`], only the directory's own entries.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Lost {
    /// The system keeps no journal across a restart (Linux): what changed since the cursor
    /// is not known.
    NoJournal,
    /// The cursor is of another journal than the volume's now: FSEvents' store has another
    /// UUID, its IDs wrapped, the USN journal was deleted and made again, or the cursor is of
    /// another system's kind.
    Reset,
    /// The journal no longer reaches back to the cursor: its oldest record is past it.
    Truncated,
    /// The system dropped changes (its queue overflowed).
    Dropped,
    /// The system says to look at this directory again (FSEvents' `MustScanSubDirs`).
    Rescan,
    /// Names directly in this directory were made, removed or renamed and the journal does not
    /// say which (NTFS's unprivileged USN read gives no names): whoever watches lists its
    /// entries again ([`crate::Effect::Entries`]), takes what is new in it whole, and drops what
    /// is gone with what was under it; nothing else under it moved for this.
    Unnamed,
    /// The watched directory was moved, replaced, or its volume mounted or unmounted.
    RootChanged,
}

impl fmt::Display for Lost {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Lost::NoJournal => "the system keeps no journal of changes across a restart",
            Lost::Reset => "the journal of changes was reset since the saved place in it",
            Lost::Truncated => "the journal of changes no longer reaches the saved place in it",
            Lost::Dropped => "the system dropped changes",
            Lost::Rescan => "the system said to look at the directory again",
            Lost::Unnamed => "the journal said names in the directory changed but not which",
            Lost::RootChanged => "the watched directory was moved, replaced or unmounted",
        })
    }
}

/// A batch of what an [`crate::Effect::Journal`] heard.
#[derive(Default, PartialEq, Eq, Debug)]
#[cfg_attr(test, derive(Clone))] // clone: inside `Done`, which only tests copy
pub struct Journaled {
    /// Files and directories strictly beneath the watched one the journal names as made,
    /// written, removed or renamed (from or to), each once, sorted. Never the watched
    /// directory itself: that is [`Journaled::itself`].
    pub files: Vec<FileName>,
    /// Subtrees strictly beneath the watched directory whose changes the journal could not
    /// name, each with why. All of the watched directory is [`Journaled::whole`].
    pub lost: Vec<(FileName, Lost)>,
    /// All of the watched directory lost, and why (a reset, dropped events, a rescan of it, a
    /// move of it): every name beneath it may have changed. One field for any directory, so
    /// the driver's root ([`crate::DirName::Root`], which no [`FileName`] names) is said as a
    /// named one is.
    pub whole: Option<Lost>,
    /// An event named the watched directory itself, not a loss (its own metadata: a mode, a
    /// time). Each entry made, removed or renamed beneath it is a name of its own in `files`.
    pub itself: bool,
    /// Where the journal is once these are taken: a watch from it is told only what is after.
    pub cursor: Cursor,
    /// Every change made before the watch started is in this batch or an earlier one; every
    /// batch after it is live.
    pub caught_up: bool,
}

/// The first batch of an [`crate::Effect::Journal`] where the system keeps no journal across
/// a restart (Linux): whatever changed since a saved cursor is lost, and the watch is live
/// from its start, with no cursor to save.
#[cfg(target_os = "linux")]
pub(crate) fn first_on_linux(since: &Cursor) -> crate::Done {
    let whole = match since {
        Cursor::None => None,
        Cursor::FsEvents { .. } | Cursor::Usn { .. } | Cursor::Sim { .. } => Some(Lost::NoJournal),
    };
    // alloc: once per batch the system told, handed to the asker.
    crate::Done::Journaled(Box::new(Journaled {
        // alloc: none: no files in the first batch.
        files: Vec::new(),
        // alloc: none: an empty vector.
        lost: Vec::new(),
        whole,
        itself: false,
        cursor: Cursor::None,
        caught_up: true,
    }))
}

/// The refusal of an [`crate::Effect::Journal`] of the driver's root by a driver that watches
/// named directories only (io_uring's inotify walk; the threads driver and IOCP refuse as their
/// own `io::Error`s): a typed failure naming the driver, never a narrower watch. bstd asks no
/// journal where the system keeps none (Linux), so this is reached only by a direct caller; the
/// native driver of macOS (kqueue.rs, through fsevents.rs) journals the root.
#[cfg(target_os = "linux")]
pub(crate) fn root_not_journaled(driver: &'static str) -> crate::Done {
    // alloc: an error path.
    crate::Done::Failed(crate::IoError(format!("a journal of the driver's root: the {driver} driver journals named directories only")))
}

/// A watch's batch as a journal's on a system with no journal (Linux): changes it dropped
/// are the whole watched directory lost. Anything but [`crate::Done::Changed`] is as it was.
#[cfg(target_os = "linux")]
pub(crate) fn live(dir: &FileName, done: crate::Done) -> crate::Done {
    match done {
        // alloc: once per batch the system told, handed to the asker.
        crate::Done::Changed { mut files, lost } => {
            // The watched directory's own name is its event, not a name beneath it.
            let itself = files.iter().any(|file| file == dir);
            files.retain(|file| file != dir);
            crate::Done::Journaled(Box::new(Journaled {
                files,
                // alloc: none: an empty vector.
                lost: Vec::new(),
                whole: lost.then_some(Lost::Dropped),
                itself,
                cursor: Cursor::None,
                caught_up: true,
            }))
        }
        done => done,
    }
}

#[cfg(test)]
mod tests {
    use super::{Cursor, Names, Stamp, cap, stamp_rows};

    #[test]
    fn names_keep_each_name_and_its_nul() {
        let mut names = Names::default();
        assert!(names.push_str("src/lib.rs"));
        assert!(!names.push_str("../out"));
        assert!(!names.push_str("a\0b"));
        assert!(names.push_joined("src", "main.rs"));
        assert!(!names.push_joined("src", ""));
        assert!(names.push_joined("", "Cargo.toml"));
        assert_eq!(names.iter().collect::<Vec<_>>(), ["src/lib.rs", "src/main.rs", "Cargo.toml"]);
        assert_eq!(names.c_str(1).to_bytes(), b"src/main.rs");
        assert_eq!(names.with_nul(2), b"Cargo.toml\0");
        let copied = Names::from_checked(&names.bytes, &names.starts);
        assert_eq!(copied, Some(names));
        assert_eq!(Names::from_checked(&[], &[]), Some(Names::default()));
        assert_eq!(Names::from_checked(b"x\0", &[1]), None);
        assert_eq!(Names::from_checked(b"x\0", &[0, 0]), None);
        assert_eq!(Names::from_checked(b"x\0", &[0, 3]), None);
        assert_eq!(Names::from_checked(b"x", &[0]), None);
        assert_eq!(Names::from_checked(b"x\0y\0", &[0]), None);
    }

    #[test]
    fn a_bad_required_row_refuses_the_whole_stamp_until_clear() {
        let mut names = Names::with_capacity(2, 32);
        names.push_checked("../outside");
        assert!(names.is_empty());
        assert_eq!(stamp_rows(&names).unwrap_err().kind(), std::io::ErrorKind::InvalidInput);
        names.push_checked("src/lib.rs");
        assert_eq!(names.get(0), "src/lib.rs");
        assert!(stamp_rows(&names).is_err());
        names.clear();
        names.push_checked("src/lib.rs");
        assert!(stamp_rows(&names).is_ok());
        names.push_checked("file\0suffix");
        assert_eq!(names.len(), 1);
        assert!(stamp_rows(&names).is_err());
    }

    #[test]
    fn stamps_and_cursors_round_trip() {
        let stamp =
            Stamp { ino: 7, size: 1 << 40, mtime_ns: 3, ctime_ns: u64::MAX, dev: 0x5155, mode: 0o100755 };
        use blaze_own::{DropWith, testing::heap};
        let alloc = heap().alloc();
        let mut bytes = cap::Vec::<u8>::new();
        let encoded = with alloc = alloc { stamp.encode(&mut bytes) };
        let wire = <[u8; Stamp::BYTES]>::try_from(bytes.as_slice());
        bytes.drop_with(alloc);
        crate::ok(encoded);
        let bytes = crate::ok(wire);
        assert_eq!(Stamp::decode(&bytes), Some(stamp));
        assert_eq!(Stamp::decode(&bytes[..Stamp::BYTES - 1]), None);
        assert!(stamp.is_file() && stamp.executable() && !stamp.is_dir());
        assert!(Stamp::GONE.is_gone());
        let cursors = [
            Cursor::None,
            Cursor::FsEvents { event: u64::MAX - 1, volume: *b"0123456789abcdef" },
            Cursor::Usn { volume: 0xdead_beef, journal: 9, next: -4 },
            Cursor::Sim { journal: 2, next: 1 << 33 },
        ];
        for cursor in cursors {
            let mut bytes = Vec::new();
            cursor.encode(&mut bytes);
            assert_eq!(bytes.len(), Cursor::BYTES);
            assert_eq!(Cursor::decode(&bytes), Some(cursor));
            assert_eq!(Cursor::decode(&bytes[..Cursor::BYTES - 1]), None);
        }
        assert_eq!(Cursor::decode(&[9; Cursor::BYTES]), None);
        assert_eq!(Cursor::decode(&[0; 3]), None);
    }
}
