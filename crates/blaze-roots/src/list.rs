//! [`ReadList`]: what a run saw, and [`ReadList::under`], the one check that it lies under the
//! run's roots, whose proof [`Checked`] the code making a record takes (rule 74).

#![blaze::sans_io]

use core::cmp::Ordering;

use blaze_own::cap::{CompactString, CompactVec};
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{Alloc, DropWith, LenIdx, LinearGuard};

use crate::Limits;
use crate::path::RelPath;
use crate::plant::RootsPlant;
use crate::roots::{Digest, RootId, RootKind, Roots, part, wide};

/// What one lookup saw.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Seen {
    /// A file, whole: its content's digest and length.
    File { digest: Digest, len: u64 },
    /// Nothing there (lib.rs, "A failed lookup is an input"). A path that is a directory where
    /// a file was asked is a `Listing` of it, never `Absent`.
    Absent,
    /// A directory, listed: the digest of its names ([`crate::listing_digest`]), only those its
    /// root admits.
    Listing { digest: Digest },
    /// A directory seen to exist and not listed (a `stat`, clang's include search, a macro's
    /// `Path::is_dir`): only its being a directory is an input, so a file added under it moves
    /// nothing. A listing of the same path covers it ([`ReadList::under`] keeps the listing).
    Dir,
}

impl Seen {
    fn rank(self) -> u8 {
        match self {
            Seen::File { .. } => 0,
            Seen::Absent => 1,
            Seen::Listing { .. } => 2,
            Seen::Dir => 3,
        }
    }

    /// Whether two sights of one path agree: equal, or a listing and a sight of the directory.
    fn agrees(self, other: Seen) -> bool {
        self == other || matches!((self, other), (Seen::Listing { .. }, Seen::Dir) | (Seen::Dir, Seen::Listing { .. }))
    }
}

/// One entry, as read back.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Entry<'l> {
    pub root: RootId,
    pub path: RelPath<'l>,
    pub seen: Seen,
}

/// The list is at a cap of its [`Limits`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Full {
    Entries { most: u32 },
    /// The byte cap exceeded, either for one path or for all paths together.
    Text { most: u32 },
}

/// Why a read list is not under its roots. [`Refused::entry`] identifies the offending read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Outside {
    /// The entry names a root the [`Roots`] lack.
    UnknownRoot { root: RootId },
    /// The root's globs do not admit the path (a file, a failed lookup or a listing).
    NotDeclared { root: RootId },
    /// A read under the output root: an output is not an input (roots.rs).
    OutputRead { root: RootId },
    /// One path seen two ways in one run (two digests, a file and an absence, a file and a
    /// directory): it moved while the run read it, and no record can be made of the run.
    Moved { root: RootId },
}

/// Options of a read list.
pub struct ReadListOpts<'a> {
    pub limits: Limits,
    pub alloc: Alloc<'a>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Row {
    root: RootId,
    at: u32,
    len: u32,
    seen: Seen,
}

// Both lengths are bounded by u32 limits. Keep one allocator for growth and teardown
// as the buffers move between ReadList, Checked and Refused.
#[blaze::linear]
struct Buffers<'a> {
    text: CompactString,
    rows: CompactVec<Row>,
    alloc: Alloc<'a>,
}

/// What a run saw, in the order it saw it, until [`ReadList::under`] puts it in canonical order.
pub struct ReadList<'a> {
    buffers: LinearGuard<Buffers<'a>, for<'b> fn(Buffers<'b>)>,
    limits: Limits,
}

impl<'a> ReadList<'a> {
    pub fn new(opts: ReadListOpts<'a>) -> ReadList<'a> {
        fn release(#[blaze::consumes] buffers: Buffers<'_>) {
            let Buffers { text, rows, alloc } = buffers;
            (text, rows).drop_with(alloc);
        }
        let buffers = Buffers { text: CompactString::new(), rows: CompactVec::new(), alloc: opts.alloc };
        let release: for<'b> fn(Buffers<'b>) = release;
        ReadList { buffers: LinearGuard::new(buffers, release), limits: opts.limits }
    }

    pub fn limits(&self) -> Limits {
        self.limits
    }

    /// Records one lookup. Nothing is checked here but the caps: the check is [`ReadList::under`].
    pub fn push(&mut self, root: RootId, path: RelPath<'_>, seen: Seen) -> Result<(), Full> {
        let most = self.limits.most_entries;
        let buffers = &mut *self.buffers;
        if u32::try_from(buffers.rows.len()).map_or(true, |n| n >= most) {
            return Err(Full::Entries { most });
        }
        let path = path.as_str();
        let most_text = self.limits.most_text;
        let at = u32::try_from(buffers.text.len()).map_err(|_| Full::Text { most: most_text })?;
        // A RelPath can come from another list with a larger per-path budget.
        let most_path = self.limits.most_path;
        let len = u32::try_from(path.len()).map_err(|_| Full::Text { most: most_path })?;
        if len > most_path {
            return Err(Full::Text { most: most_path });
        }
        if at.checked_add(len).map_or(true, |end| end > most_text) {
            return Err(Full::Text { most: most_text });
        }
        with alloc = buffers.alloc {
            buffers.text.push_str(path);
            buffers.rows.push(Row { root, at, len, seen });
        }
        Ok(())
    }

    pub fn len(&self) -> usize {
        self.buffers.rows.len()
    }

    pub fn is_empty(&self) -> bool {
        self.buffers.rows.is_empty()
    }

    /// The entries, in the order pushed.
    pub fn entries(&self) -> impl Iterator<Item = Entry<'_>> + '_ {
        self.buffers.rows.iter().map(move |row| self.entry(row))
    }

    fn entry(&self, row: &Row) -> Entry<'_> {
        Entry { root: row.root, path: path_of(&self.buffers.text, row), seen: row.seen }
    }

    /// THE CHECK: every entry names a root of `roots` that admits it, and no path was seen two
    /// ways. On success the list is in canonical order (by root, then path bytewise, then the
    /// kind of sight), each entry once, and comes back as the proof [`Checked`].
    pub fn under(self, roots: &Roots<'_>) -> Result<Checked<'a>, Refused<'a>> {
        self.under_planted(roots, NoPlant)
    }

    /// [`ReadList::under`] with a plant for the simulation's controls (plant.rs).
    pub fn under_planted(mut self, roots: &Roots<'_>, plant: impl Planted<RootsPlant>) -> Result<Checked<'a>, Refused<'a>> {
        let Buffers { text, rows, .. } = &mut *self.buffers;
        for (at, row) in rows.iter().copied().enumerate() {
            let path = path_of(text, &row);
            let Some(root) = roots.get(row.root) else {
                return Err(Refused { list: self, at, why: Outside::UnknownRoot { root: row.root } });
            };
            let admitted = match root.kind {
                RootKind::Output if plant.has(RootsPlant::OutputReadable) => true,
                RootKind::Output => {
                    return Err(Refused { list: self, at, why: Outside::OutputRead { root: row.root } });
                }
                RootKind::Package { .. } if plant.has(RootsPlant::GlobsIgnored) => true,
                RootKind::Tree { .. } | RootKind::Package { .. } => match row.seen {
                    Seen::File { .. } => root.admits_file(path),
                    Seen::Absent => root.admits_file(path) || root.admits_dir(path),
                    Seen::Listing { .. } | Seen::Dir => root.admits_dir(path),
                },
            };
            if !admitted {
                return Err(Refused { list: self, at, why: Outside::NotDeclared { root: row.root } });
            }
        }
        // Unstable is enough: the order compares every field, so rows it calls equal are equal.
        rows.sort_unstable_by(|a, b| order(text, a, b));
        let mut kept = 0;
        // The slice keeps its original length throughout. At each step kept <= at,
        // so both the previous retained row and the swap destination are in bounds.
        for at in 0..rows.len() {
            let row = rows[at];
            if kept > 0 {
                let last = rows[kept - 1];
                if same_path(text, &last, &row) {
                    // A `Dir` ranks last, so the listing it agrees with is the one kept.
                    if last.seen.agrees(row.seen) || plant.has(RootsPlant::MovedKept) {
                        continue;
                    }
                    return Err(Refused { list: self, at, why: Outside::Moved { root: row.root } });
                }
            }
            // A later conflict returns the full list through Refused::into_list.
            // Keep skipped observations in the tail until validation succeeds.
            if kept != at {
                rows.swap(kept, at);
            }
            kept += 1;
        }
        rows.truncate(kept);
        Ok(Checked { list: self })
    }
}

impl Row {
    // Both bounds came from the same live text buffer in push.
    fn text<'t>(&self, text: &'t str) -> &'t str {
        let (_, tail) = text.split_at(self.at.to_usize());
        tail.split_at(self.len.to_usize()).0
    }
}

/// Constructed only for a whole path copied from a RelPath in push.
pub(crate) struct StoredPath<'t>(&'t str);

impl<'t> StoredPath<'t> {
    pub(crate) fn text(self) -> &'t str {
        self.0
    }
}

fn path_of<'t>(text: &'t str, row: &Row) -> RelPath<'t> {
    RelPath::from_stored(StoredPath(row.text(text)))
}

fn order(text: &str, a: &Row, b: &Row) -> Ordering {
    a.root
        .cmp(&b.root)
        .then_with(|| a.text(text).cmp(b.text(text)))
        .then_with(|| a.seen.rank().cmp(&b.seen.rank()))
        .then_with(|| seen_bytes(a.seen).cmp(&seen_bytes(b.seen)))
}

fn same_path(text: &str, a: &Row, b: &Row) -> bool {
    a.root == b.root && a.text(text) == b.text(text)
}

/// The digest and length a sight carries, for ordering and the list's digest.
fn seen_bytes(seen: Seen) -> ([u8; 32], u64) {
    match seen {
        Seen::File { digest, len } => (digest.0, len),
        Seen::Absent | Seen::Dir => ([0; 32], 0),
        Seen::Listing { digest } => (digest.0, 0),
    }
}

/// A read list proven under its roots, in canonical order, each path once: the only form the
/// code that makes a record from a run takes. Its only constructor is [`ReadList::under`].
pub struct Checked<'a> {
    list: ReadList<'a>,
}

impl<'a> Checked<'a> {
    pub fn entries(&self) -> impl Iterator<Item = Entry<'_>> + '_ {
        self.list.entries()
    }

    pub fn len(&self) -> usize {
        self.list.len()
    }

    pub fn is_empty(&self) -> bool {
        self.list.is_empty()
    }

    /// The list's identity: each entry's root, path and sight, in canonical order. Two runs
    /// that saw the same things have the same digest whatever order they saw them in.
    pub fn digest(&self) -> Digest {
        let mut h = blaze_blake3::Hasher::new_derive_key("blaze-roots read list 1");
        h.update(&wide(self.list.len()).to_le_bytes());
        for entry in self.entries() {
            h.update(&entry.root.0.to_le_bytes());
            h.update(&[entry.seen.rank()]);
            part(&mut h, entry.path.as_str().as_bytes());
            let (digest, len) = seen_bytes(entry.seen);
            h.update(&digest);
            h.update(&len.to_le_bytes());
        }
        Digest(h.finalize())
    }

    /// Gives the list back (to add to it and check again).
    pub fn into_list(self) -> ReadList<'a> {
        // Restore the text budget of duplicate observations before allowing more pushes.
        let mut list = self.list;
        let Buffers { text, rows, alloc } = &mut *list.buffers;
        // Kept rows are disjoint, so their combined length still fits most_text.
        let kept = rows.iter().map(|row| row.len).sum::<u32>();
        if kept.to_usize() < text.len() {
            with alloc = *alloc {
                let mut compact = CompactString::with_capacity(kept.to_usize());
                let mut write = 0;
                for row in rows.as_mut_slice() {
                    compact.push_str(row.text(text));
                    row.at = write;
                    write += row.len;
                }
                core::mem::replace(text, compact).free();
            }
        }
        list
    }
}

/// [`ReadList::under`]'s refusal: why, and the entry it is about, with the list handed back.
pub struct Refused<'a> {
    list: ReadList<'a>,
    at: usize,
    why: Outside,
}

impl<'a> Refused<'a> {
    pub fn why(&self) -> Outside {
        self.why
    }

    /// The entry refused: its root and path name the file (rule 19).
    pub fn entry(&self) -> Entry<'_> {
        // Both refusal paths move the untruncated list together with a live row index.
        self.list.entry(&self.list.buffers.rows[self.at])
    }

    pub fn into_list(self) -> ReadList<'a> {
        self.list
    }
}

impl core::fmt::Debug for Refused<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Refused").field("why", &self.why).field("entry", &self.entry()).finish()
    }
}
