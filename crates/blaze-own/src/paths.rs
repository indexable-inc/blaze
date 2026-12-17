//! Sealed paths read in place (`PathsView`): directories as `(parent, name)` rows and files as
//! `(directory, name)` rows, each name stored once for its directory.
//!
//! A file is a [`PathId`], a directory a [`DirId`] (the root is [`DirId::ROOT`]): 4 bytes each,
//! compared and hashed as integers. The columns ([`PathColumns`]: plain `u32` and byte arrays) are
//! stored as they are and read in place through a [`PathsView`], checked once when made
//! ([`PathsView::new`]).

use core::{cmp::Ordering, fmt, ops::Range, str};

use crate::vec::out_of_bounds;

/// A directory of a [`PathsView`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct DirId(pub u32);

impl DirId {
    /// The root, the directory every relative path starts from; its name is empty.
    pub const ROOT: DirId = DirId(0);
}

/// A file of a [`PathsView`]: two equal paths have equal ids, in one table.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct PathId(pub u32);

/// Writes directory `d` (its ancestors first, joined by `/`), reading rows through `parent`
/// and `name`; nothing for the root.
fn write_dir<'n>(d: u32, parent: &impl Fn(u32) -> u32, name: &impl Fn(u32) -> &'n str, put: &mut impl FnMut(&str)) {
    if d == 0 {
        return;
    }
    const CHUNK: usize = 128;
    let mut buf = [0u32; CHUNK];
    let mut cur = d;
    let mut len = 0usize;
    for slot in &mut buf {
        if cur == 0 {
            break;
        }
        *slot = cur;
        len += 1;
        cur = parent(cur);
    }
    if cur == 0 {
        for (i, &id) in buf.iter().take(len).rev().enumerate() {
            if i > 0 {
                put("/");
            }
            put(name(id));
        }
        return;
    }
    let mut depth = len;
    while cur != 0 {
        depth += 1;
        cur = parent(cur);
    }
    // Split each long run in half, visiting ancestors before descendants. Each
    // level walks at most depth links, and a u32 directory id bounds the depth
    // of the pending stack to 32. Never restart from d for every chunk.
    let mut pending = [(0u32, 0usize); 32];
    let mut count = 0usize;
    cur = d;
    loop {
        while depth > CHUNK {
            let suffix = depth / 2;
            let Some(slot) = pending.get_mut(count) else {
                out_of_bounds("path traversal stack", count, pending.len());
            };
            *slot = (cur, suffix);
            count += 1;
            for _ in 0..suffix {
                cur = parent(cur);
            }
            depth -= suffix;
        }
        for slot in buf.iter_mut().take(depth) {
            *slot = cur;
            cur = parent(cur);
        }
        for (i, &id) in buf.iter().take(depth).rev().enumerate() {
            if cur != 0 || i > 0 {
                put("/");
            }
            put(name(id));
        }
        let Some(previous) = count.checked_sub(1) else { break };
        count = previous;
        (cur, depth) = pending.get(count).copied()
            .unwrap_or_else(|| out_of_bounds("path traversal stack", count, pending.len()));
    }
}

/// A sealed table's columns: what is stored, and what a [`PathsView`] reads in place.
#[derive(Clone, Copy, Debug)]
pub struct PathColumns<'a> {
    /// Directory `d`'s parent (the root's is 0).
    pub dir_parent: &'a [u32],
    /// Where directory `d`'s run of subdirectories ends; it starts where `d - 1`'s ends (the
    /// root's at 1).
    pub dirs_end: &'a [u32],
    /// Where directory `d`'s run of files ends; it starts where `d - 1`'s ends (the root's
    /// at 0).
    pub files_end: &'a [u32],
    pub dir_name_ends: &'a [u32],
    pub dir_name_bytes: &'a [u8],
    pub file_dir: &'a [u32],
    pub file_name_ends: &'a [u32],
    pub file_name_bytes: &'a [u8],
}

/// Why columns are not a sealed table: the rule broken and the row.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BadColumns {
    pub rule: &'static str,
    pub at: usize,
}

impl fmt::Display for BadColumns {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "path columns break \"{}\" at row {}", self.rule, self.at)
    }
}

/// A sealed table read in place, its columns checked once ([`PathsView::new`]): every read
/// after is unchecked by that proof.
#[derive(Clone, Copy, Debug)]
pub struct PathsView<'a> {
    cols: PathColumns<'a>,
}

/// The run `i` of `ends`: from the end before it (or `first`) to its own.
fn run(ends: &[u32], i: usize, first: u32) -> Option<Range<u32>> {
    let (&end, before) = ends.get(..=i)?.split_last()?;
    Some(before.last().copied().unwrap_or(first)..end)
}

/// Checks a name column: ends that rise within the bytes, each run UTF-8.
fn check_names(ends: &[u32], bytes: &[u8], rule: &'static str) -> Result<(), BadColumns> {
    let mut start = 0usize;
    for (i, &end) in ends.iter().enumerate() {
        let end = end as usize;
        if bytes.get(start..end).map_or(true, |name| str::from_utf8(name).is_err()) {
            return Err(BadColumns { rule, at: i });
        }
        start = end;
    }
    Ok(())
}

impl<'a> PathsView<'a> {
    /// Checks `cols` is a sealed table: the lengths agree, names are UTF-8 runs, every run is
    /// its directory's and sorted by name with no repeat, and each subdirectory comes after its
    /// parent (so the tree has no cycle). `O(rows + bytes)`, once.
    pub fn new(cols: PathColumns<'a>) -> Result<PathsView<'a>, BadColumns> {
        let dirs = cols.dir_parent.len();
        let files = cols.file_dir.len();
        let bad = |rule, at| Err(BadColumns { rule, at });
        if dirs == 0 || cols.dirs_end.len() != dirs || cols.files_end.len() != dirs || cols.dir_name_ends.len() != dirs {
            return bad("every directory column has one row a directory, the root at least", 0);
        }
        if cols.file_name_ends.len() != files {
            return bad("every file column has one row a file", 0);
        }
        check_names(cols.dir_name_ends, cols.dir_name_bytes, "directory names are UTF-8 runs")?;
        check_names(cols.file_name_ends, cols.file_name_bytes, "file names are UTF-8 runs")?;
        if cols.dir_parent.first() != Some(&0) || cols.dir_name_ends.first() != Some(&0) {
            return bad("the root is its own parent, with an empty name", 0);
        }
        let view = PathsView { cols };
        let (mut dirs_at, mut files_at) = (1u32, 0u32);
        for (d, (&dirs_to, &files_to)) in cols.dirs_end.iter().zip(cols.files_end).enumerate() {
            if dirs_to < dirs_at || dirs_to as usize > dirs || files_to < files_at || files_to as usize > files {
                return bad("the runs rise within the rows", d);
            }
            for c in dirs_at..dirs_to {
                if cols.dir_parent.get(c as usize).map(|&id| id as usize) != Some(d) || c as usize <= d {
                    return bad("a subdirectory's run is its parent's, after it", c as usize);
                }
                let name = view.dir_name(DirId(c));
                if name.is_empty() || name.contains('/') || (c > dirs_at && view.dir_name(DirId(c - 1)) >= name) {
                    return bad("a run's names are sorted, unrepeated, not empty, with no `/`", c as usize);
                }
            }
            for f in files_at..files_to {
                if cols.file_dir.get(f as usize).map(|&id| id as usize) != Some(d) {
                    return bad("a file's run is its directory's", f as usize);
                }
                let name = view.name(PathId(f));
                if name.is_empty() || name.contains('/') || (f > files_at && view.name(PathId(f - 1)) >= name) {
                    return bad("a run's names are sorted, unrepeated, not empty, with no `/`", f as usize);
                }
            }
            (dirs_at, files_at) = (dirs_to, files_to);
        }
        if dirs_at as usize != dirs || files_at as usize != files {
            return bad("the runs cover every row", dirs);
        }
        Ok(view)
    }

    pub fn columns(&self) -> PathColumns<'a> {
        self.cols
    }

    pub fn dirs(&self) -> usize {
        self.cols.dir_parent.len()
    }

    pub fn len(&self) -> usize {
        self.cols.file_dir.len()
    }

    pub fn is_empty(&self) -> bool {
        self.cols.file_dir.is_empty()
    }

    /// Returns no parent for the root or an id outside this view.
    pub fn dir_parent(&self, d: DirId) -> Option<DirId> {
        let parent = *self.cols.dir_parent.get(d.0 as usize)?;
        (d != DirId::ROOT).then_some(DirId(parent))
    }

    /// Returns an empty name for the root. Panics for an invalid directory id.
    pub fn dir_name(&self, d: DirId) -> &'a str {
        let Some(bytes) = run(self.cols.dir_name_ends, d.0 as usize, 0)
            .and_then(|range| self.cols.dir_name_bytes.get(range.start as usize..range.end as usize))
        else { out_of_bounds("PathsView::dir_name", d.0 as usize, self.dirs()) };
        // SAFETY: `new` checked every name run is UTF-8.
        unsafe { str::from_utf8_unchecked(bytes) }
    }

    /// Panics if the file id is outside this view.
    pub fn parent(&self, p: PathId) -> DirId {
        self.cols.file_dir.get(p.0 as usize).copied().map(DirId)
            .unwrap_or_else(|| out_of_bounds("PathsView::parent", p.0 as usize, self.len()))
    }

    /// Panics for an invalid file id.
    pub fn name(&self, p: PathId) -> &'a str {
        let Some(bytes) = run(self.cols.file_name_ends, p.0 as usize, 0)
            .and_then(|range| self.cols.file_name_bytes.get(range.start as usize..range.end as usize))
        else { out_of_bounds("PathsView::name", p.0 as usize, self.len()) };
        // SAFETY: `new` called `check_names` on these file name columns, validating
        // each run as UTF-8 with the same boundaries used here.
        unsafe { str::from_utf8_unchecked(bytes) }
    }

    /// Directory `d`'s subdirectories, in name order. Panics for an invalid directory id.
    pub fn child_dirs(&self, d: DirId) -> core::iter::Map<Range<u32>, fn(u32) -> DirId> {
        let to_dir: fn(u32) -> DirId = DirId;
        run(self.cols.dirs_end, d.0 as usize, 1)
            .unwrap_or_else(|| out_of_bounds("PathsView::child_dirs", d.0 as usize, self.dirs()))
            .map(to_dir)
    }

    /// Directory `d`'s files, in name order. Panics for an invalid directory id.
    pub fn files_in(&self, d: DirId) -> core::iter::Map<Range<u32>, fn(u32) -> PathId> {
        let to_path: fn(u32) -> PathId = PathId;
        run(self.cols.files_end, d.0 as usize, 0)
            .unwrap_or_else(|| out_of_bounds("PathsView::files_in", d.0 as usize, self.dirs()))
            .map(to_path)
    }

    /// The index in `range` whose name (by `name`) is `want`: a binary search in a sorted run.
    fn search(range: Range<u32>, want: &str, name: impl Fn(u32) -> &'a str) -> Option<u32> {
        let (mut low, mut high) = (range.start, range.end);
        while low < high {
            let mid = low + (high - low) / 2;
            match name(mid).cmp(want) {
                Ordering::Less => low = mid + 1,
                Ordering::Greater => high = mid,
                Ordering::Equal => return Some(mid),
            }
        }
        None
    }

    pub fn find_dir(&self, parent: DirId, name: &str) -> Option<DirId> {
        let range = run(self.cols.dirs_end, parent.0 as usize, 1)?;
        Self::search(range, name, |c| self.dir_name(DirId(c))).map(DirId)
    }

    pub fn find(&self, dir: DirId, name: &str) -> Option<PathId> {
        let range = run(self.cols.files_end, dir.0 as usize, 0)?;
        Self::search(range, name, |f| self.name(PathId(f))).map(PathId)
    }

    pub fn find_path(&self, path: &str) -> Option<PathId> {
        let (dirs, file) = match path.rsplit_once('/') {
            Some((dirs, file)) => (Some(dirs), file),
            None => (None, path),
        };
        let mut dir = DirId::ROOT;
        if let Some(dirs) = dirs {
            for name in dirs.split('/') {
                dir = self.find_dir(dir, name)?;
            }
        }
        self.find(dir, file)
    }

    /// Emits nothing for the root. Panics for an invalid directory id.
    pub fn write_dir(&self, d: DirId, put: &mut impl FnMut(&str)) {
        let parent = |id: u32| self.cols.dir_parent.get(id as usize).copied()
            .unwrap_or_else(|| out_of_bounds("PathsView::write_dir", id as usize, self.dirs()));
        write_dir(d.0, &parent, &|id| self.dir_name(DirId(id)), put);
    }

    /// Panics for an invalid file id.
    pub fn write(&self, p: PathId, put: &mut impl FnMut(&str)) {
        let dir = self.parent(p);
        self.write_dir(dir, put);
        if dir != DirId::ROOT {
            put("/");
        }
        put(self.name(p));
    }
}

#[test]
fn lookups_reject_out_of_range_directory_ids() {
    let view = PathsView::new(PathColumns {
        dir_parent: &[0],
        dirs_end: &[1],
        files_end: &[0],
        dir_name_ends: &[0],
        dir_name_bytes: &[],
        file_dir: &[],
        file_name_ends: &[],
        file_name_bytes: &[],
    })
    .expect("valid root");
    for id in [DirId(1), DirId(u32::MAX)] {
        assert_eq!(view.dir_parent(id), None);
        assert_eq!(view.find_dir(id, "sub"), None);
        assert_eq!(view.find(id, "file"), None);
    }
}
