//! Translation Phases 1–2 (newline normalization + backslash-newline splicing) and
//! item-relative byte spans ([`Span`]) backed by zero-stored-allocator branded storage.
//!
//! Every [`SourceFile`] keeps the spliced logical byte stream so the lexer runs linearly with
//! zero line-splice checks in its hot loop, alongside a compact splice-delta table and physical
//! line-start index so every logical offset maps back to its exact raw byte offset and 1-based
//! physical `(line, col)` in `O(log N)` (`O(1)` when a file has no splices).

#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;

use blaze_c::{HeaderId, NONE, Origin, RelPath, Root};
use blaze_ids::{ContentId, Hasher};
use blaze_own::{
    AllocFailure, BrandedAlloc, DropWith, LinearGuard, Refused, UnmanagedString, UnmanagedVec,
};

/// Domain tag for raw source content digests.
const SOURCE_DIGEST_DOMAIN: &str = "blaze-c-front source bytes";

/// Maximum file length accepted into [`SourceMap`] (strictly below [`blaze_c::NONE`]).
pub const MAX_SOURCE_BYTES: u32 = NONE - 1;

/// An item-relative byte span inside a header ([`HeaderId`]).
///
/// Mirrors [`blaze_c::Origin`]: stores no line or column numbers, only the header id and raw
/// byte range `[at, at + len)`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Span {
    pub header: HeaderId,
    pub at: u32,
    pub len: u32,
}

impl Span {
    /// Sentinel span for compiler-synthesized tokens (predefined macros, `-D` defines).
    pub const SYNTHETIC: Span = Span { header: HeaderId(NONE), at: 0, len: 0 };

    /// Creates a span in `header` covering `[at, at + len)`.
    #[inline]
    pub const fn new(header: HeaderId, at: u32, len: u32) -> Span {
        Span { header, at, len }
    }

    /// True if this span belongs to a compiler-synthesized buffer rather than a source header.
    #[inline]
    pub const fn is_synthetic(self) -> bool {
        self.header.0 == NONE
    }

    /// Exclusive raw byte end offset (saturating at `u32::MAX`).
    #[inline]
    pub const fn end(self) -> u32 {
        self.at.saturating_add(self.len)
    }

    /// Converts to [`blaze_c::Origin`].
    #[inline]
    pub const fn to_origin(self) -> Origin {
        Origin { header: self.header, at: self.at, len: self.len }
    }

    /// Item-relative `(at, len)` relative to `decl_start` (Rule 71).
    #[inline]
    pub const fn relative_to(self, decl_start: u32) -> (u32, u32) {
        (self.at.saturating_sub(decl_start), self.len)
    }

    /// Merges two spans from the same header into the smallest covering span.
    ///
    /// If the headers differ or either is synthetic, prefers `self` when non-synthetic else `other`.
    #[inline]
    pub const fn merge(self, other: Span) -> Span {
        if self.is_synthetic() {
            return other;
        }
        if other.is_synthetic() || self.header.0 != other.header.0 {
            return self;
        }
        let start = if self.at <= other.at { self.at } else { other.at };
        let end_a = self.end();
        let end_b = other.end();
        let end = if end_a >= end_b { end_a } else { end_b };
        Span { header: self.header, at: start, len: end.saturating_sub(start) }
    }
}

/// Errors produced when adding or splicing files in [`SourceMap`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SourceError {
    Alloc(AllocFailure),
    FileTooLarge { len: usize },
    TooManyFiles,
}

impl From<AllocFailure> for SourceError {
    #[inline]
    fn from(err: AllocFailure) -> SourceError {
        SourceError::Alloc(err)
    }
}

impl<T> From<Refused<T>> for SourceError {
    #[inline]
    fn from(err: Refused<T>) -> SourceError {
        SourceError::Alloc(err.why)
    }
}

impl fmt::Display for SourceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SourceError::Alloc(e) => write!(f, "source map allocation failed: {e}"),
            SourceError::FileTooLarge { len } => {
                write!(f, "source file length {len} exceeds maximum {MAX_SOURCE_BYTES}")
            }
            SourceError::TooManyFiles => write!(f, "source map file limit exceeded"),
        }
    }
}

/// Records a Phase 1–2 byte removal (UTF-8 BOM, `\r` in `\r\n`, or `\<ws>\n` line splice).
///
/// For any logical offset `pos >= logical_pos` (and before the next entry), the raw offset in
/// the original file is `pos + cumulative_removed`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SpliceEntry {
    pub logical_pos: u32,
    pub cumulative_removed: u32,
}

/// One loaded source file (or synthetic macro buffer) after Phase 1–2 normalization.
///
/// Stores **zero** allocators; free via [`SourceFile::free`] or [`DropWith::drop_with`].
#[blaze::linear]
pub struct SourceFile<'id> {
    header: HeaderId,
    root: Root,
    synthetic: bool,
    raw_len: u32,
    content_digest: ContentId,
    path: UnmanagedString<'id>,
    spliced: UnmanagedVec<'id, u8>,
    splices: UnmanagedVec<'id, SpliceEntry>,
    raw_line_starts: UnmanagedVec<'id, u32>,
}

impl<'id> SourceFile<'id> {
    /// Header identifier within the owning [`SourceMap`].
    #[inline]
    pub const fn header(&self) -> HeaderId {
        self.header
    }

    /// Root (`Package` or `Shelf`) this file was loaded from.
    #[inline]
    pub const fn root(&self) -> Root {
        self.root
    }

    /// True if this file is a synthetic buffer (predefined macros or `-D` defines).
    #[inline]
    pub const fn is_synthetic(&self) -> bool {
        self.synthetic
    }

    /// Relative path (or synthetic label such as `<predefined>`).
    #[inline]
    pub fn path(&self) -> &str {
        self.path.as_str()
    }

    /// BLAKE3 digest of the raw, unspliced source bytes.
    #[inline]
    pub const fn content_digest(&self) -> ContentId {
        self.content_digest
    }

    /// Length in bytes of the original raw source file.
    #[inline]
    pub const fn raw_len(&self) -> u32 {
        self.raw_len
    }

    /// Phase 1–2 normalized and line-spliced bytes ready for zero-copy lexing.
    #[inline]
    pub fn spliced_bytes(&self) -> &[u8] {
        self.spliced.as_slice()
    }

    /// Phase 1–2 splice/removal table.
    #[inline]
    pub fn splices(&self) -> &[SpliceEntry] {
        self.splices.as_slice()
    }

    /// Raw byte offsets of every physical line start (index 0 is always `0`).
    #[inline]
    pub fn raw_line_starts(&self) -> &[u32] {
        self.raw_line_starts.as_slice()
    }

    /// Maps a logical offset in [`Self::spliced_bytes`] back to its original raw byte offset.
    #[inline]
    pub fn logical_to_raw(&self, logical: u32) -> u32 {
        let splices = self.splices.as_slice();
        if splices.is_empty() {
            return logical;
        }
        // Last entry with `entry.logical_pos <= logical`.
        let idx = splices.partition_point(|e| e.logical_pos <= logical);
        if idx == 0 {
            logical
        } else {
            logical.saturating_add(splices[idx - 1].cumulative_removed)
        }
    }

    /// Maps a logical byte range `[logical_start, logical_end)` to a raw [`Span`].
    #[inline]
    pub fn span_of(&self, logical_start: u32, logical_end: u32) -> Span {
        if self.synthetic {
            return Span::SYNTHETIC;
        }
        let raw_start = self.logical_to_raw(logical_start);
        let raw_end = if logical_end <= logical_start {
            raw_start
        } else {
            // Map the last byte inside the token (logical_end - 1) and add 1 so a trailing
            // splice immediately after the token does not inflate the token's raw length.
            self.logical_to_raw(logical_end - 1).saturating_add(1)
        };
        Span {
            header: self.header,
            at: raw_start,
            len: raw_end.saturating_sub(raw_start),
        }
    }

    /// Returns 1-based physical `(line, column)` for a raw byte offset in this file.
    pub fn line_col(&self, raw_at: u32) -> (u32, u32) {
        let starts = self.raw_line_starts.as_slice();
        if starts.is_empty() {
            return (1, 1);
        }
        let line_idx = starts.partition_point(|&s| s <= raw_at).saturating_sub(1);
        let line_start = starts[line_idx];
        let line = u32::try_from(line_idx + 1).unwrap_or(u32::MAX);
        let col = raw_at.saturating_sub(line_start).saturating_add(1);
        (line, col)
    }

    /// Returns 1-based physical line number for a logical byte offset (for `__LINE__`).
    #[inline]
    pub fn logical_line(&self, logical_at: u32) -> u32 {
        self.line_col(self.logical_to_raw(logical_at)).0
    }

    /// Releases all buffers owned by this source file back to `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.path.free(alloc);
        self.spliced.free(alloc);
        self.splices.free(alloc);
        self.raw_line_starts.free(alloc);
    }
}

impl<'id, A: Allocator> DropWith<&BrandedAlloc<'id, A>> for SourceFile<'id> {
    #[inline]
    fn drop_with(self, alloc: &BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

/// Phase 1–2 source file registry with **zero stored allocators** (`16 B` header).
#[blaze::linear]
pub struct SourceMap<'id> {
    files: UnmanagedVec<'id, SourceFile<'id>>,
}

impl<'id> SourceMap<'id> {
    /// Creates an empty source map with zero allocations.
    #[inline]
    pub const fn new() -> SourceMap<'id> {
        SourceMap { files: UnmanagedVec::new() }
    }

    /// Number of registered files (including synthetic buffers).
    #[inline]
    pub fn len(&self) -> usize {
        self.files.len()
    }

    /// True if no files are registered.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.files.is_empty()
    }

    /// Fetches a registered file by [`HeaderId`].
    #[inline]
    pub fn get(&self, id: HeaderId) -> Option<&SourceFile<'id>> {
        if id.0 == NONE {
            return None;
        }
        self.files.get(id.0 as usize)
    }

    /// Adds a real source file loaded from `(root, path)` and performs Phase 1–2 splicing.
    pub fn add_file<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        root: Root,
        path: RelPath<'_>,
        raw: &[u8],
    ) -> Result<HeaderId, SourceError> {
        self.add_internal(alloc, root, path.as_str(), raw, false)
    }

    /// Adds a synthetic source buffer (e.g., `<predefined>` or `<command-line>`).
    pub fn add_synthetic<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        label: &str,
        raw: &[u8],
    ) -> Result<HeaderId, SourceError> {
        self.add_internal(alloc, Root::Shelf, label, raw, true)
    }

    fn add_internal<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        root: Root,
        path_str: &str,
        raw: &[u8],
        synthetic: bool,
    ) -> Result<HeaderId, SourceError> {
        let raw_len = u32::try_from(raw.len())
            .ok()
            .filter(|&n| n <= MAX_SOURCE_BYTES)
            .ok_or(SourceError::FileTooLarge { len: raw.len() })?;
        let id_raw = u32::try_from(self.files.len())
            .ok()
            .filter(|&n| n < NONE)
            .ok_or(SourceError::TooManyFiles)?;
        let header = HeaderId(id_raw);

        let mut hasher = Hasher::new(SOURCE_DIGEST_DOMAIN);
        hasher.part(raw);
        let content_digest = hasher.finish();

        let path = LinearGuard::new(
            UnmanagedString::try_from_str_in(alloc, path_str)?,
            move |s: UnmanagedString<'id>| s.free(alloc),
        );
        let mut spliced = LinearGuard::new(
            UnmanagedVec::try_with_capacity_in(alloc, raw.len())?,
            move |v: UnmanagedVec<'id, u8>| v.free(alloc),
        );
        let mut splices = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, SpliceEntry>| v.free(alloc),
        );
        let mut raw_line_starts = LinearGuard::new(
            UnmanagedVec::try_with_capacity_in(alloc, 16)?,
            move |v: UnmanagedVec<'id, u32>| v.free(alloc),
        );
        raw_line_starts.try_push(alloc, 0)?;

        splice_phase_1_2(
            raw,
            alloc,
            &mut spliced,
            &mut splices,
            &mut raw_line_starts,
        )?;

        let file = SourceFile {
            header,
            root,
            synthetic,
            raw_len,
            content_digest,
            path: LinearGuard::dismiss(path),
            spliced: LinearGuard::dismiss(spliced),
            splices: LinearGuard::dismiss(splices),
            raw_line_starts: LinearGuard::dismiss(raw_line_starts),
        };
        let file_guard = LinearGuard::new(file, move |f: SourceFile<'id>| f.free(alloc));
        self.files.try_reserve(alloc, 1)?;
        let file = LinearGuard::dismiss(file_guard);
        if let Err(refused) = self.files.try_push(alloc, file) {
            refused.value.free(alloc);
            return Err(SourceError::Alloc(refused.why));
        }
        Ok(header)
    }

    /// Maps a logical range inside `header` to an item-relative raw [`Span`].
    #[inline]
    pub fn map_span(&self, header: HeaderId, logical_start: u32, logical_end: u32) -> Span {
        match self.get(header) {
            Some(f) => f.span_of(logical_start, logical_end),
            None => Span::SYNTHETIC,
        }
    }

    /// Returns 1-based physical `(line, col)` for a raw [`Span`].
    #[inline]
    pub fn line_col(&self, span: Span) -> (u32, u32) {
        match self.get(span.header) {
            Some(f) => f.line_col(span.at),
            None => (1, 1),
        }
    }

    /// Frees every [`SourceFile`] and the backing vector back to `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(mut self, alloc: &BrandedAlloc<'id, A>) {
        while let Some(file) = self.files.pop() {
            file.free(alloc);
        }
        self.files.free(alloc);
    }
}

impl<'id, A: Allocator> DropWith<&BrandedAlloc<'id, A>> for SourceMap<'id> {
    #[inline]
    fn drop_with(self, alloc: &BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

/// Runs C11/C23 Translation Phases 1 and 2 on `raw`:
///
/// 1. Strips an optional leading UTF-8 BOM (`EF BB BF`).
/// 2. Records every physical line start (`\n`, `\r\n`, or lone `\r`) in `raw_line_starts`.
/// 3. Splices backslash-newline sequences (`\` followed by optional horizontal whitespace
///    `[ \t]*` and `\r\n` / `\n` / `\r`, matching GCC/Clang/Aro) and normalizes `\r\n` and
///    lone `\r` to `\n`.
/// 4. Records cumulative removed byte counts in `splices` so [`SourceFile::logical_to_raw`]
///    recovers exact raw byte positions.
fn splice_phase_1_2<'id, A: Allocator>(
    raw: &[u8],
    alloc: &BrandedAlloc<'id, A>,
    spliced: &mut UnmanagedVec<'id, u8>,
    splices: &mut UnmanagedVec<'id, SpliceEntry>,
    raw_line_starts: &mut UnmanagedVec<'id, u32>,
) -> Result<(), AllocFailure> {
    let mut i: usize = 0;
    let mut removed: u32 = 0;

    let record_removal = |splices: &mut UnmanagedVec<'id, SpliceEntry>,
                              logical_pos: u32,
                              delta: u32,
                              removed: &mut u32|
     -> Result<(), AllocFailure> {
        if delta == 0 {
            return Ok(());
        }
        *removed = removed.saturating_add(delta);
        if let Some(last) = splices.last_mut()
            && last.logical_pos == logical_pos
        {
            last.cumulative_removed = *removed;
            return Ok(());
        }
        splices
            .try_push(alloc, SpliceEntry { logical_pos, cumulative_removed: *removed })
            .map_err(|r| r.why)
    };

    // Strip UTF-8 BOM if present at byte 0.
    if raw.len() >= 3 && raw[0] == 0xEF && raw[1] == 0xBB && raw[2] == 0xBF {
        i = 3;
        record_removal(splices, 0, 3, &mut removed)?;
    }

    let len = raw.len();
    while i < len {
        let b = raw[i];
        if b == b'\\' {
            // Check for `\<horizontal-ws>*(\r\n|\n|\r)`.
            let mut j = i + 1;
            while j < len && (raw[j] == b' ' || raw[j] == b'\t') {
                j += 1;
            }
            if j < len && (raw[j] == b'\n' || raw[j] == b'\r') {
                let nl_end = if raw[j] == b'\r' && j + 1 < len && raw[j + 1] == b'\n' {
                    j + 2
                } else {
                    j + 1
                };
                raw_line_starts.try_push(alloc, nl_end as u32).map_err(|r| r.why)?;
                let delta = (nl_end - i) as u32;
                let logical_pos = spliced.len() as u32;
                record_removal(splices, logical_pos, delta, &mut removed)?;
                i = nl_end;
                continue;
            }
            spliced.try_push(alloc, b'\\').map_err(|r| r.why)?;
            i += 1;
        } else if b == b'\r' {
            if i + 1 < len && raw[i + 1] == b'\n' {
                // `\r\n` -> `\n`: 1 byte removed at this logical position.
                let logical_pos = spliced.len() as u32;
                record_removal(splices, logical_pos, 1, &mut removed)?;
                spliced.try_push(alloc, b'\n').map_err(|r| r.why)?;
                i += 2;
                raw_line_starts.try_push(alloc, i as u32).map_err(|r| r.why)?;
            } else {
                // Lone `\r` -> `\n`: 1-to-1 replacement, no byte count delta.
                spliced.try_push(alloc, b'\n').map_err(|r| r.why)?;
                i += 1;
                raw_line_starts.try_push(alloc, i as u32).map_err(|r| r.why)?;
            }
        } else if b == b'\n' {
            spliced.try_push(alloc, b'\n').map_err(|r| r.why)?;
            i += 1;
            raw_line_starts.try_push(alloc, i as u32).map_err(|r| r.why)?;
        } else {
            spliced.try_push(alloc, b).map_err(|r| r.why)?;
            i += 1;
        }
    }

    Ok(())
}
