//! Language-agnostic code projection interface over [`blaze_code_db::TypedSnapshot`] and
//! [`blaze_code_db::TypedSemanticDiff`].
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, **zero stored allocators**
//! (`BrandedAlloc` / `UnmanagedVec` / `UnmanagedString` / `DropWith`).
//!
//! - [`Projection`]: Trait implemented by any projection crate (`blaze-project-rust`,
//!   `blaze-project-ruby`, future Python/TS/docs projections) to render immutable snapshots and
//!   semantic diffs into deterministic virtual trees.
//! - [`ProjectedFile<'id>`] & [`ProjectedTree<'id>`]: Single-arena packed output tree (all file
//!   paths in one `path_arena`, all file bytes in one `content_arena` — zero per-file heap
//!   allocations!).
//! - [`SourceMap<'id>`]: Bidirectional `ItemKey <-> (file_idx, byte_start..byte_end)` mapping
//!   with O(log N) binary search in both directions.

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

use core::alloc::Allocator;
use core::fmt;

use blaze_code_db::{
    CodeDbError, SnapshotDigest, TypedSemanticDiff, TypedSnapshot, validate_rel_path,
};
use blaze_id::ItemKey;
use blaze_own::{BrandedAlloc, DropWith, LinearGuard, UnmanagedString, UnmanagedVec};

/// Typed error returned by [`Projection`] implementations and `parse_back` routines.
#[derive(Clone, Debug)]
pub enum ProjectError {
    /// Caller's allocator refused memory.
    AllocFailure,
    /// Underlying `blaze-code-db` error.
    CodeDb(CodeDbError),
    /// Invalid or unsafe relative path.
    InvalidPath,
    /// Integer or offset overflow.
    LengthOverflow,
    /// Requested module was not found in the snapshot.
    MissingModule,
    /// Requested item was not found in the snapshot.
    MissingItem { key: ItemKey },
    /// Reverse parse-back error mapping edited projected text back to `CodeDbTx`.
    ParseBack { what: &'static str },
}

impl From<CodeDbError> for ProjectError {
    #[inline]
    fn from(err: CodeDbError) -> Self {
        ProjectError::CodeDb(err)
    }
}

impl fmt::Display for ProjectError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ProjectError::AllocFailure => f.write_str("blaze-project: allocation refused"),
            ProjectError::CodeDb(e) => write!(f, "blaze-project code-db error: {e}"),
            ProjectError::InvalidPath => f.write_str("blaze-project: invalid relative path"),
            ProjectError::LengthOverflow => f.write_str("blaze-project: byte offset overflow"),
            ProjectError::MissingModule => f.write_str("blaze-project: module not found"),
            ProjectError::MissingItem { key } => {
                write!(f, "blaze-project: item {key:x} not found")
            }
            ProjectError::ParseBack { what } => {
                write!(f, "blaze-project parse_back error: {what}")
            }
        }
    }
}

impl core::error::Error for ProjectError {}

/// Shared options passed to every [`Projection::project_snapshot`] and
/// [`Projection::project_diff`] call.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ProjectionOpts {
    /// Emit verbatim original bytes from `BZSN01.origin_map` for untouched files (`--preserve-untouched`).
    pub preserve_untouched: bool,
    /// Include non-Rust workspace assets (`Cargo.toml`, docs, etc.) verbatim in the projected tree.
    pub include_assets: bool,
    /// Populate bidirectional [`SourceMap`] (`ItemKey <-> byte span`) during projection.
    pub include_source_map: bool,
    /// For interactive views (e.g. `blaze-project-ruby`), include instant `Ruby <-> Full Rust` toggle.
    pub include_rust_toggle: bool,
    /// Include `BZAT01` attestation badges and metadata in projected views.
    pub include_attestations: bool,
}

impl ProjectionOpts {
    pub const DEFAULT: ProjectionOpts = ProjectionOpts {
        preserve_untouched: false,
        include_assets: true,
        include_source_map: true,
        include_rust_toggle: true,
        include_attestations: true,
    };
}

impl Default for ProjectionOpts {
    #[inline]
    fn default() -> Self {
        ProjectionOpts::DEFAULT
    }
}

// ---------------------------------------------------------------------------
// 1. Bidirectional `SourceMap<'id>` (`ItemKey <-> byte span`)
// ---------------------------------------------------------------------------

/// One projected byte span belonging to `item_key` inside projected file `file_idx`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct SourceSpan {
    pub file_idx: u32,
    pub byte_start: u32,
    pub byte_end: u32,
    pub item_key: ItemKey,
}

/// Bidirectional `ItemKey <-> (file_idx, byte_start..byte_end)` source map (zero stored
/// allocators, `32` bytes on 64-bit).
///
/// Stores all spans in **one contiguous `spans` buffer** sorted by `(file_idx, byte_start,
/// byte_end)` plus **one compact index `by_item`** (`(ItemKey, span_idx)`) sorted by `ItemKey`
/// for O(log N) lookups in BOTH directions!
#[blaze::linear]
#[derive(Debug)]
pub struct SourceMap<'id> {
    spans: UnmanagedVec<'id, SourceSpan>,
    by_item: UnmanagedVec<'id, (ItemKey, u32)>,
}

impl<'id> SourceMap<'id> {
    #[inline]
    pub const fn new() -> SourceMap<'id> {
        SourceMap { spans: UnmanagedVec::new(), by_item: UnmanagedVec::new() }
    }

    /// Appends a `(file_idx, byte_start..byte_end) <-> item_key` entry. Call [`SourceMap::finalize`]
    /// once all spans are added to enable O(log N) bidirectional lookups.
    pub fn push<A: Allocator>(
        &mut self,
        file_idx: u32,
        item_key: ItemKey,
        byte_start: u32,
        byte_end: u32,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), ProjectError> {
        self.spans
            .try_push(alloc, SourceSpan { file_idx, byte_start, byte_end, item_key })
            .map_err(|_| ProjectError::AllocFailure)?;
        Ok(())
    }

    /// Sorts `spans` by `(file_idx, byte_start, byte_end)` and builds the `by_item` reverse index.
    pub fn finalize<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), ProjectError> {
        self.spans.sort_unstable();
        self.by_item.clear();
        self.by_item
            .try_reserve(alloc, self.spans.len())
            .map_err(|_| ProjectError::AllocFailure)?;
        for (idx, sp) in self.spans.as_slice().iter().enumerate() {
            let idx_u32 = u32::try_from(idx).map_err(|_| ProjectError::LengthOverflow)?;
            self.by_item
                .try_push(alloc, (sp.item_key, idx_u32))
                .map_err(|_| ProjectError::AllocFailure)?;
        }
        self.by_item.sort_unstable();
        Ok(())
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.spans.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.spans.is_empty()
    }

    /// All spans sorted by `(file_idx, byte_start, byte_end)`.
    #[inline]
    pub fn spans(&self) -> &[SourceSpan] {
        self.spans.as_slice()
    }

    /// Contiguous slice of all spans inside `file_idx` (O(log N) binary search).
    pub fn spans_in_file(&self, file_idx: u32) -> &[SourceSpan] {
        let s = self.spans.as_slice();
        let start = s.partition_point(|sp| sp.file_idx < file_idx);
        let end = s.partition_point(|sp| sp.file_idx <= file_idx);
        s.get(start..end).unwrap_or(&[])
    }

    /// Forward lookup (`(file_idx, byte_offset) -> ItemKey`) in O(log N) binary search.
    pub fn item_at(&self, file_idx: u32, byte_offset: u32) -> Option<ItemKey> {
        let file_spans = self.spans_in_file(file_idx);
        if file_spans.is_empty() {
            return None;
        }
        // Last span whose `byte_start <= byte_offset`.
        let upper = file_spans.partition_point(|sp| sp.byte_start <= byte_offset);
        if upper == 0 {
            return None;
        }
        // Check from `upper - 1` backwards for tightest enclosing span.
        let mut i = upper;
        while i > 0 {
            i -= 1;
            let sp = file_spans[i];
            if byte_offset >= sp.byte_start && byte_offset < sp.byte_end {
                return Some(sp.item_key);
            }
            if sp.byte_end <= byte_offset {
                break;
            }
        }
        None
    }

    /// Reverse lookup (`ItemKey -> Iterator<SourceSpan>`) in O(log N) binary search.
    pub fn spans_for_item(&self, key: ItemKey) -> ItemSpanIter<'_> {
        let idx = self.by_item.as_slice().partition_point(|&(k, _)| k < key);
        ItemSpanIter {
            spans: self.spans.as_slice(),
            by_item: self.by_item.as_slice(),
            cursor: idx,
            key,
        }
    }

    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let SourceMap { spans, by_item } = self;
        let _g = LinearGuard::new(by_item, move |v| v.free(alloc));
        spans.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for SourceMap<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Zero-copy iterator over all [`SourceSpan`]s mapped to a given [`ItemKey`].
#[derive(Clone, Debug)]
pub struct ItemSpanIter<'a> {
    spans: &'a [SourceSpan],
    by_item: &'a [(ItemKey, u32)],
    cursor: usize,
    key: ItemKey,
}

impl<'a> Iterator for ItemSpanIter<'a> {
    type Item = SourceSpan;

    fn next(&mut self) -> Option<SourceSpan> {
        let &(k, span_idx) = self.by_item.get(self.cursor)?;
        if k != self.key {
            return None;
        }
        self.cursor += 1;
        self.spans.get(span_idx as usize).copied()
    }
}

// ---------------------------------------------------------------------------
// 2. `ProjectedFile<'id>` & Single-Arena `ProjectedTree<'id>`
// ---------------------------------------------------------------------------

/// Standalone owned projected file (`40` bytes on 64-bit, zero stored allocator).
#[blaze::linear]
#[derive(Debug)]
pub struct ProjectedFile<'id> {
    pub rel_path: UnmanagedString<'id>,
    pub content: UnmanagedVec<'id, u8>,
    pub is_binary: bool,
    pub preserved_verbatim: bool,
}

impl<'id> ProjectedFile<'id> {
    /// Creates a new owned [`ProjectedFile`] from `rel_path` and `bytes`.
    pub fn new<A: Allocator>(
        rel_path: &str,
        bytes: &[u8],
        is_binary: bool,
        preserved_verbatim: bool,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<ProjectedFile<'id>, ProjectError> {
        validate_rel_path(rel_path).map_err(|_| ProjectError::InvalidPath)?;
        let path = UnmanagedString::try_from_str_in(alloc, rel_path)
            .map_err(|_| ProjectError::AllocFailure)?;
        let path = LinearGuard::new(path, move |s| s.free(alloc));
        let mut content = LinearGuard::new(
            UnmanagedVec::try_with_capacity_in(alloc, bytes.len())
                .map_err(|_| ProjectError::AllocFailure)?,
            move |v: UnmanagedVec<'id, u8>| v.free(alloc),
        );
        content.try_extend_from_slice(alloc, bytes).map_err(|_| ProjectError::AllocFailure)?;
        Ok(ProjectedFile {
            rel_path: LinearGuard::dismiss(path),
            content: LinearGuard::dismiss(content),
            is_binary,
            preserved_verbatim,
        })
    }

    #[inline]
    pub fn rel_path(&self) -> &str {
        self.rel_path.as_str()
    }

    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        self.content.as_slice()
    }

    #[inline]
    pub fn as_str(&self) -> Option<&str> {
        core::str::from_utf8(self.content.as_slice()).ok()
    }

    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let ProjectedFile { rel_path, content, is_binary: _, preserved_verbatim: _ } = self;
        let _g = LinearGuard::new(content, move |v| v.free(alloc));
        rel_path.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for ProjectedFile<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Compact metadata row for one file inside [`ProjectedTree`]'s single-arena storage (`20` bytes).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ProjectedFileEntry {
    pub path_off: u32,
    pub path_len: u32,
    pub data_off: u32,
    pub data_len: u32,
    pub flags: u8,
}

impl ProjectedFileEntry {
    const FLAG_BINARY: u8 = 1;
    const FLAG_VERBATIM: u8 = 2;

    #[inline]
    pub const fn is_binary(self) -> bool {
        self.flags & Self::FLAG_BINARY != 0
    }

    #[inline]
    pub const fn preserved_verbatim(self) -> bool {
        self.flags & Self::FLAG_VERBATIM != 0
    }
}

/// Zero-copy borrowed view of one projected file inside [`ProjectedTree`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ProjectedFileRef<'a> {
    pub file_idx: u32,
    pub rel_path: &'a str,
    pub bytes: &'a [u8],
    pub is_binary: bool,
    pub preserved_verbatim: bool,
}

impl<'a> ProjectedFileRef<'a> {
    #[inline]
    pub fn as_str(self) -> Option<&'a str> {
        core::str::from_utf8(self.bytes).ok()
    }
}

/// Complete deterministic projected file tree + bidirectional [`SourceMap`] (zero stored
/// allocators, SoA single-arena layout with zero per-file heap allocations!).
#[blaze::linear]
#[derive(Debug)]
pub struct ProjectedTree<'id> {
    snapshot_digest: SnapshotDigest,
    entries: UnmanagedVec<'id, ProjectedFileEntry>,
    path_arena: UnmanagedVec<'id, u8>,
    content_arena: UnmanagedVec<'id, u8>,
    source_map: SourceMap<'id>,
}

impl<'id> ProjectedTree<'id> {
    /// Creates an empty [`ProjectedTree`] for `snapshot_digest` (zero allocations).
    #[inline]
    pub const fn new(snapshot_digest: SnapshotDigest) -> ProjectedTree<'id> {
        ProjectedTree {
            snapshot_digest,
            entries: UnmanagedVec::new(),
            path_arena: UnmanagedVec::new(),
            content_arena: UnmanagedVec::new(),
            source_map: SourceMap::new(),
        }
    }

    /// Appends a file into the tree's single arenas, returning its assigned `file_idx`.
    pub fn push_file<A: Allocator>(
        &mut self,
        rel_path: &str,
        bytes: &[u8],
        is_binary: bool,
        preserved_verbatim: bool,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<u32, ProjectError> {
        validate_rel_path(rel_path).map_err(|_| ProjectError::InvalidPath)?;
        let file_idx =
            u32::try_from(self.entries.len()).map_err(|_| ProjectError::LengthOverflow)?;
        let path_off =
            u32::try_from(self.path_arena.len()).map_err(|_| ProjectError::LengthOverflow)?;
        let path_len = u32::try_from(rel_path.len()).map_err(|_| ProjectError::LengthOverflow)?;
        self.path_arena
            .try_extend_from_slice(alloc, rel_path.as_bytes())
            .map_err(|_| ProjectError::AllocFailure)?;

        let data_off =
            u32::try_from(self.content_arena.len()).map_err(|_| ProjectError::LengthOverflow)?;
        let data_len = u32::try_from(bytes.len()).map_err(|_| ProjectError::LengthOverflow)?;
        self.content_arena
            .try_extend_from_slice(alloc, bytes)
            .map_err(|_| ProjectError::AllocFailure)?;

        let mut flags = 0u8;
        if is_binary {
            flags |= ProjectedFileEntry::FLAG_BINARY;
        }
        if preserved_verbatim {
            flags |= ProjectedFileEntry::FLAG_VERBATIM;
        }
        self.entries
            .try_push(alloc, ProjectedFileEntry { path_off, path_len, data_off, data_len, flags })
            .map_err(|_| ProjectError::AllocFailure)?;
        Ok(file_idx)
    }

    /// Appends a standalone [`ProjectedFile`] into the tree, consuming & freeing it.
    pub fn push_owned_file<A: Allocator>(
        &mut self,
        #[blaze::consumes] file: ProjectedFile<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<u32, ProjectError> {
        let file = LinearGuard::new(file, move |f: ProjectedFile<'id>| f.free(alloc));
        self.push_file(
            file.rel_path(),
            file.as_bytes(),
            file.is_binary,
            file.preserved_verbatim,
            alloc,
        )
    }

    /// Finalizes `source_map` for O(log N) bidirectional lookups (`ItemKey <-> byte span`).
    pub fn finalize<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), ProjectError> {
        self.source_map.finalize(alloc)
    }

    #[inline]
    pub const fn snapshot_digest(&self) -> SnapshotDigest {
        self.snapshot_digest
    }

    #[inline]
    pub fn file_count(&self) -> usize {
        self.entries.len()
    }

    /// Zero-copy view of projected file `idx`.
    pub fn file(&self, idx: usize) -> Option<ProjectedFileRef<'_>> {
        let e = *self.entries.as_slice().get(idx)?;
        let pstart = e.path_off as usize;
        let pend = pstart.checked_add(e.path_len as usize)?;
        let rel_path = core::str::from_utf8(self.path_arena.as_slice().get(pstart..pend)?).ok()?;
        let dstart = e.data_off as usize;
        let dend = dstart.checked_add(e.data_len as usize)?;
        let bytes = self.content_arena.as_slice().get(dstart..dend)?;
        Some(ProjectedFileRef {
            file_idx: idx as u32,
            rel_path,
            bytes,
            is_binary: e.is_binary(),
            preserved_verbatim: e.preserved_verbatim(),
        })
    }

    /// Looks up a projected file by normalized relative path.
    pub fn get_file(&self, rel_path: &str) -> Option<ProjectedFileRef<'_>> {
        let norm = rel_path.strip_prefix("./").unwrap_or(rel_path);
        for idx in 0..self.entries.len() {
            if let Some(f) = self.file(idx)
                && f.rel_path == norm
            {
                return Some(f);
            }
        }
        None
    }

    /// Looks up the [`ItemKey`] covering `byte_offset` inside projected file `rel_path`.
    pub fn item_at_path(&self, rel_path: &str, byte_offset: u32) -> Option<ItemKey> {
        let f = self.get_file(rel_path)?;
        self.source_map.item_at(f.file_idx, byte_offset)
    }

    #[inline]
    pub fn source_map(&self) -> &SourceMap<'id> {
        &self.source_map
    }

    #[inline]
    pub fn source_map_mut(&mut self) -> &mut SourceMap<'id> {
        &mut self.source_map
    }

    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let ProjectedTree {
            snapshot_digest: _,
            entries,
            path_arena,
            content_arena,
            source_map,
        } = self;
        let _g1 = LinearGuard::new(source_map, move |s| s.free(alloc));
        let _g2 = LinearGuard::new(content_arena, move |v| v.free(alloc));
        let _g3 = LinearGuard::new(path_arena, move |v| v.free(alloc));
        entries.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for ProjectedTree<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

// ---------------------------------------------------------------------------
// 3. Language-Agnostic `Projection` Trait
// ---------------------------------------------------------------------------

/// Language-agnostic projection trait implemented by projection crates (`blaze-project-rust`,
/// `blaze-project-ruby`, or any third-party projection crate).
pub trait Projection {
    /// Short stable identifier for this projection (e.g. `"rust"`, `"ruby"`).
    fn name(&self) -> &'static str;

    /// Projects a full immutable [`TypedSnapshot`] into a deterministic [`ProjectedTree`] +
    /// bidirectional [`SourceMap`].
    fn project_snapshot<'id, A: Allocator>(
        &self,
        snapshot: &TypedSnapshot<'id>,
        opts: &ProjectionOpts,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<ProjectedTree<'id>, ProjectError>;

    /// Projects a [`TypedSemanticDiff`] between `old` and `new` into a deterministic
    /// [`ProjectedTree`] (e.g. semantic patch or interactive HTML diff viewer).
    fn project_diff<'id, A: Allocator>(
        &self,
        old: &TypedSnapshot<'id>,
        new: &TypedSnapshot<'id>,
        diff: &TypedSemanticDiff<'id>,
        opts: &ProjectionOpts,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<ProjectedTree<'id>, ProjectError>;
}

#[cfg(test)]
mod tests {
    use core::mem;

    use blaze_id::ContentId;
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_own::{BrandedAlloc, LinearGuard, with_brand};

    use super::*;

    #[test]
    fn zero_stored_allocators_and_bidirectional_source_map() {
        #[cfg(target_pointer_width = "64")]
        {
            assert_eq!(mem::size_of::<SourceSpan>(), 44);
            assert_eq!(mem::size_of::<SourceMap<'_>>(), 32);
            assert_eq!(mem::size_of::<ProjectedFile<'_>>(), 40);
            assert_eq!(mem::size_of::<ProjectedFileEntry>(), 20);
            assert_eq!(mem::size_of::<ProjectedTree<'_>>(), 112);
        }

        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let mut tree = LinearGuard::new(
                ProjectedTree::new(SnapshotDigest([0xAB; 32])),
                |t| t.free(&alloc),
            );
            let f0 = tree
                .push_file("src/lib.rs", b"fn a() {}\nfn b() {}\n", false, false, &alloc)
                .expect("push f0");
            let owned = ProjectedFile::new("Cargo.toml", b"[package]\n", false, true, &alloc)
                .expect("owned");
            let f1 = tree.push_owned_file(owned, &alloc).expect("push f1");
            assert_eq!(f0, 0);
            assert_eq!(f1, 1);

            let k_a = ItemKey(ContentId([0x01; 32]));
            let k_b = ItemKey(ContentId([0x02; 32]));
            tree.source_map_mut().push(f0, k_b, 10, 19, &alloc).expect("push span b");
            tree.source_map_mut().push(f0, k_a, 0, 9, &alloc).expect("push span a");
            tree.finalize(&alloc).expect("finalize");

            assert_eq!(tree.file_count(), 2);
            assert_eq!(tree.item_at_path("src/lib.rs", 3), Some(k_a));
            assert_eq!(tree.item_at_path("src/lib.rs", 15), Some(k_b));
            assert_eq!(tree.item_at_path("src/lib.rs", 9), None);

            let mut iter_a = tree.source_map().spans_for_item(k_a);
            let sp_a = iter_a.next().expect("span for k_a");
            assert_eq!((sp_a.file_idx, sp_a.byte_start, sp_a.byte_end), (0, 0, 9));
            assert!(iter_a.next().is_none());

            let cargo = tree.get_file("Cargo.toml").expect("Cargo.toml");
            assert!(cargo.preserved_verbatim);
            assert_eq!(cargo.as_str(), Some("[package]\n"));
        });
        counting.assert_empty();
    }
}
