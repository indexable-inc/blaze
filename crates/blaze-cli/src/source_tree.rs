//! Checkout source reads and live edits. Local checkouts read from the filesystem.
//! Generated workspaces and remote Git PACKs serve compiler reads from memory.

use core::cell::RefCell;
use core::ops::Bound::{Included, Unbounded};
use core::sync::atomic::{AtomicU64, Ordering};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

pub(crate) use blaze_cas::lthash::LtHash;
use blaze_git::Oid;
use blaze_ids::ContentId;
use blaze_own::{DropWith, Heap, LinearGuard};
use blaze_zir::Edition;
use bstd::fs::{Dir, Meta, ReadWrite};
use bstd::mem::{Bytes, Frame};
use bstd::sync::RwLock;

use crate::sweep;

/// Synthetic device id identifying virtual entries served from `BaseTree` / `DirtyOverlay`.
const VIRTUAL_DEV: u64 = 0x424c_5a53_5243_0001; // "BLZSRC\x00\x01"

/// Result of consulting [`SourceTree`] before falling back to local disk I/O.
#[derive(Debug)]
pub(crate) enum Lookup<T> {
    /// Answered authoritatively by `BaseTree` or `DirtyOverlay` with zero disk syscalls.
    Hit(T),
    /// Not authoritatively cached; caller should query the underlying `Dir<ReadWrite>`.
    Miss,
}

/// Atomic fast-path telemetry counters for causal proof (Rule 23) and profiling.
#[derive(Default, Debug)]
pub(crate) struct SourceTreeStats {
    pub(crate) base_hits: AtomicU64,
    pub(crate) overlay_hits: AtomicU64,
    pub(crate) disk_fallbacks: AtomicU64,
    pub(crate) stat_calls_avoided: AtomicU64,
    pub(crate) overlay_delta_hits: AtomicU64,
    pub(crate) delta_files_drained: AtomicU64,
    pub(crate) delta_items_drained: AtomicU64,
    pub(crate) lthash_updates: AtomicU64,
}

/// Plain snapshot of [`SourceTreeStats`].
#[cfg(test)]
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub(crate) struct SourceTreeStatsSnapshot {
    pub(crate) base_hits: u64,
    pub(crate) overlay_hits: u64,
    pub(crate) disk_fallbacks: u64,
    pub(crate) stat_calls_avoided: u64,
    pub(crate) overlay_delta_hits: u64,
    pub(crate) delta_files_drained: u64,
    pub(crate) delta_items_drained: u64,
    pub(crate) lthash_updates: u64,
}

#[cfg(test)]
impl SourceTreeStats {
    pub(crate) fn snapshot(&self) -> SourceTreeStatsSnapshot {
        SourceTreeStatsSnapshot {
            base_hits: self.base_hits.load(Ordering::Relaxed),
            overlay_hits: self.overlay_hits.load(Ordering::Relaxed),
            disk_fallbacks: self.disk_fallbacks.load(Ordering::Relaxed),
            stat_calls_avoided: self.stat_calls_avoided.load(Ordering::Relaxed),
            overlay_delta_hits: self.overlay_delta_hits.load(Ordering::Relaxed),
            delta_files_drained: self.delta_files_drained.load(Ordering::Relaxed),
            delta_items_drained: self.delta_items_drained.load(Ordering::Relaxed),
            lthash_updates: self.lthash_updates.load(Ordering::Relaxed),
        }
    }
}

/// Checkout metadata used by `sweep`, whose content ID domain differs from the overlay's.
#[derive(Clone, Copy, Debug)]
struct FileMeta {
    content_id: ContentId,
    stamp: Option<sweep::Stamp>,
}

type Digest = [u8; 32];
const CONTRIBUTION_DOMAIN: &str = "blaze-source-tree contribution v1";
const VERIFIED_TREE: &[u8] = b"BlazeVerifiedSourceTree\x01";
const VERIFIED_HEADER: usize = VERIFIED_TREE.len() + sweep::FILE_DOMAIN.len() + CONTRIBUTION_DOMAIN.len()
    + 20 + blaze_cas::lthash::BYTES;
// Path length, executable bit, content ID, contribution and blob length.
const VERIFIED_ROW: usize = 2 + 1 + 32 + 32 + 8;

pub(crate) fn file_contribution(path: &str, bytes: &[u8], rust: bool) -> Digest {
    let mut hash = blaze_blake3::Hasher::new_derive_key(CONTRIBUTION_DOMAIN);
    hash.update(&[u8::from(rust)]);
    hash.update(&(bstd::int::Cast::<usize, u64>::widen(path.len())).to_le_bytes());
    hash.update(path.as_bytes());
    hash.update(bytes);
    hash.finalize()
}

#[derive(Clone, Copy)]
pub(crate) struct RustFile<'a> {
    pub(crate) crate_name: &'a str,
    pub(crate) edition: Edition,
}

#[derive(Debug)]
pub(crate) enum SourceError {
    Syntax { crate_name: String, byte: u32, message: String },
    Rust { crate_name: String, error: blaze_zir::ParseError },
}

impl core::fmt::Display for SourceError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Syntax { crate_name, byte, message } => {
                write!(f, "could not parse Rust source for {crate_name} at byte {byte}: {message}")
            }
            Self::Rust { crate_name, error } => {
                write!(f, "could not parse Rust source for {crate_name}: ")?;
                match error {
                    blaze_zir::ParseError::Syntax { byte, message } => {
                        write!(f, "at byte {byte}, {message}")
                    }
                    blaze_zir::ParseError::Utf8(error) => write!(f, "{error}"),
                    blaze_zir::ParseError::TooLarge => f.write_str("file exceeds the parser size limit"),
                    blaze_zir::ParseError::Surface(_) | blaze_zir::ParseError::SurfaceRecord(_)
                    | blaze_zir::ParseError::NotBody(_) | blaze_zir::ParseError::BadExpansion(_) => write!(f, "{error:?}"),
                }
            }
        }
    }
}

impl core::error::Error for SourceError {}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ItemDelta {
    Added,
    Modified,
    Removed,
}

pub(crate) struct FileDelta<'a> {
    #[cfg(test)]
    pub(crate) path: &'a str,
    pub(crate) items: &'a [ItemDelta],
}

#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct OverlayStats {
    pub(crate) overlay_delta_hits: u64,
    pub(crate) drained_files: u64,
    pub(crate) drained_items: u64,
    pub(crate) hash_updates: u64,
    #[cfg(test)]
    pub(crate) noop_edits: u64,
}

type ItemFingerprint = (Digest, Digest);
type ItemSummary = BTreeMap<(u8, String), Vec<ItemFingerprint>>;

fn summarize_rust(
    bytes: &[u8],
    rust: RustFile<'_>,
    heap: &'static Heap,
    validate: bool,
) -> Result<ItemSummary, SourceError> {
    let parse = |error| SourceError::Rust { crate_name: rust.crate_name.to_owned(), error };
    let alloc = heap.alloc();
    let text = match core::str::from_utf8(bytes) {
        Ok(text) => text,
        // An existing Git blob can contain arbitrary bytes; it has no Rust items to compare.
        Err(_) if !validate => return Ok(ItemSummary::new()),
        Err(error) => return Err(parse(blaze_zir::ParseError::Utf8(error))),
    };
    let file = LinearGuard::new(
        blaze_zir::outline_auto_extensions(text, rust.edition, blaze_zir::Bodies::Parsed, alloc)
            .map_err(parse)?,
        |file: blaze_zir::ZirFile| file.drop_with(alloc),
    );
    let view = file.view();
    let outline = view.outline();
    if validate {
        if let Some(error) = outline.errors().next() {
            let message = outline.message(&error).ok_or_else(|| SourceError::Syntax {
                crate_name: rust.crate_name.to_owned(), byte: error.range.start, message: "missing outline diagnostic".to_owned(),
            })?.to_owned();
            return Err(SourceError::Syntax { crate_name: rust.crate_name.to_owned(), byte: error.range.start, message });
        }
    }
    let mut summary = ItemSummary::new();
    for i in 0..file.item_count() {
        if file.item_parent(u32::try_from(i).map_err(|_| parse(blaze_zir::ParseError::TooLarge))?).is_none() {
            let kind = file.item_kind.get(i).ok_or_else(|| parse(blaze_zir::ParseError::TooLarge))?;
            let sig = view.item_sig_hash.get(i).ok_or_else(|| parse(blaze_zir::ParseError::TooLarge))?;
            let body = view.item_body_hash.get(i).ok_or_else(|| parse(blaze_zir::ParseError::TooLarge))?;
            let key = (*kind, view.item_name_text(i).to_owned());
            summary.entry(key).or_default().push((*sig, *body));
        }
    }
    for fingerprints in summary.values_mut() {
        fingerprints.sort_unstable();
    }
    Ok(summary)
}

fn item_deltas(before: Option<&ItemSummary>, after: Option<&ItemSummary>) -> Vec<ItemDelta> {
    let empty = ItemSummary::new();
    let before = before.unwrap_or(&empty);
    let after = after.unwrap_or(&empty);
    let mut deltas = Vec::new();
    for (key, old) in before {
        let new = after.get(key).map_or(&[] as &[ItemFingerprint], Vec::as_slice);
        // Match unchanged duplicates first, then pair the remaining old and new items.
        let (mut i, mut j, mut equal) = (0, 0, 0);
        while let (Some(a), Some(b)) = (old.get(i), new.get(j)) {
            match a.cmp(b) {
                core::cmp::Ordering::Less => i += 1,
                core::cmp::Ordering::Greater => j += 1,
                core::cmp::Ordering::Equal => {
                    i += 1;
                    j += 1;
                    equal += 1;
                }
            }
        }
        deltas.extend(core::iter::repeat(ItemDelta::Modified).take(old.len().min(new.len()) - equal));
        deltas.extend(core::iter::repeat(ItemDelta::Removed).take(old.len().saturating_sub(new.len())));
        deltas.extend(core::iter::repeat(ItemDelta::Added).take(new.len().saturating_sub(old.len())));
    }
    for (key, new) in after {
        if !before.contains_key(key) {
            deltas.extend(core::iter::repeat(ItemDelta::Added).take(new.len()));
        }
    }
    deltas
}

struct FileState {
    contribution: Digest,
    edition: Option<Edition>,
    items: Option<ItemSummary>,
}

impl FileState {
    fn identity(&self) -> (Digest, Option<Edition>) {
        (self.contribution, self.edition)
    }
}

struct DeltaRow {
    #[cfg(test)]
    path: String,
    items: Vec<ItemDelta>,
}

struct WorkspaceOverlay {
    files: BTreeMap<String, Vec<u8>>,
    state: BTreeMap<String, FileState>,
    pending: BTreeMap<String, Option<FileState>>,
    root: LtHash,
    stats: OverlayStats,
}

impl WorkspaceOverlay {
    fn lookup(&self, path: &str) -> Option<&[u8]> {
        self.files.get(path).map(Vec::as_slice)
    }

    fn edit(
        &mut self,
        path: &str,
        bytes: Option<&[u8]>,
        rust: Option<RustFile<'_>>,
        heap: &'static Heap,
    ) -> Result<bool, SourceError> {
        let old_bytes = self.lookup(path);
        let old_state = self.state.get(path);
        let edition = bytes.and(rust.map(|rust| rust.edition));
        if old_bytes == bytes && old_state.and_then(|state| state.edition) == edition {
            #[cfg(test)]
            {
                self.stats.noop_edits += 1;
            }
            return Ok(false);
        }
        let after = bytes.map(|bytes| -> Result<FileState, SourceError> {
            let items = rust.map(|rust| summarize_rust(bytes, rust, heap, true)).transpose()?;
            Ok(FileState { contribution: file_contribution(path, bytes, edition.is_some()), edition, items })
        }).transpose()?;
        // PACK files start with no item summary. Only parse one after a live edit touches it.
        let base_items = if let (Some(FileState { items: None, edition: Some(edition), .. }), Some(old), Some(mut rust)) =
            (old_state, old_bytes, inferred_rust_file(path))
        {
            if self.pending.contains_key(path) {
                None
            } else {
                rust.edition = *edition;
                Some(summarize_rust(old, rust, heap, false)?)
            }
        } else {
            None
        };
        let content_changed = old_state.map(|state| state.contribution) != after.as_ref().map(|state| state.contribution);
        let mut before = self.state.remove(path);
        if let Some(state) = before.as_mut() {
            if content_changed {
                self.root.remove(&state.contribution);
                self.stats.hash_updates += 1;
            }
            if base_items.is_some() {
                state.items = base_items;
            }
        }
        self.pending.entry(path.to_owned()).or_insert(before);
        if let (Some(bytes), Some(after)) = (bytes, after) {
            if content_changed {
                self.root.add(&after.contribution);
                self.stats.hash_updates += 1;
            }
            self.state.insert(path.to_owned(), after);
            self.files.insert(path.to_owned(), bytes.to_vec());
        } else {
            self.files.remove(path);
        }
        Ok(content_changed)
    }

    fn drain_delta(&mut self) -> Vec<DeltaRow> {
        let mut rows = Vec::new();
        for (path, before) in core::mem::take(&mut self.pending) {
            let after = self.state.get(&path);
            if before.as_ref().map(FileState::identity) == after.map(FileState::identity) {
                continue;
            }
            let items = item_deltas(
                before.as_ref().and_then(|state| state.items.as_ref()),
                after.and_then(|state| state.items.as_ref()),
            );
            self.stats.overlay_delta_hits += 1;
            self.stats.drained_files += 1;
            self.stats.drained_items += bstd::int::Cast::<usize, u64>::widen(items.len());
            rows.push(DeltaRow {
                #[cfg(test)]
                path,
                items,
            });
        }
        rows
    }
}

/// In-memory base and checkout metadata for indexed file and directory lookups.
struct BaseTree {
    index: BaseIndex,
    overlay: WorkspaceOverlay,
}

struct BaseIndex {
    files: BTreeMap<String, FileMeta>,
    /// Normalized directory path (`""` for root) -> sorted `(name, is_dir)`.
    dirs: BTreeMap<String, Vec<(String, bool)>>,
}

impl BaseTree {
    fn from_files(files: BTreeMap<String, Vec<u8>>) -> Self {
        let mut state = BTreeMap::new();
        let mut root = LtHash::zero();
        let file_meta = files.iter().map(|(path, bytes)| {
            let edition = inferred_rust_file(path).map(|rust| rust.edition);
            let contribution = file_contribution(path, bytes, edition.is_some());
            root.add(&contribution);
            state.insert(path.clone(), FileState { contribution, edition, items: None });
            let content_id = ContentId::of(sweep::FILE_DOMAIN, bytes);
            (path.clone(), FileMeta { content_id, stamp: None })
        }).collect();
        Self::indexed(files, file_meta, state, root)
    }

    fn indexed(
        files: BTreeMap<String, Vec<u8>>,
        file_meta: BTreeMap<String, FileMeta>,
        state: BTreeMap<String, FileState>,
        root: LtHash,
    ) -> Self {
        let mut dir_sets = BTreeMap::new();
        for path in files.keys() {
            record_path_in_dirs(&mut dir_sets, path);
        }
        let dirs = dir_sets.into_iter().map(|(dir, set)| (dir, set.into_iter().collect())).collect();
        let overlay = WorkspaceOverlay { files, state, pending: BTreeMap::new(), root, stats: OverlayStats::default() };
        Self { index: BaseIndex { files: file_meta, dirs }, overlay }
    }
}

impl BaseIndex {
    fn has_dir(&self, norm_dir: &str) -> bool {
        self.dirs.contains_key(norm_dir)
    }

    fn dir_entries(&self, norm_dir: &str) -> Option<&[(String, bool)]> {
        self.dirs.get(norm_dir).map(Vec::as_slice)
    }
}

/// Live byte and delta owner plus CLI metadata for paths observed on disk or supplied by a caller.
struct OverlayHolder {
    overlay: WorkspaceOverlay,
    /// `None` records a confirmed absent path.
    entries: BTreeMap<String, Option<FileMeta>>,
}

/// A checkout snapshot with live file edits.
pub(crate) struct SourceTree {
    heap: &'static Heap,
    remote_commit: Option<Oid>,
    remote_executables: BTreeSet<String>,
    base: BaseIndex,
    overlay: RwLock<OverlayHolder>,
    /// `true` for local checkouts (disk fallback allowed on uncached misses); `false` for remote
    /// GitHub PACK v2 checkouts (the PACK remains authoritative for compiler reads).
    has_disk_backing: bool,
    stats: SourceTreeStats,
}

/// Only an untracked regular file beside its intended target can be an
/// interrupted bstd publish: `.<leaf>.[<16 hex nonce>.]<sequence>.bstd-new`.
fn checkout_temporary(leaf: &str, expected: &[(String, bool)]) -> bool {
    let Some(tagged) = leaf.strip_prefix('.').and_then(|s| s.strip_suffix(".bstd-new")) else {
        return false;
    };
    let Some((stem, sequence)) = tagged.rsplit_once('.') else { return false };
    if sequence.starts_with('+') || sequence.parse::<u64>().is_err() {
        return false;
    }
    let tracked_file = |name: &str| {
        expected.binary_search_by(|(entry, _)| entry.as_str().cmp(name)).is_ok_and(|i| !expected[i].1)
    };
    tracked_file(stem) || stem.rsplit_once('.').map_or(false, |(name, nonce)| {
        nonce.len() == 16 && nonce.bytes().all(|b| b.is_ascii_hexdigit()) && tracked_file(name)
    })
}

/// Project links as ordinary files for both virtual reads and native inputs.
/// Keep the original namespace immutable throughout resolution. In particular,
/// a link inside an aliased directory is relative to its original parent.
fn expand_pack_links(
    files: &mut BTreeMap<String, Vec<u8>>,
    links: &BTreeMap<String, String>,
    executables: &mut BTreeSet<String>,
    mut remaining: u64,
) -> Result<(), String> {
    if links.is_empty() {
        return Ok(());
    }
    let limits = blaze_git_fetch::TreeLimits::SHIPPED;
    let mut resolved = BTreeMap::new();
    for path in links.keys() {
        let prefix = dir_prefix(path);
        if paths_under(files, &prefix).next().is_some() || paths_under(links, &prefix).next().is_some() {
            return Err(format!("Git symlink also names a directory at {path}"));
        }
        let target = crate::remote_checkout::resolve_pack_link(path, links, files)?;
        resolved.insert(path.clone(), target);
    }
    let mut pending: Vec<_> = resolved.iter().map(|(path, target)| (path.clone(), target.clone())).collect();
    let mut aliases = BTreeMap::new();
    while let Some((alias, target)) = pending.pop() {
        if let Some(bytes) = files.get(&target) {
            remaining = remaining.checked_sub(bstd::int::Cast::<usize, u64>::widen(bytes.len()))
                .ok_or_else(|| format!("Git working tree exceeds byte limit at {alias}"))?;
            if executables.contains(&target) {
                executables.insert(alias.clone());
            }
            aliases.insert(alias, bytes.clone());
            continue;
        }
        let prefix = dir_prefix(&target);
        let mut children = paths_under(files, &prefix).chain(paths_under(&resolved, &prefix)).peekable();
        if children.peek().is_none() {
            return Err(format!("missing Git symlink target {target} at {alias}"));
        }
        for child in children {
            let suffix = child.strip_prefix(prefix.as_str())
                .ok_or_else(|| format!("Git symlink child {child} outside {target} at {alias}"))?;
            let path = join_rel(&alias, suffix);
            if path.len() > usize::from(limits.most_path)
                || path.matches('/').count() > usize::from(limits.most_depth)
                || files.len() + aliases.len() + pending.len() >= bstd::int::idx(limits.most_files)
            {
                return Err(format!("Git symlink expansion exceeds tree limits at {alias}"));
            }
            let source = resolved.get(child).map_or(child, String::as_str);
            pending.push((path, source.to_owned()));
        }
    }
    files.append(&mut aliases);
    Ok(())
}

impl SourceTree {
    /// Constructs a [`SourceTree`] directly from a [`BaseTree`] and overlay mode.
    fn from_base(
        base: BaseTree,
        has_disk_backing: bool,
        heap: &'static Heap,
    ) -> Self {
        let BaseTree { index, overlay } = base;
        Self {
            heap,
            remote_commit: None,
            remote_executables: BTreeSet::new(),
            base: index,
            overlay: RwLock::new("checkout source overlay", OverlayHolder {
                overlay,
                entries: BTreeMap::new(),
            }),
            has_disk_backing,
            stats: SourceTreeStats::default(),
        }
    }

    /// A complete empty workspace populated by a generated or watched source stream.
    pub(crate) fn new_virtual(heap: &'static Heap) -> Self {
        Self::from_base(BaseTree::from_files(BTreeMap::new()), false, heap)
    }

    /// Opens a disk-backed checkout. Disk reads do not populate the live edit overlay.
    pub(crate) fn open_local(_root: &Dir<ReadWrite>, heap: &'static Heap) -> Self {
        Self::from_base(BaseTree::from_files(BTreeMap::new()), true, heap)
    }

    /// Decodes the selected commit from a Git PACK v2 without unpacking a working tree.
    pub(crate) fn open_or_import_remote_pack(
        commit_oid: Oid,
        pack_bytes: &[u8],
        heap: &'static Heap,
    ) -> Result<Self, String> {
        use blaze_git_fetch::{Index, Mode, PackLimits, TreeLimits, files};

        let alloc = heap.alloc();
        let limits = PackLimits::SHIPPED;
        let mut index = Index::new_in(pack_bytes, limits, alloc)
            .map_err(|error| format!("invalid Git PACK: {error:?}"))?;
        let mut listed = Vec::new();
        let mut executables = BTreeSet::new();
        let mut unsupported = None;
        files(&mut index, commit_oid, TreeLimits::SHIPPED, alloc, |file| {
            if unsupported.is_some() {
                return;
            }
            match (file.mode, file.object) {
                (Mode::File | Mode::Exec | Mode::Symlink, Some(object)) => {
                    if file.mode == Mode::Exec {
                        executables.insert(file.path.to_owned());
                    }
                    listed.push((file.path.to_owned(), object, file.mode));
                }
                (Mode::Submodule, _) => {
                    unsupported = Some(format!("Git PACK contains an unavailable submodule at {}", file.path));
                }
                (Mode::File | Mode::Exec | Mode::Symlink, None) => {
                    unsupported = Some(format!("Git PACK lacks the blob at {}", file.path));
                }
            }
        }).map_err(|error| format!("could not read tree for {commit_oid}: {error:?}"))?;
        if let Some(error) = unsupported {
            return Err(error);
        }

        let mut files = BTreeMap::new();
        let mut links = BTreeMap::new();
        let mut remaining = limits.most_total;
        for (path, object, mode) in listed {
            if mode == Mode::Symlink && object.size > u64::from(TreeLimits::SHIPPED.most_path) {
                return Err(format!("Git symlink target too long at {path}"));
            }
            remaining = remaining.checked_sub(object.size)
                .ok_or_else(|| format!("Git working tree exceeds {} bytes", limits.most_total))?;
            let size = usize::try_from(object.size)
                .map_err(|_| format!("Git blob is too large at {path}"))?;
            let mut bytes = Vec::new();
            bytes.try_reserve_exact(size)
                .map_err(|error| format!("could not allocate Git blob at {path}: {error}"))?;
            bytes.resize(size, 0);
            index.read(object, &mut bytes)
                .map_err(|error| format!("could not read Git blob at {path}: {error:?}"))?;
            if files.contains_key(&path) || links.contains_key(&path) {
                return Err(format!("Git tree contains a duplicate path at {path}"));
            }
            if mode == Mode::Symlink {
                let target = String::from_utf8(bytes)
                    .map_err(|_| format!("invalid UTF-8 in Git symlink at {path}"))?;
                links.insert(path, target);
            } else {
                files.insert(path, bytes);
            }
        }
        expand_pack_links(&mut files, &links, &mut executables, remaining)?;
        Self::remote(BaseTree::from_files(files), commit_oid, executables, heap)
    }

    fn remote(
        base: BaseTree,
        commit_oid: Oid,
        executables: BTreeSet<String>,
        heap: &'static Heap,
    ) -> Result<Self, String> {
        if let Some(path) = base.index.dirs.keys().find(|path| base.index.files.contains_key(*path)) {
            return Err(format!("Git tree contains both a file and directory at {path}"));
        }
        let mut tree = Self::from_base(base, false, heap);
        tree.remote_commit = Some(commit_oid);
        tree.remote_executables = executables;
        Ok(tree)
    }

    /// Snapshot only the immutable result of PACK verification, before any live edits.
    /// Sorted paths include expanded links. One extent checksum covers data and metadata.
    pub(crate) fn encode_verified(&self) -> Result<Vec<u8>, &'static str> {
        let guard = self.overlay.read();
        if !guard.entries.is_empty() {
            return Err("cannot cache a modified Git checkout");
        }
        let commit = self.remote_commit.ok_or("missing verified Git commit")?;
        let overlay = &guard.overlay;
        let size = overlay.files.iter().try_fold(VERIFIED_HEADER + 32, |size, (path, bytes)| {
            size.checked_add(VERIFIED_ROW)?.checked_add(path.len())?.checked_add(bytes.len())
        }).ok_or("verified Git tree size overflow")?;
        let mut out = Vec::new();
        out.try_reserve_exact(size).map_err(|_| "cannot reserve verified Git tree bytes")?;
        out.extend_from_slice(VERIFIED_TREE);
        out.extend_from_slice(sweep::FILE_DOMAIN.as_bytes());
        out.extend_from_slice(CONTRIBUTION_DOMAIN.as_bytes());
        out.extend_from_slice(&commit.0);
        out.extend_from_slice(&overlay.root.to_bytes());
        for (path, bytes) in &overlay.files {
            let len = u16::try_from(path.len()).map_err(|_| "verified Git path too long")?;
            out.extend_from_slice(&len.to_le_bytes());
            out.extend_from_slice(path.as_bytes());
            out.push(u8::from(self.remote_executables.contains(path)));
            let meta = self.base.files.get(path).ok_or("missing verified Git file metadata")?;
            let state = overlay.state.get(path).ok_or("missing verified Git file state")?;
            out.extend_from_slice(&meta.content_id.0);
            out.extend_from_slice(&state.contribution);
            let size = u64::try_from(bytes.len()).map_err(|_| "verified Git file too large")?;
            out.extend_from_slice(&size.to_le_bytes());
            out.extend_from_slice(bytes);
        }
        let checksum = blaze_blake3::hash(&out);
        out.extend_from_slice(&checksum);
        debug_assert_eq!(out.len(), size);
        Ok(out)
    }

    /// Restore both digest domains and the accumulated root without opening the
    /// PACK or computing any per-file hashes. A torn or stale extent is a miss.
    pub(crate) fn open_verified(commit: Oid, bytes: &[u8], heap: &'static Heap) -> Option<Self> {
        fn take<'a>(rows: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
            let prefix = rows.get(..n)?;
            *rows = rows.get(n..)?;
            Some(prefix)
        }

        let (body, checksum) = bytes.split_at(bytes.len().checked_sub(32)?);
        let limits = blaze_git_fetch::TreeLimits::SHIPPED;
        let pack = blaze_git_fetch::PackLimits::SHIPPED;
        let max_body = bstd::int::Cast::<usize, u64>::widen(VERIFIED_HEADER) + pack.most_total
            + u64::from(limits.most_files) * (bstd::int::Cast::<usize, u64>::widen(VERIFIED_ROW) + u64::from(limits.most_path));
        if body.len() < VERIFIED_HEADER || bstd::int::Cast::<usize, u64>::widen(body.len()) > max_body {
            return None;
        }
        let mut rows = body.strip_prefix(VERIFIED_TREE)?
            .strip_prefix(sweep::FILE_DOMAIN.as_bytes())?
            .strip_prefix(CONTRIBUTION_DOMAIN.as_bytes())?
            .strip_prefix(&commit.0)?;
        if &blaze_blake3::hash(body) != checksum {
            return None;
        }
        let Ok(root) = take(&mut rows, blaze_cas::lthash::BYTES)?.try_into() else { return None };
        let mut remaining = pack.most_total;
        let mut files = BTreeMap::<String, Vec<u8>>::new();
        let mut meta = BTreeMap::new();
        let mut state = BTreeMap::new();
        let mut executables = BTreeSet::new();
        while !rows.is_empty() {
            let len = u16::from_le_bytes(take(&mut rows, 2)?.try_into().ok()?);
            let path = core::str::from_utf8(take(&mut rows, usize::from(len))?).ok()?;
            if len > limits.most_path || files.len() >= bstd::int::idx(limits.most_files)
                || files.last_key_value().map_or(false, |(prev, _)| prev.as_str() >= path)
                || path.matches('/').count() > usize::from(limits.most_depth)
                || path.contains(['\\', '\0'])
                || path.split('/').any(|part| matches!(part, "" | "." | "..") || part.eq_ignore_ascii_case(".git"))
            {
                return None;
            }
            match *take(&mut rows, 1)?.first()? {
                0 => {}
                1 => { executables.insert(path.to_owned()); }
                _ => return None,
            }
            let content_id = ContentId(take(&mut rows, 32)?.try_into().ok()?);
            let contribution = take(&mut rows, 32)?.try_into().ok()?;
            let size = u64::from_le_bytes(take(&mut rows, 8)?.try_into().ok()?);
            if size > pack.most_object {
                return None;
            }
            remaining = remaining.checked_sub(size)?;
            let bytes = take(&mut rows, usize::try_from(size).ok()?)?;
            let edition = inferred_rust_file(path).map(|rust| rust.edition);
            state.insert(path.to_owned(), FileState { contribution, edition, items: None });
            meta.insert(path.to_owned(), FileMeta { content_id, stamp: None });
            files.insert(path.to_owned(), bytes.to_vec());
        }
        let base = BaseTree::indexed(files, meta, state, LtHash::from_bytes(root));
        Self::remote(base, commit, executables, heap).ok()
    }

    /// Native scripts and path macros can open arbitrary checkout-relative inputs.
    /// Project the complete verified snapshot only for layouts that need that API.
    /// Files become visible atomically. The next opener checks every existing entry
    /// and can complete an interrupted projection without trusting a marker.
    pub(crate) fn prepare_native_inputs(
        &self, cx: &bstd::cx::Cx, root: &Dir<ReadWrite>, frame: &Frame,
    ) -> Result<(), crate::CliError> {
        use bstd::fs::{Content, Durable, EntryKind, FileMode};
        use bstd::path::Path;
        use crate::CliError;

        let Some(commit) = self.remote_commit else { return Ok(()) };
        let Some(name) = root.name().name() else {
            return Err(CliError::Text { what: "missing GitHub checkout anchor for native inputs" });
        };
        let anchor = name.as_str();
        // Fs::home names the anchor relative to HOME on native drivers, and
        // beneath the simulated home prefix on the single simulation driver.
        let expected_anchor = format!("{}/pack-{commit}", crate::remote_checkout::REMOTE_CHECKOUTS);
        if !anchor.strip_suffix(expected_anchor.as_str()).map_or(false, |prefix| prefix.is_empty() || prefix.ends_with('/')) {
            return Err(CliError::Changed { paths: anchor.to_owned() });
        }
        let home = root.world().need_fs()?.root();
        let lock = home.lock_exclusive(cx, &Path::new(&format!("{anchor}.lock"))?)?;
        let guard = self.overlay.read();
        if !guard.entries.is_empty() {
            return Err(CliError::Changed { paths: anchor.to_owned() });
        }
        let mut buf = Bytes::new_in(frame, "verifying native checkout input");
        // BTreeMap order visits each parent before its children.
        for (dir, expected) in &self.base.dirs {
            let folder = if dir.is_empty() { anchor.to_owned() } else { format!("{anchor}/{dir}") };
            let entries = home.entries_confined(cx, &Path::new(&folder)?)?
                .ok_or_else(|| CliError::Changed { paths: folder.clone() })?;
            for (leaf, kind) in entries.iter() {
                // The engine writes profiles and package indexes between runs.
                // The sandbox excludes this root directory from served inputs.
                if dir.is_empty() && leaf == crate::clean::CHECKOUT_STATE && kind == EntryKind::Dir {
                    continue;
                }
                match expected.binary_search_by(|(name, _)| name.as_str().cmp(leaf)) {
                    Ok(i) if kind == (if expected[i].1 { EntryKind::Dir } else { EntryKind::File }) => {}
                    Err(_) if kind == EntryKind::File && checkout_temporary(leaf, expected) => {
                        // The checkout lock excludes a live publisher. This can
                        // also be a second link to an already published file.
                        root.remove(cx, &Path::new(&join_rel(dir, leaf))?, Durable::No)?;
                    }
                    Ok(_) | Err(_) => return Err(CliError::Changed { paths: format!("{folder}/{leaf}") }),
                }
            }
            for (leaf, is_dir) in expected {
                let rel = join_rel(dir, leaf);
                let path = Path::new(&rel)?;
                let existing = entries.find(leaf);
                if *is_dir {
                    if existing.is_none() {
                        root.make_dir(cx, &path, Durable::No)?;
                    }
                    continue;
                }
                let bytes = guard.overlay.lookup(&rel).ok_or_else(|| CliError::Changed { paths: rel.clone() })?;
                if let Some(i) = existing {
                    buf.clear();
                    if entries.len_of(i) != bstd::int::Cast::<usize, u64>::widen(bytes.len())
                        || root.read_all_confined(cx, &path, &mut buf)? != bytes.len()
                        || buf.as_slice() != bytes
                    {
                        return Err(CliError::Changed { paths: rel });
                    }
                } else if !root.publish_if_absent(cx, &path, Content::bytes(bytes), Durable::No)? {
                    return Err(CliError::Changed { paths: rel });
                }
                if cfg!(unix) {
                    let mode = if self.remote_executables.contains(&rel) { FileMode::EXECUTABLE } else { FileMode::FILE };
                    // Repair older checkouts and interruptions between publication
                    // and chmod. Never chmod an existing, possibly shared inode.
                    if existing.map_or(0, |i| entries.mode(i) & 0o111) != (mode.bits() & 0o111) {
                        if existing.is_some() {
                            root.publish(cx, &path, Content::bytes(bytes), Durable::No)?;
                        }
                        root.set_mode(cx, &path, mode, Durable::No)?;
                    }
                }
            }
        }
        lock.unlock(cx)?;
        Ok(())
    }

    pub(crate) fn apply_workspace_edit(
        &self,
        path: &str,
        bytes: &[u8],
        stamp: Option<sweep::Stamp>,
    ) -> Result<LtHash, SourceError> {
        self.apply_edit(path, bytes, None, stamp)
    }

    pub(crate) fn apply_edit(
        &self,
        path: &str,
        bytes: &[u8],
        rust: Option<RustFile<'_>>,
        stamp: Option<sweep::Stamp>,
    ) -> Result<LtHash, SourceError> {
        let norm = normalize_rel(path);
        let rust = inferred_rust_file(norm).map(|inferred| rust.unwrap_or(inferred));
        let mut guard = self.overlay.write();
        let before = guard.overlay.stats.hash_updates;
        let changed = guard.overlay.edit(norm, Some(bytes), rust, self.heap)?;
        let content_id = if changed {
            ContentId::of(sweep::FILE_DOMAIN, bytes)
        } else {
            guard.entries.get(norm).copied().flatten().or_else(|| self.base.files.get(norm).copied())
                .map_or_else(|| ContentId::of(sweep::FILE_DOMAIN, bytes), |meta| meta.content_id)
        };
        guard.entries.insert(norm.to_owned(), Some(FileMeta { content_id, stamp }));
        self.stats
            .lthash_updates
            .fetch_add(guard.overlay.stats.hash_updates - before, Ordering::Relaxed);
        Ok(guard.overlay.root.clone())
    }

    /// Marks `path` as deleted in the live workspace.
    #[cfg(test)]
    pub(crate) fn mark_deleted(&self, path: &str) {
        if let Err(err) = self.try_mark_deleted(path) {
            std::eprintln!("blaze: could not record removal of `{path}`: {err}");
        }
    }

    pub(crate) fn try_mark_deleted(&self, path: &str) -> Result<(), SourceError> {
        let path = normalize_rel(path);
        let mut guard = self.overlay.write();
        let before = guard.overlay.stats.hash_updates;
        guard.overlay.edit(path, None, None, self.heap)?;
        if self.has_disk_backing || self.base.files.contains_key(path) {
            guard.entries.insert(path.to_owned(), None);
        } else {
            guard.entries.remove(path);
        }
        self.stats
            .lthash_updates
            .fetch_add(guard.overlay.stats.hash_updates - before, Ordering::Relaxed);
        Ok(())
    }

    /// Returns whether this tree has local disk backing (`false` for zero-unpack remote PACK v2).
    #[inline]
    pub(crate) fn has_disk_backing(&self) -> bool {
        self.has_disk_backing
    }

    /// Number of files indexed in the immutable [`BaseTree`].
    #[cfg(test)]
    #[inline]
    pub(crate) fn base_file_count(&self) -> usize {
        self.base.files.len()
    }

    /// Snapshot of fast-path hit counters.
    #[cfg(test)]
    pub(crate) fn stats_snapshot(&self) -> SourceTreeStatsSnapshot {
        self.stats.snapshot()
    }

    /// Drain pending changes relative to the previous live observation boundary.
    pub(crate) fn drain_deltas(&self, mut emit: impl FnMut(FileDelta<'_>)) -> usize {
        let rows = {
            let mut guard = self.overlay.write();
            let before = guard.overlay.stats;
            let rows = guard.overlay.drain_delta();
            let after = guard.overlay.stats;
            self.stats
                .overlay_delta_hits
                .fetch_add(after.overlay_delta_hits - before.overlay_delta_hits, Ordering::Relaxed);
            self.stats
                .delta_files_drained
                .fetch_add(after.drained_files - before.drained_files, Ordering::Relaxed);
            self.stats
                .delta_items_drained
                .fetch_add(after.drained_items - before.drained_items, Ordering::Relaxed);
            rows
        };
        let count = rows.len();
        for row in &rows {
            emit(FileDelta {
                #[cfg(test)]
                path: row.path.as_str(),
                items: row.items.as_slice(),
            });
        }
        count
    }

    pub(crate) fn workspace_lthash(&self) -> LtHash {
        self.overlay.read().overlay.root.clone()
    }

    #[cfg(test)]
    pub(crate) fn overlay_stats(&self) -> OverlayStats {
        self.overlay.read().overlay.stats
    }

    fn lookup_visible_file<'a>(
        &self,
        guard: &'a OverlayHolder,
        path: &str,
    ) -> Lookup<Option<(&'a [u8], FileMeta)>> {
        let (entry, hits) = if let Some(entry) = guard.entries.get(path) {
            (*entry, &self.stats.overlay_hits)
        } else if !self.has_disk_backing {
            (self.base.files.get(path).copied(), &self.stats.base_hits)
        } else {
            self.stats.disk_fallbacks.fetch_add(1, Ordering::Relaxed);
            return Lookup::Miss;
        };
        hits.fetch_add(1, Ordering::Relaxed);
        self.stats.stat_calls_avoided.fetch_add(1, Ordering::Relaxed);
        Lookup::Hit(entry.and_then(|meta| guard.overlay.lookup(path).map(|bytes| (bytes, meta))))
    }

    /// Answers `stat_checkout_entry` from the live workspace before falling back to disk.
    pub(crate) fn stat(&self, path: &str) -> Lookup<Option<Meta>> {
        if sweep::split_above(path).is_some() {
            self.stats.disk_fallbacks.fetch_add(1, Ordering::Relaxed);
            return Lookup::Miss;
        }
        let norm = normalize_rel(path);
        let guard = self.overlay.read();

        // A local tree answers only files supplied explicitly by a caller.
        match self.lookup_visible_file(&guard, norm) {
            Lookup::Hit(Some((bytes, meta))) => Lookup::Hit(Some(virtual_file_meta(
                bstd::int::Cast::<usize, u64>::widen(bytes.len()),
                &meta.content_id,
                meta.stamp,
            ))),
            Lookup::Hit(None) if !self.has_disk_backing
                && (norm.is_empty() || self.dir_has_any_live_file(norm, &guard)) => {
                Lookup::Hit(Some(virtual_dir_meta(norm)))
            }
            Lookup::Hit(None) => Lookup::Hit(None),
            Lookup::Miss => Lookup::Miss,
        }
    }

    /// Answers `read_checkout_file` from `DirtyOverlay` -> `BaseTree` before falling back to disk.
    pub(crate) fn read_file(&self, path: &str, into: &mut Bytes<'_>) -> Result<Lookup<Option<usize>>, bstd::Stopped> {
        if sweep::split_above(path).is_some() {
            self.stats.disk_fallbacks.fetch_add(1, Ordering::Relaxed);
            return Ok(Lookup::Miss);
        }
        let norm = normalize_rel(path);
        let guard = self.overlay.read();

        Ok(match self.lookup_visible_file(&guard, norm) {
            Lookup::Hit(Some((bytes, _))) => {
                into.try_reserve(bytes.len().saturating_sub(into.len()))?;
                into.truncate(0);
                into.try_extend(bytes)?;
                Lookup::Hit(Some(bytes.len()))
            }
            Lookup::Hit(None) => Lookup::Hit(None),
            Lookup::Miss => Lookup::Miss,
        })
    }

    /// Answers a directory listing from `BaseTree` merged with `DirtyOverlay` when complete or
    /// virtual (remote PACK v2). Returns sorted direct `(name, is_dir)` entries.
    pub(crate) fn list_dir(&self, dir: &str) -> Lookup<Option<Vec<(String, bool)>>> {
        if sweep::split_above(dir).is_some() {
            self.stats.disk_fallbacks.fetch_add(1, Ordering::Relaxed);
            return Lookup::Miss;
        }
        let norm_dir = normalize_rel(dir);
        let guard = self.overlay.read();

        if self.has_disk_backing {
            self.stats.disk_fallbacks.fetch_add(1, Ordering::Relaxed);
            return Lookup::Miss;
        }

        let base_exists = self.base.has_dir(norm_dir);
        if !base_exists && !self.dir_has_any_live_file(norm_dir, &guard) && !norm_dir.is_empty() {
            self.stats.base_hits.fetch_add(1, Ordering::Relaxed);
            self.stats.stat_calls_avoided.fetch_add(1, Ordering::Relaxed);
            return Lookup::Hit(None);
        }

        let mut merged: BTreeMap<String, bool> = BTreeMap::new();
        if let Some(entries) = self.base.dir_entries(norm_dir) {
            for (name, is_dir) in entries {
                let child_path = join_rel(norm_dir, name);
                if !is_dir && guard.overlay.lookup(&child_path).is_none() {
                    continue;
                }
                merged.insert(name.clone(), *is_dir);
            }
        }

        // Apply overlay additions (files and their implied parent directories).
        let prefix = dir_prefix(norm_dir);
        let mut touched_overlay = false;
        for (path, meta) in guard.entries.range::<str, _>((Included(prefix.as_str()), Unbounded)) {
            let Some(rest) = path.strip_prefix(prefix.as_str()) else { break };
            if meta.is_none() || rest.is_empty() {
                continue;
            }
            touched_overlay = true;
            match rest.split_once('/') {
                Some((sub_dir, _)) => {
                    merged.insert(sub_dir.to_owned(), true);
                }
                None => {
                    merged.insert(rest.to_owned(), false);
                }
            }
        }

        // Remove any subdirectories that became empty due to overlay deletions.
        merged.retain(|name, is_dir| {
            if !*is_dir {
                return true;
            }
            let sub = join_rel(norm_dir, name);
            self.dir_has_any_live_file(&sub, &guard)
        });

        if touched_overlay {
            self.stats.overlay_hits.fetch_add(1, Ordering::Relaxed);
        } else {
            self.stats.base_hits.fetch_add(1, Ordering::Relaxed);
        }
        self.stats.stat_calls_avoided.fetch_add(1, Ordering::Relaxed);
        if merged.is_empty() && !norm_dir.is_empty() {
            return Lookup::Hit(None);
        }
        Lookup::Hit(Some(merged.into_iter().collect()))
    }

    fn dir_has_any_live_file(&self, dir: &str, guard: &OverlayHolder) -> bool {
        let prefix = dir_prefix(dir);
        paths_under(&guard.entries, &prefix).any(|path| guard.overlay.lookup(path).is_some())
            || paths_under(&self.base.files, &prefix)
                .any(|path| guard.overlay.lookup(path).is_some())
    }

    /// Fast-path leaf evaluator for [`sweep::Follow`] (`Slot`, `Manifest`, `MacroFile`, `Listing`):
    /// answers directly from `BaseTree` + `DirtyOverlay` with zero `stat()` calls when the path is
    /// covered authoritatively.
    pub(crate) fn follow_leaf(
        &self,
        kind: sweep::LeafKind,
        old_flags: u8,
        path: &str,
        frame: &Frame,
    ) -> Lookup<(u8, Option<sweep::Stamp>, ContentId)> {
        if sweep::split_above(path).is_some() {
            return Lookup::Miss;
        }
        if self.has_disk_backing {
            return Lookup::Miss;
        }

        match kind {
            sweep::LeafKind::Slot => {
                let is_mod = old_flags & sweep::MODULE != 0;
                let base_flag = if is_mod { sweep::MODULE } else { 0 };
                let rs = self.lookup_file_digest(path);
                if !is_mod {
                    return match rs {
                        Lookup::Hit(Some((stamp, id))) => Lookup::Hit((base_flag, stamp, id)),
                        Lookup::Hit(None) => {
                            Lookup::Hit((base_flag | sweep::ABSENT, None, ContentId([0; 32])))
                        }
                        Lookup::Miss => Lookup::Miss,
                    };
                }
                let mod_rs_bytes = sweep::mod_rs_of(path, frame);
                let Ok(mod_rs) = core::str::from_utf8(&mod_rs_bytes) else {
                    return Lookup::Miss;
                };
                let bl_bytes = sweep::bl_of(path, frame);
                let Ok(bl) = core::str::from_utf8(&bl_bytes) else {
                    return Lookup::Miss;
                };
                let mod_bl_bytes = sweep::mod_bl_of(path, frame);
                let Ok(mod_bl) = core::str::from_utf8(&mod_bl_bytes) else {
                    return Lookup::Miss;
                };
                let at_mod_rs = self.lookup_file_digest(mod_rs);
                let at_bl = self.lookup_file_digest(bl);
                let at_mod_bl = self.lookup_file_digest(mod_bl);
                let mut hit: Option<(Option<sweep::Stamp>, ContentId, u8)> = None;
                let mut hits = 0u8;
                let mut mask = 0u8;
                for (bit, (lookup, extra)) in [
                    (rs, 0u8),
                    (at_mod_rs, sweep::AT_MOD_RS),
                    (at_bl, sweep::AT_BL),
                    (at_mod_bl, sweep::AT_MOD_RS | sweep::AT_BL),
                ]
                .into_iter()
                .enumerate()
                {
                    match lookup {
                        Lookup::Miss => return Lookup::Miss,
                        Lookup::Hit(Some((stamp, id))) => {
                            mask |= 1u8 << bit;
                            hits += 1;
                            if hits == 1 {
                                hit = Some((stamp, id, extra));
                            }
                        }
                        Lookup::Hit(None) => {}
                    }
                }
                if hits >= 2 {
                    Lookup::Hit((
                        base_flag | sweep::BOTH,
                        None,
                        sweep::both_id(path, mask),
                    ))
                } else if let Some((stamp, id, extra)) = hit {
                    Lookup::Hit((base_flag | extra, stamp, id))
                } else {
                    Lookup::Hit((base_flag | sweep::ABSENT, None, ContentId([0; 32])))
                }
            }
            sweep::LeafKind::Manifest | sweep::LeafKind::MacroFile => {
                let post_graph = old_flags & sweep::POST_GRAPH_MACRO;
                let root_marks = old_flags & sweep::ROOT_MARKS;
                if root_marks != 0 {
                    // Need file bytes to compute `root_marks_gate_id`.
                    let guard = self.overlay.read();
                    return match self.lookup_visible_file(&guard, normalize_rel(path)) {
                        Lookup::Hit(Some((bytes, meta))) => {
                            let id = crate::units::root_marks_gate_id(bytes);
                            Lookup::Hit((
                                post_graph | root_marks,
                                Some(meta.stamp.unwrap_or_else(|| virtual_stamp(bstd::int::Cast::<usize, u64>::widen(bytes.len()), &meta.content_id))),
                                id,
                            ))
                        }
                        Lookup::Hit(None) => Lookup::Hit((
                            sweep::ABSENT | post_graph | root_marks,
                            None,
                            ContentId([0; 32]),
                        )),
                        Lookup::Miss => Lookup::Miss,
                    };
                }
                match self.lookup_file_digest(path) {
                    Lookup::Hit(Some((stamp, id))) => Lookup::Hit((post_graph, stamp, id)),
                    Lookup::Hit(None) => {
                        Lookup::Hit((sweep::ABSENT | post_graph, None, ContentId([0; 32])))
                    }
                    Lookup::Miss => Lookup::Miss,
                }
            }
            sweep::LeafKind::Listing => match self.list_dir(path) {
                Lookup::Hit(Some(entries)) => {
                    let last = path.rsplit('/').next().unwrap_or(path);
                    let filtered = entries
                        .iter()
                        .filter(|(name, is_dir)| sweep::wanted(last, name, *is_dir, false))
                        .map(|(name, is_dir)| (name.as_str(), *is_dir));
                    let (flags, id) = sweep::listing_id(Some(filtered));
                    let stamp = if flags & sweep::ABSENT == 0 {
                        Some(virtual_stamp(bstd::int::Cast::<usize, u64>::widen(entries.len()), &id))
                    } else {
                        None
                    };
                    Lookup::Hit((flags, stamp, id))
                }
                Lookup::Hit(None) => Lookup::Hit((sweep::ABSENT, None, ContentId([0; 32]))),
                Lookup::Miss => Lookup::Miss,
            },
            sweep::LeafKind::HomeListing | sweep::LeafKind::MacroFiles | sweep::LeafKind::MacroFolder
            | sweep::LeafKind::ScriptFile | sweep::LeafKind::ScriptListing | sweep::LeafKind::ScriptStat
            | sweep::LeafKind::ScriptGit | sweep::LeafKind::DepProbes => Lookup::Miss,
        }
    }

    fn lookup_file_digest(&self, path: &str) -> Lookup<Option<(Option<sweep::Stamp>, ContentId)>> {
        let norm = normalize_rel(path);
        let guard = self.overlay.read();
        match self.lookup_visible_file(&guard, norm) {
            Lookup::Hit(Some((bytes, meta))) => {
                let stamp = meta
                    .stamp
                    .or_else(|| Some(virtual_stamp(bstd::int::Cast::<usize, u64>::widen(bytes.len()), &meta.content_id)));
                Lookup::Hit(Some((stamp, meta.content_id)))
            }
            Lookup::Hit(None) => Lookup::Hit(None),
            Lookup::Miss => Lookup::Miss,
        }
    }
}

// ---------------------------------------------------------------------------
// Thread-local scoped binding (`ActiveSourceTreeGuard`)
// ---------------------------------------------------------------------------

std::thread_local! {
    static ACTIVE_SOURCE_TREE: RefCell<Option<Arc<SourceTree>>> = const { RefCell::new(None) };
}

/// RAII guard binding the active [`SourceTree`] for the duration of a command or worker task,
/// restoring the previous binding on drop (including early return or panic).
pub(crate) struct ActiveSourceTreeGuard {
    prev: Option<Arc<SourceTree>>,
}

impl ActiveSourceTreeGuard {
    pub(crate) fn enter(tree: Option<Arc<SourceTree>>) -> Self {
        let prev = ACTIVE_SOURCE_TREE.with(|cell| core::mem::replace(&mut *cell.borrow_mut(), tree));
        Self { prev }
    }
}

impl Drop for ActiveSourceTreeGuard {
    fn drop(&mut self) {
        let prev = self.prev.take();
        ACTIVE_SOURCE_TREE.with(|cell| {
            *cell.borrow_mut() = prev;
        });
    }
}

/// Clones the currently bound [`SourceTree`] on this thread, if any.
pub(crate) fn active_source_tree() -> Option<Arc<SourceTree>> {
    ACTIVE_SOURCE_TREE.with(|cell| cell.borrow().clone())
}

/// Carry the caller's checkout view across a task boundary. Both bindings are
/// thread-local, so a worker must install them even when it runs on a reused thread.
#[derive(Clone)]
pub(crate) struct CheckoutBinding {
    tree: Option<Arc<SourceTree>>,
    inputs: Option<Arc<crate::multi_target::Inputs>>,
}

impl CheckoutBinding {
    pub(crate) fn capture() -> Self {
        Self { tree: active_source_tree(), inputs: crate::multi_target::active() }
    }

    #[must_use = "keep the checkout bound until the worker finishes"]
    pub(crate) fn enter(self) -> (ActiveSourceTreeGuard, crate::multi_target::Binding) {
        (ActiveSourceTreeGuard::enter(self.tree), crate::multi_target::Binding::enter(self.inputs))
    }
}

fn normalize_rel(path: &str) -> &str {
    let path = path.trim_start_matches("./").trim_end_matches('/');
    if path == "." { "" } else { path }
}

fn inferred_rust_file(path: &str) -> Option<RustFile<'_>> {
    if !edition::is_source_path(path) {
        return None;
    }
    let crate_name = path
        .strip_prefix("crates/")
        .and_then(|path| path.split_once('/'))
        .map_or("workspace", |(name, _)| name);
    Some(RustFile { crate_name, edition: Edition::CURRENT })
}

fn dir_prefix(dir: &str) -> String {
    if dir.is_empty() { String::new() } else { format!("{dir}/") }
}

fn paths_under<'a, T>(
    files: &'a BTreeMap<String, T>,
    prefix: &'a str,
) -> impl Iterator<Item = &'a str> {
    files
        .range::<str, _>((Included(prefix), Unbounded))
        .map(|(path, _)| path.as_str())
        .take_while(move |path| path.starts_with(prefix))
}

fn join_rel(dir: &str, name: &str) -> String {
    if dir.is_empty() {
        name.to_owned()
    } else {
        let mut out = String::with_capacity(dir.len() + 1 + name.len());
        out.push_str(dir);
        out.push('/');
        out.push_str(name);
        out
    }
}

fn record_path_in_dirs(dirs: &mut BTreeMap<String, BTreeSet<(String, bool)>>, norm_path: &str) {
    let mut cur_dir = String::new();
    let mut parts = norm_path.split('/').peekable();
    while let Some(part) = parts.next() {
        let is_dir = parts.peek().is_some();
        dirs.entry(cur_dir.clone()).or_default().insert((part.to_owned(), is_dir));
        if is_dir {
            if !cur_dir.is_empty() {
                cur_dir.push('/');
            }
            cur_dir.push_str(part);
            dirs.entry(cur_dir.clone()).or_default();
        }
    }
}

fn synthetic_ino(id: &ContentId) -> u64 {
    let raw = u64::from_le_bytes([
        id.0[0], id.0[1], id.0[2], id.0[3], id.0[4], id.0[5], id.0[6], id.0[7],
    ]);
    if raw == 0 { 1 } else { raw }
}

fn virtual_stamp(len: u64, id: &ContentId) -> sweep::Stamp {
    sweep::Stamp { len, mtime_ns: 1, ctime_ns: 1, ino: synthetic_ino(id), dev: VIRTUAL_DEV }
}

fn virtual_file_meta(len: u64, id: &ContentId, stamp: Option<sweep::Stamp>) -> Meta {
    let st = stamp.unwrap_or_else(|| virtual_stamp(len, id));
    Meta {
        dir: false,
        len,
        stamp: bstd::fs::Stamp {
            len: st.len,
            modified_ns: st.mtime_ns,
            changed_ns: st.ctime_ns,
            ino: st.ino,
            dev: st.dev,
        },
    }
}

fn virtual_dir_meta(dir: &str) -> Meta {
    let id = ContentId::of("blaze-cli source_tree virtual dir 1", dir.as_bytes());
    Meta {
        dir: true,
        len: 0,
        stamp: bstd::fs::Stamp {
            len: 0,
            modified_ns: 1,
            changed_ns: 1,
            ino: synthetic_ino(&id),
            dev: VIRTUAL_DEV,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::testing::heap as test_heap;
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::path::Path;

    #[test]
    fn remote_github_pack_worker_restores_previous_checkout() {
        let heap = test_heap();
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let clock = io.need_clock().expect("clock");
        let session = crate::multi_target::Session::new(2, heap, &clock);
        let tree = Arc::new(SourceTree::new_virtual(heap));
        let (checkout, inputs) = {
            let _tree = ActiveSourceTreeGuard::enter(Some(Arc::clone(&tree)));
            let _target = session.enter_target(0);
            (CheckoutBinding::capture(), crate::multi_target::active().expect("caller inputs"))
        };

        // Model a thread already bound to another checkout when it takes this job.
        let previous = Arc::new(SourceTree::new_virtual(heap));
        let _tree = ActiveSourceTreeGuard::enter(Some(Arc::clone(&previous)));
        let _target = crate::multi_target::Binding::enter(None);
        {
            let _worker = checkout.enter();
            assert!(Arc::ptr_eq(&active_source_tree().expect("worker tree"), &tree));
            assert!(Arc::ptr_eq(&crate::multi_target::active().expect("worker inputs"), &inputs));
        }
        assert!(Arc::ptr_eq(&active_source_tree().expect("previous tree"), &previous));
        assert!(crate::multi_target::active().is_none());
    }

    #[test]
    fn live_edits_match_cold_lthash_with_constant_delta_work() {
        fn run(file_count: usize) -> [(u64, usize); 4] {
            let original = b"pub fn value() -> u32 { 1 }\n";
            let modified = b"pub fn value() -> u32 { 2 }\n";
            let paths: Vec<_> = (0..file_count).map(|i| format!("src/file_{i}.rs")).collect();
            let mut live: BTreeMap<&str, &[u8]> =
                paths.iter().map(|name| (name.as_str(), original.as_slice())).collect();
            let base = BaseTree::from_files(live.iter().map(|(&path, &bytes)| (path.to_owned(), bytes.to_vec())).collect());
            let tree = SourceTree::from_base(base, false, test_heap());
            let rust = Some(RustFile { crate_name: "demo", edition: Edition::CURRENT });
            let changes = [
                ("src/extra.rs", Some(original.as_slice())),
                ("src/file_0.rs", Some(modified.as_slice())),
                ("src/extra.rs", None),
                ("src/file_0.rs", Some(original.as_slice())),
            ];
            changes.map(|(path, after)| {
                let before = tree.overlay_stats();
                if let Some(bytes) = after {
                    live.insert(path, bytes);
                    tree.apply_edit(path, bytes, rust, None).expect("apply live edit");
                } else {
                    live.remove(path);
                    tree.mark_deleted(path);
                }
                let mut cold = LtHash::zero();
                for (&path, &bytes) in &live {
                    cold.add(&file_contribution(path, bytes, true));
                }
                assert_eq!(tree.workspace_lthash().to_bytes(), cold.to_bytes());

                let mut items = 0;
                assert_eq!(
                    tree.drain_deltas(|row| {
                        assert_eq!(row.path, path);
                        items += row.items.len();
                    }),
                    1
                );
                assert_eq!(items, 1);
                let after = tree.overlay_stats();
                assert_eq!(after.overlay_delta_hits - before.overlay_delta_hits, 1);
                assert_eq!(tree.stats_snapshot().overlay_delta_hits, after.overlay_delta_hits);
                (
                    after.hash_updates - before.hash_updates,
                    items,
                )
            })
        }

        let expected = [(1, 1), (2, 1), (1, 1), (2, 1)];
        assert_eq!(run(8), expected);
        assert_eq!(run(96), expected);
    }

    #[test]
    fn duplicate_names_have_independent_deltas_and_noop_saves_do_no_hash_work() {
        let tree = SourceTree::new_virtual(test_heap());
        let original = b"fn value() -> u32 { 1 } fn value() -> u32 { 2 }";
        let modified = b"fn value() -> u32 { 2 } fn value() -> u32 { 3 }";
        tree.apply_workspace_edit("lib.rs", original, None).expect("insert duplicate names");
        assert_eq!(tree.drain_deltas(|file| {
            assert_eq!(file.path, "lib.rs");
            assert_eq!(file.items, &[ItemDelta::Added, ItemDelta::Added]);
        }), 1);

        tree.apply_workspace_edit("lib.rs", modified, None).expect("edit duplicate name");
        let before_save = tree.overlay_stats();
        assert_eq!(before_save.hash_updates, 3);
        tree.apply_workspace_edit("lib.rs", modified, None).expect("identical save");
        assert_eq!(tree.overlay_stats().hash_updates, before_save.hash_updates);
        assert_eq!(tree.overlay_stats().noop_edits, before_save.noop_edits + 1);
        assert_eq!(tree.drain_deltas(|file| assert_eq!(file.items, &[ItemDelta::Modified])), 1);
        assert_eq!(tree.drain_deltas(|_| panic!("identical save cannot add a delta")), 0);

        tree.apply_workspace_edit("lib.rs", b"fn value() -> u32 { 3 }", None).expect("remove one duplicate");
        tree.apply_workspace_edit("settings.txt", b"asset", None).expect("insert asset");
        assert_eq!(tree.drain_deltas(|file| match file.path {
            "lib.rs" => assert_eq!(file.items, &[ItemDelta::Removed]),
            "settings.txt" => assert!(file.items.is_empty()),
            path => panic!("unexpected delta for {path}"),
        }), 2);
    }

    fn sample_workspace_files() -> [(&'static str, &'static [u8]); 3] {
        [
            ("Cargo.toml", b"[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n"),
            ("src/lib.rs", b"pub mod helper;\npub fn answer() -> u32 { helper::value() }\n"),
            ("src/helper.rs", b"pub fn value() -> u32 { 42 }\n"),
        ]
    }

    /// Base files and live edits serve the real build readers without disk I/O.
    #[test]
    fn base_tree_and_live_edits_serve_sweep_and_units_with_zero_disk_stats() {
        let files = sample_workspace_files();
        let base = BaseTree::from_files(
            files.iter().map(|&(path, bytes)| (path.to_owned(), bytes.to_vec())).collect(),
        );

        let tree = Arc::new(SourceTree::from_base(base, false, test_heap()));
        assert_eq!(tree.base_file_count(), 3);
        // Layer a modified file + an untracked file in DirtyOverlay.
        tree.apply_workspace_edit("src/helper.rs", b"pub fn value() -> u32 { 99 }\n", None).expect("edit helper");
        tree.apply_workspace_edit("src/extra.rs", b"pub fn extra() -> u32 { 7 }\n", None).expect("add file");

        // Simulated filesystem with ZERO files on disk — any disk read/stat would fail or see absent!
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let root = io.need_fs().expect("fs").root();
        let clock = io.need_clock().expect("clock");
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root cx");
        let frame = cx.frame();
        let stamps = sweep::FromMeta::now(&clock);
        let heap = test_heap();
        let erased = blaze_own::Erased::new(frame);

        let _guard = ActiveSourceTreeGuard::enter(Some(Arc::clone(&tree)));

        // 1. `units::lay` reads Cargo.toml & lists src/ purely through `SourceTree`!
        let mut rows = sweep::Rows::new_in(frame);
        let laid = crate::units::lay(
            &cx,
            &root,
            &stamps,
            &mut rows,
            blaze_toolchain::PINNED,
            heap,
            frame,
            erased.handle(),
        )
        .expect("units::lay over virtual BaseTree + DirtyOverlay");
        assert_eq!(
            laid.members.len(),
            1,
            "units::lay must discover the package from BaseTree Cargo.toml"
        );

        // 2. `sweep::probe_slot` & `sweep::read_checkout_file` see clean BaseTree AND DirtyOverlay!
        let expected_lib = files[1].1;
        let expected_lib_text = core::str::from_utf8(expected_lib).expect("src/lib.rs utf8");
        assert!(
            expected_lib_text.contains("pub mod helper;")
                && expected_lib_text.contains("helper::value()"),
            "BaseTree src/lib.rs must preserve semantic items: {expected_lib_text:?}"
        );
        let Ok(lib_probed) = sweep::probe_slot(&cx, &root, &stamps, "src/lib.rs", false, frame)
        else {
            panic!("probe clean src/lib.rs failed");
        };
        let lib_id =
            sweep::opened("src/lib.rs", lib_probed, &mut rows).expect("src/lib.rs present");
        assert_eq!(lib_id, ContentId::of(sweep::FILE_DOMAIN, expected_lib));

        let Ok(helper_probed) =
            sweep::probe_slot(&cx, &root, &stamps, "src/helper.rs", true, frame)
        else {
            panic!("probe dirty src/helper.rs failed");
        };
        let helper_id = sweep::opened("src/helper.rs", helper_probed, &mut rows)
            .expect("src/helper.rs present");
        assert_eq!(
            helper_id,
            ContentId::of(sweep::FILE_DOMAIN, b"pub fn value() -> u32 { 99 }\n"),
            "DirtyOverlay must override BaseTree for modified src/helper.rs"
        );

        let mut extra_buf = Bytes::new_in(frame, "extra");
        assert!(
            sweep::read_checkout_file(&cx, &root, "src/extra.rs", &mut extra_buf).is_ok(),
            "read untracked src/extra.rs from DirtyOverlay"
        );
        assert_eq!(extra_buf.as_slice(), b"pub fn extra() -> u32 { 7 }\n");

        // 3. `sweep::Follow` hits BaseTree + DirtyOverlay fast path and detects subsequent edit!
        let leaves_bytes = sweep::Leaves::bytes_in(&rows, frame).expect("encode leaves");
        let (leaves, older) = sweep::Leaves::of(&leaves_bytes).expect("decode leaves");
        assert!(older.is_none());

        let follow = sweep::Follow { stamps, plant: sweep::Plant::None };
        let followed_clean = follow.follow(&cx, &root, None, &leaves, frame).expect("follow 1");
        for i in 0..leaves.len() {
            assert!(!followed_clean.changed(i), "row {i} ({}) should be unchanged", leaves.path(i));
        }

        // Now mutate `src/helper.rs` in DirtyOverlay and re-run `Follow`: ONLY `src/helper.rs` moves!
        tree.apply_workspace_edit("src/helper.rs", b"pub fn value() -> u32 { 123 }\n", None).expect("edit helper");
        let followed_edited = follow.follow(&cx, &root, None, &leaves, frame).expect("follow 2");
        let mut changed_paths = Vec::new();
        for i in 0..leaves.len() {
            if followed_edited.changed(i) {
                changed_paths.push(leaves.path(i).to_owned());
            }
        }
        assert_eq!(changed_paths, vec!["src/helper.rs".to_owned()]);

        // Causal proof (Rule 23): BOTH `BaseTree` AND `DirtyOverlay` fast-path hits > 0, zero disk fallbacks!
        let stats = tree.stats_snapshot();
        assert!(stats.base_hits > 0, "BaseTree fast-path hits MUST be > 0: {stats:?}");
        assert!(stats.overlay_hits > 0, "DirtyOverlay fast-path hits MUST be > 0: {stats:?}");
        assert!(stats.stat_calls_avoided > 0, "stat_calls_avoided MUST be > 0: {stats:?}");
        assert_eq!(stats.disk_fallbacks, 0, "disk_fallbacks MUST be 0: {stats:?}");
    }

    #[test]
    fn local_disk_reads_do_not_index_source() {
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let root = io.need_fs().expect("fs").root();
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root cx");
        let frame = cx.frame();
        root.publish(
            &cx,
            &Path::new("Cargo.toml").expect("valid manifest path"),
            bstd::fs::Content::bytes(b"[package]\nname = \"plain\"\nversion = \"0.1.0\"\n"),
            bstd::fs::Durable::No,
        )
        .expect("publish manifest");

        let tree = Arc::new(SourceTree::open_local(&root, test_heap()));
        assert_eq!(tree.base_file_count(), 0);

        let _guard = ActiveSourceTreeGuard::enter(Some(Arc::clone(&tree)));
        let mut buf = Bytes::new_in(frame, "manifest");
        assert!(
            sweep::read_checkout_file(&cx, &root, "Cargo.toml", &mut buf).is_ok(),
            "first read from disk"
        );
        assert!(buf.as_slice().starts_with(b"[package]"));
        let before = tree.stats_snapshot();
        buf.truncate(0);
        assert!(
            sweep::read_checkout_file(&cx, &root, "Cargo.toml", &mut buf).is_ok(),
            "second read from disk"
        );
        let after = tree.stats_snapshot();
        assert_eq!(after.disk_fallbacks, before.disk_fallbacks + 1);
        assert_eq!(after.overlay_hits, 0);
        assert_eq!(after.lthash_updates, 0);
        assert_eq!(tree.drain_deltas(|_| panic!("disk read cannot add a delta")), 0);
    }

    #[test]
    fn remote_github_verified_tree_restores_digests_without_rehashing() {
        let heap = test_heap();
        let commit = Oid([7; 20]);
        let path = "src/tool.rs";
        let conflicting = BaseTree::from_files(BTreeMap::from([
            ("src".to_owned(), Vec::new()),
            (path.to_owned(), Vec::new()),
        ]));
        assert!(SourceTree::remote(conflicting, commit, BTreeSet::new(), heap).is_err());
        let mut base = BaseTree::from_files(BTreeMap::from([(path.to_owned(), b"fn main() {}".to_vec())]));
        // Sentinels make rebuilding any of the three hashes observable.
        base.index.files.get_mut(path).unwrap().content_id = ContentId([1; 32]);
        base.overlay.state.get_mut(path).unwrap().contribution = [2; 32];
        base.overlay.root = LtHash::zero();
        let tree = SourceTree::remote(base, commit, BTreeSet::from([path.to_owned()]), heap)
            .expect("valid remote paths");
        let mut record = tree.encode_verified().expect("encode verified tree");
        let restored = SourceTree::open_verified(commit, &record, heap).expect("verified snapshot");
        assert_eq!(restored.encode_verified().expect("encode verified tree"), record);
        assert_eq!(restored.base.dirs, tree.base.dirs);
        assert!(SourceTree::open_verified(Oid([8; 20]), &record, heap).is_none());
        for end in 0..record.len() {
            assert!(SourceTree::open_verified(commit, &record[..end], heap).is_none());
        }
        // Recompute the checksum so these failures exercise the decoder itself.
        let mode = VERIFIED_HEADER + 2 + path.len();
        for (offset, value) in [
            (0, b'?'),
            (VERIFIED_TREE.len() - 1, 2),
            (VERIFIED_HEADER + 1, 0xff),
            (VERIFIED_HEADER + 2, b'/'),
            (mode, 2),
            (mode + 1 + 64, 0xff),
            (mode + 1 + 64 + 3, 0x40),
        ] {
            let mut bad = record.clone();
            bad[offset] = value;
            let (body, checksum) = bad.split_at_mut(record.len() - 32);
            checksum.copy_from_slice(&blaze_blake3::hash(body));
            assert!(SourceTree::open_verified(commit, &bad, heap).is_none(), "offset {offset}");
        }
        let last_blob_byte = record.len() - 33;
        record[last_blob_byte] ^= 1;
        assert!(SourceTree::open_verified(commit, &record, heap).is_none());
    }

    #[test]
    fn remote_github_pack_symlinks_enforce_limits() {
        let mut files = BTreeMap::new();
        files.insert(String::from("pkg/brew/f"), vec![42u8]);
        let mut links = BTreeMap::new();
        let mut exec = BTreeSet::new();
        links.insert(String::from("HomebrewFormula"), String::from("pkg/brew"));
        assert!(expand_pack_links(&mut files, &links, &mut exec, 0).is_err());
        links.insert(String::from("pkg/brew/back"), String::from(".."));
        assert!(expand_pack_links(&mut files, &links, &mut exec, 1000).is_err());
        assert_eq!(files.len(), 1);

        // Following back first leaves one component, so the second .. escapes.
        links.insert(String::from("alias"), String::from("pkg/brew/back/../../pkg"));
        let error = crate::remote_checkout::resolve_pack_link("alias", &links, &files).unwrap_err();
        assert!(error.contains("escapes"), "{error}");
    }

    #[test]
    fn remote_github_pack_symlinks() {
        use blaze_git::ObjectKind;
        use blaze_git::pack_write::{PackWriteOpts, write_pack_from_store};
        use blaze_git::storage::{MemStore, ObjectStore, Signature, TreeBuildEntry, encode_commit_into, encode_tree_into};
        use crate::guarded::Scratch;

        fn import(target: &str) -> Result<SourceTree, String> {
            let heap = test_heap();
            let alloc = heap.alloc();
            let mut store = MemStore::new(alloc);
            let formula = store.write_object(ObjectKind::Blob, b"formula bytes").expect("formula");
            let file_link = store.write_object(ObjectKind::Blob, b"../formula.rb").expect("file link");
            let dir_link = store.write_object(ObjectKind::Blob, target.as_bytes()).expect("directory link");
            let mut scratch = with alloc = alloc { Scratch::new() };
            with alloc = alloc {
                encode_tree_into(&[
                    TreeBuildEntry { mode: 0o120000, name: b"rg.rb", oid: file_link },
                ], &mut scratch)
            }.expect("brew tree");
            let brew = store.write_object(ObjectKind::Tree, scratch.as_slice()).expect("store brew");
            with alloc = alloc {
                encode_tree_into(&[
                    TreeBuildEntry { mode: 0o040000, name: b"brew", oid: brew },
                    TreeBuildEntry { mode: 0o100755, name: b"formula.rb", oid: formula },
                ], &mut scratch)
            }.expect("pkg tree");
            let pkg = store.write_object(ObjectKind::Tree, scratch.as_slice()).expect("store pkg");
            with alloc = alloc {
                encode_tree_into(&[
                    TreeBuildEntry { mode: 0o120000, name: b"HomebrewFormula", oid: dir_link },
                    TreeBuildEntry { mode: 0o040000, name: b"pkg", oid: pkg },
                ], &mut scratch)
            }.expect("root tree");
            let root = store.write_object(ObjectKind::Tree, scratch.as_slice()).expect("store root");
            let author = Signature { name: "Blaze", email: "blaze@ix.dev", timestamp: 1_700_000_000, tz: "+0000" };
            with alloc = alloc { encode_commit_into(root, &[], author, author, "remote links", &mut scratch); }
            let commit = store.write_object(ObjectKind::Commit, scratch.as_slice()).expect("commit");
            let oids = [commit, root, pkg, brew, formula, file_link, dir_link];
            let mut pack = blaze_own::Vec::new_in(alloc);
            write_pack_from_store(&store, &oids, PackWriteOpts::FAST, alloc, &mut pack).expect("write pack");
            SourceTree::open_or_import_remote_pack(commit, pack.as_slice(), heap)
        }

        let tree = import("pkg/brew").expect("in-tree directory and file links");
        let tree = SourceTree::open_verified(tree.remote_commit.unwrap(), &tree.encode_verified().expect("encode verified tree"), test_heap())
            .expect("restore expanded Git links");
        assert!(!tree.has_disk_backing());
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root cx");
        for path in ["pkg/brew/rg.rb", "HomebrewFormula/rg.rb"] {
            let mut bytes = Bytes::new_in(cx.frame(), "linked formula");
            assert!(matches!(tree.read_file(path, &mut bytes), Ok(Lookup::Hit(Some(_)))), "{path}");
            assert_eq!(bytes.as_slice(), b"formula bytes");
            assert!(tree.remote_executables.contains(path));
        }
        assert_eq!(tree.stats_snapshot().disk_fallbacks, 0);
        for target in [
            "/pkg/brew", "C:/pkg/brew", "pkg\\brew", "pkg/../../pkg/brew", "pkg/..",
            "pkg/brew/rg.rb/..", "HomebrewFormula", "missing", "", "pkg/\0brew",
        ] {
            let error = import(target).err().expect("unsafe or cyclic link must fail");
            assert!(error.contains("HomebrewFormula"), "{target}: {error}");
        }
    }

    #[test]
    fn remote_github_pack_v2_serves_base_tree_with_zero_unpacked_files() {
        use blaze_git::ObjectKind;
        use blaze_git::pack_write::{PackWriteOpts, write_pack_from_store};
        use blaze_git::storage::{MemStore, ObjectStore, Signature, TreeBuildEntry, encode_commit_into, encode_tree_into};
        use crate::guarded::Scratch;

        let heap = test_heap();
        let alloc = heap.alloc();
        let mut store = MemStore::new(alloc);
        let [_, (_, lib), (_, helper)] = sample_workspace_files();
        let manifest = br#"[package]
name = "demo"
version = "0.1.0"
edition = "2024"
[workspace.metadata.blaze]
lints = "strict"
[profile.dev]
overflow-checks = false
panic = "abort"
[profile.release]
overflow-checks = true
panic = "abort"
"#;
        let manifest = store.write_object(ObjectKind::Blob, manifest).expect("manifest blob");
        let lib = store.write_object(ObjectKind::Blob, lib).expect("lib blob");
        let helper = store.write_object(ObjectKind::Blob, helper).expect("helper blob");
        let mut scratch = with alloc = alloc { Scratch::new() };
        with alloc = alloc {
            encode_tree_into(&[
                TreeBuildEntry { mode: 0o100644, name: b"lib.rs", oid: lib },
                TreeBuildEntry { mode: 0o100644, name: b"helper.rs", oid: helper },
            ], &mut scratch)
        }.expect("src tree");
        let src = store.write_object(ObjectKind::Tree, scratch.as_slice()).expect("store src tree");
        with alloc = alloc {
            encode_tree_into(&[
                TreeBuildEntry { mode: 0o100644, name: b"Cargo.toml", oid: manifest },
                TreeBuildEntry { mode: 0o040000, name: b"src", oid: src },
            ], &mut scratch)
        }.expect("root tree");
        let root_oid = store.write_object(ObjectKind::Tree, scratch.as_slice()).expect("store root tree");
        let author = Signature { name: "Blaze", email: "blaze@ix.dev", timestamp: 1_700_000_000, tz: "+0000" };
        with alloc = alloc { encode_commit_into(root_oid, &[], author, author, "remote commit", &mut scratch); }
        let commit_oid = store.write_object(ObjectKind::Commit, scratch.as_slice()).expect("store commit");
        let oids = [commit_oid, root_oid, src, manifest, lib, helper];
        let mut pack_bytes = blaze_own::Vec::new_in(alloc);
        write_pack_from_store(&store, &oids, PackWriteOpts::FAST, alloc, &mut pack_bytes).expect("write pack");
        let tree = Arc::new(
            SourceTree::open_or_import_remote_pack(commit_oid, pack_bytes.as_slice(), heap)
                .expect("decode PACK v2"),
        );
        assert!(
            !tree.has_disk_backing(),
            "RemotePack must have zero unpacked working-tree files on disk"
        );
        assert_eq!(tree.base_file_count(), 3);

        // The engine needs lint and profile facts even before layout projects any native inputs.
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let root = io.need_fs().expect("fs").root();
        let clock = io.need_clock().expect("clock");
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root cx");
        let frame = cx.frame();
        let stamps = sweep::FromMeta::now(&clock);
        let erased = blaze_own::Erased::new(frame);

        let _guard = ActiveSourceTreeGuard::enter(Some(Arc::clone(&tree)));
        use blaze_ladder::run::OverflowChecks;
        use blaze_manifest::layout::panic::ProfilePanic;
        assert_eq!(crate::lints::of_root(&cx, &root, frame).expect("PACK lints").step, blaze_lint::Step::Strict);
        assert_eq!(crate::program::dev_overflow(&cx, &root, frame).expect("dev overflow"), OverflowChecks::Off);
        assert_eq!(crate::program::release_overflow(&cx, &root, frame).expect("release overflow"), OverflowChecks::On);
        assert_eq!(crate::program::dev_profile_panic(&cx, &root, frame).expect("dev panic"), ProfilePanic::Abort);
        assert_eq!(crate::program::release_profile_panic(&cx, &root, frame).expect("release panic"), ProfilePanic::Abort);
        assert!(root.stat(&cx, &Path::new("Cargo.toml").expect("manifest")).expect("stat").is_none());
        let mut rows = sweep::Rows::new_in(frame);
        let laid = crate::units::lay(
            &cx,
            &root,
            &stamps,
            &mut rows,
            blaze_toolchain::PINNED,
            heap,
            frame,
            erased.handle(),
        )
        .expect("units::lay over zero-unpack remote PACK v2 BaseTree");
        assert_eq!(laid.members.len(), 1);

        let mut buf = Bytes::new_in(frame, "remote lib.rs");
        assert!(
            sweep::read_checkout_file(&cx, &root, "src/lib.rs", &mut buf).is_ok(),
            "read remote src/lib.rs"
        );
        let remote_text = core::str::from_utf8(buf.as_slice()).expect("remote src/lib.rs utf8");
        assert!(
            remote_text.contains("pub mod helper;") && remote_text.contains("helper::value()"),
            "remote BaseTree src/lib.rs must preserve semantic items: {remote_text:?}"
        );

        let stats = tree.stats_snapshot();
        assert!(stats.base_hits > 0, "Remote PACK v2 BaseTree hits MUST be > 0: {stats:?}");
        assert_eq!(stats.disk_fallbacks, 0, "Remote PACK v2 MUST do 0 disk fallbacks: {stats:?}");
    }
}
