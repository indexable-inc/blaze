//! Live incremental hot-reload driver for `blaze run --live` (alias `--hot`).
//!
//! Owns the workspace file watcher (`blaze_sys::fs_watch::FsWatcher`), the `#![blaze::sans_io]`
//! burst debouncer (`blaze_sys::fs_watch::WatchDebouncer`), live slot signature/record tracking,
//! incremental diffing (`Down::Bytes` + `Down::PatchSlot { txn, binds, together }`), live blob
//! updates (`Down::UpdateBlob`), and crisp human-readable status formatting for child replies
//! (`HotPatchUp::HotPatchAck`, `HotPatchUp::HotPatchRefused`, `HotPatchUp::BlobUpdated`).
//!
//! Zero fallbacks (Rule 3): never silently restarts the running child process on a compile error
//! or an ABI signature refusal (`HotPatchRefused`); prints the exact reason while keeping the
//! live process running untouched so the user can fix the error, save again, and recover
//! seamlessly.

use core::fmt;
use core::time::Duration;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ffi::CString;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use blaze_launch::wire::run::{BYTES_PART_MOST, Down, FnSigHash, HotPatchUp, PatchBind, SlotSig};
use blaze_launch::wire::{List, RecordId, WireError};
use blaze_launch::{Slot, Txn};
use blaze_own::{AString, AVec, Alloc, DropWith, Heap, LinearGuard, Vec as OwnVec};
use blaze_sys::Timespec;
use blaze_sys::fs_watch::{
    ChangedToken, DebounceOpts, FsWatcher, MAX_WATCHED_FDS, WatchDebouncer, WatchError,
    WatchEvent, WatchToken,
};
use blaze_zir::{Bodies, Edition, ItemBodyHash, ItemCutoff, ItemKind, ItemSigHash, ParseError, ZirFile};

use crate::guarded::Scratch;
use crate::run_parent::{Needs, WireOut};
use crate::source_tree::{SourceError, SourceTree};
#[cfg(test)]
use crate::source_tree::{LtHash, SourceTreeStatsSnapshot};

/// Maximum source directories visited while discovering `.rs` files to watch (Rule 18).
const MAX_WALK_DIRS: usize = 256;

/// Typed error from [`LiveReloadSession`] setup or polling (Rule 19).
#[derive(Debug)]
pub(crate) enum HotReloadError {
    Watch(WatchError),
    Io { path: PathBuf, why: std::io::ErrorKind },
    Syntax { path: PathBuf, line: usize, diagnostic: std::string::String },
    Source { path: PathBuf, why: SourceError },
    WatchCoverage { what: &'static str },
    Wire(WireError),
}

impl fmt::Display for HotReloadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            HotReloadError::Watch(err) => write!(f, "blaze run --live: {err}"),
            HotReloadError::Io { path, why } => {
                write!(f, "blaze run --live: cannot inspect `{}` ({why:?})", path.display())
            }
            HotReloadError::Syntax { path, line, diagnostic } => {
                write!(f, "{}:{line}: {diagnostic} — live process untouched", path.display())
            }
            HotReloadError::Source { path, why } => {
                write!(f, "blaze run --live: cannot index {} ({why})", path.display())
            }
            HotReloadError::WatchCoverage { what } => {
                write!(f, "blaze run --live: {what}; live reload disabled, restart required")
            }
            HotReloadError::Wire(err) => write!(f, "blaze run --live: hot-patch wire error: {err}"),
        }
    }
}

impl core::error::Error for HotReloadError {}

/// Live metadata tracked per published function slot in the running child.
#[derive(Clone, Debug)]
pub(crate) struct LiveSlotMeta {
    pub(crate) slot: Slot,
    pub(crate) record_id: RecordId,
    pub(crate) sig_hash: FnSigHash,
    pub(crate) label: std::string::String,
}

/// One freshly compiled function candidate produced by an incremental edit recompile.
#[derive(Clone, Debug)]
pub(crate) struct CompiledCandidate {
    pub(crate) symbol: [u8; 32],
    pub(crate) record_id: RecordId,
    pub(crate) code_bytes: std::vec::Vec<u8>,
    pub(crate) sig_hash: FnSigHash,
    pub(crate) label: std::string::String,
}

/// Coalesced batch of changed source paths emitted when the 40 ms debounce window closes.
#[derive(Clone, Debug)]
pub(crate) struct ReloadBatch {
    pub(crate) paths: std::vec::Vec<PathBuf>,
    pub(crate) overflowed: bool,
    pub(crate) started_ns: u64,
}

/// Summary of diffing a recompile's candidates against the live child's slot table.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum DiffOutcome {
    /// Every candidate matched the child's already-live `RecordId`; nothing sent.
    Unchanged,
    /// Emitted `Down::Bytes` + `Down::PatchSlot` for `patched` changed function(s) under `txn`.
    Dispatched { txn: Txn, patched: usize },
}

#[derive(Clone, Debug)]
struct PendingTxn {
    started_ns: u64,
    names: std::vec::Vec<std::string::String>,
    updates: std::vec::Vec<([u8; 32], Slot, RecordId, FnSigHash, std::string::String)>,
}

/// Result of parsing a changed `.rs` file for immediate syntax validation and function signature
/// extraction during live hot-reload.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ParsedFnSnapshot {
    /// Item identity includes its enclosing module/trait/impl and duplicate disambiguator.
    pub(crate) key: [u8; 32],
    pub(crate) name: std::string::String,
    pub(crate) sig_hash: FnSigHash,
    pub(crate) body_hash: [u8; 32],
}

/// Parses a Rust source file before touching the live process and extracts function fingerprints.
pub(crate) fn inspect_source_functions(
    path: &Path,
    src: &str,
    alloc: Alloc<'static>,
) -> Result<AVec<'static, ParsedFnSnapshot>, HotReloadError> {
    let file = LinearGuard::new(
        blaze_zir::outline_auto_extensions(src, Edition::Edition2024, Bodies::Parsed, alloc)
            .map_err(|why| {
                let (line, diagnostic) = match why {
                    ParseError::Syntax { byte, message } => {
                        let line = src.bytes().take(byte as usize).filter(|&b| b == b'\n').count() + 1;
                        (line, message.into_owned())
                    }
                    other => (1, std::format!("{other:?}")),
                };
                HotReloadError::Syntax { path: path.to_path_buf(), line, diagnostic }
            })?,
        |file: ZirFile| file.drop_with(alloc),
    );
    let view = file.view();
    let outline = view.outline();
    if let Some(error) = outline.errors().next() {
        return Err(HotReloadError::Syntax {
            path: path.to_path_buf(),
            line: view.span_map().line_column(error.range.start).0 as usize,
            diagnostic: outline.message(&error).expect("an outline error has a message").into(),
        });
    }

    let mut out = OwnVec::new_in(alloc);
    for i in 0..file.item_count() {
        if file.item_kind[i] != ItemKind::Fn as u8 {
            continue;
        }
        let name = view.item_name_text(i);
        if name.is_empty() {
            continue;
        }
        out.push(ParsedFnSnapshot {
            key: view.item_identity_key(i).0,
            name: name.to_owned(),
            sig_hash: FnSigHash(view.item_sig_hash[i]),
            body_hash: view.item_body_hash[i],
        });
    }
    Ok(out)
}

/// Stateful parent-side hot-reload coordinator for `blaze run --live` / `--hot`.
pub(crate) struct LiveReloadSession {
    checkout_dir: PathBuf,
    heap: &'static Heap,
    source_tree: Arc<SourceTree>,
    #[cfg(test)]
    last_delta_items: usize,
    watcher: FsWatcher,
    debouncer: WatchDebouncer,
    watched_paths: HashMap<WatchToken, PathBuf>,
    path_tokens: HashMap<PathBuf, WatchToken>,
    next_token: u32,
    next_txn: u64,
    generation: u64,
    slot_state: HashMap<[u8; 32], LiveSlotMeta>,
    pending_txns: HashMap<u64, PendingTxn>,
    source_snapshots: BTreeMap<PathBuf, AVec<'static, ParsedFnSnapshot>>,
    retry_paths: BTreeSet<PathBuf>,
    watch_lost: bool,
}

impl LiveReloadSession {
    /// Starts watching workspace `.rs` sources under `checkout_dir` (skipping `target/`, `.git/`,
    /// `.blaze/`, and `node_modules/`), bounded by [`MAX_WATCHED_FDS`].
    pub(crate) fn open(checkout_dir: &Path, heap: &'static Heap) -> Result<LiveReloadSession, HotReloadError> {
        let watcher = FsWatcher::new().map_err(HotReloadError::Watch)?;
        let mut session = LiveReloadSession {
            checkout_dir: checkout_dir.to_path_buf(),
            heap,
            source_tree: Arc::new(SourceTree::new_virtual(heap)),
            #[cfg(test)]
            last_delta_items: 0,
            watcher,
            debouncer: WatchDebouncer::new(DebounceOpts::DEFAULT),
            watched_paths: HashMap::new(),
            path_tokens: HashMap::new(),
            next_token: 1,
            next_txn: 1,
            generation: 0,
            slot_state: HashMap::new(),
            pending_txns: HashMap::new(),
            source_snapshots: BTreeMap::new(),
            retry_paths: BTreeSet::new(),
            watch_lost: false,
        };
        session.watch_tree(checkout_dir)?;
        session.source_tree.drain_deltas(|_| {});
        Ok(session)
    }

    #[cfg(test)]
    fn workspace_lthash(&self) -> LtHash {
        self.source_tree.workspace_lthash()
    }

    #[cfg(test)]
    fn stats_snapshot(&self) -> SourceTreeStatsSnapshot {
        self.source_tree.stats_snapshot()
    }

    #[cfg(test)]
    fn last_delta_items(&self) -> usize {
        self.last_delta_items
    }

    /// Number of files and directories currently watched by the OS file watcher.
    pub(crate) fn watched_count(&self) -> usize {
        self.watcher.len()
    }

    /// Underlying OS file descriptor (`kqueue` on macOS, `inotify` on Linux) for multiplexed
    /// `poll()` waits.
    pub(crate) fn poll_fd(&self) -> blaze_sys::Fd {
        self.watcher.poll_fd()
    }

    /// Current committed live reload generation.
    pub(crate) fn generation(&self) -> u64 {
        self.generation
    }

    /// Next monotonic deadline (`now_ns`) when the active debounce window closes, or `None`.
    pub(crate) fn next_deadline_ns(&self) -> Option<u64> {
        self.debouncer.next_deadline_ns()
    }

    /// Walks `root` up to [`MAX_WALK_DIRS`] directories and registers `.rs` files (and their
    /// parent directories for atomic save detection) up to [`MAX_WATCHED_FDS`].
    fn watch_tree(&mut self, root: &Path) -> Result<(), HotReloadError> {
        let mut queue = std::collections::VecDeque::new();
        queue.push_back(root.to_path_buf());
        let mut dirs_visited = 0usize;

        while let Some(dir) = queue.pop_front() {
            if dirs_visited >= MAX_WALK_DIRS || self.watcher.len() >= MAX_WATCHED_FDS {
                return Err(HotReloadError::WatchCoverage { what: "source watch limit exceeded" });
            }
            dirs_visited += 1;
            let entries = match fs::read_dir(&dir) {
                Ok(it) => it,
                Err(err) => return Err(HotReloadError::Io { path: dir, why: err.kind() }),
            };
            let mut subdirs = std::vec::Vec::new();
            let mut rs_files = std::vec::Vec::new();
            for entry in entries {
                let entry = entry.map_err(|err| HotReloadError::Io {
                    path: dir.clone(), why: err.kind(),
                })?;
                let path = entry.path();
                let Some(name) = path.file_name().and_then(|s| s.to_str()) else {
                    continue;
                };
                if matches!(name, "target" | ".git" | ".blaze" | "node_modules") {
                    continue;
                }
                let ft = entry.file_type().map_err(|err| HotReloadError::Io {
                    path: path.clone(), why: err.kind(),
                })?;
                if ft.is_dir() {
                    subdirs.push(path);
                } else if ft.is_file() && path.extension().and_then(|e| e.to_str()) == Some("rs") {
                    rs_files.push(path);
                }
            }
            subdirs.sort();
            rs_files.sort();
            self.watch_single_path(&dir)?;
            for file in rs_files {
                if self.watcher.len() >= MAX_WATCHED_FDS {
                    return Err(HotReloadError::WatchCoverage { what: "source watch limit exceeded" });
                }
                self.watch_single_path(&file)?;
                let alloc = self.heap.alloc();
                if let Some(text) = read_source(&file, alloc)? {
                    self.index_source(&file, Some(text.as_str()))?;
                    let fns = inspect_source_functions(&file, text.as_str(), alloc)
                        .unwrap_or_else(|_| OwnVec::new_in(alloc));
                    self.source_snapshots.insert(file, fns);
                }
            }
            for sub in subdirs {
                queue.push_back(sub);
            }
        }
        Ok(())
    }

    fn index_source(&self, path: &Path, text: Option<&str>) -> Result<(), HotReloadError> {
        let relative = path
            .strip_prefix(&self.checkout_dir)
            .ok()
            .and_then(Path::to_str)
            .ok_or_else(|| HotReloadError::Io {
                path: path.to_path_buf(),
                why: std::io::ErrorKind::InvalidInput,
            })?;
        #[cfg(windows)]
        let normalized = relative.replace('\\', "/");
        #[cfg(windows)]
        let relative = normalized.as_str();
        match text {
            Some(text) => {
                self.source_tree.apply_workspace_edit(relative, text.as_bytes(), None).map(|_| ())
            }
            None => self.source_tree.try_mark_deleted(relative),
        }
        .map_err(|why| HotReloadError::Source { path: path.to_path_buf(), why })
    }

    fn watch_single_path(&mut self, path: &Path) -> Result<WatchToken, HotReloadError> {
        if let Some(&token) = self.path_tokens.get(path) {
            return Ok(token);
        }
        let Some(utf8) = path.to_str() else {
            return Err(HotReloadError::Io {
                path: path.to_path_buf(),
                why: std::io::ErrorKind::InvalidInput,
            });
        };
        let Ok(cpath) = CString::new(utf8) else {
            return Err(HotReloadError::Io {
                path: path.to_path_buf(),
                why: std::io::ErrorKind::InvalidInput,
            });
        };
        let token = WatchToken(self.next_token);
        let next = self.next_token.checked_add(1)
            .ok_or(HotReloadError::WatchCoverage { what: "source watch token limit exceeded" })?;
        self.watcher
            .watch_path(blaze_sys::Path::new(&cpath), token)
            .map_err(HotReloadError::Watch)?;
        self.next_token = next;
        self.watched_paths.insert(token, path.to_path_buf());
        self.path_tokens.insert(path.to_path_buf(), token);
        Ok(token)
    }

    fn path_of(&self, token: WatchToken) -> Option<&Path> {
        self.watched_paths.get(&token).map(PathBuf::as_path)
    }

    fn rearm_token(&mut self, token: WatchToken) {
        let Some(path) = self.path_of(token).map(Path::to_path_buf) else {
            return;
        };
        let Some(utf8) = path.to_str() else {
            return;
        };
        let Ok(cpath) = CString::new(utf8) else {
            return;
        };
        let _ = self.watcher.watch_path(blaze_sys::Path::new(&cpath), token);
    }

    /// Non-blockingly drains pending OS file events, re-arms any atomically replaced inodes,
    /// advances the sans-IO debouncer to `now_ns`, and returns a coalesced [`ReloadBatch`] once
    /// the quiet window closes.
    pub(crate) fn poll_ready_batch(
        &mut self,
        now_ns: u64,
    ) -> Result<Option<ReloadBatch>, HotReloadError> {
        if self.watch_lost {
            return Ok(None);
        }
        let mut raw = [WatchEvent::EMPTY; 64];
        loop {
            let n = self
                .watcher
                .wait(Timespec::ZERO, &mut raw)
                .map_err(HotReloadError::Watch)?;
            if n == 0 {
                break;
            }
            for &ev in &raw[..n] {
                if ev.needs_rearm {
                    self.rearm_token(ev.token);
                }
                self.debouncer.record(ev, now_ns);
            }
            if n < raw.len() {
                break;
            }
        }
        let mut changed = [ChangedToken::EMPTY; 64];
        let (count, overflowed) = self.debouncer.drain_ready(now_ns, &mut changed);
        if overflowed {
            self.watch_lost = true;
            return Err(HotReloadError::WatchCoverage { what: "source watch events were lost" });
        }
        if count == 0 {
            return Ok(None);
        }
        let mut paths = std::vec::Vec::with_capacity(count);
        for item in &changed[..count] {
            if let Some(p) = self.path_of(item.token) {
                if p.extension().and_then(|e| e.to_str()) == Some("rs") {
                    paths.push(p.to_path_buf());
                } else {
                    // Removed entries are absent from read_dir. Include previously observed
                    // descendants so directory deletion cannot leave their hash contributions live.
                    paths.extend(
                        self.source_snapshots.range(p.to_path_buf()..)
                            .take_while(|(path, _)| path.starts_with(p))
                            .map(|(path, _)| path.clone()),
                    );
                    // Directory change (atomic rename-over-target): collect any `.rs` files in it.
                    if let Ok(rd) = fs::read_dir(p) {
                        for entry in rd.flatten() {
                            let fp = entry.path();
                            if fp.extension().and_then(|e| e.to_str()) == Some("rs")
                                && !paths.contains(&fp)
                            {
                                paths.push(fp);
                            }
                        }
                    }
                }
            }
        }
        paths.sort();
        paths.dedup();
        Ok(Some(ReloadBatch { paths, overflowed, started_ns: now_ns }))
    }

    /// Synchronizes newly published function slots from `Needs` into `self.slot_state`,
    /// emitting `Down::SlotSig` for any newly observed slots so the child enforces `FnSigHash`
    /// safety on every subsequent `Down::PatchSlot`.
    pub(crate) fn sync_published_slots<A: core::alloc::Allocator>(
        &mut self,
        needs: &Needs<'_>,
        out: &mut std::vec::Vec<u8, A>,
        seq: &mut u64,
    ) -> Result<usize, HotReloadError> {
        let mut new_sigs = std::vec::Vec::new();
        needs.for_each_published(|symbol, slot, record_id| {
            if !self.slot_state.contains_key(&symbol) {
                let sig_hash = FnSigHash(blaze_blake3::hash(&symbol));
                let label = std::format!("slot#{}", slot.0);
                self.slot_state.insert(
                    symbol,
                    LiveSlotMeta { slot, record_id, sig_hash, label },
                );
                new_sigs.push(SlotSig { slot, sig_hash });
            }
        });
        if !new_sigs.is_empty() {
            let msg = Down::SlotSig { pairs: List::of(new_sigs.as_slice()) };
            msg.encode(*seq, out).map_err(HotReloadError::Wire)?;
            *seq = seq.wrapping_add(1);
        }
        Ok(new_sigs.len())
    }

    /// Registers a live slot explicitly (used by incremental compiler drivers and tests).
    pub(crate) fn register_live_slot(
        &mut self,
        symbol: [u8; 32],
        slot: Slot,
        record_id: RecordId,
        sig_hash: FnSigHash,
        label: &str,
    ) {
        self.slot_state.insert(
            symbol,
            LiveSlotMeta { slot, record_id, sig_hash, label: label.to_owned() },
        );
    }

    /// Inspects a coalesced [`ReloadBatch`] of edited `.rs` files, returning either a clean
    /// summary of changed functions (distinguishing body-only edits vs signature-changing edits)
    /// or an exact syntax error message without touching the running process.
    pub(crate) fn inspect_batch_changes(
        &mut self,
        batch: &ReloadBatch,
    ) -> Result<AVec<'static, (PathBuf, AString<'static>, bool)>, HotReloadError> {
        if batch.overflowed || self.watch_lost {
            self.watch_lost = true;
            #[cfg(test)]
            {
                self.last_delta_items = 0;
            }
            return Err(HotReloadError::WatchCoverage {
                what: "source watch events were lost",
            });
        }
        let mut changed_fns = OwnVec::new_in(self.heap.alloc());
        let mut first_error = None;
        let paths: BTreeSet<_> = self.retry_paths.iter().chain(&batch.paths).cloned().collect();
        let mut snapshots = std::vec::Vec::with_capacity(paths.len());
        for path in &paths {
            match self.inspect_changed_path(path, &mut changed_fns) {
                Ok(snapshot) => snapshots.push((path.clone(), snapshot)),
                Err(err) => { first_error.get_or_insert(err); }
            }
        }
        if let Some(error) = first_error {
            // Neither acknowledge successful siblings nor consume their pending deltas when
            // the caller receives an error for the batch. Retry them with the next save.
            self.retry_paths = paths;
            #[cfg(test)]
            {
                self.last_delta_items = 0;
            }
            return Err(error);
        }
        for (path, snapshot) in snapshots {
            if let Some(snapshot) = snapshot {
                self.source_snapshots.insert(path, snapshot);
            } else {
                self.source_snapshots.remove(&path);
            }
        }
        self.retry_paths.clear();
        #[cfg(test)]
        {
            let mut items = 0;
            self.source_tree.drain_deltas(|delta| items += delta.items.len());
            self.last_delta_items = items;
        }
        #[cfg(not(test))]
        self.source_tree.drain_deltas(|_| {});
        Ok(changed_fns)
    }

    fn inspect_changed_path(
        &mut self,
        path: &Path,
        changed_fns: &mut AVec<'static, (PathBuf, AString<'static>, bool)>,
    ) -> Result<Option<AVec<'static, ParsedFnSnapshot>>, HotReloadError> {
        let alloc = self.heap.alloc();
        let text = read_source(path, alloc)?;
        if text.is_some() {
            // Directory notifications can introduce a file without a dedicated
            // watch. Watch it before parsing so the next save can repair errors.
            self.watch_single_path(path)?;
        } else if let Some(token) = self.path_tokens.remove(path) {
            self.watcher.unwatch(token);
            self.watched_paths.remove(&token);
        }
        let text = text.as_ref().map(AString::as_str);
        let current = text.map(|text| inspect_source_functions(path, text, alloc)).transpose()?;
        self.index_source(path, text)?;
        let prev = self.source_snapshots.get(path);
        let mut previous: HashMap<_, _> = prev.into_iter().flatten().map(|old| (old.key, old)).collect();
        for cur in current.iter().flatten() {
            match previous.remove(&cur.key) {
                Some(old) => match blaze_zir::fingerprint::classify_item_cutoff(
                    ItemSigHash(old.sig_hash.0),
                    ItemBodyHash(old.body_hash),
                    ItemSigHash(cur.sig_hash.0),
                    ItemBodyHash(cur.body_hash),
                ) {
                    ItemCutoff::Unchanged => {}
                    ItemCutoff::BodyOnly => {
                        changed_fns.push((path.to_path_buf(), AString::from_str_in(&cur.name, alloc), false));
                    }
                    // Includes exported-body edits (`#[inline]`, `const fn`, generic fns) because
                    // live callers may have already inlined or monomorphized the old body.
                    ItemCutoff::SignatureChanged | ItemCutoff::Added | ItemCutoff::Removed => {
                        changed_fns.push((path.to_path_buf(), AString::from_str_in(&cur.name, alloc), true));
                    }
                },
                None => changed_fns.push((path.to_path_buf(), AString::from_str_in(&cur.name, alloc), false)),
            }
        }
        for old in prev.into_iter().flatten().filter(|old| previous.contains_key(&old.key)) {
            // Removing a published function cannot be applied as a body-only patch.
            changed_fns.push((path.to_path_buf(), AString::from_str_in(&old.name, alloc), true));
        }
        Ok(current)
    }

    /// Diffs compiled candidates against the live child's slot table and encodes `Down::Bytes` +
    /// one transactional `Down::PatchSlot` for ONLY the changed functions.
    pub(crate) fn diff_and_emit_patch(
        &mut self,
        candidates: &[CompiledCandidate],
        out: &mut WireOut<Alloc<'_>>,
        seq: &mut u64,
        now_ns: u64,
        alloc: Alloc<'_>,
    ) -> Result<DiffOutcome, HotReloadError> {
        let mut binds = with alloc = alloc { Scratch::new() };
        let mut names = std::vec::Vec::new();
        let mut updates = std::vec::Vec::new();

        for cand in candidates {
            let Some(live) = self.slot_state.get(&cand.symbol) else {
                continue;
            };
            if live.record_id == cand.record_id && live.sig_hash == cand.sig_hash {
                continue;
            }
            // Send inline record bytes in canonical `BYTES_PART_MOST` chunks before `PatchSlot`.
            let total = cand.code_bytes.len() as u64;
            let chunk_cap = usize::try_from(BYTES_PART_MOST).unwrap_or(4 << 20);
            let mut offset = 0usize;
            while offset < cand.code_bytes.len() {
                let end = (offset + chunk_cap).min(cand.code_bytes.len());
                let part = &cand.code_bytes[offset..end];
                Down::Bytes {
                    record: cand.record_id,
                    at: offset as u64,
                    total,
                    part,
                }
                .encode(*seq, out)
                .map_err(HotReloadError::Wire)?;
                *seq = seq.wrapping_add(1);
                offset = end;
            }
            with alloc = alloc {
                binds.push(PatchBind {
                    slot: live.slot,
                    record: cand.record_id,
                    sig_hash: cand.sig_hash,
                });
            }
            let label = if cand.label.is_empty() {
                live.label.clone()
            } else {
                cand.label.clone()
            };
            names.push(label.clone());
            updates.push((cand.symbol, live.slot, cand.record_id, cand.sig_hash, label));
        }

        if binds.is_empty() {
            return Ok(DiffOutcome::Unchanged);
        }

        let txn = Txn(self.next_txn);
        self.next_txn = self.next_txn.saturating_add(1);
        let together = binds.len() > 1;
        Down::PatchSlot { txn, binds: List::of(binds.as_slice()), together }
            .encode(*seq, out)
            .map_err(HotReloadError::Wire)?;
        *seq = seq.wrapping_add(1);

        let patched = binds.len();
        self.pending_txns.insert(txn.0, PendingTxn { started_ns: now_ns, names, updates });
        Ok(DiffOutcome::Dispatched { txn, patched })
    }

    /// Encodes a live `Down::UpdateBlob` frame for hot-swapping comptime tables or GPU shaders.
    pub(crate) fn emit_blob_update(
        &mut self,
        asset_id: u64,
        bytes: &[u8],
        out: &mut WireOut<Alloc<'_>>,
        seq: &mut u64,
    ) -> Result<(), HotReloadError> {
        Down::UpdateBlob { asset_id, bytes }
            .encode(*seq, out)
            .map_err(HotReloadError::Wire)?;
        *seq = seq.wrapping_add(1);
        Ok(())
    }

    /// Handles a child `HotPatchUp` reply, updating `slot_state` ONLY on commit (`HotPatchAck`),
    /// and returns a concise live status line for stderr.
    pub(crate) fn on_child_reply(&mut self, reply: HotPatchUp, now_ns: u64) -> std::string::String {
        match reply {
            HotPatchUp::HotPatchAck { txn, generation, patched, retreated } => {
                self.generation = generation;
                let (names_joined, elapsed_ms) = match self.pending_txns.remove(&txn.0) {
                    Some(info) => {
                        for (sym, slot, record_id, sig_hash, label) in info.updates {
                            self.slot_state.insert(
                                sym,
                                LiveSlotMeta { slot, record_id, sig_hash, label },
                            );
                        }
                        let dt = Duration::from_nanos(now_ns.saturating_sub(info.started_ns));
                        (info.names.join(", "), dt.as_millis())
                    }
                    None => (std::string::String::from("?"), 0),
                };
                if retreated > 0 {
                    std::format!(
                        "hot-reloaded {patched} fn ({names_joined}) in {elapsed_ms}ms [gen #{generation}, retreated {retreated} inliner(s)]"
                    )
                } else {
                    std::format!(
                        "hot-reloaded {patched} fn ({names_joined}) in {elapsed_ms}ms [gen #{generation}]"
                    )
                }
            }
            HotPatchUp::HotPatchRefused { txn, slot, reason } => {
                // Rule 3: leave `self.slot_state` untouched and NEVER silently restart the child!
                let name = self
                    .pending_txns
                    .remove(&txn.0)
                    .and_then(|info| {
                        info.updates
                            .into_iter()
                            .find(|(_, s, _, _, _)| *s == slot)
                            .map(|(_, _, _, _, label)| label)
                    })
                    .unwrap_or_else(|| std::format!("slot#{}", slot.0));
                std::format!(
                    "hot-reload refused ({name}, slot {}): {reason} — live process untouched",
                    slot.0
                )
            }
            HotPatchUp::BlobUpdated { asset_id, generation } => {
                std::format!("hot-reloaded blob #{asset_id} [gen #{generation}]")
            }
        }
    }
}

fn read_source<'a>(path: &Path, alloc: Alloc<'a>) -> Result<Option<AString<'a>>, HotReloadError> {
    match fs::read_to_string(path) {
        Ok(text) => Ok(Some(AString::from_str_in(&text, alloc))),
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(err) => Err(HotReloadError::Io { path: path.to_path_buf(), why: err.kind() }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_launch::wire::run::HotPatchRefuse;
    use blaze_launch::wire::split;
    use blaze_own::testing::heap as test_heap;
    use crate::source_tree::file_contribution;

    #[test]
    fn function_snapshots_use_rust_syntax_and_scoped_identity() {
        let path = Path::new("src/lib.rs");
        let source = r###"
            // fn pretend() { }
            const TEXT: &str = r#"fn fake() { \" }"#;
            fn real() { let _ = '}'; let _ = r#"}"#; }
            mod a { fn tick() {} }
            struct A;
            impl A { fn tick() {} }
            struct B;
            impl B { fn tick() {} }
            fn λ() {}
        "###;
        let alloc = test_heap().alloc();
        let snapshots = inspect_source_functions(path, source, alloc).expect("valid Rust literals");
        assert_eq!(snapshots.len(), 5);
        let keys: BTreeSet<_> = snapshots.iter().map(|snapshot| snapshot.key).collect();
        assert_eq!(keys.len(), snapshots.len(), "same-named methods must be distinct");
        let shifted = format!(
            "{}// added at line one\n{}",
            "\n".repeat(100),
            source.replace("fn real() {", "fn /* signature trivia */ real() { /* body trivia */\n"),
        );
        let shifted = inspect_source_functions(path, &shifted, alloc).expect("trivia-only edit");
        assert_eq!(snapshots, shifted);
        let qualified = inspect_source_functions(path, &source.replace("fn real", "pub unsafe fn real"), alloc)
            .expect("qualified function");
        assert_eq!(snapshots[0].key, qualified[0].key);
        assert_ne!(snapshots[0].sig_hash, qualified[0].sig_hash);
        assert_eq!(snapshots[0].body_hash, qualified[0].body_hash);
        let changed = inspect_source_functions(path, &source.replace("let _ = '}'", "let _ = '{'"), alloc)
            .expect("changed character literal");
        assert_eq!(snapshots[0].key, changed[0].key);
        assert_eq!(snapshots[0].sig_hash, changed[0].sig_hash);
        assert_ne!(snapshots[0].body_hash, changed[0].body_hash);
        let broken = format!("{}fn broken() {{ let x = ; }}\n", "\n".repeat(100));
        assert!(matches!(
            inspect_source_functions(path, &broken, alloc),
            Err(HotReloadError::Syntax { line: 101, .. })
        ));
    }

    #[test]
    fn failed_reload_batch_retries_siblings_and_preserves_pending_deltas() {
        let dir = std::env::temp_dir().join(format!("blaze-cli-hot-retry-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create workspace");
        let a = dir.join("a.rs");
        let b = dir.join("b.rs");
        let original = "fn value() -> u32 { 1 }\n";
        let modified = "fn value() -> u32 { 2 }\n";
        fs::write(&a, original).expect("seed a");
        fs::write(&b, original).expect("seed b");
        let mut session = LiveReloadSession::open(&dir, test_heap()).expect("watch sources");
        let original_a = session.source_snapshots[&a].clone();
        fs::write(&a, modified).expect("edit a");
        fs::write(&b, "fn value() { let x = ; }").expect("break b");
        assert!(session.inspect_batch_changes(&ReloadBatch {
            paths: vec![a.clone(), b.clone()], overflowed: false, started_ns: 1,
        }).is_err());
        assert_eq!(session.source_snapshots[&a], original_a);
        assert_eq!(session.last_delta_items(), 0);

        fs::write(&b, modified).expect("repair b");
        let batch = ReloadBatch { paths: vec![b.clone()], overflowed: false, started_ns: 2 };
        assert_eq!(session.inspect_batch_changes(&batch).expect("retry both files").len(), 2);
        assert_eq!(session.last_delta_items(), 2);
        assert!(session.retry_paths.is_empty());
        let mut cold = LtHash::zero();
        for path in ["a.rs", "b.rs"] {
            cold.add(&file_contribution(path, modified.as_bytes(), true));
        }
        assert_eq!(session.workspace_lthash().to_bytes(), cold.to_bytes());

        fs::write(&a, "").expect("remove function without removing file");
        let removed = session.inspect_batch_changes(&ReloadBatch {
            paths: vec![a.clone(), a.clone()], overflowed: false, started_ns: 3,
        }).expect("function removal");
        assert_eq!(removed.len(), 1);
        assert_eq!(removed[0].0, a);
        assert_eq!(removed[0].1.as_str(), "value");
        assert!(removed[0].2);
        assert_eq!(session.last_delta_items(), 1);
        let overflow_err = session.inspect_batch_changes(&ReloadBatch {
            paths: vec![], overflowed: true, started_ns: 4,
        }).expect_err("lost events must stop reload");
        assert!(std::format!("{overflow_err}").contains("restart required"));
        assert!(session.poll_ready_batch(5).expect("disabled watcher").is_none());
        assert!(session.inspect_batch_changes(&batch).is_err());
        drop(session);
        fs::remove_dir_all(dir).expect("remove workspace");
    }

    #[test]
    fn live_reload_drains_only_changed_files_at_both_workspace_sizes() {
        fn scenario(files: usize) -> (u64, u64, u64, u64) {
            let dir = std::env::temp_dir().join(format!(
                "blaze-cli-hot-overlay-{}-{files}",
                std::process::id()
            ));
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(dir.join("src")).expect("create watcher workspace");
            let paths: std::vec::Vec<_> = (0..files)
                .map(|i| std::format!("src/unit_{i}.rs"))
                .collect();
            for path in &paths {
                fs::write(dir.join(path), "fn value() -> u32 { 1 }\n").expect("seed file");
            }
            let cold = || {
                let mut root = LtHash::zero();
                for path in &paths {
                    match fs::read(dir.join(path)) {
                        Ok(bytes) => root.add(&file_contribution(path, &bytes, true)),
                        Err(err) if err.kind() == std::io::ErrorKind::NotFound => {}
                        Err(err) => panic!("cannot recompute {path}: {err}"),
                    }
                }
                root.to_bytes()
            };
            let mut session = LiveReloadSession::open(&dir, test_heap()).expect("open watcher");
            assert_eq!(session.workspace_lthash().to_bytes(), cold());
            let before = session.stats_snapshot();

            let batch = ReloadBatch {
                paths: vec![dir.join(&paths[0]), dir.join(&paths[1])],
                overflowed: false,
                started_ns: 1,
            };
            for path in &batch.paths {
                fs::write(path, "fn value() -> u32 { 2 }\n").expect("modify watched file");
            }
            let expected = cold();
            let unreported = dir.join(paths.last().expect("unreported file"));
            fs::write(&unreported, "fn value() -> u32 { 3 }\n").expect("unreported edit");
            assert_eq!(session.inspect_batch_changes(&batch).expect("edit batch").len(), 2);
            assert_eq!(session.workspace_lthash().to_bytes(), expected);
            let after = session.stats_snapshot();
            let touched = (
                after.overlay_delta_hits - before.overlay_delta_hits,
                after.delta_files_drained - before.delta_files_drained,
                after.delta_items_drained - before.delta_items_drained,
                after.lthash_updates - before.lthash_updates,
            );
            assert_eq!(touched, (2, 2, 2, 4));
            assert_eq!(session.last_delta_items(), 2);

            for path in &batch.paths {
                fs::write(path, "fn value() -> u32 { 2 }\n").expect("save identical bytes");
            }
            assert!(session.inspect_batch_changes(&batch).expect("no-op batch").is_empty());
            assert_eq!(session.last_delta_items(), 0);
            assert_eq!(session.stats_snapshot(), after);
            assert_eq!(session.workspace_lthash().to_bytes(), expected);

            fs::write(unreported, "fn value() -> u32 { 1 }\n")
                .expect("restore unreported file");
            fs::remove_file(&batch.paths[0]).expect("delete watched file");
            let deleted = session.inspect_batch_changes(&batch).expect("deletion batch");
            assert_eq!(deleted.len(), 1);
            assert_eq!((&deleted[0].0, deleted[0].1.as_str(), deleted[0].2), (&batch.paths[0], "value", true));
            assert_eq!(session.last_delta_items(), 1);
            assert_eq!(session.workspace_lthash().to_bytes(), cold());
            drop(session);
            fs::remove_dir_all(&dir).expect("remove watcher workspace");
            touched
        }

        assert_eq!(scenario(8), scenario(128));
    }

    #[test]
    fn live_reload_session_detects_edit_diffs_emits_patch_and_formats_ack_and_refusal() {
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("blaze-cli-hot-reload-test-{pid}"));
        let src_dir = dir.join("src");
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&src_dir).expect("mkdir src");
        let main_rs = src_dir.join("main.rs");
        fs::write(&main_rs, "fn tick() -> i32 { 1 }\n").expect("write v1");

        let mut session = LiveReloadSession::open(&dir, test_heap()).expect("open session");
        assert!(session.watched_count() >= 2, "must watch src/ and src/main.rs");

        let sym_tick = [0xAA; 32];
        let sym_unchanged = [0xBB; 32];
        let sig_tick = FnSigHash([0x11; 32]);
        let sig_unchanged = FnSigHash([0x22; 32]);
        let rec_v1 = RecordId([0x01; 32]);
        let rec_unchanged = RecordId([0x02; 32]);

        session.register_live_slot(sym_tick, Slot(1), rec_v1, sig_tick, "app::tick");
        session.register_live_slot(
            sym_unchanged,
            Slot(2),
            rec_unchanged,
            sig_unchanged,
            "app::keep",
        );

        // Edit `src/main.rs` on disk and verify watcher + debouncer emit one clean batch.
        fs::write(&main_rs, "fn tick() -> i32 { 42 }\n").expect("write v2");
        let mut saw_batch = None;
        for step in 0..10u64 {
            let now_ns = (step + 1) * 20_000_000;
            if let Some(batch) = session.poll_ready_batch(now_ns).expect("poll") {
                saw_batch = Some(batch);
                break;
            }
            std::thread::sleep(Duration::from_millis(15));
        }
        let batch = saw_batch.expect("expected debounced reload batch after saving src/main.rs");
        assert!(batch.paths.contains(&main_rs));
        let changed = session.inspect_batch_changes(&batch).expect("valid rust syntax");
        assert_eq!(changed.len(), 1);
        assert_eq!(changed[0].1.as_str(), "tick");
        assert!(!changed[0].2, "body-only edit must not flag signature change");

        // Diff candidates: only `app::tick` changed; `app::keep` is unchanged and skipped.
        let rec_v2_bytes = b"fake-code-record-v2".to_vec();
        let rec_v2 = RecordId(blaze_blake3::hash(&rec_v2_bytes));
        let candidates = [
            CompiledCandidate {
                symbol: sym_tick,
                record_id: rec_v2,
                code_bytes: rec_v2_bytes,
                sig_hash: sig_tick,
                label: std::string::String::from("app::tick"),
            },
            CompiledCandidate {
                symbol: sym_unchanged,
                record_id: rec_unchanged,
                code_bytes: b"same".to_vec(),
                sig_hash: sig_unchanged,
                label: std::string::String::from("app::keep"),
            },
        ];

        let alloc = Alloc::global();
        let mut out = crate::run_parent::wire_out(alloc);
        let mut seq = 10u64;
        let diff = session
            .diff_and_emit_patch(&candidates, &mut out, &mut seq, 100_000_000, alloc)
            .expect("diff");
        assert_eq!(diff, DiffOutcome::Dispatched { txn: Txn(1), patched: 1 });

        // Verify wire output contains `Down::Bytes` followed by `Down::PatchSlot` for Slot(1) only.
        let mut cursor = 0usize;
        let mut saw_bytes = false;
        let mut saw_patch = false;
        while cursor < out.len() {
            let (item, took) = split(&out[cursor..]).expect("split").expect("frame");
            let (_, msg) = Down::decode(item).expect("decode down");
            match msg {
                Down::Bytes { record, .. } => {
                    assert_eq!(record, rec_v2);
                    saw_bytes = true;
                }
                Down::PatchSlot { txn, binds, together } => {
                    assert_eq!(txn, Txn(1));
                    assert!(!together);
                    assert_eq!(binds.len(), 1);
                    let b = binds.iter().next().expect("single slot binding");
                    assert_eq!(b.slot, Slot(1));
                    assert_eq!(b.record, rec_v2);
                    assert_eq!(b.sig_hash, sig_tick);
                    saw_patch = true;
                }
                other => panic!("unexpected down msg: {other:?}"),
            }
            cursor += took;
        }
        assert!(saw_bytes && saw_patch);

        // Child replies with `HotPatchAck`: status line names `app::tick`, elapsed ms, and gen #1.
        let line = session.on_child_reply(
            HotPatchUp::HotPatchAck { txn: Txn(1), generation: 1, patched: 1, retreated: 0 },
            112_000_000,
        );
        assert_eq!(line, "hot-reloaded 1 fn (app::tick) in 12ms [gen #1]");
        assert_eq!(session.generation(), 1);

        // Next save breaks syntax -> reported loudly without killing live process, then recovers!
        fs::write(&main_rs, "fn tick() -> i32 { 99\n").expect("write broken");
        let err = session
            .inspect_batch_changes(&ReloadBatch {
                paths: vec![main_rs.clone()],
                overflowed: false,
                started_ns: 200_000_000,
            })
            .expect_err("broken syntax must report error");
        assert!(std::format!("{err}").contains("live process untouched"), "{err}");

        // Next save changes signature -> refused loudly via `HotPatchRefused`, keeping v2 live!
        let bad_sig = FnSigHash([0x99; 32]);
        let rec_v3 = RecordId([0x03; 32]);
        out.clear();
        let diff2 = session
            .diff_and_emit_patch(
                &[CompiledCandidate {
                    symbol: sym_tick,
                    record_id: rec_v3,
                    code_bytes: b"v3".to_vec(),
                    sig_hash: bad_sig,
                    label: std::string::String::from("app::tick"),
                }],
                &mut out,
                &mut seq,
                250_000_000,
                alloc,
            )
            .expect("diff2");
        assert_eq!(diff2, DiffOutcome::Dispatched { txn: Txn(2), patched: 1 });
        let refuse_line = session.on_child_reply(
            HotPatchUp::HotPatchRefused {
                txn: Txn(2),
                slot: Slot(1),
                reason: HotPatchRefuse::SigMismatch { expected: sig_tick, got: bad_sig },
            },
            255_000_000,
        );
        assert!(refuse_line.contains("hot-reload refused (app::tick, slot 1)"));
        assert!(refuse_line.contains("live process untouched"));
        // Slot state stays at `rec_v2` / `sig_tick` (NOT overwritten by refused `rec_v3`)!
        assert_eq!(session.slot_state[&sym_tick].record_id, rec_v2);
        assert_eq!(session.slot_state[&sym_tick].sig_hash, sig_tick);

        let _ = fs::remove_dir_all(&dir);
    }
}
