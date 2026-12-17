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

use blaze_ladder::Covariant;
use blaze_launch::wire::run::{BYTES_PART_MOST, Down, FnSigHash, HotPatchUp, PatchBind, SlotSig};
use blaze_launch::wire::{List, RecordId, WireError};
use blaze_launch::{Slot, Txn};
use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith, Heap, LinearGuard};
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
    Rearm { path: PathBuf, why: WatchError },
    Io { path: PathBuf, why: std::io::ErrorKind },
    Syntax { path: PathBuf, line: usize, diagnostic: std::string::String },
    Source { path: PathBuf, why: SourceError },
    WatchCoverage { what: &'static str },
    PatchInFlight,
    Wire(WireError),
}

impl fmt::Display for HotReloadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            HotReloadError::Watch(err) => write!(f, "blaze run --live: {err}"),
            HotReloadError::Rearm { path, why } => write!(
                f, "blaze run --live: cannot rearm watch for {} ({why}); live reload disabled, restart required", path.display()
            ),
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
            HotReloadError::PatchInFlight => f.write_str("hot reload deferred until the child replies"),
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
    /// Every compiled record already matches the live child.
    Unchanged,
    /// No patch sent. Changed functions remain queued for a later batch.
    Deferred,
    /// Emitted `Down::Bytes` + `Down::PatchSlot` for `patched` changed function(s) under `txn`.
    Dispatched { txn: Txn, patched: usize },
}

/// The observed source tree may be ahead of the child. Keep the entire batch together
/// until all changed functions can be installed in one transaction.
#[must_use = "commit an unchanged edit, defer it, or submit it for acknowledgement"]
#[derive(Debug)]
pub(crate) struct PendingEdit {
    pub(crate) changed_fns: Scratch<'static, (PathBuf, Covariant<'static, String>, bool)>,
    snapshots: std::vec::Vec<(PathBuf, Option<Covariant<'static, Vec<ParsedFnSnapshot>>>)>,
    paths: BTreeSet<PathBuf>,
}

impl PendingEdit {
    /// A short name alone cannot disambiguate two methods in the same file.
    pub(crate) fn unique_function(&self, path: &Path, name: &str) -> bool {
        let Ok(index) = self.snapshots.binary_search_by(|(p, _)| p.as_path().cmp(path)) else {
            return false;
        };
        let Some(entries) = &self.snapshots[index].1 else {
            return false;
        };
        entries.iter().filter(|f| f.name.as_str() == name).take(2).count() == 1
    }
}

struct PendingTxn {
    edit: PendingEdit,
    started_ns: u64,
    updates: std::vec::Vec<([u8; 32], Slot, RecordId, FnSigHash, std::string::String)>,
}

/// Result of parsing a changed `.rs` file for immediate syntax validation and function signature
/// extraction during live hot-reload.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ParsedFnSnapshot {
    /// Item identity includes its enclosing module/trait/impl and duplicate disambiguator.
    pub(crate) key: [u8; 32],
    pub(crate) name: Covariant<'static, String>,
    pub(crate) sig_hash: FnSigHash,
    pub(crate) body_hash: [u8; 32],
}

/// Parses a Rust source file before touching the live process and extracts function fingerprints.
pub(crate) fn inspect_source_functions(
    path: &Path,
    src: &str,
    alloc: Alloc<'static>,
) -> Result<Covariant<'static, Vec<ParsedFnSnapshot>>, HotReloadError> {
    let file = LinearGuard::new(
        blaze_zir::outline_auto_extensions(src, Edition::Edition2024, Bodies::Parsed, alloc)
            .map_err(|why| {
                let (line, diagnostic) = match why {
                    ParseError::Syntax { byte, message } => {
                        let line = src.bytes().take(bstd::int::idx(byte)).filter(|&b| b == b'\n').count() + 1;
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
            line: bstd::int::idx(view.span_map().line_column(error.range.start).0),
            diagnostic: outline.message(&error).unwrap_or("outline error without a diagnostic message").into(),
        });
    }

    let mut out = Covariant::new(Vec::new(), alloc);
    for i in 0..file.item_count() {
        let missing_column = || HotReloadError::Syntax {
            path: path.to_path_buf(), line: 1, diagnostic: "incomplete function fingerprint columns".into(),
        };
        if *file.item_kind.get(i).ok_or_else(missing_column)? != ItemKind::Fn.byte() {
            continue;
        }
        let name = view.item_name_text(i);
        if name.is_empty() {
            continue;
        }
        let sig_hash = FnSigHash(*view.item_sig_hash.get(i).ok_or_else(missing_column)?);
        let body_hash = *view.item_body_hash.get(i).ok_or_else(missing_column)?;
        with alloc = alloc {
            out.push(ParsedFnSnapshot {
                key: view.item_identity_key(i).0,
                name: Covariant::new(String::from_str(name), alloc),
                sig_hash,
                body_hash,
            });
        }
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
    /// The child retains complete inline records even when it refuses a slot transaction.
    /// Re-sending the bytes of a retained record is a fatal wire error.
    inline_records: BTreeSet<[u8; 32]>,
    pending_txns: HashMap<u64, PendingTxn>,
    source_snapshots: BTreeMap<PathBuf, Covariant<'static, Vec<ParsedFnSnapshot>>>,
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
            inline_records: BTreeSet::new(),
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
        if self.watch_lost || !self.pending_txns.is_empty() {
            return None;
        }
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
                if let Some(text) = read_source(&file)? {
                    self.index_source(&file, Some(text.as_str()))?;
                    let fns = inspect_source_functions(&file, text.as_str(), alloc)?;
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

    fn rearm_token(&mut self, token: WatchToken) -> Result<(), HotReloadError> {
        let Some(path) = self.watched_paths.get(&token) else {
            // An event queued before unwatch can outlive its token.
            return Ok(());
        };
        if self.path_tokens.get(path) != Some(&token) {
            return Ok(());
        }
        let invalid = || HotReloadError::Io { path: path.clone(), why: std::io::ErrorKind::InvalidInput };
        let cpath = CString::new(path.to_str().ok_or_else(invalid)?).map_err(|_| invalid())?;
        match self.watcher.watch_path(blaze_sys::Path::new(&cpath), token) {
            Ok(()) => Ok(()),
            Err(WatchError::Sys { errno: blaze_sys::Errno::NoEnt, .. }) => {
                // Keep the path for the debounced deletion. A replacement before
                // inspection must obtain a fresh watch through watch_single_path.
                if !self.watcher.unwatch(token) {
                    return Err(HotReloadError::WatchCoverage { what: "cannot retire a missing source watch" });
                }
                self.path_tokens.remove(path);
                Ok(())
            }
            Err(why) => Err(HotReloadError::Rearm { path: path.clone(), why }),
        }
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
            let Some(events) = raw.get(..n) else {
                self.watch_lost = true;
                return Err(HotReloadError::WatchCoverage { what: "watch event count exceeds its buffer" });
            };
            for &ev in events {
                if ev.needs_rearm {
                    if let Err(why) = self.rearm_token(ev.token) {
                        self.watch_lost = true;
                        return Err(why);
                    }
                }
                self.debouncer.record(ev, now_ns);
            }
            if n < raw.len() {
                break;
            }
        }
        // Collect saves while awaiting the child, but leave them in the debouncer.
        // The in-flight edit exclusively owns the source tree's undrained deltas.
        if !self.pending_txns.is_empty() {
            return Ok(None);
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
        let Some(ready) = changed.get(..count) else {
            self.watch_lost = true;
            return Err(HotReloadError::WatchCoverage { what: "debounced event count exceeds its buffer" });
        };
        let mut paths = std::vec::Vec::with_capacity(ready.len());
        for item in ready {
            if let Some(p) = self.path_of(item.token) {
                let retired = self.path_tokens.get(p) != Some(&item.token);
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
                            if fp.extension().and_then(|e| e.to_str()) == Some("rs") {
                                paths.push(fp);
                            }
                        }
                    }
                }
                if retired {
                    self.watched_paths.remove(&item.token);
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

    /// Include ordinary demand records in the child's inline set so a revert can bind
    /// the original body without sending the same bytes twice.
    pub(crate) fn note_sent_record(&mut self, record: RecordId) {
        self.inline_records.insert(record.0);
    }

    pub(crate) fn has_inline_record(&self, record: RecordId) -> bool {
        self.inline_records.contains(&record.0)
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
    ) -> Result<PendingEdit, HotReloadError> {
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
        if !self.pending_txns.is_empty() {
            self.retry_paths.extend(batch.paths.iter().cloned());
            return Err(HotReloadError::PatchInFlight);
        }
        let mut changed_fns = with alloc = self.heap.alloc() { Scratch::new() };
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
        Ok(PendingEdit { changed_fns, snapshots, paths })
    }

    pub(crate) fn defer_edit(&mut self, edit: PendingEdit) {
        self.retry_paths.extend(edit.paths);
    }

    /// A closed pipe cannot deliver the outstanding transaction to the child.
    pub(crate) fn defer_pending(&mut self) {
        for (_, pending) in self.pending_txns.drain() {
            self.retry_paths.extend(pending.edit.paths);
        }
    }

    pub(crate) fn commit_unchanged(&mut self, edit: PendingEdit) {
        if edit.changed_fns.is_empty() {
            self.commit_snapshots(edit);
        } else {
            self.defer_edit(edit);
        }
    }

    fn commit_snapshots(&mut self, edit: PendingEdit) {
        for (path, snapshot) in edit.snapshots {
            self.retry_paths.remove(&path);
            if let Some(snapshot) = snapshot {
                self.source_snapshots.insert(path, snapshot);
            } else {
                self.source_snapshots.remove(&path);
            }
        }
        #[cfg(test)]
        {
            let mut items = 0;
            self.source_tree.drain_deltas(|delta| items += delta.items.len());
            self.last_delta_items = items;
        }
        #[cfg(not(test))]
        self.source_tree.drain_deltas(|_| {});
    }

    fn inspect_changed_path(
        &mut self,
        path: &Path,
        changed_fns: &mut Vec<(PathBuf, Covariant<'static, String>, bool)>,
    ) -> Result<Option<Covariant<'static, Vec<ParsedFnSnapshot>>>, HotReloadError> {
        let alloc = self.heap.alloc();
        let text = read_source(path)?;
        if text.is_some() {
            // Directory notifications can introduce a file without a dedicated
            // watch. Watch it before parsing so the next save can repair errors.
            self.watch_single_path(path)?;
        } else if let Some(&token) = self.path_tokens.get(path) {
            if !self.watcher.unwatch(token) {
                self.watch_lost = true;
                return Err(HotReloadError::WatchCoverage { what: "cannot retire a deleted source watch" });
            }
            self.path_tokens.remove(path);
            self.watched_paths.remove(&token);
        }
        let text = text.as_deref();
        let current = text.map(|text| inspect_source_functions(path, text, alloc)).transpose()?;
        self.index_source(path, text)?;
        let prev = self.source_snapshots.get(path);
        let mut previous: HashMap<_, _> = prev.into_iter().flatten().map(|old| (old.key, old)).collect();
        for cur in current.iter().flatten() {
            let signature_changed = match previous.remove(&cur.key) {
                Some(old) => match blaze_zir::fingerprint::classify_item_cutoff(
                    ItemSigHash(old.sig_hash.0),
                    ItemBodyHash(old.body_hash),
                    ItemSigHash(cur.sig_hash.0),
                    ItemBodyHash(cur.body_hash),
                ) {
                    ItemCutoff::Unchanged => continue,
                    ItemCutoff::BodyOnly => false,
                    // Includes exported-body edits (`#[inline]`, `const fn`, generic fns) because
                    // live callers may have already inlined or monomorphized the old body.
                    ItemCutoff::SignatureChanged | ItemCutoff::Added | ItemCutoff::Removed => true,
                },
                None => true,
            };
            with alloc = alloc {
                changed_fns.push((path.to_path_buf(), cur.name.clone(), signature_changed));
            }
        }
        for old in prev.into_iter().flatten().filter(|old| previous.contains_key(&old.key)) {
            // Removing a published function cannot be applied as a body-only patch.
            with alloc = alloc {
                changed_fns.push((path.to_path_buf(), old.name.clone(), true));
            }
        }
        Ok(current)
    }

    /// Diffs compiled candidates against the live child's slot table and encodes `Down::Bytes` +
    /// one transactional `Down::PatchSlot` for ONLY the changed functions.
    pub(crate) fn diff_and_emit_patch(
        &mut self,
        edit: PendingEdit,
        candidates: &[CompiledCandidate],
        out: &mut WireOut<Alloc<'_>>,
        seq: &mut u64,
        now_ns: u64,
        alloc: Alloc<'_>,
    ) -> Result<DiffOutcome, HotReloadError> {
        if edit.changed_fns.is_empty() {
            self.commit_unchanged(edit);
            return Ok(DiffOutcome::Unchanged);
        }
        // The compiler supplies one candidate per changed function in batch order.
        // A partial patch could acknowledge a file containing an unpatched body.
        if candidates.len() != edit.changed_fns.len() || edit.changed_fns.iter().any(|f| f.2) {
            self.defer_edit(edit);
            return Ok(DiffOutcome::Deferred);
        }
        let mut binds = with alloc = alloc { Scratch::new() };
        let mut updates = std::vec::Vec::with_capacity(candidates.len().min(1024));
        let mut changed = std::vec::Vec::new();
        let mut symbols = BTreeSet::new();

        for cand in candidates {
            let Some(live) = self.slot_state.get(&cand.symbol) else {
                self.defer_edit(edit);
                return Ok(DiffOutcome::Deferred);
            };
            if cand.code_bytes.is_empty() || !symbols.insert(cand.symbol) {
                self.defer_edit(edit);
                return Ok(DiffOutcome::Deferred);
            }
            if live.record_id == cand.record_id && live.sig_hash == cand.sig_hash {
                continue;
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
            updates.push((cand.symbol, live.slot, cand.record_id, cand.sig_hash, label));
            changed.push(cand);
        }

        if binds.is_empty() {
            self.commit_snapshots(edit);
            return Ok(DiffOutcome::Unchanged);
        }
        let txn = Txn(self.next_txn);
        let patched = binds.len();
        let start = out.len();
        let mut next = *seq;
        let mut sent = BTreeSet::new();
        let encoded = (|| -> Result<(), WireError> {
            for cand in changed {
                if self.has_inline_record(cand.record_id) || !sent.insert(cand.record_id.0) {
                    continue;
                }
                let mut at = 0;
                let chunk = usize::try_from(BYTES_PART_MOST).map_err(|_| WireError::Long { len: BYTES_PART_MOST })?;
                let total = bstd::int::Cast::<usize, u64>::widen(cand.code_bytes.len());
                for part in cand.code_bytes.chunks(chunk) {
                    Down::Bytes {
                        record: cand.record_id,
                        at,
                        total,
                        part,
                    }.encode(next, out)?;
                    next = next.wrapping_add(1);
                    at += bstd::int::Cast::<usize, u64>::widen(part.len());
                }
            }
            Down::PatchSlot { txn, binds: List::of(binds.as_slice()), together: patched > 1 }
                .encode(next, out)
        })();
        if let Err(why) = encoded {
            out.truncate(start);
            self.defer_edit(edit);
            return Err(HotReloadError::Wire(why));
        }
        *seq = next.wrapping_add(1);
        self.inline_records.extend(sent);
        self.next_txn = self.next_txn.wrapping_add(1);
        self.pending_txns.insert(txn.0, PendingTxn { edit, started_ns: now_ns, updates });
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
                let Some(info) = self.pending_txns.remove(&txn.0) else {
                    return std::format!("ignored unexpected hot-reload acknowledgement for transaction {}", txn.0);
                };
                if bstd::int::idx(patched) != info.updates.len() {
                    self.defer_edit(info.edit);
                    return std::format!("hot-reload transaction {} acknowledged {patched} of {} functions", txn.0, info.updates.len());
                }
                self.generation = generation;
                let mut names_joined = std::string::String::new();
                for (sym, slot, record_id, sig_hash, label) in info.updates {
                    if !names_joined.is_empty() {
                        names_joined.push_str(", ");
                    }
                    names_joined.push_str(&label);
                    self.slot_state.insert(sym, LiveSlotMeta { slot, record_id, sig_hash, label });
                }
                self.commit_snapshots(info.edit);
                let elapsed_ms = Duration::from_nanos(now_ns.saturating_sub(info.started_ns)).as_millis();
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
                        self.defer_edit(info.edit);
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

impl LiveReloadSession {
    /// Compile the exact overlay inspected for this batch. Reading disk again could pair
    /// a later save's code with the earlier save's signature and acknowledgement.
    pub(crate) fn compile_candidates(
        &self,
        edit: &PendingEdit,
        needs: &Needs<'_>,
        picked: &crate::run_package::Program<'_>,
        builder: blaze_ladder::code_records::Builder,
        shelf: &str,
        unit: blaze_id::CrateItemKey,
        alloc: Alloc<'static>,
    ) -> Result<std::vec::Vec<CompiledCandidate>, std::string::String> {
        use blaze_ladder::code_records::{MemoryStore, RecordRun, entry_of, statics::entry_record};
        use blaze_ladder::refusal::SourceFile;
        use blaze_ladder::run::{NewFront, build_records_for_unit};
        use crate::source_tree::Lookup;

        let package_dir = picked.manifest.strip_suffix("Cargo.toml")
            .ok_or_else(|| format!("invalid package manifest path {}", picked.manifest))?;
        let root = picked.root.strip_prefix(package_dir)
            .ok_or_else(|| format!("{} is outside {}", picked.root, picked.manifest))?;
        let source_dir = self.checkout_dir.join(picked.sources());
        for (path, name, signature_changed) in edit.changed_fns.iter() {
            if *signature_changed || !path.starts_with(&source_dir) || !edit.unique_function(path, name.as_str()) {
                return Err(format!("cannot isolate a body-only edit for {} in {}", name.as_str(), path.display()));
            }
        }

        let frame = bstd::mem::Frame::new(bstd::mem::Tag::Other)
            .map_err(|why| format!("cannot allocate reload source buffer: {why:?}"))?;
        let mut bytes = bstd::mem::Bytes::new_in(&frame, "live source");
        let mut texts = std::vec::Vec::new();
        let unchanged = self.source_snapshots.range(source_dir.clone()..)
            .take_while(|(path, _)| path.starts_with(&source_dir))
            .map(|(path, _)| path)
            .filter(|path| !edit.paths.contains(*path));
        let current = edit.snapshots.iter()
            .filter(|(path, snapshot)| path.starts_with(&source_dir) && snapshot.is_some())
            .map(|(path, _)| path);
        for path in unchanged.chain(current) {
            let relative = path.strip_prefix(&self.checkout_dir)
                .map_err(|why| format!("cannot locate {} in checkout: {why}", path.display()))?;
            let relative = relative.to_str()
                .ok_or_else(|| format!("non-UTF-8 source path {}", path.display()))?;
            #[cfg(windows)]
            let normalized = relative.replace('\\', "/");
            #[cfg(windows)]
            let relative = normalized.as_str();
            let file = relative.strip_prefix(package_dir)
                .ok_or_else(|| format!("{relative} is outside {}", picked.manifest))?;
            match self.source_tree.read_file(relative, &mut bytes)
                .map_err(|why| format!("cannot read indexed {relative}: {why}"))? {
                Lookup::Hit(Some(_)) => {
                    let text = core::str::from_utf8(bytes.as_slice())
                        .map_err(|why| format!("invalid indexed {relative}: {why}"))?;
                    texts.push((file.to_owned(), text.to_owned()));
                }
                Lookup::Miss | Lookup::Hit(None) => return Err(format!("missing indexed source {relative}")),
            }
        }
        texts.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        let files: std::vec::Vec<_> = texts.iter()
            .map(|(path, text)| SourceFile { path, text }).collect();
        let front = NewFront {
            package: picked.package,
            edition: picked.edition,
            shelf: Some(shelf),
            overflow: builder.settings.overflow_checks,
        };
        let mut store = MemoryStore::new_in(alloc);
        let mut records = RecordRun::new_in(&mut store, builder, alloc)
            .map_err(|why| format!("cannot emit reload records for {root}: {why:?}"))?;
        let base = self.checkout_dir.join(package_dir);
        let mut locations = HashMap::new();
        build_records_for_unit(&files, root, front, &mut records, Some(unit), |symbol, file| {
            if needs.published_record(&symbol).is_some() {
                locations.insert(symbol, file.map(|path| base.join(path)));
            }
        }, alloc).map_err(|why| format!("cannot recompile {root}: {why}"))?;

        // A row path may omit the module. Join by the exact published symbol and its
        // source file as well, and refuse multiple instances of a single changed item.
        let mut wanted: HashMap<&str, HashMap<&Path, Option<&blaze_ladder::code_records::Met>>> = HashMap::new();
        for (path, name, _) in edit.changed_fns.iter() {
            wanted.entry(name.as_str()).or_default().insert(path.as_path(), None);
        }
        for row in &records.met {
            if let (Some(rows), Some(location)) = (
                row.function.rsplit("::").next().and_then(|name| wanted.get_mut(name)),
                locations.get(&row.symbol.0),
            ) {
                let file = location.as_ref()
                    .map_err(|why| format!("cannot locate compiled {}: {why:?}", row.function))?;
                if rows.get_mut(file.as_path()).and_then(|found| found.replace(row)).is_some() {
                    return Err(format!("ambiguous published instances for {} in {}", row.function, file.display()));
                }
            }
        }
        let mut candidates = std::vec::Vec::with_capacity(edit.changed_fns.len());
        for (path, name, _) in edit.changed_fns.iter() {
            let name = name.as_str();
            let row = wanted.get(name).and_then(|rows| rows.get(path.as_path())).and_then(|row| *row)
                .ok_or_else(|| format!("no published instance for {name} in {}", path.display()))?;
            let symbol = row.symbol.0;
            let live = self.slot_state.get(&symbol)
                .ok_or_else(|| format!("no registered slot for {name} in {}", path.display()))?;
            let entry = entry_of(&*records.store, row.key)
                .map_err(|why| format!("cannot read compiled {name}: {why}"))?
                .ok_or_else(|| format!("missing compiled record for {name}"))?;
            let code = entry_record(entry).map_err(|why| format!("invalid compiled {name}: {why}"))?;
            candidates.push(CompiledCandidate {
                symbol,
                record_id: RecordId(blaze_blake3::hash(code)),
                code_bytes: code.to_vec(),
                sig_hash: live.sig_hash,
                label: row.function.to_string(),
            });
        }
        Ok(candidates)
    }
}

fn read_source(path: &Path) -> Result<Option<std::string::String>, HotReloadError> {
    match fs::read_to_string(path) {
        Ok(text) => Ok(Some(text)),
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(err) => Err(HotReloadError::Io { path: path.to_path_buf(), why: err.kind() }),
    }
}

#[cfg(test)]
mod tests {
    use super::{
        Alloc, BTreeSet, CompiledCandidate, DiffOutcome, Down, Duration, FnSigHash, HotPatchUp,
        HotReloadError, LiveReloadSession, LtHash, Path, PendingEdit, RecordId, ReloadBatch, Slot,
        Txn, fs, inspect_source_functions,
    };
    use blaze_launch::wire::run::HotPatchRefuse;
    use blaze_launch::wire::split;
    use blaze_own::testing::heap as test_heap;
    use crate::source_tree::file_contribution;

    fn dispatch_batch(session: &mut LiveReloadSession, edit: PendingEdit) -> (Txn, u64) {
        let mut candidates = std::vec::Vec::new();
        for (index, (_, name, signature_changed)) in edit.changed_fns.iter().enumerate() {
            assert!(!*signature_changed);
            let symbol = [u8::try_from(index).expect("test symbol index"); 32];
            let sig_hash = FnSigHash(symbol);
            session.register_live_slot(symbol, Slot(u32::try_from(index).expect("test slot index")), RecordId([0; 32]), sig_hash, name.as_str());
            candidates.push(CompiledCandidate {
                symbol,
                record_id: RecordId(blaze_blake3::hash(&symbol)),
                code_bytes: symbol.to_vec(),
                sig_hash,
                label: name.as_str().to_owned(),
            });
        }
        let alloc = Alloc::global();
        let mut out = crate::run_parent::wire_out(alloc);
        let mut seq = 0;
        let diff = session.diff_and_emit_patch(edit, &candidates, &mut out, &mut seq, 1, alloc)
            .expect("encode complete patch");
        let DiffOutcome::Dispatched { txn, patched } = diff else {
            panic!("expected a patch");
        };
        assert_eq!(patched, candidates.len());
        (txn, seq)
    }

    fn acknowledge_batch(session: &mut LiveReloadSession, edit: PendingEdit) {
        let patched = u32::try_from(edit.changed_fns.len()).expect("test edit count");
        let (txn, _) = dispatch_batch(session, edit);
        session.on_child_reply(HotPatchUp::HotPatchAck {
            txn, generation: 1, patched, retreated: 0,
        }, 2);
    }

    #[test]
    fn refused_edit_commits_snapshots_and_deltas_only_on_retry_ack() {
        let dir = std::env::temp_dir().join(format!("blaze-cli-hot-ack-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create workspace");
        let path = dir.join("main.rs");
        fs::write(&path, "fn tick() -> u32 { 1 }").expect("seed file");
        let mut session = LiveReloadSession::open(&dir, test_heap()).expect("open workspace");
        let original = session.source_snapshots[&path].clone();
        let drained = session.stats_snapshot().delta_items_drained;
        fs::write(&path, "fn tick() -> u32 { 2 }").expect("edit body");
        let edit = session.inspect_batch_changes(&ReloadBatch {
            paths: vec![path.clone()], overflowed: false, started_ns: 1,
        }).expect("stage edit");
        assert_eq!(session.source_snapshots[&path], original);
        assert_eq!(session.stats_snapshot().delta_items_drained, drained);
        let (txn, frames) = dispatch_batch(&mut session, edit);
        assert_eq!(frames, 2, "the first patch sends Bytes and PatchSlot");
        session.on_child_reply(HotPatchUp::HotPatchRefused {
            txn,
            slot: Slot(0),
            reason: HotPatchRefuse::SigMismatch {
                expected: FnSigHash([1; 32]),
                got: FnSigHash([0; 32]),
            },
        }, 2);
        assert_eq!(session.source_snapshots[&path], original);
        assert_eq!(session.slot_state[&[0; 32]].record_id, RecordId([0; 32]));
        assert_eq!(session.stats_snapshot().delta_items_drained, drained);
        let retry = ReloadBatch { paths: vec![], overflowed: false, started_ns: 3 };
        let edit = session.inspect_batch_changes(&retry).expect("stage refused edit again");
        let (txn, frames) = dispatch_batch(&mut session, edit);
        assert_eq!(frames, 1, "retry reuses the child's retained bytes");
        assert_eq!(session.source_snapshots[&path], original);
        assert_eq!(session.stats_snapshot().delta_items_drained, drained);
        session.on_child_reply(HotPatchUp::HotPatchAck {
            txn, generation: 1, patched: 1, retreated: 0,
        }, 4);
        assert_ne!(session.source_snapshots[&path], original);
        assert_ne!(session.slot_state[&[0; 32]].record_id, RecordId([0; 32]));
        assert_eq!(session.stats_snapshot().delta_items_drained, drained + 1);
        assert!(session.retry_paths.is_empty());
        drop(session);
        fs::remove_dir_all(dir).expect("remove workspace");
    }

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
        let edit = session.inspect_batch_changes(&batch).expect("retry both files");
        assert_eq!(edit.changed_fns.len(), 2);
        assert_eq!(session.last_delta_items(), 0);
        acknowledge_batch(&mut session, edit);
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
        assert_eq!(removed.changed_fns.len(), 1);
        assert_eq!(removed.changed_fns[0].0, a);
        assert_eq!(removed.changed_fns[0].1.as_str(), "value");
        assert!(removed.changed_fns[0].2);
        session.defer_edit(removed);
        assert!(session.retry_paths.contains(&a));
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
            let edit = session.inspect_batch_changes(&batch).expect("edit batch");
            assert_eq!(edit.changed_fns.len(), 2);
            acknowledge_batch(&mut session, edit);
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
            let same = session.inspect_batch_changes(&batch).expect("no-op batch");
            assert!(same.changed_fns.is_empty());
            session.commit_unchanged(same);
            assert_eq!(session.last_delta_items(), 0);
            assert_eq!(session.stats_snapshot(), after);
            assert_eq!(session.workspace_lthash().to_bytes(), expected);

            fs::write(unreported, "fn value() -> u32 { 1 }\n")
                .expect("restore unreported file");
            fs::remove_file(&batch.paths[0]).expect("delete watched file");
            let deleted = session.inspect_batch_changes(&batch).expect("deletion batch");
            assert_eq!(deleted.changed_fns.len(), 1);
            let (path, name, signature_changed) = &deleted.changed_fns[0];
            assert_eq!((path, name.as_str(), *signature_changed), (&batch.paths[0], "value", true));
            session.defer_edit(deleted);
            assert_eq!(session.stats_snapshot().delta_items_drained, after.delta_items_drained);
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
        fs::write(&main_rs, "fn tick() -> i32 { 1 }\nfn keep() -> i32 { 2 }\n").expect("write v1");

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
        fs::write(&main_rs, "fn tick() -> i32 { 42 }\nfn keep() -> i32 { 1 + 1 }\n").expect("write v2");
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
        let v1 = session.source_snapshots[&main_rs].clone();
        let before = session.stats_snapshot();
        let changed = session.inspect_batch_changes(&batch).expect("valid rust syntax");
        assert_eq!(changed.changed_fns.len(), 2);
        assert_eq!(changed.changed_fns[0].1.as_str(), "tick");
        assert!(!changed.changed_fns[0].2, "body-only edit must not flag signature change");
        assert_eq!(session.source_snapshots[&main_rs], v1);
        assert_eq!(session.stats_snapshot().delta_items_drained, before.delta_items_drained);
        assert!(changed.unique_function(&main_rs, "tick"));

        // Both bodies changed, but constant folding left keep's record identical.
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
        assert_eq!(
            session.diff_and_emit_patch(changed, &[], &mut out, &mut seq, 0, alloc).expect("no candidate"),
            DiffOutcome::Deferred,
        );
        assert!(out.is_empty());
        assert!(session.retry_paths.contains(&main_rs));
        let retry = ReloadBatch { paths: vec![], overflowed: false, started_ns: 0 };
        let edit = session.inspect_batch_changes(&retry).expect("retry unpatched body");
        let diff = session
            .diff_and_emit_patch(edit, &candidates, &mut out, &mut seq, 100_000_000, alloc)
            .expect("diff");
        assert_eq!(diff, DiffOutcome::Dispatched { txn: Txn(1), patched: 1 });
        assert!(!session.has_inline_record(rec_unchanged));
        session.on_child_reply(
            HotPatchUp::HotPatchAck { txn: Txn(99), generation: 99, patched: 1, retreated: 0 },
            101_000_000,
        );
        assert_eq!(session.generation(), 0);
        assert_eq!(session.source_snapshots[&main_rs], v1);
        assert_eq!(session.slot_state[&sym_tick].record_id, rec_v1);
        assert_eq!(session.stats_snapshot().delta_items_drained, before.delta_items_drained);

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
        let v2 = session.source_snapshots[&main_rs].clone();
        assert_ne!(v1, v2);
        assert_eq!(session.slot_state[&sym_tick].record_id, rec_v2);
        assert_eq!(session.slot_state[&sym_unchanged].record_id, rec_unchanged);
        assert!(session.retry_paths.is_empty());
        let after = session.stats_snapshot();
        assert_eq!(after.delta_items_drained, before.delta_items_drained + 2);

        // A source-only change which compiles to the same record needs no acknowledgement.
        fs::write(&main_rs, "fn tick() -> i32 { 42 }\nfn keep() -> i32 { 2 }\n").expect("fold keep");
        let edit = session.inspect_batch_changes(&batch).expect("same record");
        assert_eq!(edit.changed_fns.len(), 1);
        out.clear();
        assert_eq!(
            session.diff_and_emit_patch(edit, &candidates[1..], &mut out, &mut seq, 0, alloc).expect("no-op"),
            DiffOutcome::Unchanged,
        );
        assert!(out.is_empty());
        assert!(session.pending_txns.is_empty());
        assert!(session.retry_paths.is_empty());
        let after = session.stats_snapshot();
        let v2 = session.source_snapshots[&main_rs].clone();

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

        // Even a body-only source change can be refused by the child's ABI check.
        fs::write(&main_rs, "fn tick() -> i32 { 99 }\nfn keep() -> i32 { 2 }\n").expect("write v3");
        let edit = session.inspect_batch_changes(&batch).expect("valid v3");
        let bad_sig = FnSigHash([0x99; 32]);
        let rec_v3 = RecordId([0x03; 32]);
        out.clear();
        let diff2 = session
            .diff_and_emit_patch(
                edit,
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
        assert_eq!(session.source_snapshots[&main_rs], v2);
        assert_eq!(session.stats_snapshot().delta_items_drained, after.delta_items_drained);
        assert!(session.retry_paths.contains(&main_rs));
        let edit = session.inspect_batch_changes(&retry).expect("retry refused body");
        assert_eq!(edit.changed_fns.len(), 1);
        session.defer_edit(edit);

        let _ = fs::remove_dir_all(&dir);
    }
}
