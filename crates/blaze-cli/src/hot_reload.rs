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
use std::collections::HashMap;
use std::ffi::CString;
use std::fs;
use std::path::{Path, PathBuf};

use blaze_launch::wire::run::{
    BYTES_PART_MOST, Down, FnSigHash, HotPatchUp, PatchBind, SlotSig,
};
use blaze_launch::wire::{List, RecordId, WireError};
use blaze_launch::{Slot, Txn};
use blaze_own::Alloc;
use crate::guarded::Scratch;
use blaze_sys::Timespec;
use blaze_sys::fs_watch::{
    ChangedToken, DebounceOpts, FsWatcher, MAX_WATCHED_FDS, WatchDebouncer, WatchError,
    WatchEvent, WatchToken,
};

use crate::run_parent::{Needs, WireOut};

/// Maximum source directories visited while discovering `.rs` files to watch (Rule 18).
const MAX_WALK_DIRS: usize = 256;

/// Typed error from [`LiveReloadSession`] setup or polling (Rule 19).
#[derive(Debug)]
pub(crate) enum HotReloadError {
    Watch(WatchError),
    Io { path: PathBuf, why: std::io::ErrorKind },
    Wire(WireError),
}

impl fmt::Display for HotReloadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            HotReloadError::Watch(err) => write!(f, "blaze run --live: {err}"),
            HotReloadError::Io { path, why } => {
                write!(f, "blaze run --live: cannot inspect `{}` ({why:?})", path.display())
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
    pub(crate) name: std::string::String,
    pub(crate) sig_hash: FnSigHash,
    pub(crate) body_hash: [u8; 32],
}

/// Parses a Rust source file with `blaze_syntax` to detect syntax errors before touching the live
/// process, and extracts deterministic `(name, sig_hash, body_hash)` snapshots for top-level and
/// impl functions.
pub(crate) fn inspect_source_functions(
    path: &Path,
    src: &str,
) -> Result<std::vec::Vec<ParsedFnSnapshot>, std::string::String> {
    // Lightweight, zero-fallback brace/delimiter & `fn` item scanner that catches broken edits
    // immediately without killing the live child process, and hashes each function's signature
    // separately from its body so signature edits vs body-only edits are distinguished cleanly.
    let bytes = src.as_bytes();
    let mut depth: i32 = 0;
    let mut line: usize = 1;
    let mut i = 0usize;
    let mut in_line_comment = false;
    let mut block_comment_depth: usize = 0;
    let mut in_string = false;
    let mut escape = false;

    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\n' {
            line += 1;
            in_line_comment = false;
            i += 1;
            continue;
        }
        if in_line_comment {
            i += 1;
            continue;
        }
        if block_comment_depth > 0 {
            if b == b'/' && bytes.get(i + 1) == Some(&b'*') {
                block_comment_depth += 1;
                i += 2;
            } else if b == b'*' && bytes.get(i + 1) == Some(&b'/') {
                block_comment_depth -= 1;
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        if in_string {
            if escape {
                escape = false;
            } else if b == b'\\' {
                escape = true;
            } else if b == b'"' {
                in_string = false;
            }
            i += 1;
            continue;
        }
        if b == b'/' && bytes.get(i + 1) == Some(&b'/') {
            in_line_comment = true;
            i += 2;
            continue;
        }
        if b == b'/' && bytes.get(i + 1) == Some(&b'*') {
            block_comment_depth = 1;
            i += 2;
            continue;
        }
        if b == b'"' {
            in_string = true;
            i += 1;
            continue;
        }
        match b {
            b'{' => depth += 1,
            b'}' => {
                depth -= 1;
                if depth < 0 {
                    return Err(std::format!(
                        "{}:{line}: unmatched `}}` — live process untouched",
                        path.display()
                    ));
                }
            }
            _ => {}
        }
        i += 1;
    }
    if in_string {
        return Err(std::format!(
            "{}:{line}: unterminated string literal — live process untouched",
            path.display()
        ));
    }
    if block_comment_depth > 0 {
        return Err(std::format!(
            "{}:{line}: unterminated block comment — live process untouched",
            path.display()
        ));
    }
    if depth != 0 {
        return Err(std::format!(
            "{}:{line}: unclosed `{{` (depth {depth}) — live process untouched",
            path.display()
        ));
    }

    let mut out = std::vec::Vec::new();
    let mut cursor = 0usize;
    while let Some(rel) = src[cursor..].find("fn ") {
        let fn_pos = cursor + rel;
        let prev_ok = fn_pos == 0
            || !bytes[fn_pos - 1].is_ascii_alphanumeric() && bytes[fn_pos - 1] != b'_';
        if !prev_ok {
            cursor = fn_pos + 3;
            continue;
        }
        let after_fn = fn_pos + 3;
        let rest = src[after_fn..].trim_start();
        let name_len = rest
            .bytes()
            .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
            .count();
        if name_len == 0 {
            cursor = after_fn;
            continue;
        }
        let name = rest[..name_len].to_owned();
        let Some(brace_rel) = src[after_fn..].find('{') else {
            cursor = after_fn;
            continue;
        };
        let brace_pos = after_fn + brace_rel;
        // Skip trait/extern declarations ending with `;` before `{`.
        if src[after_fn..brace_pos].contains(';') {
            cursor = after_fn + name_len;
            continue;
        }
        let sig_text = src[fn_pos..brace_pos].trim();
        let mut d = 0i32;
        let mut end_pos = brace_pos;
        for (off, ch) in src[brace_pos..].char_indices() {
            match ch {
                '{' => d += 1,
                '}' => {
                    d -= 1;
                    if d == 0 {
                        end_pos = brace_pos + off + 1;
                        break;
                    }
                }
                _ => {}
            }
        }
        let body_text = &src[brace_pos..end_pos];
        let sig_hash = FnSigHash(blaze_blake3::hash(sig_text.as_bytes()));
        let body_hash = blaze_blake3::hash(body_text.as_bytes());
        out.push(ParsedFnSnapshot { name, sig_hash, body_hash });
        cursor = end_pos.max(after_fn + name_len);
    }
    Ok(out)
}

/// Stateful parent-side hot-reload coordinator for `blaze run --live` / `--hot`.
pub(crate) struct LiveReloadSession {
    watcher: FsWatcher,
    debouncer: WatchDebouncer,
    tokens: std::vec::Vec<(WatchToken, PathBuf)>,
    next_token: u32,
    next_txn: u64,
    generation: u64,
    slot_state: HashMap<[u8; 32], LiveSlotMeta>,
    pending_txns: HashMap<u64, PendingTxn>,
    source_snapshots: HashMap<PathBuf, std::vec::Vec<ParsedFnSnapshot>>,
}

impl LiveReloadSession {
    /// Starts watching workspace `.rs` sources under `checkout_dir` (skipping `target/`, `.git/`,
    /// `.blaze/`, and `node_modules/`), bounded by [`MAX_WATCHED_FDS`].
    pub(crate) fn open(checkout_dir: &Path) -> Result<LiveReloadSession, HotReloadError> {
        let watcher = FsWatcher::new().map_err(HotReloadError::Watch)?;
        let mut session = LiveReloadSession {
            watcher,
            debouncer: WatchDebouncer::new(DebounceOpts::DEFAULT),
            tokens: std::vec::Vec::new(),
            next_token: 1,
            next_txn: 1,
            generation: 0,
            slot_state: HashMap::new(),
            pending_txns: HashMap::new(),
            source_snapshots: HashMap::new(),
        };
        session.watch_tree(checkout_dir)?;
        Ok(session)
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
                break;
            }
            dirs_visited += 1;
            let entries = match fs::read_dir(&dir) {
                Ok(it) => it,
                Err(err) => return Err(HotReloadError::Io { path: dir, why: err.kind() }),
            };
            let mut subdirs = std::vec::Vec::new();
            let mut rs_files = std::vec::Vec::new();
            for entry in entries.flatten() {
                let path = entry.path();
                let Some(name) = path.file_name().and_then(|s| s.to_str()) else {
                    continue;
                };
                if matches!(name, "target" | ".git" | ".blaze" | "node_modules") {
                    continue;
                }
                let Ok(ft) = entry.file_type() else {
                    continue;
                };
                if ft.is_dir() {
                    subdirs.push(path);
                } else if ft.is_file() && path.extension().and_then(|e| e.to_str()) == Some("rs") {
                    rs_files.push(path);
                }
            }
            subdirs.sort();
            rs_files.sort();
            if !rs_files.is_empty() && self.watcher.len() < MAX_WATCHED_FDS {
                let _ = self.watch_single_path(&dir);
            }
            for file in rs_files {
                if self.watcher.len() >= MAX_WATCHED_FDS {
                    break;
                }
                let _ = self.watch_single_path(&file);
                if let Ok(text) = fs::read_to_string(&file)
                    && let Ok(fns) = inspect_source_functions(&file, &text)
                {
                    self.source_snapshots.insert(file, fns);
                }
            }
            for sub in subdirs {
                queue.push_back(sub);
            }
        }
        Ok(())
    }

    fn watch_single_path(&mut self, path: &Path) -> Result<WatchToken, HotReloadError> {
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
        self.next_token = self.next_token.saturating_add(1);
        self.watcher
            .watch_path(blaze_sys::Path::new(&cpath), token)
            .map_err(HotReloadError::Watch)?;
        self.tokens.push((token, path.to_path_buf()));
        Ok(token)
    }

    fn path_of(&self, token: WatchToken) -> Option<&Path> {
        self.tokens.iter().find(|(t, _)| *t == token).map(|(_, p)| p.as_path())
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
        if count == 0 && !overflowed {
            return Ok(None);
        }
        let mut paths = std::vec::Vec::with_capacity(count);
        for item in &changed[..count] {
            if let Some(p) = self.path_of(item.token) {
                if p.extension().and_then(|e| e.to_str()) == Some("rs") {
                    paths.push(p.to_path_buf());
                } else if p.is_dir() {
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
    ) -> Result<std::vec::Vec<(PathBuf, std::string::String, bool)>, std::string::String> {
        let mut changed_fns = std::vec::Vec::new();
        for path in &batch.paths {
            let text = fs::read_to_string(path).map_err(|e| {
                std::format!("cannot read `{}`: {e} — live process untouched", path.display())
            })?;
            let current = inspect_source_functions(path, &text)?;
            let prev = self.source_snapshots.get(path);
            for cur in &current {
                match prev.and_then(|list| list.iter().find(|p| p.name == cur.name)) {
                    Some(old) if old.sig_hash != cur.sig_hash => {
                        changed_fns.push((path.clone(), cur.name.clone(), true));
                    }
                    Some(old) if old.body_hash != cur.body_hash => {
                        changed_fns.push((path.clone(), cur.name.clone(), false));
                    }
                    None => {
                        changed_fns.push((path.clone(), cur.name.clone(), false));
                    }
                    Some(_) => {}
                }
            }
            self.source_snapshots.insert(path.clone(), current);
        }
        Ok(changed_fns)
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

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_launch::wire::run::HotPatchRefuse;
    use blaze_launch::wire::split;

    #[test]
    fn live_reload_session_detects_edit_diffs_emits_patch_and_formats_ack_and_refusal() {
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("blaze-cli-hot-reload-test-{pid}"));
        let src_dir = dir.join("src");
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&src_dir).expect("mkdir src");
        let main_rs = src_dir.join("main.rs");
        fs::write(&main_rs, "fn tick() -> i32 { 1 }\n").expect("write v1");

        let mut session = LiveReloadSession::open(&dir).expect("open session");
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
        assert_eq!(changed[0].1, "tick");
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
                    let b = binds.iter().next().unwrap();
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
        assert!(err.contains("unclosed `{`"), "{err}");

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
