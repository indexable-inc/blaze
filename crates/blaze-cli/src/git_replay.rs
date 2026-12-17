//! Whole-command replay for a verified clean Git worktree. The caller supplies the effective
//! command identity and a receipt covering all observed environment and filesystem inputs.

use core::sync::atomic::{AtomicU64, Ordering};
use std::alloc::Global;
use std::fs::{self, File, Metadata, OpenOptions};
use std::io::{self, Read, Write};
use std::path::{Component, Path, PathBuf};

use blaze_git::index::{IndexEntry, ParsedIndex, parse_index};
use blaze_git::refs::{
    HeadFile, lookup_packed_ref, parse_gitdir_file, parse_head, parse_loose_ref,
};
use blaze_git::{FileKind, FileStat, Oid};
use blaze_git_fetch::store::{ObjectDb, ObjectSource, StoreWhy};
use blaze_git_fetch::{Mode, TreeError, TreeLimits, TreeWhy, walk_with};
use blaze_own::planted::NoPlant;

use crate::store::env_secret::EnvSecret;

pub(crate) const REPLAY_ROOT: &str = "git-replay";
const MAGIC: &[u8; 6] = b"BGRP01";
const VERSION: u8 = 1;
const MAX_INDEX: u64 = 256 << 20;
const MAX_RECEIPT: u64 = 64 << 20;
const MAX_DEPENDENCIES: usize = 1 << 20;
const MAX_GIT_METADATA: u64 = 16 << 20;

static HITS: AtomicU64 = AtomicU64::new(0);
static MISSES: AtomicU64 = AtomicU64::new(0);
static BYPASSES: AtomicU64 = AtomicU64::new(0);

/// Receipts validated by the guard. Build callers still have to materialize the artifact.
pub fn replay_hits() -> u64 {
    HITS.load(Ordering::Relaxed)
}
pub fn replay_misses() -> u64 {
    MISSES.load(Ordering::Relaxed)
}
pub fn replay_bypasses() -> u64 {
    BYPASSES.load(Ordering::Relaxed)
}

/// Failures in optional replay must not change a completed command's result.
#[derive(Clone, Copy)]
enum Ignore {
    OpenBypass,
    CaptureEnvBypass,
    StoreReceipt,
    StoreBuild,
    Materialize,
    StagingCleanup,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::OpenBypass => {
                "git-replay-open-bypass: optional clean-tree replay skipped when command setup returns an error; normal execution will surface it"
            }
            Ignore::StoreReceipt => "git-replay-store-receipt: a failed receipt write leaves future commands to verify the tree again",
            Ignore::StoreBuild => "git-replay-store-build: the completed build does not depend on caching its output",
            Ignore::Materialize => "git-replay-materialize: normal execution supplies the artifact when replay cannot restore it",
            Ignore::StagingCleanup => "git-replay-staging-cleanup: deleting a private staging path cannot change the publication result",
            Ignore::CaptureEnvBypass => {
                "git-replay-env-bypass: optional clean-tree replay skipped when environment variable inspection fails; normal execution will surface it"
            }
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GitReplayPlant {
    None,
    SkipDirtyFileCheck,
    SkipEnvCheck,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReplayCommandKind {
    Check,
    Build,
}

#[derive(Clone, Copy)]
pub struct ReplayInputs<'a> {
    pub toolchain_id: [u8; 32],
    pub target: &'a str,
    pub command_kind: ReplayCommandKind,
    /// Effective flags, ambient configuration, and any path identity observable in the result.
    pub flags_digest: [u8; 32],
    pub packages_digest: [u8; 32],
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ReplayKey(pub [u8; 32]);

impl ReplayKey {
    pub fn new(head_oid: [u8; 20], index_digest: [u8; 32], inputs: ReplayInputs<'_>) -> Self {
        let command = match inputs.command_kind {
            ReplayCommandKind::Check => 0,
            ReplayCommandKind::Build => 1,
        };
        let mut hash = blaze_ids::Hasher::new("blaze-cli git replay key 1");
        hash.update(&head_oid)
            .update(&index_digest)
            .update(&inputs.toolchain_id)
            .part(inputs.target.as_bytes())
            .update(&[command])
            .update(&inputs.flags_digest)
            .update(&inputs.packages_digest);
        Self(hash.finish().0)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReplayReceipt {
    pub status_code: u8,
    /// Values are per-install keyed fingerprints. Obtain them through `ReplayFs::get_env`.
    pub tracked_env: Vec<(String, Option<String>)>,
    /// A complete list of observed file inputs outside the tracked worktree snapshot, as
    /// worktree-relative paths with their BLAKE3 digests. The driver bypasses unsupported paths.
    pub rerun_if_changed: Vec<(String, [u8; 32])>,
    pub check_output: Vec<u8>,
    pub artifact_cas_key: Option<[u8; 32]>,
    pub artifact_mode: u32,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BypassReason {
    NotGitRepository,
    InvalidIndex,
    UnmergedIndex,
    UnsupportedIndexEntry,
    StagedChanges,
    MissingTrackedFile,
    DirtyTrackedFile,
    UntrackedInput,
    EnvironmentChanged,
    RerunInputChanged,
    InvalidReceipt,
    UnstableCheckout,
    Io,
}

#[derive(Debug, Eq, PartialEq)]
#[must_use]
pub enum ReplayVerdict {
    Hit(ReplayKey, ReplayReceipt),
    Bypass(BypassReason),
    Miss(ReplayKey),
}

pub struct ReplayIndex {
    pub bytes: Vec<u8>,
    pub stat: FileStat,
}

pub trait ReplayFs: Sync {
    fn read_index(&self) -> Result<ReplayIndex, BypassReason>;
    fn read_head(&self) -> Result<Oid, BypassReason>;
    fn index_matches_head(
        &self,
        head: Oid,
        index: &ParsedIndex<'_, '_>,
    ) -> Result<bool, BypassReason>;
    fn stat_file(&self, path: &str) -> io::Result<FileStat>;
    fn read_file_bytes(&self, path: &str) -> io::Result<Vec<u8>>;
    /// Returns true if there is any relevant untracked input, including ignored source files.
    fn list_untracked_relevant(&self, index: &ParsedIndex<'_, '_>) -> io::Result<bool>;
    /// The observed directory versions, when the caller must prove a command did not span edits.
    fn listing_digest(&self, _index: &ParsedIndex<'_, '_>) -> io::Result<Option<[u8; 32]>> {
        Ok(None)
    }
    /// A per-install keyed fingerprint of the current value; absence and empty are distinct.
    fn get_env(&self, name: &str) -> io::Result<Option<String>>;
    fn load_receipt(&self, key: ReplayKey) -> io::Result<Option<ReplayReceipt>>;
    fn store_receipt(&self, key: ReplayKey, receipt: &ReplayReceipt) -> io::Result<()>;
    fn materialize_artifact(&self, key: [u8; 32], mode: u32, output: &Path) -> io::Result<()>;

    fn uncertain_files_match(&self, files: &[UncertainFile<'_>]) -> bool {
        uncertain_files_match(self, files)
    }

    fn index_unchanged(&self, initial: &ReplayIndex) -> Result<bool, BypassReason> {
        let current = self.read_index()?;
        Ok(current.stat == initial.stat && current.bytes == initial.bytes)
    }
}

pub struct UncertainFile<'a> {
    pub path: &'a str,
    pub stat: FileStat,
    pub oid: Oid,
}

/// Verifies a receipt against a stable checkout. The caller must capture all observable inputs
/// when producing the receipt, including arbitrary includes, external reads and build-script
/// observations. Only regular worktree-relative file dependencies can be replayed.
///
/// A build hit authorizes a materialization attempt. A failed attempt requires ordinary
/// execution so an absent or corrupt CAS artifact cannot be reported as a successful build.
pub fn verify_clean_tree_and_replay(
    fs: &impl ReplayFs,
    inputs: ReplayInputs<'_>,
    plant: GitReplayPlant,
) -> ReplayVerdict {
    match verify(fs, inputs, plant) {
        Ok(verdict @ ReplayVerdict::Hit(..)) => {
            HITS.fetch_add(1, Ordering::Relaxed);
            verdict
        }
        Ok(verdict @ ReplayVerdict::Miss(_)) => {
            MISSES.fetch_add(1, Ordering::Relaxed);
            verdict
        }
        Ok(ReplayVerdict::Bypass(reason)) | Err(reason) => {
            BYPASSES.fetch_add(1, Ordering::Relaxed);
            ReplayVerdict::Bypass(reason)
        }
    }
}

fn verify(
    fs: &impl ReplayFs,
    inputs: ReplayInputs<'_>,
    plant: GitReplayPlant,
) -> Result<ReplayVerdict, BypassReason> {
    use BypassReason::{
        DirtyTrackedFile, EnvironmentChanged, InvalidIndex, InvalidReceipt, Io, MissingTrackedFile,
        RerunInputChanged, StagedChanges, UnmergedIndex, UnstableCheckout, UnsupportedIndexEntry,
        UntrackedInput,
    };

    let raw = fs.read_index()?;
    let checksum_at = raw.bytes.len().checked_sub(20).ok_or(InvalidIndex)?;
    let (body, checksum) = raw.bytes.split_at(checksum_at);
    if blaze_sha1::digest(body).as_slice() != checksum {
        return Err(InvalidIndex);
    }
    let alloc = blaze_own::Erased::new(Global);
    let index = parse_index(&raw.bytes, blaze_git::Limits::SHIPPED, alloc.handle(), NoPlant)
        .map_err(|_| InvalidIndex)?;
    if index.conflicted_count != 0 || !index.conflicts.is_empty() {
        return Err(UnmergedIndex);
    }
    let mut previous = None;
    let mut uncertain = Vec::new();
    let mut observed = Vec::new();
    let listing_digest = fs.listing_digest(&index).map_err(|_| Io)?;
    let mut snapshot = blaze_ids::Hasher::new("blaze-cli git replay worktree versions 1");
    for entry in index.entries.iter() {
        if entry.stage != 0 {
            return Err(UnmergedIndex);
        }
        if entry.assume_valid
            || entry.skip_worktree
            || entry.intent_to_add
            || !matches!(entry.mode, 0o100644 | 0o100755)
        {
            return Err(UnsupportedIndexEntry);
        }
        let path =
            index.path_str(entry).filter(|path| safe_path(path)).ok_or(UnsupportedIndexEntry)?;
        if previous.map_or(false, |last: &str| last >= path) {
            return Err(InvalidIndex);
        }
        previous = Some(path);
        if plant == GitReplayPlant::SkipDirtyFileCheck {
            continue;
        }
        let stat = fs.stat_file(path).map_err(|_| Io)?;
        if stat.kind == FileKind::Gone {
            return Err(MissingTrackedFile);
        }
        if stat.kind != FileKind::File
            || (stat.mode & 0o100 != 0) != entry.is_executable()
            || stat.size != u64::from(entry.size)
        {
            return Err(DirtyTrackedFile);
        }
        if stat_uncertain(stat, entry, raw.stat) {
            uncertain.push(UncertainFile { path, stat, oid: entry.oid });
        }
        observed.push((path, stat));
        if listing_digest.is_some() {
            hash_stat(&mut snapshot, stat);
        }
    }
    if fs.list_untracked_relevant(&index).map_err(|_| Io)? {
        return Err(UntrackedInput);
    }
    if !fs.uncertain_files_match(&uncertain) {
        return Err(DirtyTrackedFile);
    }
    let head = fs.read_head()?;
    if !fs.index_matches_head(head, &index)? {
        return Err(StagedChanges);
    }
    let index_digest = match listing_digest {
        Some(listing) => snapshot.part(&raw.bytes).update(&listing).finish().0,
        None => blaze_blake3::hash(&raw.bytes),
    };
    let key = ReplayKey::new(head.0, index_digest, inputs);
    let receipt = fs.load_receipt(key).map_err(|_| InvalidReceipt)?;
    if let Some(receipt) = &receipt {
        if !receipt_fits(inputs.command_kind, receipt) {
            return Err(InvalidReceipt);
        }
        if plant != GitReplayPlant::SkipEnvCheck {
            for (name, expected) in &receipt.tracked_env {
                if fs.get_env(name).map_err(|_| EnvironmentChanged)? != *expected {
                    return Err(EnvironmentChanged);
                }
            }
        }
        for (path, expected) in &receipt.rerun_if_changed {
            let bytes = fs.read_file_bytes(path).map_err(|_| RerunInputChanged)?;
            if blaze_blake3::hash(&bytes) != *expected {
                return Err(RerunInputChanged);
            }
        }
    }
    if !fs.index_unchanged(&raw)?
        || fs.read_head()? != head
        || fs.listing_digest(&index).map_err(|_| Io)? != listing_digest
    {
        return Err(UnstableCheckout);
    }
    // The dirty-file check preceded the tree walk and receipt reads. Recheck even the
    // initially clean entries, whose contents were proved from their Git stat stamps.
    for (path, initial) in observed {
        if fs.stat_file(path).map_err(|_| Io)? != initial {
            return Err(UnstableCheckout);
        }
    }
    Ok(match receipt {
        Some(receipt) => ReplayVerdict::Hit(key, receipt),
        None => ReplayVerdict::Miss(key),
    })
}

fn hash_stat(hash: &mut blaze_ids::Hasher, stat: FileStat) {
    hash.update(&stat.ino.to_le_bytes())
        .update(&stat.dev.to_le_bytes())
        .update(&stat.size.to_le_bytes())
        .update(&stat.mtime_sec.to_le_bytes())
        .update(&stat.mtime_nsec.to_le_bytes())
        .update(&stat.ctime_sec.to_le_bytes())
        .update(&stat.ctime_nsec.to_le_bytes())
        .update(&stat.mode.to_le_bytes());
}

fn stat_uncertain(stat: FileStat, entry: &IndexEntry, index: FileStat) -> bool {
    let mtime = (stat.mtime_sec, stat.mtime_nsec);
    let ctime = (stat.ctime_sec, stat.ctime_nsec);
    let written = (index.mtime_sec, index.mtime_nsec);
    mtime >= written
        || ctime >= written
        || mtime != (i64::from(entry.mtime_sec), entry.mtime_nsec)
        || ctime != (i64::from(entry.ctime_sec), entry.ctime_nsec)
        || stat.ino == 0
        // Git's index stores only the low 32 bits of the filesystem identifiers.
        || (stat.ino & u64::from(u32::MAX)) != u64::from(entry.ino)
        || (stat.dev & u64::from(u32::MAX)) != u64::from(entry.dev)
}

fn uncertain_files_match(fs: &(impl ReplayFs + ?Sized), files: &[UncertainFile<'_>]) -> bool {
    files.iter().all(|file| {
        let Ok(bytes) = fs.read_file_bytes(file.path) else {
            return false;
        };
        blob_oid(&bytes) == file.oid && fs.stat_file(file.path).is_ok_and(|stat| stat == file.stat)
    })
}

fn blob_oid(bytes: &[u8]) -> Oid {
    let mut sha = blaze_sha1::Sha1::new();
    sha.update(format!("blob {}\0", bytes.len()).as_bytes()).update(bytes);
    Oid(sha.finish())
}

fn safe_path(path: &str) -> bool {
    !path.contains(['\\', ':', '\0'])
        && path.split('/').all(|part| {
            !part.is_empty() && part != "." && part != ".." && !part.eq_ignore_ascii_case(".git")
        })
}

fn receipt_fits(command: ReplayCommandKind, receipt: &ReplayReceipt) -> bool {
    match command {
        ReplayCommandKind::Check => {
            receipt.artifact_cas_key.is_none() && receipt.artifact_mode == 0
        }
        ReplayCommandKind::Build if receipt.status_code == 0 => receipt.artifact_cas_key.is_some(),
        ReplayCommandKind::Build => {
            receipt.artifact_cas_key.is_none() && receipt.artifact_mode == 0
        }
    }
}

fn hex_digest(digest: [u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for byte in digest {
        out.push(char::from(HEX[usize::from(byte >> 4)]));
        out.push(char::from(HEX[usize::from(byte & 15)]));
    }
    out
}

fn encode_receipt(key: ReplayKey, receipt: &ReplayReceipt) -> io::Result<Vec<u8>> {
    if receipt.artifact_mode & !0o777 != 0 || !valid_dependencies(receipt) {
        return Err(invalid("invalid replay receipt dependencies or mode"));
    }
    let mut bytes = Vec::new();
    bytes.extend_from_slice(MAGIC);
    bytes.push(VERSION);
    bytes.extend_from_slice(&key.0);
    bytes.push(receipt.status_code);
    bytes.extend_from_slice(&receipt.artifact_mode.to_le_bytes());
    match receipt.artifact_cas_key {
        Some(key) => {
            bytes.push(1);
            bytes.extend_from_slice(&key);
        }
        None => bytes.push(0),
    }
    push_len(&mut bytes, receipt.tracked_env.len())?;
    for (name, value) in &receipt.tracked_env {
        push_bytes(&mut bytes, name.as_bytes())?;
        match value {
            Some(value) => {
                bytes.push(1);
                push_bytes(&mut bytes, value.as_bytes())?;
            }
            None => bytes.push(0),
        }
    }
    push_len(&mut bytes, receipt.rerun_if_changed.len())?;
    for (path, digest) in &receipt.rerun_if_changed {
        push_bytes(&mut bytes, path.as_bytes())?;
        bytes.extend_from_slice(digest);
    }
    push_bytes(&mut bytes, &receipt.check_output)?;
    let checksum = blaze_blake3::hash(&bytes);
    bytes.extend_from_slice(&checksum);
    if bstd::int::Cast::<usize, u64>::widen(bytes.len()) > MAX_RECEIPT {
        return Err(invalid("replay receipt exceeds its byte limit"));
    }
    Ok(bytes)
}

fn valid_dependencies(receipt: &ReplayReceipt) -> bool {
    receipt.tracked_env.len() <= MAX_DEPENDENCIES
        && receipt.rerun_if_changed.len() <= MAX_DEPENDENCIES
        && receipt.tracked_env.iter().all(|(name, value)| {
            !name.is_empty()
                && !name.contains(['=', '\0'])
                && value.as_ref().map_or(true, |value| {
                    value.len() == 64 && value.bytes().all(|byte| byte.is_ascii_hexdigit())
                })
        })
        && receipt.rerun_if_changed.iter().all(|(path, _)| safe_path(path))
}

fn push_len(out: &mut Vec<u8>, len: usize) -> io::Result<()> {
    let len = u32::try_from(len).map_err(|_| invalid("replay receipt field is too long"))?;
    out.extend_from_slice(&len.to_le_bytes());
    Ok(())
}

fn push_bytes(out: &mut Vec<u8>, bytes: &[u8]) -> io::Result<()> {
    push_len(out, bytes.len())?;
    out.extend_from_slice(bytes);
    Ok(())
}

fn decode_receipt(key: ReplayKey, bytes: &[u8]) -> io::Result<ReplayReceipt> {
    try_decode_receipt(key, bytes).ok_or_else(|| invalid("invalid replay receipt"))
}

fn try_decode_receipt(key: ReplayKey, bytes: &[u8]) -> Option<ReplayReceipt> {
    let (body, checksum) = bytes.split_at(bytes.len().checked_sub(32)?);
    if blaze_blake3::hash(body).as_slice() != checksum {
        return None;
    }
    let mut input = ReceiptReader(body.strip_prefix(MAGIC)?);
    if input.byte()? != VERSION || input.take(32)? != key.0 {
        return None;
    }
    let status_code = input.byte()?;
    let artifact_mode = u32::from_le_bytes(input.array()?);
    if artifact_mode & !0o777 != 0 {
        return None;
    }
    let artifact_cas_key = match input.byte()? {
        0 => None,
        1 => Some(input.array()?),
        _ => return None,
    };
    let mut tracked_env = Vec::new();
    for _ in 0..input.count()? {
        let name = input.string()?;
        let value = match input.byte()? {
            0 => None,
            1 => Some(input.string()?),
            _ => return None,
        };
        tracked_env.push((name, value));
    }
    let mut rerun_if_changed = Vec::new();
    for _ in 0..input.count()? {
        let path = input.string()?;
        rerun_if_changed.push((path, input.array()?));
    }
    let check_output = input.bytes()?.to_vec();
    let receipt = ReplayReceipt {
        status_code,
        tracked_env,
        rerun_if_changed,
        check_output,
        artifact_cas_key,
        artifact_mode,
    };
    (input.0.is_empty() && valid_dependencies(&receipt)).then_some(receipt)
}

struct ReceiptReader<'a>(&'a [u8]);

impl<'a> ReceiptReader<'a> {
    fn take(&mut self, len: usize) -> Option<&'a [u8]> {
        let (part, rest) = (self.0.get(..len)?, self.0.get(len..)?);
        self.0 = rest;
        Some(part)
    }

    fn array<const N: usize>(&mut self) -> Option<[u8; N]> {
        let part = match self.0.get(..N)?.try_into() {
            Ok(part) => part,
            Err(_) => return None,
        };
        self.0 = self.0.get(N..)?;
        Some(part)
    }

    fn byte(&mut self) -> Option<u8> {
        self.take(1)?.first().copied()
    }
    fn len(&mut self) -> Option<usize> {
        Some(bstd::int::idx(u32::from_le_bytes(self.array()?)))
    }
    fn count(&mut self) -> Option<usize> {
        let count = self.len()?;
        (count <= MAX_DEPENDENCIES).then_some(count)
    }
    fn bytes(&mut self) -> Option<&'a [u8]> {
        let len = self.len()?;
        self.take(len)
    }
    fn string(&mut self) -> Option<String> {
        Some(core::str::from_utf8(self.bytes()?).ok()?.to_owned())
    }
}

fn invalid(message: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}

pub struct OsGitReplay {
    worktree: PathBuf,
    store_root: PathBuf,
    git_dir: PathBuf,
    common_dir: PathBuf,
    workers: usize,
    env_secret: EnvSecret,
    command_env: Vec<(String, Option<String>)>,
    require_closed_inputs: bool,
}

impl OsGitReplay {
    pub fn new(
        worktree: PathBuf,
        store_root: PathBuf,
        workers: usize,
        env_secret: EnvSecret,
    ) -> Result<Self, BypassReason> {
        let (git_dir, common_dir) = git_dirs(&worktree)?;
        Ok(Self {
            worktree,
            store_root,
            git_dir,
            common_dir,
            workers: workers.max(1),
            env_secret,
            command_env: Vec::new(),
            require_closed_inputs: false,
        })
    }

    fn receipt_path(&self, key: ReplayKey) -> PathBuf {
        shard(self.store_root.join(REPLAY_ROOT), key.0, "bgrp")
    }

    fn artifact_path(&self, key: [u8; 32]) -> PathBuf {
        shard(self.store_root.join(REPLAY_ROOT).join("artifacts"), key, "bin")
    }

    pub fn store_artifact(&self, bytes: &[u8]) -> io::Result<[u8; 32]> {
        let key = blaze_blake3::hash(bytes);
        atomic_write(&self.artifact_path(key), bytes)?;
        Ok(key)
    }

    fn closed_inputs(&self, index: &ParsedIndex<'_, '_>) -> io::Result<bool> {
        // The whole-check entry point has no complete trace for scripts, proc macros, path
        // dependencies, custom roots or source includes. Admit single-package manifests with
        // ordinary Rust module discovery, and leave the rest to the engine's leaf sweep.
        if index.find_entry(b"Cargo.toml").is_none() {
            return Ok(false);
        }
        for entry in index.entries.iter() {
            let Some(path) = index.path_str(entry) else { return Ok(false) };
            if path == "Cargo.toml" {
                let bytes = self.read_file_bytes(path)?;
                if blob_oid(&bytes) != entry.oid {
                    return Ok(false);
                }
                let Ok(manifest) = core::str::from_utf8(&bytes) else { return Ok(false) };
                let closed = blaze_toml::Document::with_parsed(
                    manifest,
                    blaze_toml::Limits::CARGO,
                    Global,
                    |doc| {
                        let root = doc.root();
                        root.children().all(|item| matches!(item.key(), "package" | "dependencies"))
                            && root
                                .get("dependencies")
                                .map_or(true, |deps| deps.is_table() && deps.is_empty())
                            && root.get("package").map_or(false, |package| {
                                package.is_table()
                                    && package.children().all(|item| match item.key() {
                                        "name" | "version" | "edition" => item.as_str().is_some(),
                                        "build" => item.as_bool() == Some(false),
                                        _ => false,
                                    })
                            })
                    },
                )
                .unwrap_or(false);
                if !closed {
                    return Ok(false);
                }
            } else if path.rsplit('/').next().map_or(false, |name| {
                name.eq_ignore_ascii_case("Cargo.toml")
                    || name.eq_ignore_ascii_case("build.rs")
                    || name.eq_ignore_ascii_case("blaze.lock")
            }) || path.split('/').any(|part| part.eq_ignore_ascii_case(".cargo"))
            {
                return Ok(false);
            } else if Path::new(path).extension().map_or(false, |ext| ext.eq_ignore_ascii_case("rs"))
            {
                let bytes = self.read_file_bytes(path)?;
                if blob_oid(&bytes) != entry.oid {
                    return Ok(false);
                }
                // Attributes can select files outside the checkout, and macros can read arbitrary
                // paths or environment. The two fixed crate attributes require neither.
                let body = bytes.strip_prefix(b"#![no_std]\n").unwrap_or(&bytes);
                let body = body.strip_prefix(b"#![no_main]\n").unwrap_or(body);
                if body.iter().any(|&byte| matches!(byte, b'#' | b'!')) {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    fn checked_input_path(&self, relative: &str) -> io::Result<PathBuf> {
        if !safe_path(relative) {
            return Err(invalid("invalid replay input path"));
        }
        let mut path = self.worktree.clone();
        let mut parts = Path::new(relative).components().peekable();
        while let Some(Component::Normal(part)) = parts.next() {
            path.push(part);
            if parts.peek().is_some() && !fs::symlink_metadata(&path)?.is_dir() {
                return Err(invalid("replay input traverses a non-directory"));
            }
        }
        Ok(path)
    }

    fn resolve_head(&self) -> io::Result<Oid> {
        let head = read_limited(&self.git_dir.join("HEAD"), MAX_GIT_METADATA)?;
        let mut name = match parse_head(&head).map_err(|_| invalid("invalid Git HEAD"))? {
            HeadFile::Detached(oid) => return Ok(oid),
            HeadFile::Symbolic(name) => name.to_owned(),
        };
        for _ in 0..8 {
            if !name.starts_with("refs/") || !safe_path(&name) {
                return Err(invalid("invalid Git ref path"));
            }
            let loose = match read_optional(&self.git_dir.join(&name), MAX_GIT_METADATA)? {
                None if self.common_dir != self.git_dir => {
                    read_optional(&self.common_dir.join(&name), MAX_GIT_METADATA)?
                }
                other => other,
            };
            if let Some(loose) = loose {
                match parse_loose_ref(&loose).map_err(|_| invalid("invalid loose Git ref"))? {
                    HeadFile::Detached(oid) => return Ok(oid),
                    HeadFile::Symbolic(target) => name = target.to_owned(),
                }
            } else {
                let packed = read_limited(&self.common_dir.join("packed-refs"), MAX_GIT_METADATA)?;
                return lookup_packed_ref(&packed, &name)
                    .ok_or_else(|| invalid("Git ref is unresolved"));
            }
        }
        Err(invalid("too many symbolic Git refs"))
    }
}

fn git_dirs(worktree: &Path) -> Result<(PathBuf, PathBuf), BypassReason> {
    let control = worktree.join(".git");
    let metadata = fs::symlink_metadata(&control).map_err(|error| {
        if error.kind() == io::ErrorKind::NotFound {
            BypassReason::NotGitRepository
        } else {
            BypassReason::Io
        }
    })?;
    let git_dir = if metadata.is_dir() {
        control
    } else if metadata.is_file() {
        let pointer = read_limited(&control, MAX_GIT_METADATA).map_err(|_| BypassReason::Io)?;
        worktree.join(parse_gitdir_file(&pointer).map_err(|_| BypassReason::NotGitRepository)?)
    } else {
        return Err(BypassReason::NotGitRepository);
    };
    let common_dir = match read_optional(&git_dir.join("commondir"), MAX_GIT_METADATA)
        .map_err(|_| BypassReason::Io)?
    {
        Some(bytes) => {
            let path = core::str::from_utf8(&bytes)
                .map_err(|_| BypassReason::Io)?
                .trim_end_matches(['\r', '\n']);
            if path.is_empty() || path.contains('\0') {
                return Err(BypassReason::Io);
            }
            git_dir.join(path)
        }
        None => git_dir.clone(),
    };
    Ok((git_dir, common_dir))
}

/// One command's authenticated environment snapshot and argument identity.
pub(crate) struct CommandReplay {
    fs: OsGitReplay,
    toolchain_id: [u8; 32],
    target: crate::graph::TargetTriple,
    command: ReplayCommandKind,
    flags_digest: [u8; 32],
    packages_digest: [u8; 32],
}

impl CommandReplay {
    #[expect(clippy::too_many_arguments, reason = "explicit command capabilities and identity")]
    pub(crate) fn open(
        cx: &bstd::Cx,
        args: &bstd::args::Args,
        fs: &bstd::fs::Fs,
        env: Option<&bstd::env::Env>,
        host: &bstd::host::Host,
        rng: &mut bstd::rng::Rng,
        flags: &crate::Flags<'_>,
        command: ReplayCommandKind,
    ) -> Option<Self> {
        if cx.is_simulated()
            || flags.origin.is_some()
            || flags.origin_key.is_some()
            || flags.stats
            || flags.status_every.is_some()
            || flags.fix.is_some()
            || flags.verify
            || flags.verbose
            || flags.each
            || !flags.grants_specs.is_empty()
            || flags.names_oracle.on()
            || flags.driver.is_some()
            || flags.multi_target_count() > 1
            || flags.live
            || flags.open == blaze_run::viewer::OpenExplore::Open
            || flags.emit_stream_bundle.is_some()
            || flags.dir.map_or(false, |path| {
                blaze_fetch::remote_spec::is_any_remote_spec(path)
                    || crate::single_file::is_script_arg(path)
            })
        {
            return None;
        }
        match crate::store::remote_cas_client::resolve_remote_cache_url(flags.remote_cache, env) {
            Ok(None) => {}
            Ok(Some(_)) => return None,
            Err(err) => {
                bstd::error::ignored(err, Ignore::OpenBypass);
                return None;
            }
        }
        let frame = cx.frame();
        let checkout = match crate::checkout::checkout(flags.dir, frame) {
            Ok(value) => value,
            Err(error) => {
                bstd::error::ignored(error, Ignore::OpenBypass);
                return None;
            }
        };
        let located = match crate::run_package::locate_with_manifest(
            cx,
            fs,
            &checkout,
            flags.manifest_path,
            frame,
        ) {
            Ok(located) => located,
            Err(err) => {
                bstd::error::ignored(err, Ignore::OpenBypass);
                return None;
            }
        };
        if located.source_tree.is_some()
            || command == ReplayCommandKind::Check
                && (located.manifest.map_or(false, |path| path != "Cargo.toml")
                    || !located.member.is_empty())
        {
            return None;
        }
        let manifest_path = located.manifest.unwrap_or("Cargo.toml");
        let inspect = || -> io::Result<_> {
            let worktree = std::env::current_dir()?.join(located.at).canonicalize()?;
            let manifest = fs::symlink_metadata(worktree.join(manifest_path))?;
            Ok((worktree, metadata_stat(&manifest)?))
        };
        let (worktree, manifest_stat) = match inspect() {
            Ok(value) => value,
            Err(error) => {
                bstd::error::ignored(error, Ignore::OpenBypass);
                return None;
            }
        };
        let manifest = match bstd::path::Path::new(manifest_path) {
            Ok(value) => value,
            Err(error) => {
                bstd::error::ignored(error, Ignore::OpenBypass);
                return None;
            }
        };
        let snapshot = match located.root.stat(cx, &manifest) {
            Ok(value) => value,
            Err(error) => {
                bstd::error::ignored(error, Ignore::OpenBypass);
                return None;
            }
        }?;
        if manifest_stat.ino == 0
            || manifest_stat.ino != snapshot.stamp.ino
            || manifest_stat.dev != snapshot.stamp.dev
        {
            return None;
        }
        let home = match crate::store::HomeRoot::from_env(env) {
            Ok(Some(home)) => home,
            Ok(None) => return None,
            Err(err) => {
                bstd::error::ignored(err, Ignore::OpenBypass);
                return None;
            }
        };
        let store = match crate::store::Home::of(cx, fs, Some(home)) {
            Ok(store) => store,
            Err(err) => {
                bstd::error::ignored(err, Ignore::OpenBypass);
                return None;
            }
        };
        let secret = match store.load_env_secret(cx, rng, frame) {
            Ok(secret) => secret,
            Err(err) => {
                bstd::error::ignored(err, Ignore::OpenBypass);
                return None;
            }
        };
        let store_path = home.format_subpath(blaze_paths::home::names::STORE, frame);
        // Check can replay before opening the engine and its worker lease.
        let mut replay_fs = match OsGitReplay::new(worktree, PathBuf::from(store_path.as_str()), 1, secret) {
            Ok(value) => value,
            Err(error) => {
                bstd::error::ignored(error, Ignore::OpenBypass);
                return None;
            }
        };
        replay_fs.require_closed_inputs = command == ReplayCommandKind::Check;
        replay_fs.capture_env(env)?;

        let mut flags_hash =
            blaze_ids::Hasher::new_keyed(secret.as_bytes(), "blaze-cli git replay command 1");
        flags_hash.part(replay_fs.worktree.as_os_str().as_encoded_bytes());
        flags_hash.update(&(bstd::int::Cast::<usize, u64>::widen(args.len())).to_le_bytes());
        for arg in args.each() {
            flags_hash.part(arg.as_bytes());
        }
        for (name, value) in &replay_fs.command_env {
            flags_hash.part(name.as_bytes()).opt_part(value.as_deref().map(str::as_bytes));
        }
        let mut packages_hash = blaze_ids::Hasher::new("blaze-cli git replay packages 1");
        packages_hash.opt_part(flags.select.package).opt_part(flags.select.bin);
        for package in &flags.packages {
            packages_hash.part(package.as_bytes());
        }
        let mut toolchain = blaze_ids::Hasher::new("blaze-cli git replay toolchain 1");
        let build = match host.build_id() {
            Ok(value) => value,
            Err(error) => {
                bstd::error::ignored(error, Ignore::OpenBypass);
                return None;
            }
        };
        toolchain.part(build.as_bytes()).update(&blaze_toolchain::PINNED.0);
        let target = match flags.target_triple() {
            Ok(target) => target,
            Err(err) => {
                bstd::error::ignored(err, Ignore::OpenBypass);
                return None;
            }
        };
        Some(Self {
            fs: replay_fs,
            toolchain_id: toolchain.finish().0,
            target,
            command,
            flags_digest: flags_hash.finish().0,
            packages_digest: packages_hash.finish().0,
        })
    }

    pub(crate) fn probe(&self, frozen_inputs: &[u8]) -> ReplayVerdict {
        verify_clean_tree_and_replay(&self.fs, self.inputs(frozen_inputs), GitReplayPlant::None)
    }

    pub(crate) fn with_workers(mut self, workers: core::num::NonZeroU32) -> Self {
        self.fs.workers = bstd::int::idx(workers.get());
        self
    }

    fn inputs(&self, frozen_inputs: &[u8]) -> ReplayInputs<'_> {
        let mut flags = blaze_ids::Hasher::new("blaze-cli git replay frozen inputs 1");
        flags.update(&self.flags_digest).part(frozen_inputs);
        ReplayInputs {
            toolchain_id: self.toolchain_id,
            target: self.target.as_str(),
            command_kind: self.command,
            flags_digest: flags.finish().0,
            packages_digest: self.packages_digest,
        }
    }

    pub(crate) fn receipt(&self) -> io::Result<ReplayReceipt> {
        let mut manifest_inputs = Vec::new();
        for path in ["Cargo.toml", "Cargo.lock"] {
            if self.fs.stat_file(path)?.kind != FileKind::Gone {
                let bytes = self.fs.read_file_bytes(path)?;
                manifest_inputs.push((path.to_owned(), blaze_blake3::hash(&bytes)));
            }
        }
        Ok(ReplayReceipt {
            status_code: bstd::entry::Status::OK.0,
            tracked_env: self.fs.command_env.clone(),
            rerun_if_changed: manifest_inputs,
            check_output: Vec::new(),
            artifact_cas_key: None,
            artifact_mode: 0,
        })
    }

    pub(crate) fn store(&self, key: ReplayKey, receipt: &ReplayReceipt, frozen_inputs: &[u8]) {
        let current = verify(&self.fs, self.inputs(frozen_inputs), GitReplayPlant::None);
        let may_publish = match current {
            Ok(ReplayVerdict::Miss(current)) => current == key,
            Ok(ReplayVerdict::Hit(current, _)) => {
                self.command == ReplayCommandKind::Build && current == key
            }
            Ok(ReplayVerdict::Bypass(_)) | Err(_) => false,
        };
        if may_publish {
            if let Err(error) = self.fs.store_receipt(key, receipt) {
                bstd::error::ignored(error, Ignore::StoreReceipt);
            }
        }
    }

    pub(crate) fn materialize(&self, receipt: &ReplayReceipt, output: &Path) -> bool {
        receipt.status_code == bstd::entry::Status::OK.0
            && receipt.artifact_cas_key.map_or(false, |key| {
                match self.fs.materialize_artifact(key, receipt.artifact_mode, output) {
                    Ok(()) => true,
                    Err(error) => {
                        bstd::error::ignored(error, Ignore::Materialize);
                        false
                    }
                }
            })
    }

    pub(crate) fn store_build(&self, key: ReplayKey, output: &Path, frozen_inputs: &[u8]) {
        let prepare = || -> io::Result<Option<ReplayReceipt>> {
            let metadata = fs::symlink_metadata(output)?;
            if !metadata.is_file() {
                return Ok(None);
            }
            let stat = metadata_stat(&metadata)?;
            let bytes = read_limited(output, MAX_INDEX)?;
            if metadata_stat(&fs::symlink_metadata(output)?)? != stat {
                return Ok(None);
            }
            let artifact = self.fs.store_artifact(&bytes)?;
            let mut receipt = self.receipt()?;
            receipt.artifact_cas_key = Some(artifact);
            receipt.artifact_mode = stat.mode & 0o777;
            Ok(Some(receipt))
        };
        match prepare() {
            Ok(Some(receipt)) => self.store(key, &receipt, frozen_inputs),
            Ok(None) => {}
            Err(error) => bstd::error::ignored(error, Ignore::StoreBuild),
        }
    }
}

impl OsGitReplay {
    fn capture_env(&mut self, env: Option<&bstd::env::Env>) -> Option<()> {
        const REQUIRED: &[&str] = &[
            "RUSTFLAGS",
            "RUSTC",
            "CC",
            "CXX",
            "CFLAGS",
            "CXXFLAGS",
            "SDKROOT",
            "MACOSX_DEPLOYMENT_TARGET",
            "PKG_CONFIG_PATH",
            "PKG_CONFIG_SYSROOT_DIR",
            "OUT_DIR",
            "TARGET",
            "HOST",
            "PROFILE",
            "OPT_LEVEL",
            "DEBUG",
            "CI",
        ];
        let digest = |value| {
            hex_digest(self.env_secret.hash_env_opt("blaze-cli git replay env 1", Some(value)))
        };
        for name in REQUIRED {
            let raw = match crate::env_var(env, name) {
                Ok(value) => value,
                Err(err) => {
                    bstd::error::ignored(err, Ignore::CaptureEnvBypass);
                    return None;
                }
            };
            let value = raw.map(|value| digest(value.as_bytes()));
            self.command_env.push(((*name).to_owned(), value));
        }
        if let Some(env) = env {
            for (name, value) in env.each_os() {
                let name = match name.to_str() {
                    Ok(value) => value,
                    Err(error) => {
                        bstd::error::ignored(error, Ignore::CaptureEnvBypass);
                        return None;
                    }
                };
                if !REQUIRED.contains(&name) {
                    let value = if name.starts_with("BLAZE_") || name.starts_with("CARGO_") {
                        let raw = match crate::env_var(Some(env), name) {
                            Ok(value) => value,
                            Err(err) => {
                                bstd::error::ignored(err, Ignore::CaptureEnvBypass);
                                return None;
                            }
                        };
                        raw.map(|value| digest(value.as_bytes()))
                    } else {
                        Some(digest(value.as_bytes()))
                    };
                    self.command_env.push((name.to_owned(), value));
                }
            }
        }
        self.command_env.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        Some(())
    }
}

impl ReplayFs for OsGitReplay {
    fn read_index(&self) -> Result<ReplayIndex, BypassReason> {
        let path = self.git_dir.join("index");
        let before = fs::symlink_metadata(&path).map_err(|_| BypassReason::InvalidIndex)?;
        let bytes = read_limited(&path, MAX_INDEX).map_err(|_| BypassReason::InvalidIndex)?;
        let after = fs::symlink_metadata(&path).map_err(|_| BypassReason::InvalidIndex)?;
        let stat = metadata_stat(&after).map_err(|_| BypassReason::Io)?;
        if metadata_stat(&before).map_err(|_| BypassReason::Io)? != stat {
            return Err(BypassReason::UnstableCheckout);
        }
        Ok(ReplayIndex { bytes, stat })
    }

    fn read_head(&self) -> Result<Oid, BypassReason> {
        self.resolve_head().map_err(|_| BypassReason::NotGitRepository)
    }

    fn index_matches_head(
        &self,
        head: Oid,
        index: &ParsedIndex<'_, '_>,
    ) -> Result<bool, BypassReason> {
        let mut object_source =
            GitObjectReader { root: self.common_dir.join("objects"), packs: Vec::new() };
        let pack_indexes = object_source.find_packs().map_err(|_| BypassReason::Io)?;
        let views: Vec<_> =
            pack_indexes.iter().map(|(bytes, len)| (bytes.as_slice(), *len)).collect();
        let mut db = ObjectDb::new(&views, blaze_git_fetch::PackLimits::SHIPPED, Global)
            .map_err(|_| BypassReason::Io)?;
        let mut count = 0;
        let mut matching = true;
        let walked = walk_with(
            head,
            TreeLimits::SHIPPED,
            Global,
            |oid, want, path, body| {
                let got = db.read_object(&oid, &mut object_source, body).map_err(|(_, why)| {
                    TreeError::new_for_store(
                        path,
                        match why {
                            StoreWhy::Entry(why) => TreeWhy::Read(why),
                            StoreWhy::IdxShort | StoreWhy::IdxMagic | StoreWhy::IdxVersion { .. }
                            | StoreWhy::IdxFanout { .. } | StoreWhy::IdxOver { .. } | StoreWhy::IdxOffset { .. }
                            | StoreWhy::LooseHeader | StoreWhy::Loose(_) | StoreWhy::Id { .. } => TreeWhy::Missing { oid },
                        },
                    )
                })?;
                match got {
                    Some(kind) if kind == want => Ok(()),
                    Some(_) => Err(TreeError::new_for_store(path, TreeWhy::NotKind { oid, want })),
                    None => Err(TreeError::new_for_store(path, TreeWhy::Missing { oid })),
                }
            },
            |path, mode, oid| {
                count += 1;
                let expected_mode = match mode {
                    Mode::File => 0o100644,
                    Mode::Exec => 0o100755,
                    Mode::Symlink | Mode::Submodule => 0,
                };
                let entry = index.find_entry(path.as_bytes()).and_then(|at| index.entries.get(at));
                if !entry.map_or(false, |entry| entry.oid == oid && entry.mode == expected_mode) {
                    matching = false;
                    return Err(TreeError::new_for_store(path.as_bytes(), TreeWhy::Entry));
                }
                Ok(())
            },
        );
        if !matching {
            return Ok(false);
        }
        walked.map_err(|_| BypassReason::Io)?;
        Ok(count == index.entries.len())
    }

    fn stat_file(&self, path: &str) -> io::Result<FileStat> {
        // The untracked walk also checks every ancestor is a real directory. Keeping this stat
        // to one lstat makes the certain-file path independent of directory depth.
        if !safe_path(path) {
            return Err(invalid("invalid replay input path"));
        }
        match fs::symlink_metadata(self.worktree.join(path)) {
            Ok(metadata) => metadata_stat(&metadata),
            Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(FileStat::GONE),
            Err(error) => Err(error),
        }
    }

    fn read_file_bytes(&self, path: &str) -> io::Result<Vec<u8>> {
        let full = self.checked_input_path(path)?;
        let initial = self.stat_file(path)?;
        let bytes = read_limited(&full, MAX_INDEX)?;
        if self.stat_file(path)? != initial {
            return Err(invalid("replay input changed while reading"));
        }
        Ok(bytes)
    }

    fn list_untracked_relevant(&self, index: &ParsedIndex<'_, '_>) -> io::Result<bool> {
        if self.require_closed_inputs && !self.closed_inputs(index)? {
            return Ok(true);
        }
        let limits = blaze_git::Limits::SHIPPED;
        let mut dirs = vec![(self.worktree.clone(), String::new(), 0)];
        let mut seen = 0u32;
        while let Some((dir, relative, depth)) = dirs.pop() {
            for entry in fs::read_dir(dir)? {
                seen += 1;
                if seen > limits.most_worktree_entries {
                    return Err(invalid("replay worktree traversal limit exceeded"));
                }
                let entry = entry?;
                let name = entry.file_name();
                let name = name.to_str().ok_or_else(|| invalid("non-UTF-8 worktree path"))?;
                if depth == 0 && name == ".git" {
                    continue;
                }
                let path = if relative.is_empty() {
                    name.to_owned()
                } else {
                    format!("{relative}/{name}")
                };
                let kind = entry.file_type()?;
                if kind.is_dir() {
                    if is_relevant(&path, name) {
                        return Ok(true);
                    }
                    if depth == limits.most_dir_depth {
                        return Err(invalid("replay worktree depth limit exceeded"));
                    }
                    dirs.push((entry.path(), path, depth + 1));
                } else if !kind.is_file()
                    || is_relevant(&path, name) && index.find_entry(path.as_bytes()).is_none()
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    fn listing_digest(&self, index: &ParsedIndex<'_, '_>) -> io::Result<Option<[u8; 32]>> {
        if !self.require_closed_inputs {
            return Ok(None);
        }
        // The manifest audit permits Cargo's conventional roots only. A transient untracked
        // source can disappear before the post-check, but its parent directory's version moves.
        let mut parents = std::collections::BTreeSet::new();
        parents.extend(["", "src", "src/bin", "tests", "examples", "benches"]);
        for entry in index.entries.iter() {
            let path = index.path_str(entry).ok_or_else(|| invalid("invalid replay index path"))?;
            if !safe_path(path) {
                return Err(invalid("invalid replay index path"));
            }
            if Path::new(path).extension().map_or(false, |ext| ext.eq_ignore_ascii_case("rs")) {
                parents.extend(path.match_indices('/').map(|(at, _)| &path[..at]));
            }
        }
        let mut hash = blaze_ids::Hasher::new("blaze-cli git replay listing versions 1");
        for path in parents {
            hash.part(path.as_bytes());
            match fs::symlink_metadata(self.worktree.join(path)) {
                Ok(metadata) if metadata.is_dir() => {
                    hash.update(&[1]);
                    hash_stat(&mut hash, metadata_stat(&metadata)?);
                }
                Err(error) if error.kind() == io::ErrorKind::NotFound => {
                    hash.update(&[0]);
                }
                Ok(_) => return Err(invalid("replay listing is not a real directory")),
                Err(error) => return Err(error),
            }
        }
        Ok(Some(hash.finish().0))
    }

    fn get_env(&self, name: &str) -> io::Result<Option<String>> {
        if name.is_empty() || name.contains(['=', '\0']) {
            return Err(invalid("invalid replay environment variable name"));
        }
        match self.command_env.binary_search_by(|(key, _)| key.as_str().cmp(name)) {
            Ok(at) => Ok(self.command_env[at].1.clone()),
            Err(_) => Ok(None),
        }
    }

    fn load_receipt(&self, key: ReplayKey) -> io::Result<Option<ReplayReceipt>> {
        read_optional(&self.receipt_path(key), MAX_RECEIPT)?
            .map(|bytes| decode_receipt(key, &bytes))
            .transpose()
    }

    fn store_receipt(&self, key: ReplayKey, receipt: &ReplayReceipt) -> io::Result<()> {
        atomic_write(&self.receipt_path(key), &encode_receipt(key, receipt)?)
    }

    fn materialize_artifact(&self, key: [u8; 32], mode: u32, output: &Path) -> io::Result<()> {
        materialize_verified(&self.artifact_path(key), output, key, mode)
    }

    fn uncertain_files_match(&self, files: &[UncertainFile<'_>]) -> bool {
        let workers = self.workers.min(files.len());
        if workers <= 1 {
            return uncertain_files_match(self, files);
        }
        std::thread::scope(|scope| {
            let width = 1 + (files.len() - 1) / workers;
            let (first, remaining) = files.split_at(width);
            let chunks = remaining.chunks(width);
            let handles: Vec<_> = chunks
                .map(|chunk| {
                    std::thread::Builder::new()
                        .spawn_scoped(scope, move || uncertain_files_match(self, chunk))
                })
                .collect();
            let mut clean = uncertain_files_match(self, first);
            for handle in handles {
                clean &= handle.is_ok_and(|handle| handle.join().unwrap_or(false));
            }
            clean
        })
    }

    fn index_unchanged(&self, initial: &ReplayIndex) -> Result<bool, BypassReason> {
        let (git_dir, common_dir) = git_dirs(&self.worktree)?;
        if git_dir != self.git_dir || common_dir != self.common_dir {
            return Ok(false);
        }
        #[cfg(unix)]
        {
            let stat = fs::symlink_metadata(self.git_dir.join("index"))
                .and_then(|metadata| metadata_stat(&metadata))
                .map_err(|_| BypassReason::Io)?;
            Ok(stat == initial.stat)
        }
        #[cfg(not(unix))]
        {
            let current = self.read_index()?;
            Ok(current.stat == initial.stat && current.bytes == initial.bytes)
        }
    }
}

fn is_relevant(path: &str, name: &str) -> bool {
    Path::new(name).extension().map_or(false, |ext| ext.eq_ignore_ascii_case("rs"))
        || ["Cargo.toml", "Cargo.lock", "blaze.lock"]
            .iter()
            .any(|entry| name.eq_ignore_ascii_case(entry))
        || Path::new(path)
            .parent()
            .and_then(Path::file_name)
            .map_or(false, |dir| dir.eq_ignore_ascii_case(".cargo"))
}

fn shard(root: PathBuf, digest: [u8; 32], ext: &str) -> PathBuf {
    let hex = hex_digest(digest);
    root.join(&hex[..2]).join(format!("{hex}.{ext}"))
}

fn metadata_stat(metadata: &Metadata) -> io::Result<FileStat> {
    let kind = if metadata.is_file() {
        FileKind::File
    } else if metadata.is_dir() {
        FileKind::Dir
    } else if metadata.is_symlink() {
        FileKind::Symlink
    } else {
        FileKind::Other
    };
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        Ok(FileStat {
            kind,
            size: metadata.len(),
            mtime_sec: metadata.mtime(),
            mtime_nsec: u32::try_from(metadata.mtime_nsec()).map_err(|_| invalid("invalid mtime nanoseconds"))?,
            ctime_sec: metadata.ctime(),
            ctime_nsec: u32::try_from(metadata.ctime_nsec()).map_err(|_| invalid("invalid ctime nanoseconds"))?,
            ino: metadata.ino(),
            dev: metadata.dev(),
            mode: metadata.mode(),
        })
    }
    #[cfg(not(unix))]
    {
        let stamp = metadata
            .modified()?
            .duration_since(std::time::UNIX_EPOCH)
            .map_err(|_| invalid("replay file date precedes the Unix epoch"))?;
        Ok(FileStat {
            kind,
            size: metadata.len(),
            mtime_sec: i64::try_from(stamp.as_secs()).map_err(|_| invalid("replay file date exceeds signed seconds"))?,
            mtime_nsec: stamp.subsec_nanos(),
            ctime_sec: i64::MIN,
            ctime_nsec: 0,
            ino: 0,
            dev: 0,
            mode: 0o100644,
        })
    }
}

fn read_limited(path: &Path, max: u64) -> io::Result<Vec<u8>> {
    let file = open_regular(path)?;
    if file.metadata()?.len() > max {
        return Err(invalid("replay input exceeds its byte limit"));
    }
    let mut bytes = Vec::new();
    file.take(max + 1).read_to_end(&mut bytes)?;
    if bstd::int::Cast::<usize, u64>::widen(bytes.len()) > max {
        return Err(invalid("replay input exceeds its byte limit"));
    }
    Ok(bytes)
}

fn open_regular(path: &Path) -> io::Result<File> {
    let mut options = OpenOptions::new();
    options.read(true);
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        use blaze_sys::posix::io::OpenFlags;
        use std::os::unix::fs::OpenOptionsExt;
        options.custom_flags(i32::from_ne_bytes(OpenFlags::NO_FOLLOW.with(OpenFlags::NONBLOCK).bits().to_ne_bytes()));
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    if !fs::symlink_metadata(path)?.is_file() {
        return Err(invalid("replay input is not a regular file"));
    }
    let file = options.open(path)?;
    if !file.metadata()?.is_file() {
        return Err(invalid("replay input is not a regular file"));
    }
    Ok(file)
}

fn read_optional(path: &Path, max: u64) -> io::Result<Option<Vec<u8>>> {
    match read_limited(path, max) {
        Ok(bytes) => Ok(Some(bytes)),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(error),
    }
}

struct GitObjectReader {
    root: PathBuf,
    packs: Vec<PathBuf>,
}

impl GitObjectReader {
    fn find_packs(&mut self) -> io::Result<Vec<(Vec<u8>, u64)>> {
        let entries = match fs::read_dir(self.root.join("pack")) {
            Ok(entries) => entries,
            Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(Vec::new()),
            Err(error) => return Err(error),
        };
        let mut indexes = Vec::new();
        let mut bytes = 0u64;
        for entry in entries {
            let path = entry?.path();
            if path.extension().map_or(true, |ext| ext != "idx") {
                continue;
            }
            if indexes.len() == blaze_git::Limits::SHIPPED.most_packs {
                return Err(invalid("Git pack traversal limit exceeded"));
            }
            let pack = path.with_extension("pack");
            let pack_len = fs::symlink_metadata(&pack)?.len();
            let index = read_limited(&path, MAX_INDEX.saturating_sub(bytes))?;
            bytes += bstd::int::Cast::<usize, u64>::widen(index.len());
            self.packs.push(pack);
            indexes.push((index, pack_len));
        }
        Ok(indexes)
    }
}

impl ObjectSource<Global> for GitObjectReader {
    fn read_loose(
        &mut self,
        oid: &Oid,
        out: &mut blaze_own::Vec<u8, Global>,
    ) -> Result<bool, StoreWhy> {
        out.clear();
        let hex = oid.hex();
        let hex = core::str::from_utf8(&hex).map_err(|_| StoreWhy::LooseHeader)?;
        let path = self.root.join(&hex[..2]).join(&hex[2..]);
        let Some(bytes) =
            read_optional(&path, MAX_GIT_METADATA).map_err(|_| StoreWhy::LooseHeader)?
        else {
            return Ok(false);
        };
        out.extend_from_slice(&bytes);
        Ok(true)
    }

    fn read_pack_range(
        &mut self,
        pack: usize,
        offset: u64,
        len: u64,
        out: &mut blaze_own::Vec<u8, Global>,
    ) -> Result<bool, StoreWhy> {
        use std::io::{Seek, SeekFrom};
        out.clear();
        if len > MAX_INDEX {
            return Err(StoreWhy::IdxShort);
        }
        let path = self.packs.get(pack).ok_or(StoreWhy::IdxShort)?;
        let mut file = open_regular(path).map_err(|_| StoreWhy::IdxShort)?;
        file.seek(SeekFrom::Start(offset)).map_err(|_| StoreWhy::IdxShort)?;
        let mut bytes = Vec::new();
        file.take(len).read_to_end(&mut bytes).map_err(|_| StoreWhy::IdxShort)?;
        out.extend_from_slice(&bytes);
        Ok(bstd::int::Cast::<usize, u64>::widen(bytes.len()) == len)
    }
}

static NEXT_TEMP: AtomicU64 = AtomicU64::new(0);

struct Staging(PathBuf);

impl Staging {
    fn beside(output: &Path) -> io::Result<Self> {
        let parent = output
            .parent()
            .filter(|path| !path.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        fs::create_dir_all(parent)?;
        for _ in 0..32 {
            let path = parent.join(format!(
                ".blaze-replay-{}-{}",
                std::process::id(),
                NEXT_TEMP.fetch_add(1, Ordering::Relaxed),
            ));
            let builder = fs::DirBuilder::new();
            #[cfg(unix)]
            let builder = {
                use std::os::unix::fs::DirBuilderExt;
                let mut builder = builder;
                builder.mode(0o700);
                builder
            };
            match builder.create(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
                Err(error) => return Err(error),
            }
        }
        Err(io::Error::new(io::ErrorKind::AlreadyExists, "no replay temporary path available"))
    }
}

impl Drop for Staging {
    fn drop(&mut self) {
        match fs::remove_file(self.0.join("record")) {
            Ok(()) => {}
            Err(error) if error.kind() == io::ErrorKind::NotFound => {}
            Err(error) => bstd::error::ignored(error, Ignore::StagingCleanup),
        }
        if let Err(error) = fs::remove_dir(&self.0) {
            bstd::error::ignored(error, Ignore::StagingCleanup);
        }
    }
}

fn atomic_write(path: &Path, bytes: &[u8]) -> io::Result<()> {
    let staging = Staging::beside(path)?;
    let temporary = staging.0.join("record");
    let mut options = OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    let mut file = options.open(&temporary)?;
    file.write_all(bytes)?;
    file.sync_all()?;
    drop(file);
    fs::rename(temporary, path)
}

fn materialize_verified(
    source: &Path,
    output: &Path,
    expected: [u8; 32],
    mode: u32,
) -> io::Result<()> {
    if mode & !0o777 != 0 || !fs::symlink_metadata(source)?.is_file() {
        return Err(invalid("invalid replay artifact mode or source"));
    }
    let staging = Staging::beside(output)?;
    let temporary = staging.0.join("record");
    if !try_clone(source, &temporary)? {
        fs::copy(source, &temporary)?;
    }
    let mut file = OpenOptions::new().read(true).write(true).open(&temporary)?;
    let mut hasher = blaze_blake3::Hasher::new();
    let mut block = [0; 64 * 1024];
    loop {
        let count = file.read(&mut block)?;
        if count == 0 {
            break;
        }
        hasher.update(&block[..count]);
    }
    if hasher.finalize() != expected {
        return Err(invalid("Git replay artifact integrity check failed"));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        file.set_permissions(fs::Permissions::from_mode(mode))?;
    }
    file.sync_all()?;
    drop(file);
    fs::rename(temporary, output)
}

#[cfg(target_os = "macos")]
fn try_clone(from: &Path, to: &Path) -> io::Result<bool> {
    use blaze_sys::Errno;
    use std::ffi::CString;
    use std::os::unix::ffi::OsStrExt;
    let from =
        CString::new(from.as_os_str().as_bytes()).map_err(|_| invalid("invalid artifact path"))?;
    let to = CString::new(to.as_os_str().as_bytes()).map_err(|_| invalid("invalid output path"))?;
    match blaze_sys::posix::proc::clone_file(blaze_sys::Path::new(&from), blaze_sys::Path::new(&to))
    {
        Ok(()) => Ok(true),
        Err(Errno::XDev | Errno::NotSup | Errno::OpNotSupp) => Ok(false),
        Err(error) => Err(io::Error::from_raw_os_error(i32::from(error.raw()))),
    }
}

#[cfg(target_os = "linux")]
fn try_clone(from: &Path, to: &Path) -> io::Result<bool> {
    use blaze_sys::{Errno, Fd};
    use std::os::fd::AsRawFd;
    let source = File::open(from)?;
    let output = OpenOptions::new().read(true).write(true).create_new(true).open(to)?;
    match blaze_sys::linux::ficlone(Fd::new(output.as_raw_fd()), Fd::new(source.as_raw_fd())) {
        Ok(()) => Ok(true),
        Err(Errno::XDev | Errno::NotSup | Errno::OpNotSupp | Errno::Inval | Errno::NoTty) => {
            drop(output);
            fs::remove_file(to)?;
            Ok(false)
        }
        Err(error) => Err(io::Error::from_raw_os_error(i32::from(error.raw()))),
    }
}

#[cfg(not(any(target_os = "macos", target_os = "linux")))]
fn try_clone(_: &Path, _: &Path) -> io::Result<bool> {
    Ok(false)
}

#[cfg(test)]
mod tests {
    use super::{
        BypassReason, FileKind, FileStat, GitReplayPlant, Oid, ParsedIndex, Path, ReplayCommandKind,
        ReplayFs, ReplayIndex, ReplayInputs, ReplayKey, ReplayReceipt, ReplayVerdict, blob_oid,
        decode_receipt, encode_receipt, hex_digest, io, is_relevant, replay_hits,
        verify_clean_tree_and_replay,
    };
    use blaze_sim::{Broke, Config, Tape, check, control};

    const INPUTS: ReplayInputs<'static> = ReplayInputs {
        toolchain_id: [1; 32],
        target: "aarch64-apple-darwin",
        command_kind: ReplayCommandKind::Check,
        flags_digest: [2; 32],
        packages_digest: [3; 32],
    };
    const PATH: &str = "src/lib.rs";
    const SOURCE: &[u8] = b"const N: u8 = 0;";
    const DEP: &str = "local-data";
    const DEP_BYTES: &[u8] = b"input";
    const HEAD: Oid = Oid([4; 20]);
    const DIRTY: &str = "dirty tracked file replayed";
    const ENV: &str = "changed env input replayed";

    fn make_index(version: u32) -> Vec<u8> {
        let mut bytes = b"DIRC".to_vec();
        bytes.extend_from_slice(&version.to_be_bytes());
        bytes.extend_from_slice(&1u32.to_be_bytes());
        let entry_start = bytes.len();
        for field in [10u32, 0, 10, 0, 1, 2, 0o100644, 0, 0, u32::try_from(SOURCE.len()).expect("index entry size")] {
            bytes.extend_from_slice(&field.to_be_bytes());
        }
        bytes.extend_from_slice(&blob_oid(SOURCE).0);
        bytes.extend_from_slice(&u16::try_from(PATH.len()).expect("index path length").to_be_bytes());
        if version == 4 {
            bytes.push(0); // Drop zero bytes from the preceding (empty) path.
        }
        bytes.extend_from_slice(PATH.as_bytes());
        bytes.push(0);
        if version != 4 {
            let padding = (8 - (bytes.len() - entry_start) % 8) % 8;
            bytes.resize(bytes.len() + padding, 0);
        }
        let checksum = blaze_sha1::digest(&bytes);
        bytes.extend_from_slice(&checksum);
        bytes
    }

    fn stat(size: usize, mtime_sec: i64, ctime_sec: i64) -> FileStat {
        FileStat {
            kind: FileKind::File,
            size: bstd::int::Cast::<usize, u64>::widen(size),
            mtime_sec,
            mtime_nsec: 0,
            ctime_sec,
            ctime_nsec: 0,
            ino: 2,
            dev: 1,
            mode: 0o100644,
        }
    }

    struct SimReplay {
        index: Vec<u8>,
        source: Vec<u8>,
        source_stat: FileStat,
        dependency: Vec<u8>,
        untracked: Option<&'static str>,
        env: Option<String>,
        receipt: Option<(ReplayKey, Vec<u8>)>,
    }

    impl SimReplay {
        fn new(version: u32) -> Self {
            Self {
                index: make_index(version),
                source: SOURCE.to_vec(),
                source_stat: stat(SOURCE.len(), 10, 10),
                dependency: DEP_BYTES.to_vec(),
                untracked: None,
                env: Some(hex_digest([8; 32])),
                receipt: None,
            }
        }
    }

    impl ReplayFs for SimReplay {
        fn read_index(&self) -> Result<ReplayIndex, BypassReason> {
            Ok(ReplayIndex { bytes: self.index.clone(), stat: stat(self.index.len(), 11, 11) })
        }

        fn read_head(&self) -> Result<Oid, BypassReason> {
            Ok(HEAD)
        }

        fn index_matches_head(
            &self,
            head: Oid,
            index: &ParsedIndex<'_, '_>,
        ) -> Result<bool, BypassReason> {
            Ok(head == HEAD
                && index.entries.len() == 1
                && index.entries[0].oid == blob_oid(SOURCE)
                && index.path_str(&index.entries[0]) == Some(PATH))
        }

        fn stat_file(&self, path: &str) -> io::Result<FileStat> {
            Ok(if path == PATH { self.source_stat } else { FileStat::GONE })
        }

        fn read_file_bytes(&self, path: &str) -> io::Result<Vec<u8>> {
            match path {
                PATH => Ok(self.source.clone()),
                DEP => Ok(self.dependency.clone()),
                _ => Err(io::Error::from(io::ErrorKind::NotFound)),
            }
        }

        fn list_untracked_relevant(&self, index: &ParsedIndex<'_, '_>) -> io::Result<bool> {
            Ok(self.untracked.is_some_and(|path| {
                let name = path.rsplit('/').next().unwrap_or(path);
                is_relevant(path, name) && index.find_entry(path.as_bytes()).is_none()
            }))
        }

        fn get_env(&self, name: &str) -> io::Result<Option<String>> {
            Ok(if name == "BUILD_INPUT" { self.env.clone() } else { None })
        }

        fn load_receipt(&self, key: ReplayKey) -> io::Result<Option<ReplayReceipt>> {
            self.receipt
                .as_ref()
                .filter(|(saved, _)| *saved == key)
                .map(|(_, bytes)| decode_receipt(key, bytes))
                .transpose()
        }

        fn store_receipt(&self, _: ReplayKey, _: &ReplayReceipt) -> io::Result<()> {
            Err(io::Error::from(io::ErrorKind::Unsupported))
        }

        fn materialize_artifact(&self, _: [u8; 32], _: u32, _: &Path) -> io::Result<()> {
            Err(io::Error::from(io::ErrorKind::Unsupported))
        }
    }

    fn exercise(tape: &Tape, plant: GitReplayPlant) -> Result<(), Broke> {
        for version in 2..=4 {
            let mut fs = SimReplay::new(version);
            let ReplayVerdict::Miss(key) = verify_clean_tree_and_replay(&fs, INPUTS, plant) else {
                return Err(Broke::oracle("clean worktree cannot seed the replay receipt"));
            };
            let receipt = ReplayReceipt {
                status_code: 0,
                tracked_env: vec![("BUILD_INPUT".into(), fs.env.clone())],
                rerun_if_changed: vec![(DEP.into(), blaze_blake3::hash(DEP_BYTES))],
                check_output: b"check succeeded\n".to_vec(),
                artifact_cas_key: None,
                artifact_mode: 0,
            };
            fs.receipt = Some((key, encode_receipt(key, &receipt).expect("valid receipt")));
            let hits = replay_hits();
            if verify_clean_tree_and_replay(&fs, INPUTS, plant) != ReplayVerdict::Hit(key, receipt)
                || replay_hits() <= hits
            {
                return Err(Broke::oracle("clean worktree failed to replay its verified receipt"));
            }
            let at = tape.index(SOURCE.len(), "dirty byte offset");
            fs.source[at] ^= 1;
            // Same size and possibly restored mtime. The ctime or racy mtime forces blob hashing.
            if tape.chance(0.5, "index-racy mtime") {
                fs.source_stat.mtime_sec = 11;
            } else {
                fs.source_stat.ctime_sec = 12;
            }
            if verify_clean_tree_and_replay(&fs, INPUTS, plant)
                != ReplayVerdict::Bypass(BypassReason::DirtyTrackedFile)
            {
                return Err(Broke::oracle(DIRTY));
            }
            fs.source[at] ^= 1;
            fs.source_stat = stat(fs.source.len(), 10, 10);
            fs.untracked = Some("src/generated/new_module.rs");
            if verify_clean_tree_and_replay(&fs, INPUTS, plant)
                != ReplayVerdict::Bypass(BypassReason::UntrackedInput)
            {
                return Err(Broke::oracle("untracked Rust source replayed"));
            }
            fs.untracked = None;
            let env = fs.env.take();
            if tape.chance(0.5, "changed env stays present") {
                fs.env = Some(hex_digest([7; 32]));
            }
            if verify_clean_tree_and_replay(&fs, INPUTS, plant)
                != ReplayVerdict::Bypass(BypassReason::EnvironmentChanged)
            {
                return Err(Broke::oracle(ENV));
            }
            fs.env = env;
            fs.dependency[0] ^= 1;
            if verify_clean_tree_and_replay(&fs, INPUTS, plant)
                != ReplayVerdict::Bypass(BypassReason::RerunInputChanged)
            {
                return Err(Broke::oracle("changed build-script file input replayed"));
            }
            fs.dependency[0] ^= 1;
            fs.receipt.as_mut().expect("receipt").1[0] ^= 1;
            if verify_clean_tree_and_replay(&fs, INPUTS, plant)
                != ReplayVerdict::Bypass(BypassReason::InvalidReceipt)
            {
                return Err(Broke::oracle("corrupt receipt replayed"));
            }
        }
        Ok(())
    }

    #[test]
    fn clean_replay_refuses_mutated_inputs() {
        check(Config::cases(64), |tape| exercise(tape, GitReplayPlant::None));
    }

    #[test]
    fn the_oracle_catches_skip_dirty_file_check() {
        control(
            Config::cases(64),
            GitReplayPlant::None,
            GitReplayPlant::SkipDirtyFileCheck,
            DIRTY,
            exercise,
        );
    }

    #[test]
    fn the_oracle_catches_skip_env_check() {
        control(
            Config::cases(64),
            GitReplayPlant::None,
            GitReplayPlant::SkipEnvCheck,
            ENV,
            exercise,
        );
    }
}
