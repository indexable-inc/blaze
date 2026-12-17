//! Immutable, content-addressed binaries and their activation history.

#![forbid(unsafe_code)]

use core::fmt;
use std::fs;
use std::io::{self, Write as _};
use std::path::{Path, PathBuf};
use std::string::String;
use std::vec::Vec;

use blaze_data::{Int, Map, Value};
use blaze_own::Alloc;
#[cfg(all(test, unix))]
use blaze_own::cap::String as CapString;
#[cfg(all(test, unix))]
use crate::guarded::{Guarded, guard};
use blaze_paths::home::names::{BINS, BIN, BINS_CURRENT, BINS_PREVIOUS, BINS_GENERATIONS, BINS_META};
use blaze_paths::{BLAZE_BIN, LAUNCHER_BIN, FACT_SHIM_BIN};

pub(crate) const DEFAULT_KEEP_RECENT: usize = 5;
const SNAPSHOT_HASH_HEX_LEN: usize = 16;
type ShortHash = [u8; SNAPSHOT_HASH_HEX_LEN];
type Json<'a> = Value<Alloc<'a>>;

#[derive(Clone, Copy)]
enum BinShelfIgnore {
    TempCleanup,
    HelpFormat,
    LauncherUnavailable,
}

impl bstd::error::Why for BinShelfIgnore {
    fn id(self) -> &'static str {
        match self {
            BinShelfIgnore::TempCleanup => "bin-shelf-temp-cleanup: best-effort cleanup of failed temp staging path; original error is returned",
            BinShelfIgnore::HelpFormat => "bin-shelf-help-format: formatting help text into infallible frame string",
            BinShelfIgnore::LauncherUnavailable => "bin-shelf-launcher-unavailable: a self upgrade can run without the optional sibling launcher",
        }
    }
}

struct ShelfRoot {
    blaze_dir: PathBuf,
}

impl ShelfRoot {
    fn from_user_home(home_dir: &Path) -> Self {
        Self::from_blaze_dir(home_dir.join(blaze_paths::home::ROOT))
    }

    fn from_blaze_dir(blaze_dir: PathBuf) -> Self {
        Self { blaze_dir }
    }

    fn bins_dir(&self) -> PathBuf {
        self.blaze_dir.join(BINS)
    }

    fn bin_dir(&self) -> PathBuf {
        self.blaze_dir.join(BIN)
    }

    fn generations_path(&self) -> PathBuf {
        self.bins_dir().join(BINS_GENERATIONS)
    }

    fn snapshot(&self, hash: &str) -> PathBuf {
        self.bins_dir().join(hash)
    }

    fn current(&self) -> Result<Option<ShortHash>, BinShelfError> {
        read_link_hash(&self.bins_dir(), BINS_CURRENT)
    }

    // Keep the entire history update, switch, or sweep under one writer lock.
    #[cfg(unix)]
    fn lock(&self) -> Result<fs::File, BinShelfError> {
        let bins = self.bins_dir();
        fs::create_dir_all(&bins).map_err(|e| io_err("creating shelf", &bins, e))?;
        let path = bins.join(".generations.lock");
        let file = fs::OpenOptions::new().read(true).write(true).create(true).truncate(false)
            .open(&path).map_err(|e| io_err("opening writer lock", &path, e))?;
        file.lock().map_err(|e| io_err("locking shelf", &path, e))?;
        Ok(file)
    }

    #[cfg(not(unix))]
    fn lock(&self) -> Result<fs::File, BinShelfError> {
        Err(BinShelfError::UnsupportedPlatform)
    }
}

#[derive(Debug)]
pub(crate) enum BinShelfError {
    Io {
        what: &'static str,
        path: PathBuf,
        source: io::Error,
    },
    InvalidSnapshotTarget { link: PathBuf, target: PathBuf },
    MissingSnapshotDir(PathBuf),
    SnapshotConflict(PathBuf),
    InvalidDigest,
    InvalidHistory { path: PathBuf, line: usize, detail: String },
    Json(String),
    GenerationNotFound(String),
    AmbiguousSelector { selector: String, matches: Vec<String> },
    NoRollbackTarget,
    GenerationIdExhausted,
    #[cfg(not(unix))]
    UnsupportedPlatform,
}

impl fmt::Display for BinShelfError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io { what, path, source } => write!(f, "bin shelf {what} {}: {source}", path.display()),
            Self::InvalidSnapshotTarget { link, target } => {
                write!(f, "bin shelf link {} has invalid snapshot target {}", link.display(), target.display())
            }
            Self::MissingSnapshotDir(path) => write!(f, "missing or incomplete bin shelf snapshot {}", path.display()),
            Self::SnapshotConflict(path) => write!(f, "bin shelf snapshot {} has different binary contents", path.display()),
            Self::InvalidDigest => f.write_str("bin shelf binary digest is not lowercase hexadecimal"),
            Self::InvalidHistory { path, line, detail } => write!(f, "{}:{line}: {detail}", path.display()),
            Self::Json(detail) => write!(f, "encoding bin shelf JSON: {detail}"),
            Self::GenerationNotFound(selector) => write!(f, "no generation matches {selector:?}"),
            Self::AmbiguousSelector { selector, matches } => {
                write!(f, "generation selector {selector:?} matches {}", matches.join(", "))
            }
            Self::NoRollbackTarget => f.write_str("no earlier verified generation to roll back to"),
            Self::GenerationIdExhausted => f.write_str("bin shelf generation IDs exhausted"),
            #[cfg(not(unix))]
            Self::UnsupportedPlatform => f.write_str("bin shelf mutations require Unix symlinks"),
        }
    }
}

impl core::error::Error for BinShelfError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Io { source, .. } => Some(source),
            Self::InvalidSnapshotTarget { .. } | Self::MissingSnapshotDir(_) | Self::SnapshotConflict(_)
            | Self::InvalidHistory { .. } | Self::Json(_) | Self::GenerationNotFound(_) | Self::AmbiguousSelector { .. }
            | Self::NoRollbackTarget | Self::GenerationIdExhausted | Self::InvalidDigest => None,
            #[cfg(not(unix))]
            Self::UnsupportedPlatform => None,
        }
    }
}

fn io_err(what: &'static str, path: &Path, source: io::Error) -> BinShelfError {
    BinShelfError::Io { what, path: path.to_path_buf(), source }
}

fn read_optional(path: &Path) -> Result<Option<Vec<u8>>, BinShelfError> {
    match fs::read(path) {
        Ok(bytes) => Ok(Some(bytes)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(io_err("reading", path, e)),
    }
}

fn digest(bytes: &[u8]) -> [u8; 64] {
    blaze_hex::encode_array::<32, 64>(&blaze_blake3::hash(bytes))
}

fn hash_str(bytes: &[u8]) -> &str {
    // Only the hex encoder and parse_hash_name produce these bytes. Keep
    // malformed text distinguishable from every valid snapshot selector.
    core::str::from_utf8(bytes).unwrap_or("<invalid digest>")
}

#[cfg(all(test, unix))]
fn snapshot_hash_of_bytes(bytes: &[u8]) -> ShortHash {
    let encoded = digest(bytes);
    core::array::from_fn(|i| encoded[i])
}

pub(crate) fn is_snapshot_hash_name(name: &str) -> bool {
    name.len() == SNAPSHOT_HASH_HEX_LEN && blaze_hex::decode_lower_array::<8>(name.as_bytes()).is_ok()
}

fn parse_hash_name(name: &str) -> Option<ShortHash> {
    if !is_snapshot_hash_name(name) {
        return None;
    }
    match name.as_bytes().get(..SNAPSHOT_HASH_HEX_LEN)?.try_into() {
        Ok(hash) => Some(hash),
        Err(_) => None,
    }
}

fn read_link_hash(dir: &Path, name: &str) -> Result<Option<ShortHash>, BinShelfError> {
    let path = dir.join(name);
    let target = match fs::read_link(&path) {
        Ok(target) => target,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(io_err("reading symlink", &path, e)),
    };
    target.file_name().and_then(|leaf| leaf.to_str()).and_then(parse_hash_name)
        .map(Some).ok_or(BinShelfError::InvalidSnapshotTarget { link: path, target })
}

#[derive(Debug, PartialEq, Eq)]
struct GenerationRecord {
    gen_id: u64,
    short_hash: ShortHash,
    binary_blake3: String,
    launcher_blake3: Option<String>,
    fact_shim_blake3: Option<String>,
    version: String,
    src_rev: String,
    store_format: u32,
    created_at: u64,
    verified: bool,
    pinned: bool,
}

fn json_text<'a>(text: &str, alloc: Alloc<'a>) -> Json<'a> {
    Value::Text(blaze_own::String::from_str_in(text, alloc))
}

fn json_number<'a>(number: u64) -> Json<'a> {
    Value::Int(Int::from_u64(number))
}

fn json_object<'a, const N: usize>(fields: [(&str, Json<'a>); N], alloc: Alloc<'a>) -> Json<'a> {
    let mut map = Map::new_in(alloc);
    for (key, value) in fields {
        drop(map.insert(blaze_own::String::from_str_in(key, alloc), value));
    }
    Value::Map(map)
}

fn json_encode<'a>(value: &Json<'a>, alloc: Alloc<'a>) -> Result<blaze_own::String<Alloc<'a>>, BinShelfError> {
    bstd::json::to_string_in(value, bstd::json::WriteOptions::COMPACT, alloc)
        .map_err(|e| BinShelfError::Json(e.to_string()))
}

impl GenerationRecord {
    fn hash(&self) -> &str {
        hash_str(&self.short_hash)
    }

    fn to_json<'a>(&self, alloc: Alloc<'a>) -> Json<'a> {
        json_object([
            ("gen_id", json_number(self.gen_id)),
            ("short_hash", json_text(self.hash(), alloc)),
            ("binary_blake3", json_text(&self.binary_blake3, alloc)),
            ("launcher_blake3", self.launcher_blake3.as_deref().map_or(Value::Null, |s| json_text(s, alloc))),
            ("fact_shim_blake3", self.fact_shim_blake3.as_deref().map_or(Value::Null, |s| json_text(s, alloc))),
            ("version", json_text(&self.version, alloc)),
            ("src_rev", json_text(&self.src_rev, alloc)),
            ("store_format", json_number(u64::from(self.store_format))),
            ("created_at", json_number(self.created_at)),
            ("verified", Value::Bool(self.verified)),
            ("pinned", Value::Bool(self.pinned)),
        ], alloc)
    }

    fn from_json(value: &Json<'_>) -> Result<Self, &'static str> {
        let get = |key| value.get(key);
        let text = |key| get(key).and_then(Value::as_str);
        let number = |key| get(key).and_then(Value::as_u64);
        let flag = |key| get(key).and_then(Value::as_bool);
        let is_digest = |s: &str| blaze_hex::decode_lower_array::<32>(s.as_bytes()).is_ok();
        let short_hash = text("short_hash").and_then(parse_hash_name).ok_or("invalid short_hash")?;
        let binary_blake3 = text("binary_blake3")
            .filter(|s| is_digest(s) && s.starts_with(hash_str(&short_hash)))
            .ok_or("invalid binary_blake3 or short_hash prefix")?;
        let launcher = get("launcher_blake3").ok_or("invalid launcher_blake3")?;
        let launcher_blake3 = if matches!(launcher, Value::Null) {
            None
        } else {
            Some(String::from(launcher.as_str().filter(|s| is_digest(s)).ok_or("invalid launcher_blake3")?))
        };
        let fact_shim_blake3 = match get("fact_shim_blake3") {
            None | Some(Value::Null) => None,
            Some(value) => Some(String::from(value.as_str().filter(|s| is_digest(s)).ok_or("invalid fact_shim_blake3")?)),
        };
        Ok(Self {
            gen_id: number("gen_id").filter(|id| *id != 0).ok_or("invalid gen_id")?,
            short_hash,
            binary_blake3: String::from(binary_blake3),
            launcher_blake3,
            fact_shim_blake3,
            version: String::from(text("version").ok_or("invalid version")?),
            src_rev: String::from(text("src_rev").ok_or("invalid src_rev")?),
            store_format: u32::try_from(number("store_format").ok_or("invalid store_format")?).map_err(|_| "invalid store_format")?,
            created_at: number("created_at").ok_or("invalid created_at")?,
            verified: flag("verified").ok_or("invalid verified flag")?,
            pinned: flag("pinned").ok_or("invalid pinned flag")?,
        })
    }
}

fn read_generations(root: &ShelfRoot, alloc: Alloc<'_>) -> Result<Option<Vec<GenerationRecord>>, BinShelfError> {
    let path = root.generations_path();
    let Some(bytes) = read_optional(&path)? else { return Ok(None) };
    decode_generations(&path, &bytes, alloc).map(Some)
}

fn decode_generations(path: &Path, bytes: &[u8], alloc: Alloc<'_>) -> Result<Vec<GenerationRecord>, BinShelfError> {
    let mut gens = Vec::new();
    for (index, line) in bytes.split_inclusive(|byte| *byte == b'\n').enumerate() {
        let invalid = |detail| BinShelfError::InvalidHistory {
            path: path.to_path_buf(),
            line: index + 1,
            detail,
        };
        let value = bstd::json::read_in(line, bstd::json::Limits::SHIPPED, alloc)
            .map_err(|e| invalid(e.to_string()))?;
        let generation = GenerationRecord::from_json(&value).map_err(|e| invalid(String::from(e)))?;
        if gens.last().map_or(false, |last: &GenerationRecord| last.gen_id >= generation.gen_id) {
            return Err(invalid(String::from("generation IDs must be strictly increasing")));
        }
        gens.push(generation);
    }
    Ok(gens)
}

/// Interpret the shelf's history for the doctor without opening or repairing the shelf.
pub(crate) fn doctor_history<'a>(
    bytes: &[u8],
    current: Option<&str>,
    snapshot_exists: impl Fn(&str) -> bool,
    snapshots: impl Iterator<Item = &'a str>,
    alloc: Alloc<'_>,
) -> Result<(usize, usize, usize), BinShelfError> {
    let generations = decode_generations(Path::new(BINS_GENERATIONS), bytes, alloc)?;
    let broken = generations.iter().filter(|generation| !snapshot_exists(generation.hash())).count();
    let current = current.and_then(parse_hash_name);
    let plan = plan_gc_retention(&generations, current.as_ref(), None, DEFAULT_KEEP_RECENT);
    let evictable = snapshots.filter(|hash| plan.retained_hashes.binary_search_by(|name| name.as_str().cmp(hash)).is_err()).count();
    Ok((generations.len(), broken, evictable))
}

fn list_generations(root: &ShelfRoot, alloc: Alloc<'_>) -> Result<(Vec<GenerationRecord>, Option<ShortHash>), BinShelfError> {
    let current = root.current()?;
    Ok((read_generations(root, alloc)?.unwrap_or_default(), current))
}

fn resolve_selector<'a>(gens: &'a [GenerationRecord], selector: &str) -> Result<&'a GenerationRecord, BinShelfError> {
    let missing = || BinShelfError::GenerationNotFound(String::from(selector));
    if let Some(explicit) = selector.strip_prefix('#') {
        let id = explicit.parse::<core::num::NonZeroU64>().map_err(|_| missing())?;
        return gens.iter().find(|generation| generation.gen_id == id.get()).ok_or_else(missing);
    }
    if let Ok(id) = selector.parse::<core::num::NonZeroU64>() {
        if let Some(found) = gens.iter().find(|generation| generation.gen_id == id.get()) {
            return Ok(found);
        }
    }
    if selector.is_empty() {
        return Err(missing());
    }
    let lower = selector.to_ascii_lowercase();
    let mut matches: Vec<_> = gens.iter().filter(|generation| {
        generation.binary_blake3.starts_with(&lower) || generation.src_rev.starts_with(selector)
    }).collect();
    matches.sort_unstable_by_key(|generation| generation.gen_id);
    let latest = matches.last().copied().ok_or_else(missing)?;
    if matches.iter().any(|generation| generation.short_hash != latest.short_hash) {
        return Err(BinShelfError::AmbiguousSelector {
            selector: String::from(selector),
            matches: matches.iter().map(|generation| std::format!("#{} ({})", generation.gen_id, generation.hash())).collect(),
        });
    }
    Ok(latest)
}

fn latest_for_hash<'a>(gens: &'a [GenerationRecord], hash: &ShortHash) -> Option<&'a GenerationRecord> {
    gens.iter().filter(|generation| &generation.short_hash == hash).max_by_key(|generation| generation.gen_id)
}

fn select_rollback_target<'a>(
    gens: &'a [GenerationRecord],
    current_hash: Option<&ShortHash>,
) -> Option<&'a GenerationRecord> {
    let active = current_hash.and_then(|hash| latest_for_hash(gens, hash));
    gens.iter().filter(|generation| {
        generation.verified && Some(&generation.short_hash) != current_hash && active.map_or(true, |a| generation.gen_id < a.gen_id)
    }).max_by_key(|generation| generation.gen_id)
}

struct GcPlan<'a> {
    retained_hashes: Vec<String>,
    kept_gens: Vec<&'a GenerationRecord>,
    evicted_gens: Vec<&'a GenerationRecord>,
}

fn plan_gc_retention<'a>(
    gens: &'a [GenerationRecord],
    current: Option<&ShortHash>,
    previous: Option<&ShortHash>,
    keep_verified: usize,
) -> GcPlan<'a> {
    let mut verified: Vec<_> = gens.iter().filter(|generation| generation.verified).collect();
    // Only the newest verified generation of a hash can occupy a retention slot.
    verified.sort_unstable_by_key(|generation| (generation.short_hash, core::cmp::Reverse(generation.gen_id)));
    verified.dedup_by_key(|generation| generation.short_hash);
    verified.sort_unstable_by_key(|generation| core::cmp::Reverse(generation.gen_id));
    let mut retained: Vec<&str> = verified.into_iter().take(keep_verified).map(GenerationRecord::hash).collect();
    for hash in [current, previous].into_iter().flatten() {
        retained.push(hash_str(hash));
    }
    // After `self use`, the previous activation and the prior verified ID can differ.
    if let Some(target) = select_rollback_target(gens, current) {
        retained.push(target.hash());
    }
    retained.extend(gens.iter().filter(|generation| generation.pinned).map(GenerationRecord::hash));
    retained.sort_unstable();
    retained.dedup();
    let (kept_gens, evicted_gens) = gens.iter().partition(|generation| retained.binary_search(&generation.hash()).is_ok());
    GcPlan { retained_hashes: retained.into_iter().map(String::from).collect(), kept_gens, evicted_gens }
}

fn snapshot_dirs(bins: &Path) -> Result<Vec<(String, fs::Metadata)>, BinShelfError> {
    let entries = match fs::read_dir(bins) {
        Ok(entries) => entries,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(e) => return Err(io_err("listing shelf", bins, e)),
    };
    let mut snapshots = Vec::new();
    for entry in entries {
        let entry = entry.map_err(|e| io_err("reading shelf entry", bins, e))?;
        let name = entry.file_name();
        let Some(name) = name.to_str().filter(|name| is_snapshot_hash_name(name)) else { continue };
        let path = entry.path();
        match fs::symlink_metadata(&path) {
            Ok(meta) if meta.is_dir() => snapshots.push((String::from(name), meta)),
            Ok(_) => {}
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => return Err(io_err("checking snapshot", &path, e)),
        }
    }
    Ok(snapshots)
}

fn legacy_retention(root: &ShelfRoot, keep_recent: usize, current: Option<&ShortHash>) -> Result<Vec<String>, BinShelfError> {
    let bins = root.bins_dir();
    let mut snapshots = Vec::new();
    for (name, meta) in snapshot_dirs(&bins)? {
        let modified = meta.modified().map_err(|e| io_err("reading snapshot timestamp", &bins.join(&name), e))?;
        snapshots.push((modified, name));
    }
    snapshots.sort_unstable_by(|a, b| b.cmp(a));
    let mut retained: Vec<String> = snapshots.into_iter().take(keep_recent).map(|(_, name)| name).collect();
    if let Some(hash) = current {
        retained.push(String::from(hash_str(hash)));
    }
    if let Some(hash) = read_link_hash(&bins, BINS_PREVIOUS)? {
        retained.push(String::from(hash_str(&hash)));
    }
    retained.sort_unstable();
    retained.dedup();
    Ok(retained)
}


static TEMP_SEQ: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(1);

fn temp_path(dir: &Path, name: &str) -> PathBuf {
    let pid = std::process::id();
    let seq = TEMP_SEQ.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
    dir.join(std::format!(".{name}.{pid}.{seq}.tmp"))
}

#[derive(Clone, Copy)]
enum SwitchFault {
    None,
    #[cfg(all(test, unix))]
    FailBeforeRename,
}

#[cfg(unix)]
fn atomic_replace_symlink_with_fault(dir: &Path, name: &str, target: &Path, fault: SwitchFault) -> Result<(), BinShelfError> {
    let tmp = temp_path(dir, name);
    let dst = dir.join(name);
    std::os::unix::fs::symlink(target, &tmp).map_err(|e| io_err("creating temp symlink", &tmp, e))?;
    match fault {
        SwitchFault::None => {}
        #[cfg(test)]
        SwitchFault::FailBeforeRename => return Err(io_err("injected failure before symlink rename", &dst, io::ErrorKind::Interrupted.into())),
    }
    publish(&tmp, &dst)
}

#[cfg(not(unix))]
fn atomic_replace_symlink_with_fault(_: &Path, _: &str, _: &Path, _: SwitchFault) -> Result<(), BinShelfError> {
    Err(BinShelfError::UnsupportedPlatform)
}

fn publish(tmp: &Path, dst: &Path) -> Result<(), BinShelfError> {
    if let Err(e) = fs::rename(tmp, dst) {
        if let Err(clean) = fs::remove_file(tmp) {
            bstd::error::ignored(clean, BinShelfIgnore::TempCleanup);
        }
        return Err(io_err("publishing", dst, e));
    }
    Ok(())
}

fn sync_dir(dir: &Path) -> Result<(), BinShelfError> {
    fs::File::open(dir).and_then(|file| file.sync_all()).map_err(|e| io_err("syncing directory", dir, e))
}

fn write_generations<'a>(
    root: &ShelfRoot,
    gens: impl IntoIterator<Item = &'a GenerationRecord>,
    alloc: Alloc<'_>,
) -> Result<(), BinShelfError> {
    let path = root.generations_path();
    let bins = root.bins_dir();
    let tmp = temp_path(&bins, BINS_GENERATIONS);
    let mut file = fs::File::create_new(&tmp).map_err(|e| io_err("creating temporary history", &tmp, e))?;
    let write = || -> Result<(), BinShelfError> {
        for generation in gens {
            let line = json_encode(&generation.to_json(alloc), alloc)?;
            file.write_all(line.as_bytes()).and_then(|()| file.write_all(b"\n"))
                .map_err(|e| io_err("writing history", &tmp, e))?;
        }
        file.sync_all().map_err(|e| io_err("syncing history", &tmp, e))
    };
    if let Err(e) = write() {
        if let Err(clean) = fs::remove_file(&tmp) {
            bstd::error::ignored(clean, BinShelfIgnore::TempCleanup);
        }
        return Err(e);
    }
    drop(file);
    publish(&tmp, &path)?;
    sync_dir(&bins)
}

fn write_snapshot_file(dir: &Path, name: &str, bytes: &[u8], mode: u32) -> Result<(), BinShelfError> {
    let path = dir.join(name);
    let mut file = fs::File::create_new(&path).map_err(|e| io_err("creating snapshot file", &path, e))?;
    file.write_all(bytes).map_err(|e| io_err("writing snapshot file", &path, e))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        file.set_permissions(fs::Permissions::from_mode(mode))
            .map_err(|e| io_err("setting snapshot file permissions", &path, e))?;
    }
    #[cfg(not(unix))]
    let _ = mode;
    file.sync_all().map_err(|e| io_err("syncing snapshot file", &path, e))
}

fn stage_snapshot(
    root: &ShelfRoot,
    generation: &GenerationRecord,
    binary: &[u8],
    launcher: Option<&[u8]>,
    shim: Option<&[u8]>,
    alloc: Alloc<'_>,
) -> Result<(), BinShelfError> {
    let bins = root.bins_dir();
    let dst = root.snapshot(generation.hash());
    let stage = temp_path(&bins, generation.hash());
    fs::create_dir(&stage).map_err(|e| io_err("creating snapshot staging directory", &stage, e))?;
    let stage_and_publish = || -> Result<(), BinShelfError> {
        write_snapshot_file(&stage, BLAZE_BIN, binary, 0o555)?;
        if let Some(bytes) = launcher {
            write_snapshot_file(&stage, LAUNCHER_BIN, bytes, 0o555)?;
        }
        if let Some(bytes) = shim {
            write_snapshot_file(&stage, FACT_SHIM_BIN, bytes, 0o555)?;
        }
        let meta = json_encode(&generation.to_json(alloc), alloc)?;
        write_snapshot_file(&stage, BINS_META, meta.as_bytes(), 0o444)?;
        sync_dir(&stage)?;
        fs::rename(&stage, &dst).map_err(|e| io_err("publishing snapshot", &dst, e))?;
        sync_dir(&bins)
    };
    if let Err(e) = stage_and_publish() {
        if let Err(clean) = fs::remove_dir_all(&stage) {
            bstd::error::ignored(clean, BinShelfIgnore::TempCleanup);
        }
        return Err(e);
    }
    Ok(())
}

fn wire_bin(root: &ShelfRoot, snapshot: &Path) -> Result<(), BinShelfError> {
    let bin = root.bin_dir();
    fs::create_dir_all(&bin).map_err(|e| io_err("creating bin directory", &bin, e))?;
    for name in [BLAZE_BIN, LAUNCHER_BIN, FACT_SHIM_BIN] {
        let target = Path::new("..").join(BINS).join(BINS_CURRENT).join(name);
        let link = bin.join(name);
        if name == BLAZE_BIN || snapshot.join(name).is_file() {
            if fs::read_link(&link).is_ok_and(|existing| existing == target) {
                continue;
            }
            atomic_replace_symlink_with_fault(&bin, name, &target, SwitchFault::None)?;
        } else if fs::read_link(&link).is_ok_and(|existing| existing == target) {
            fs::remove_file(&link).map_err(|e| io_err("removing inactive companion symlink", &link, e))?;
        }
    }
    sync_dir(&bin)
}

// An existing generation is immutable. Before changing history or activation,
// compare the files on disk with the recorded full digests, not just the directory name.
fn snapshot_contents(
    snapshot: &Path,
    binary_blake3: &str,
    recorded: Option<&GenerationRecord>,
    supplied_launcher: Option<&[u8]>,
    supplied_shim: Option<&[u8]>,
) -> Result<(Option<String>, Option<String>), BinShelfError> {
    for name in [BLAZE_BIN, LAUNCHER_BIN, FACT_SHIM_BIN] {
        let path = snapshot.join(name);
        match fs::symlink_metadata(&path) {
            Ok(meta) if meta.is_file() => {}
            Ok(_) => return Err(BinShelfError::SnapshotConflict(path)),
            Err(e) if e.kind() == io::ErrorKind::NotFound && name != BLAZE_BIN => {}
            Err(e) => return Err(io_err("checking snapshot file", &path, e)),
        }
    }
    if hash_str(&digest(&read_binary(&snapshot.join(BLAZE_BIN))?)) != binary_blake3 {
        return Err(BinShelfError::SnapshotConflict(snapshot.to_path_buf()));
    }
    let launcher_bytes = read_optional(&snapshot.join(LAUNCHER_BIN))?;
    let launcher = launcher_bytes.as_deref().map(|bytes| String::from(hash_str(&digest(bytes))));
    let shim_bytes = read_optional(&snapshot.join(FACT_SHIM_BIN))?;
    let shim = shim_bytes.as_deref().map(|bytes| String::from(hash_str(&digest(bytes))));
    if let Some(previous) = recorded {
        // A legacy generation can acquire a digest only on re-promotion with matching bytes.
        let supplied_match = previous.fact_shim_blake3.is_none() && shim_bytes.as_deref() == supplied_shim;
        if previous.binary_blake3 != binary_blake3 || previous.launcher_blake3 != launcher
            || (previous.fact_shim_blake3 != shim && !supplied_match)
        {
            return Err(BinShelfError::SnapshotConflict(snapshot.to_path_buf()));
        }
    } else if launcher_bytes.as_deref() != supplied_launcher
        || shim_bytes.as_deref() != supplied_shim
    {
        // An orphaned snapshot has no history to authenticate its companions.
        return Err(BinShelfError::SnapshotConflict(snapshot.to_path_buf()));
    }
    Ok((launcher, shim))
}

fn activate(
    root: &ShelfRoot,
    hash: &ShortHash,
    current: Option<&ShortHash>,
    fault: SwitchFault,
) -> Result<(), BinShelfError> {
    let name = hash_str(hash);
    let snapshot = root.snapshot(name);
    let binary = snapshot.join(BLAZE_BIN);
    match fs::symlink_metadata(&snapshot) {
        Ok(meta) if meta.is_dir() => {}
        Ok(_) => return Err(BinShelfError::MissingSnapshotDir(snapshot)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Err(BinShelfError::MissingSnapshotDir(snapshot)),
        Err(e) => return Err(io_err("checking activation directory", &snapshot, e)),
    }
    match fs::metadata(&binary) {
        Ok(meta) if meta.is_file() => {}
        Ok(_) => return Err(BinShelfError::MissingSnapshotDir(snapshot)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Err(BinShelfError::MissingSnapshotDir(snapshot)),
        Err(e) => return Err(io_err("checking activation binary", &binary, e)),
    }
    let bins = root.bins_dir();
    if current != Some(hash) {
        if let Some(old) = current {
            atomic_replace_symlink_with_fault(&bins, BINS_PREVIOUS, Path::new(hash_str(old)), SwitchFault::None)?;
        }
        atomic_replace_symlink_with_fault(&bins, BINS_CURRENT, Path::new(name), fault)?;
        sync_dir(&bins)?;
    }
    wire_bin(root, &snapshot)
}

struct PromoteOpts<'a> {
    blaze: &'a Path,
    launcher: Option<&'a Path>,
    fact_shim: Option<&'a Path>,
    version: &'a str,
    src_rev: &'a str,
    store_format: u32,
    created_at: u64,
    verified: bool,
    pinned: bool,
}

struct PromoteOutcome {
    generation: GenerationRecord,
    already_present: bool,
}

fn read_binary(path: &Path) -> Result<Vec<u8>, BinShelfError> {
    fs::read(path).map_err(|e| io_err("reading binary", path, e))
}

fn promote_generation(root: &ShelfRoot, opts: PromoteOpts<'_>, alloc: Alloc<'_>) -> Result<PromoteOutcome, BinShelfError> {
    let binary = read_binary(opts.blaze)?;
    let launcher = opts.launcher.map(read_binary).transpose()?;
    let shim = opts.fact_shim.map(read_binary).transpose()?;
    let binary_digest = digest(&binary);
    let binary_blake3 = hash_str(&binary_digest);
    let short_hash = binary_blake3.get(..SNAPSHOT_HASH_HEX_LEN).and_then(parse_hash_name)
        .ok_or(BinShelfError::InvalidDigest)?;
    let snapshot = root.snapshot(hash_str(&short_hash));

    let _lock = root.lock()?;
    let (mut gens, current) = list_generations(root, alloc)?;
    let (exists, (launcher_blake3, fact_shim_blake3)) = match fs::symlink_metadata(&snapshot) {
        Ok(meta) if meta.is_dir() => {
            let previous = latest_for_hash(&gens, &short_hash);
            (true, snapshot_contents(&snapshot, binary_blake3, previous, launcher.as_deref(), shim.as_deref())?)
        }
        Ok(_) => return Err(BinShelfError::MissingSnapshotDir(snapshot)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => {
            (false, (
                launcher.as_deref().map(|bytes| String::from(hash_str(&digest(bytes)))),
                shim.as_deref().map(|bytes| String::from(hash_str(&digest(bytes)))),
            ))
        }
        Err(e) => return Err(io_err("checking snapshot", &snapshot, e)),
    };
    if exists && current == Some(short_hash) {
        let latest = gens.iter().enumerate().rev().find(|(_, generation)| generation.short_hash == short_hash);
        if let Some((index, _)) = latest.filter(|(_, generation)| {
            generation.verified == opts.verified && generation.pinned == opts.pinned
                && generation.fact_shim_blake3 == fact_shim_blake3
        }) {
            activate(root, &short_hash, current.as_ref(), SwitchFault::None)?;
            return Ok(PromoteOutcome { generation: gens.remove(index), already_present: true });
        }
    }

    let gen_id = gens.last().map_or(0, |generation| generation.gen_id).checked_add(1).ok_or(BinShelfError::GenerationIdExhausted)?;
    let generation = GenerationRecord {
        gen_id,
        short_hash,
        binary_blake3: String::from(binary_blake3),
        launcher_blake3,
        fact_shim_blake3,
        version: String::from(opts.version),
        src_rev: String::from(opts.src_rev),
        store_format: opts.store_format,
        created_at: opts.created_at,
        verified: opts.verified,
        pinned: opts.pinned,
    };

    if !exists {
        stage_snapshot(root, &generation, &binary, launcher.as_deref(), shim.as_deref(), alloc)?;
    }
    write_generations(root, gens.iter().chain(core::iter::once(&generation)), alloc)?;
    activate(root, &short_hash, current.as_ref(), SwitchFault::None)?;
    Ok(PromoteOutcome { generation, already_present: false })
}

fn use_generation(root: &ShelfRoot, selector: &str, alloc: Alloc<'_>) -> Result<GenerationRecord, BinShelfError> {
    switch_generation(root, Some(selector), SwitchFault::None, alloc)
}

fn rollback_generation(root: &ShelfRoot, alloc: Alloc<'_>) -> Result<GenerationRecord, BinShelfError> {
    switch_generation(root, None, SwitchFault::None, alloc)
}

fn switch_generation(root: &ShelfRoot, selector: Option<&str>, fault: SwitchFault, alloc: Alloc<'_>) -> Result<GenerationRecord, BinShelfError> {
    let _lock = root.lock()?;
    let (mut gens, current) = list_generations(root, alloc)?;
    let generation = match selector {
        Some(selector) => resolve_selector(&gens, selector)?,
        None => select_rollback_target(&gens, current.as_ref()).ok_or(BinShelfError::NoRollbackTarget)?,
    };
    let index = gens.binary_search_by_key(&generation.gen_id, |entry| entry.gen_id)
        .map_err(|_| BinShelfError::GenerationNotFound(std::format!("{}", generation.gen_id)))?;
    let snapshot = root.snapshot(generation.hash());
    match fs::symlink_metadata(&snapshot) {
        Ok(meta) if meta.is_dir() => {}
        Ok(_) => return Err(BinShelfError::MissingSnapshotDir(snapshot)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Err(BinShelfError::MissingSnapshotDir(snapshot)),
        Err(e) => return Err(io_err("checking snapshot", &snapshot, e)),
    }
    drop(snapshot_contents(&snapshot, &generation.binary_blake3, Some(generation), None, None)?);
    activate(root, &generation.short_hash, current.as_ref(), fault)?;
    Ok(gens.remove(index))
}

struct GcOutcome {
    retained_hashes: Vec<String>,
    evicted_hashes: Vec<String>,
    evicted_generations: usize,
}

/// Both GC commands keep the writer lock alive until the last snapshot removal.
pub(crate) struct ShelfGc {
    _lock: Option<fs::File>,
    retained_hashes: Vec<String>,
    evicted_generations: usize,
}

impl ShelfGc {
    pub(crate) fn for_home(home: crate::store::HomeRoot<'_>, dry_run: bool, alloc: Alloc<'_>) -> Result<Self, BinShelfError> {
        Self::prepare(&ShelfRoot::from_blaze_dir(home.store_dir()), DEFAULT_KEEP_RECENT, dry_run, alloc)
    }

    fn prepare(root: &ShelfRoot, keep_verified: usize, dry_run: bool, alloc: Alloc<'_>) -> Result<Self, BinShelfError> {
        // A dry run must not create either the shelf or a writer lock.
        let lock = if dry_run { None } else { Some(root.lock()?) };
        let current = root.current()?;
        let Some(history) = read_generations(root, alloc)? else {
            let retained_hashes = legacy_retention(root, keep_verified, current.as_ref())?;
            return Ok(Self { _lock: lock, retained_hashes, evicted_generations: 0 });
        };
        let previous = read_link_hash(&root.bins_dir(), BINS_PREVIOUS)?;
        let plan = plan_gc_retention(&history, current.as_ref(), previous.as_ref(), keep_verified);
        // Commit history first. An interrupted sweep leaves only unreferenced directories.
        if !dry_run && !plan.evicted_gens.is_empty() {
            write_generations(root, plan.kept_gens, alloc)?;
        }
        Ok(Self { _lock: lock, retained_hashes: plan.retained_hashes, evicted_generations: plan.evicted_gens.len() })
    }

    pub(crate) fn retains(&self, hash: &str) -> bool {
        self.retained_hashes.binary_search_by(|name| name.as_str().cmp(hash)).is_ok()
    }
}

fn gc_generations(root: &ShelfRoot, keep_verified: usize, dry_run: bool, alloc: Alloc<'_>) -> Result<GcOutcome, BinShelfError> {
    let gc = ShelfGc::prepare(root, keep_verified, dry_run, alloc)?;
    let bins = root.bins_dir();
    let mut evicted_hashes: Vec<_> = snapshot_dirs(&bins)?.into_iter().map(|(name, _)| name)
        .filter(|name| !gc.retains(name)).collect();
    evicted_hashes.sort_unstable();
    if !dry_run {
        for hash in &evicted_hashes {
            let path = root.snapshot(hash);
            match fs::remove_dir_all(&path) {
                Ok(()) => {}
                Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                Err(e) => return Err(io_err("removing evicted snapshot", &path, e)),
            }
        }
        sync_dir(&bins)?;
    }
    Ok(GcOutcome { retained_hashes: gc.retained_hashes, evicted_hashes, evicted_generations: gc.evicted_generations })
}

/// Resolves `blaze_exe` to its canonical immutable CAS shelf binary path whenever available:
/// 1. Resolves any symlinks (e.g. `<blaze_home>/bins/current/blaze` -> `<blaze_home>/bins/<16-hex>/blaze`)
///    and relative paths (e.g. `target/release/blaze`) via `std::fs::canonicalize`.
/// 2. If the canonical path is NOT already under `<blaze_home>/bins/<16-hex>/blaze`, checks
///    whether a matching immutable snapshot exists at `<blaze_home>/bins/<hash(blaze_exe)>/blaze`
///    and pins to that immutable CAS path so upgrading `blaze` never breaks older `--jit` binaries.
/// 3. Falls back cleanly to the canonical absolute path (or `blaze_exe` unchanged if not on disk,
///    such as in simulated unit tests).
#[cfg(all(test, unix))]
fn resolve_canonical_blaze<'a>(
    blaze_exe: &str,
    home_root: crate::store::HomeRoot<'_>,
    alloc: Alloc<'a>,
) -> Guarded<'a, CapString> {
    let copy = |text: &str| with alloc = alloc { guard(CapString::from_str(text), alloc) };
    let exe_path = std::path::Path::new(blaze_exe);
    let canonical = std::fs::canonicalize(exe_path).ok();
    let active_path = canonical.as_deref().unwrap_or(exe_path);

    let bins_dir = ShelfRoot::from_blaze_dir(home_root.store_dir()).bins_dir();
    let canonical_bins = std::fs::canonicalize(&bins_dir).unwrap_or(bins_dir);

    // Already inside `<store_home>/.blaze/bins/<16-hex>/blaze` -> immutable CAS path!
    if let Ok(rel) = active_path.strip_prefix(&canonical_bins) {
        let mut comps = rel.components();
        if let (Some(std::path::Component::Normal(hash_os)), Some(std::path::Component::Normal(leaf_os)), None) =
            (comps.next(), comps.next(), comps.next())
        {
            if hash_os.to_str().map_or(false, is_snapshot_hash_name) && leaf_os == BLAZE_BIN {
                if let Some(s) = active_path.to_str() {
                    return copy(s);
                }
            }
        }
    }

    // If `active_path` exists as a regular file and an identical immutable CAS snapshot exists
    // under `<store_home>/.blaze/bins/<hash>/blaze`, pin to the immutable snapshot.
    if let Ok(bytes) = std::fs::read(active_path) {
        let hash = snapshot_hash_of_bytes(&bytes);
        let hash_str = hash_str(&hash);
        let cas_bin = canonical_bins.join(hash_str).join(BLAZE_BIN);
        if cas_bin.is_file() {
            if let Some(s) = cas_bin.to_str() {
                return copy(s);
            }
        }
    }

    if let Some(s) = canonical.as_deref().and_then(Path::to_str) {
        return copy(s);
    }
    copy(blaze_exe)
}


/// Builds the synthetic `blaze build` argv used by `blaze self upgrade`.
fn self_upgrade_build_argv<'a>(
    dir: Option<&'a str>,
    hot: bool,
    fast_dev: bool,
    pgo_profile: Option<&'a str>,
    output: &'a str,
    alloc: Alloc<'a>,
) -> crate::guarded::Scratch<'a, &'a str> {
    with alloc = alloc {
        let mut words = crate::guarded::Scratch::with_capacity(14);
        words.push("blaze");
        words.push("build");
        if let Some(d) = dir {
            words.push(d);
        }
        words.push("-p");
        words.push("blaze-cli");
        words.push("--bin");
        words.push("blaze");
        if hot {
            words.push("--bundle=hot");
            words.push("--fast-dev");
        } else {
            words.push("--bundle=all");
            if fast_dev {
                words.push("--fast-dev");
            }
        }
        if let Some(pgo) = pgo_profile {
            words.push("--pgo-profile");
            words.push(pgo);
        }
        words.push("-o");
        words.push(output);
        words
    }
}

#[expect(clippy::too_many_arguments, reason = "top-level self command entry takes explicit CLI capabilities for self upgrade/promote")]
pub(crate) fn run_self_command(
    cx: &bstd::Cx,
    args: &bstd::args::Args,
    bstd_fs: &bstd::fs::Fs,
    env: Option<&bstd::env::Env>,
    net: Option<&bstd::net::Net>,
    host: &bstd::host::Host,
    clock: &bstd::clock::Clock,
    rng: &mut bstd::rng::Rng,
    out: &bstd::out::Out,
    err: &bstd::out::Out,
    phases: &mut crate::phases::Phases,
    heap: &'static blaze_own::Heap,
) -> Result<bstd::entry::Status, crate::CliError> {
    use blaze_cli_spec::blaze_app::BLAZE_APP;
    use bstd::cli::{ParseOutcome, format_help_with_path_into, parse_in};
    use bstd::entry::Status;
    use crate::CliError;

    let frame = cx.frame();
    let alloc = frame.arena().alloc();
    let argv = with alloc = alloc {
        let mut argv = crate::guarded::guard(blaze_own::cap::Vec::new(), alloc);
        argv.0.try_extend_from_iter(args.each())
            .map_err(|_| CliError::Text { what: "the blaze self arguments exceeded the command frame" })?;
        argv
    };
    let erased = blaze_own::Erased::new(frame);
    let help = |command: &bstd::cli::CommandSpec<'_>, path: &[&str]| -> Result<Status, CliError> {
        let mut buf = blaze_own::String::new_in(frame);
        if let Err(err) = format_help_with_path_into(command, path, out.is_terminal(), &mut buf) {
            bstd::error::ignored(err, BinShelfIgnore::HelpFormat);
        }
        out.write_all(cx, buf.as_bytes())?;
        out.flush(cx)?;
        Ok(Status::OK)
    };
    let parsed = match parse_in(&BLAZE_APP, argv.0.as_slice().get(1..).unwrap_or(&[]), erased.handle())
        .map_err(crate::parse_error_to_cli)?
    {
        ParseOutcome::Matched(parsed) => parsed,
        ParseOutcome::Help { command, path } => return help(command, path.as_slice()),
        ParseOutcome::Version { name, version } => {
            out.line(cx, format_args!("{name} {version}"))?;
            out.flush(cx)?;
            return Ok(Status::OK);
        }
    };
    let path = parsed.command_path();
    let action = match path {
        ["blaze", "self"] => {
            let command = BLAZE_APP.subcommands.iter().find(|sub| sub.name == "self")
                .ok_or(CliError::Usage("missing blaze self command specification"))?;
            return help(command.spec, path);
        }
        ["blaze", "self", action] => *action,
        _ => return Err(CliError::Usage("expected a blaze self command")),
    };

    let root = if let Some(dir) = crate::blaze_home(env)? {
        ShelfRoot::from_blaze_dir(PathBuf::from(dir))
    } else {
        let home = crate::user_home(env)?.filter(|home| !home.is_empty())
            .ok_or_else(|| CliError::Usage("blaze self requires BLAZE_HOME or a user home directory"))?;
        ShelfRoot::from_user_home(Path::new(home))
    };
    let shelf_error = |error| CliError::SelfShelf(blaze_own::Box::new_in(error, heap.alloc()));
    let positionals = parsed.pre_passthrough_positionals();
    let json = parsed.flag("json");
    let output = match action {
        "upgrade" => {
            let hot = parsed.flag("hot");
            let fast_dev = parsed.flag("fast-dev");
            let pgo_profile = parsed.opt("pgo-profile");
            let dir = positionals.first().copied();
            let seq = TEMP_SEQ.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
            let stage_dir = root.bins_dir().join(".tmp-upgrade");
            fs::create_dir_all(&stage_dir).map_err(|source| shelf_error(BinShelfError::Io {
                what: "creating self-upgrade staging directory",
                path: stage_dir.clone(),
                source,
            }))?;
            let staged_bin = stage_dir.join(std::format!("blaze-upgrade-{seq}"));
            let staged_str = staged_bin.to_str().ok_or_else(|| {
                CliError::Usage("self upgrade staging path is not valid UTF-8")
            })?;
            let build_words = self_upgrade_build_argv(dir, hot, fast_dev, pgo_profile, staged_str, alloc);
            let build_list = bstd::args::ArgList::from_slices_in(build_words.as_slice(), heap.shared());
            let build_args = bstd::args::Args::from_list(build_list);
            let status = crate::build::command(
                cx,
                &build_args,
                bstd_fs,
                env,
                net,
                host,
                clock,
                rng,
                out,
                err,
                phases,
                heap,
            )?;
            if status != Status::OK {
                if let Err(rm_err) = fs::remove_file(&staged_bin) {
                    bstd::error::ignored(rm_err, BinShelfIgnore::TempCleanup);
                }
                return Ok(status);
            }
            let launcher = match host.exe() {
                Ok(exe) => {
                    let sibling = Path::new(&*exe).with_file_name(LAUNCHER_BIN);
                    match fs::metadata(&sibling) {
                        Ok(meta) => meta.is_file().then_some(sibling),
                        Err(e) if e.kind() == io::ErrorKind::NotFound => None,
                        Err(error) => {
                            bstd::error::ignored(error, BinShelfIgnore::LauncherUnavailable);
                            None
                        }
                    }
                }
                Err(error) => {
                    bstd::error::ignored(error, BinShelfIgnore::LauncherUnavailable);
                    None
                }
            };
            let [b0, b1, b2, b3] = crate::producers::compiler_source_tag();
            let src_rev = std::format!("src-{b0:02x}{b1:02x}{b2:02x}{b3:02x}");
            let promoted = promote_generation(&root, PromoteOpts {
                blaze: staged_bin.as_path(),
                launcher: launcher.as_deref(),
                fact_shim: None,
                version: crate::BLAZE_VERSION.trim(),
                src_rev: src_rev.as_str(),
                store_format: blaze_cas::plain::FORMAT,
                created_at: clock.wall().secs(),
                verified: true,
                pinned: parsed.flag("pin"),
            }, alloc);
            if let Err(rm_err) = fs::remove_file(&staged_bin) {
                bstd::error::ignored(rm_err, BinShelfIgnore::TempCleanup);
            }
            let promoted = promoted.map_err(shelf_error)?;
            let generation = promoted.generation;
            if json {
                Some(json_object([
                    ("generation", generation.to_json(alloc)),
                    ("hot", Value::Bool(hot)),
                    ("fast_dev", Value::Bool(hot || fast_dev)),
                    ("already_present", Value::Bool(promoted.already_present)),
                ], alloc))
            } else {
                let mode = if hot { "hot-bundle" } else { "full-bundle" };
                let verb = if promoted.already_present { "Already active" } else { "Upgraded to" };
                out.line(cx, format_args!("{verb} generation #{} ({}, {mode})", generation.gen_id, generation.hash()))?;
                None
            }
        }
        "promote" => {
            let blaze = Path::new(positionals.first().copied().ok_or_else(|| CliError::Usage("self promote requires BLAZE_BIN"))?);
            let sibling = blaze.with_file_name(LAUNCHER_BIN);
            let launcher = parsed.opt("launcher").map(Path::new).or_else(|| {
                (blaze.file_name().map_or(false, |name| name == BLAZE_BIN) && sibling.is_file()).then_some(sibling.as_path())
            });
            let source_tag;
            let src_rev = match parsed.opt("src-rev").or(option_env!("BLAZE_GIT_SHA").filter(|sha| !sha.is_empty())) {
                Some(rev) => rev,
                None => {
                    let [b0, b1, b2, b3] = crate::producers::compiler_source_tag();
                    source_tag = std::format!("src-{b0:02x}{b1:02x}{b2:02x}{b3:02x}");
                    source_tag.as_str()
                }
            };
            let store_format = parsed.opt("store-format").map(str::parse::<u32>).transpose()
                .map_err(|_| CliError::Usage("--store-format requires an unsigned 32-bit integer"))?
                .unwrap_or(blaze_cas::plain::FORMAT);
            let promoted = promote_generation(&root, PromoteOpts {
                blaze,
                launcher,
                fact_shim: parsed.opt("fact-shim").map(Path::new),
                version: parsed.opt("version").unwrap_or(crate::BLAZE_VERSION.trim()),
                src_rev,
                store_format,
                created_at: clock.wall().secs(),
                verified: parsed.flag("verified"),
                pinned: parsed.flag("pin"),
            }, alloc).map_err(shelf_error)?;
            let generation = promoted.generation;
            if json {
                Some(json_object([("generation", generation.to_json(alloc)), ("already_present", Value::Bool(promoted.already_present))], alloc))
            } else {
                let verb = if promoted.already_present { "Already active" } else { "Promoted" };
                out.line(cx, format_args!("{verb} generation #{} ({})", generation.gen_id, generation.hash()))?;
                None
            }
        }
        "list" => {
            let (gens, current) = list_generations(&root, alloc).map_err(shelf_error)?;
            let active = current.as_ref().and_then(|hash| latest_for_hash(&gens, hash));
            if json {
                let mut rows = blaze_own::Vec::try_with_capacity_in(gens.len(), alloc)
                    .map_err(|_| CliError::Text { what: "the generation list exceeded the command frame" })?;
                rows.extend(gens.iter().map(|generation| generation.to_json(alloc)));
                Some(json_object([
                    ("current_hash", current.as_ref().map_or(Value::Null, |hash| json_text(hash_str(hash), alloc))),
                    ("current_gen_id", active.map_or(Value::Null, |generation| json_number(generation.gen_id))),
                    ("generations", Value::List(rows)),
                ], alloc))
            } else {
                let version_width = gens.iter().map(|generation| generation.version.len()).max().unwrap_or(0).max(7);
                let rev_width = gens.iter().map(|generation| generation.src_rev.len()).max().unwrap_or(0).max(7);
                let id_width = gens.last().map_or(3, |generation| generation.gen_id.to_string().len().max(3));
                out.line(cx, format_args!(
                    "{:<id_width$}  {:<16}  {:<version_width$}  {:<rev_width$}  {:<8}  CURRENT",
                    "GEN", "HASH", "VERSION", "SRC_REV", "VERIFIED"
                ))?;
                for generation in &gens {
                    let marker = if active.map_or(false, |a| a.gen_id == generation.gen_id) { "*" } else { "" };
                    let verified = if generation.verified { "yes" } else { "no" };
                    out.line(cx, format_args!(
                        "{:<id_width$}  {}  {:<version_width$}  {:<rev_width$}  {:<8}  {marker}",
                        generation.gen_id, generation.hash(), generation.version, generation.src_rev, verified
                    ))?;
                }
                None
            }
        }
        "use" | "rollback" => {
            let (generation, verb) = if action == "use" {
                let selector = positionals.first().copied().ok_or_else(|| CliError::Usage("self use requires a generation selector"))?;
                (use_generation(&root, selector, alloc).map_err(shelf_error)?, "Activated")
            } else {
                (rollback_generation(&root, alloc).map_err(shelf_error)?, "Rolled back to")
            };
            if json {
                Some(generation.to_json(alloc))
            } else {
                out.line(cx, format_args!("{verb} generation #{} ({})", generation.gen_id, generation.hash()))?;
                None
            }
        }
        "gc" => {
            let keep = parsed.opt("keep").map(str::parse::<usize>).transpose()
                .map_err(|_| CliError::Usage("--keep requires a nonnegative integer"))?
                .unwrap_or(DEFAULT_KEEP_RECENT);
            let dry_run = parsed.flag("dry-run");
            let result = gc_generations(&root, keep, dry_run, alloc).map_err(shelf_error)?;
            if json {
                Some(json_object([
                    ("dry_run", Value::Bool(dry_run)),
                    ("retained_hashes", json_hashes(&result.retained_hashes, alloc)?),
                    ("evicted_hashes", json_hashes(&result.evicted_hashes, alloc)?),
                    ("evicted_generations", json_number(bstd::int::Cast::<usize, u64>::widen(result.evicted_generations))),
                ], alloc))
            } else {
                let verb = if dry_run { "Would remove" } else { "Removed" };
                out.line(cx, format_args!("{verb} {} snapshots and {} generation records. {} snapshots retained.",
                    result.evicted_hashes.len(), result.evicted_generations, result.retained_hashes.len()))?;
                if dry_run {
                    for hash in &result.evicted_hashes {
                        out.line(cx, format_args!("  {hash}"))?;
                    }
                }
                None
            }
        }
        _ => return Err(CliError::Usage("unknown blaze self command")),
    };
    if let Some(value) = output {
        let text = json_encode(&value, alloc).map_err(shelf_error)?;
        out.line(cx, format_args!("{text}"))?;
    }
    out.flush(cx)?;
    Ok(Status::OK)
}

fn json_hashes<'a>(hashes: &[String], alloc: Alloc<'a>) -> Result<Json<'a>, crate::CliError> {
    let mut list = blaze_own::Vec::try_with_capacity_in(hashes.len(), alloc)
        .map_err(|_| crate::CliError::Text { what: "the snapshot hash list exceeded the command frame" })?;
    list.extend(hashes.iter().map(|hash| json_text(hash, alloc)));
    Ok(Value::List(list))
}

#[cfg(all(test, unix))]
mod tests {
    use std::os::unix::fs::PermissionsExt as _;

    use blaze_sim::{Broke, Config as SimConfig, Tape};

    use super::*;

    fn test_alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    fn write_bin(dir: &Path, name: &str, bytes: &[u8]) -> PathBuf {
        let path = dir.join(name);
        fs::write(&path, bytes).expect("write test binary");
        path
    }

    fn promote_test(
        root: &ShelfRoot,
        blaze: &Path,
        launcher: Option<&Path>,
        version: &str,
        src_rev: &str,
        created_at: u64,
        verified: bool,
        pinned: bool,
    ) -> PromoteOutcome {
        promote_generation(
            root,
            PromoteOpts {
                blaze,
                launcher,
                fact_shim: None,
                version,
                src_rev,
                store_format: blaze_cas::plain::FORMAT,
                created_at,
                verified,
                pinned,
            },
            test_alloc(),
        )
        .expect("promote generation")
    }

    #[test]
    fn promote_gen1_then_gen2_keeps_gen1_immutable_and_flips_current_atomically() {
        let alloc = test_alloc();
        let base = blaze_core::temp::TempDir::for_test("blaze-bin-shelf-promote-");
        let root = ShelfRoot::from_user_home(base.join("home").as_path());
        let stage = base.join("stage");
        fs::create_dir_all(&stage).expect("mkdir stage");

        let b1 = write_bin(&stage, "blaze-1", b"blaze-binary-v1-payload");
        let l1 = write_bin(&stage, "launcher-1", b"launcher-v1");
        let p1 = promote_test(&root, &b1, Some(&l1), "0.2-dev", "src-11111111", 1000, true, false);
        assert!(!p1.already_present);
        assert!(p1.generation.gen_id == 1);

        let snap1 = root.snapshot(p1.generation.hash());
        assert!(fs::metadata(snap1.join(BLAZE_BIN)).expect("stat blaze").permissions().mode() & 0o777 == 0o555);
        assert!(fs::metadata(snap1.join(LAUNCHER_BIN)).expect("stat launcher").permissions().mode() & 0o777 == 0o555);
        assert!(fs::metadata(snap1.join(BINS_META)).expect("stat meta").permissions().mode() & 0o777 == 0o444);
        assert!(fs::read_link(root.bins_dir().join(BINS_CURRENT)).expect("current") == PathBuf::from(p1.generation.hash()));
        assert!(fs::read_link(root.bin_dir().join(BLAZE_BIN)).expect("bin/blaze") == PathBuf::from("../bins/current/blaze"));
        assert!(
            fs::read_link(root.bin_dir().join(LAUNCHER_BIN)).expect("bin/blaze-launcher")
                == PathBuf::from("../bins/current/blaze-launcher")
        );

        // Idempotent re-promote does not mutate snapshot #1 or create duplicate gen.
        let l1_tamper = write_bin(&stage, "launcher-tamper", b"tampered-launcher");
        let p1_dup = promote_test(&root, &b1, Some(&l1_tamper), "0.2-dev", "src-11111111", 1001, true, false);
        assert!(p1_dup.already_present);
        assert!(p1_dup.generation.gen_id == 1);
        assert!(fs::read(snap1.join(LAUNCHER_BIN)).expect("read immutable launcher") == b"launcher-v1");

        // Promote gen #2: gen #1 stays immutable, current flips atomically, previous -> gen #1.
        let b2 = write_bin(&stage, "blaze-2", b"blaze-binary-v2-payload");
        let l2 = write_bin(&stage, "launcher-2", b"launcher-v2");
        let p2 = promote_test(&root, &b2, Some(&l2), "0.2-dev", "src-22222222", 2000, true, false);
        assert!(!p2.already_present);
        assert!(p2.generation.gen_id == 2);
        assert!(p1.generation.short_hash != p2.generation.short_hash);

        assert!(fs::read_link(root.bins_dir().join(BINS_CURRENT)).expect("current") == PathBuf::from(p2.generation.hash()));
        assert!(fs::read_link(root.bins_dir().join(BINS_PREVIOUS)).expect("previous") == PathBuf::from(p1.generation.hash()));
        assert!(fs::read(root.bin_dir().join(BLAZE_BIN)).expect("active blaze") == b"blaze-binary-v2-payload");
        assert!(fs::read(root.bin_dir().join(LAUNCHER_BIN)).expect("active launcher") == b"launcher-v2");
        assert!(fs::read(snap1.join(BLAZE_BIN)).expect("gen1 blaze untouched") == b"blaze-binary-v1-payload");

        let (gens, cur) = list_generations(&root, alloc).expect("list");
        assert!(gens.len() == 2);
        assert!(cur == Some(p2.generation.short_hash));
    }

    #[test]
    fn rollback_flips_back_to_prior_verified_and_preserves_forward_use() {
        let alloc = test_alloc();
        let base = blaze_core::temp::TempDir::for_test("blaze-bin-shelf-rollback-");
        let root = ShelfRoot::from_user_home(base.join("home").as_path());
        let stage = base.join("stage");
        fs::create_dir_all(&stage).expect("mkdir stage");

        // No generations -> rollback fails cleanly.
        assert!(matches!(rollback_generation(&root, alloc), Err(BinShelfError::NoRollbackTarget)));

        let b1 = write_bin(&stage, "blaze-1", b"compiler-v1");
        let b2 = write_bin(&stage, "blaze-2", b"compiler-v2-unverified");
        let b3 = write_bin(&stage, "blaze-3", b"compiler-v3");

        let p1 = promote_test(&root, &b1, None, "0.2-dev", "src-aaaa0001", 100, true, false);
        assert!(matches!(rollback_generation(&root, alloc), Err(BinShelfError::NoRollbackTarget)));

        let _p2 = promote_test(&root, &b2, None, "0.2-dev", "src-aaaa0002", 200, false, false);
        let p3 = promote_test(&root, &b3, None, "0.2-dev", "src-aaaa0003", 300, true, false);

        // Rollback skips unverified #2 and lands on verified #1 in 1 step.
        let rolled = rollback_generation(&root, alloc).expect("rollback to #1");
        assert!(rolled.gen_id == 1);
        assert!(rolled.short_hash == p1.generation.short_hash);
        assert!(fs::read(root.bin_dir().join(BLAZE_BIN)).expect("active after rollback") == b"compiler-v1");

        // No prior verified generation before #1 -> fails cleanly without ping-ponging.
        assert!(matches!(rollback_generation(&root, alloc), Err(BinShelfError::NoRollbackTarget)));

        // Gen #3 is preserved intact so `use 3` goes forward again!
        let forward = use_generation(&root, "3", alloc).expect("use 3");
        assert!(forward.gen_id == 3);
        assert!(forward.short_hash == p3.generation.short_hash);
        assert!(fs::read(root.bin_dir().join(BLAZE_BIN)).expect("active after forward use") == b"compiler-v3");
    }

    #[test]
    fn use_resolves_gen_id_hash_and_src_prefixes_and_refuses_ambiguous_prefix() {
        let alloc = test_alloc();
        let base = blaze_core::temp::TempDir::for_test("blaze-bin-shelf-use-");
        let root = ShelfRoot::from_user_home(base.join("home").as_path());
        let stage = base.join("stage");
        fs::create_dir_all(&stage).expect("mkdir stage");

        let b1 = write_bin(&stage, "blaze-1", b"compiler-alpha");
        let b2 = write_bin(&stage, "blaze-2", b"compiler-beta");
        let p1 = promote_test(&root, &b1, None, "0.2-dev", "src-dead0001", 10, true, false);
        let _p2 = promote_test(&root, &b2, None, "0.2-dev", "src-dead0002", 20, true, false);

        // Unambiguous hash prefix resolves cleanly.
        let hash1_prefix = &p1.generation.binary_blake3[..8];
        let activated = use_generation(&root, hash1_prefix, alloc).expect("use by hash prefix");
        assert!(activated.gen_id == 1);

        // Unambiguous src_rev prefix resolves cleanly.
        let activated = use_generation(&root, "src-dead0002", alloc).expect("use by src_rev prefix");
        assert!(activated.gen_id == 2);

        // `#1` syntax resolves cleanly.
        let activated = use_generation(&root, "#1", alloc).expect("use #1");
        assert!(activated.gen_id == 1);

        // Ambiguous prefix shared by gen #1 and gen #2 MUST refuse loudly!
        let ambig = use_generation(&root, "src-dead", alloc);
        assert!(
            matches!(ambig, Err(BinShelfError::AmbiguousSelector { ref matches, .. }) if matches.len() == 2),
            "expected AmbiguousSelector, got {ambig:?}"
        );

        // Also test hash-prefix ambiguity directly via `resolve_selector` with synthetic records.
        let mut h1 = [b'a'; SNAPSHOT_HASH_HEX_LEN];
        h1[15] = b'1';
        let mut h2 = [b'a'; SNAPSHOT_HASH_HEX_LEN];
        h2[15] = b'2';
        let synth = [
            GenerationRecord {
                gen_id: 1,
                short_hash: h1,
                binary_blake3: std::format!("{}{}", hash_str(&h1), "0".repeat(48)),
                launcher_blake3: None,
                fact_shim_blake3: None,
                version: String::from("0.2"),
                src_rev: String::from("rev-1"),
                store_format: 7,
                created_at: 1,
                verified: true,
                pinned: false,
            },
            GenerationRecord {
                gen_id: 2,
                short_hash: h2,
                binary_blake3: std::format!("{}{}", hash_str(&h2), "0".repeat(48)),
                launcher_blake3: None,
                fact_shim_blake3: None,
                version: String::from("0.2"),
                src_rev: String::from("rev-2"),
                store_format: 7,
                created_at: 2,
                verified: true,
                pinned: false,
            },
        ];
        assert!(matches!(
            resolve_selector(&synth, "aaaa"),
            Err(BinShelfError::AmbiguousSelector { ref matches, .. }) if matches.len() == 2
        ));
        assert!(matches!(
            resolve_selector(&synth, "ffff"),
            Err(BinShelfError::GenerationNotFound(_))
        ));
    }

    #[test]
    fn gc_keep_2_protects_current_pinned_and_last_two_verified_generations() {
        let alloc = test_alloc();
        let base = blaze_core::temp::TempDir::for_test("blaze-bin-shelf-gc-");
        let home = base.join("home");
        let root = ShelfRoot::from_user_home(&home);
        let stage = base.join("stage");
        fs::create_dir_all(&stage).expect("mkdir stage");

        // Promote 5 generations:
        // #1 verified + pinned
        // #2 verified (evictable)
        // #3 verified (within last 2 verified)
        // #4 verified (within last 2 verified)
        // #5 unverified (current!)
        let mut hashes = Vec::new();
        let specs = [
            (true, true),
            (true, false),
            (true, false),
            (true, false),
            (false, false),
        ];
        for (i, (verified, pinned)) in specs.into_iter().enumerate() {
            let bin = write_bin(&stage, &std::format!("blaze-{i}"), &std::format!("payload-{i}").into_bytes());
            let out = promote_test(&root, &bin, None, "0.2-dev", &std::format!("src-000{i}"), u64::try_from(i).expect("idx"), verified, pinned);
            hashes.push(String::from(out.generation.hash()));
        }

        // Dry run predicts eviction without deleting anything.
        let dry = gc_generations(&root, 2, true, alloc).expect("gc dry-run");
        assert!(dry.evicted_hashes.as_slice() == [hashes[1].as_str()]);
        assert!(root.snapshot(&hashes[1]).is_dir());

        // Real GC evicts ONLY #2, strictly protecting #5 (current), #1 (pinned), #3 & #4 (last 2 verified).
        let gc = gc_generations(&root, 2, false, alloc).expect("gc --keep 2");
        assert!(gc.evicted_hashes.as_slice() == [hashes[1].as_str()]);
        assert!(gc.evicted_generations == 1);
        assert!(root.snapshot(&hashes[0]).is_dir(), "pinned #1 must remain");
        assert!(!root.snapshot(&hashes[1]).exists(), "evicted #2 must be removed");
        assert!(root.snapshot(&hashes[2]).is_dir(), "last-2 verified #3 must remain");
        assert!(root.snapshot(&hashes[3]).is_dir(), "last-2 verified #4 must remain");
        assert!(root.snapshot(&hashes[4]).is_dir(), "current #5 must remain");

        let retained = gc_generations(&root, 2, true, alloc).expect("retention after gc").retained_hashes;
        assert!(retained.contains(&hashes[0]));
        assert!(retained.contains(&hashes[2]));
        assert!(retained.contains(&hashes[3]));
        assert!(retained.contains(&hashes[4]));
        assert!(!retained.contains(&hashes[1]));
    }

    #[test]
    fn custom_home_gc_keeps_previous_activation_and_distinct_rollback_target() {
        let alloc = test_alloc();
        let base = blaze_core::temp::TempDir::for_test("blaze-bin-shelf-previous-");
        let dir = base.join("custom");
        let home = crate::store::HomeRoot::BlazeHome(dir.to_str().expect("utf8 home"));
        let root = ShelfRoot::from_blaze_dir(dir.clone());
        let stage = base.join("stage");
        fs::create_dir_all(&stage).expect("mkdir stage");
        for i in 1u8..=9 {
            let bin = write_bin(&stage, "blaze", &[i]);
            promote_test(&root, &bin, None, "dev", "src", u64::from(i), true, false);
        }
        let previous = use_generation(&root, "#1", alloc).expect("previous");
        let current = use_generation(&root, "#3", alloc).expect("current");
        let gc = ShelfGc::for_home(home, false, alloc).expect("prepare gc");
        assert!(gc.retains(previous.hash()));
        assert!(gc.retains(current.hash()));
        assert_eq!(gc.evicted_generations, 1); // Only #4 is unreferenced.
        drop(gc);
        gc_generations(&root, DEFAULT_KEEP_RECENT, false, alloc).expect("sweep snapshots");
        assert!(root.snapshot(previous.hash()).is_dir());
        assert_eq!(read_link_hash(&root.bins_dir(), BINS_PREVIOUS).expect("link"), Some(previous.short_hash));
        assert_eq!(rollback_generation(&root, alloc).expect("rollback").gen_id, 2);
    }

    #[test]
    fn interrupted_atomic_symlink_swap_never_leaves_current_missing() {
        let alloc = test_alloc();
        let base = blaze_core::temp::TempDir::for_test("blaze-bin-shelf-fault-");
        let root = ShelfRoot::from_user_home(base.join("home").as_path());
        let stage = base.join("stage");
        fs::create_dir_all(&stage).expect("mkdir stage");

        let b1 = write_bin(&stage, "blaze-1", b"stable-gen-1");
        let b2 = write_bin(&stage, "blaze-2", b"candidate-gen-2");
        let p1 = promote_test(&root, &b1, None, "0.2-dev", "src-0001", 1, true, false);
        let p2 = promote_test(&root, &b2, None, "0.2-dev", "src-0002", 2, true, false);

        // Switch back to #1 so current is #1.
        let _ = use_generation(&root, "1", alloc).expect("use 1");
        assert!(root.current().expect("current") == Some(p1.generation.short_hash));

        // Simulate crash/interruption right before `rename(2)` while switching to #2!
        let err = switch_generation(&root, Some("2"), SwitchFault::FailBeforeRename, alloc);
        assert!(err.is_err(), "injected fault must fail switch");

        // `current` MUST still exist and point cleanly to #1, and `bin/blaze` MUST still read #1!
        assert!(root.current().expect("current after interrupted switch") == Some(p1.generation.short_hash));
        assert!(fs::read(root.bin_dir().join(BLAZE_BIN)).expect("bin/blaze intact") == b"stable-gen-1");

        // Retrying without fault succeeds cleanly and flips to #2!
        let switched = use_generation(&root, "2", alloc).expect("retry use 2");
        assert!(switched.short_hash == p2.generation.short_hash);
        assert!(fs::read(root.bin_dir().join(BLAZE_BIN)).expect("bin/blaze after retry") == b"candidate-gen-2");
    }

    #[test]
    fn bin_shelf_dst_invariants_across_random_operations() {
        let alloc = test_alloc();
        blaze_sim::check(SimConfig::cases(24), |tape: &Tape| -> Result<(), Broke> {
            let base = blaze_core::temp::TempDir::for_test("blaze-bin-shelf-dst-");
            let root = ShelfRoot::from_user_home(base.join("home").as_path());
            let stage = base.join("stage");
            fs::create_dir_all(&stage).map_err(|e| Broke::Harness(std::format!("mkdir stage: {e}")))?;

            let mut expected_bytes: std::collections::BTreeMap<String, Vec<u8>> = std::collections::BTreeMap::new();
            let mut created_at = 100u64;

            for step in 0..16u64 {
                created_at += 1;
                let op = tape.index(6, "op");
                match op {
                    0 | 1 => {
                        let variant = tape.index(6, "variant");
                        let payload = std::format!("dst-compiler-variant-{variant}").into_bytes();
                        let bin_path = write_bin(&stage, &std::format!("blaze-{step}"), &payload);
                        let verified = tape.coin("verified");
                        let pinned = tape.coin("pinned");
                        let out = promote_generation(
                            &root,
                            PromoteOpts {
                                blaze: &bin_path,
                                launcher: None,
                                fact_shim: None,
                                version: "0.2-dev",
                                src_rev: &std::format!("src-dst-{variant}"),
                                store_format: blaze_cas::plain::FORMAT,
                                created_at,
                                verified,
                                pinned,
                            },
                            alloc,
                        )
                        .map_err(|e| Broke::Oracle(std::format!("promote failed: {e}")))?;
                        expected_bytes.entry(String::from(out.generation.hash())).or_insert(payload);
                    }
                    2 => {
                        let (gens, _) = list_generations(&root, alloc).map_err(|e| Broke::Oracle(std::format!("list: {e}")))?;
                        if !gens.is_empty() {
                            let target = &gens[tape.index(gens.len(), "target")];
                            let fault = if tape.coin("fault") { SwitchFault::FailBeforeRename } else { SwitchFault::None };
                            let sel = std::format!("{}", target.gen_id);
                            let res = switch_generation(&root, Some(&sel), fault, alloc);
                            if matches!(fault, SwitchFault::None) {
                                res.map_err(|e| Broke::Oracle(std::format!("use failed: {e}")))?;
                            }
                        }
                    }
                    3 => {
                        drop(rollback_generation(&root, alloc));
                    }
                    4 => {
                        let keep = tape.index(4, "keep");
                        let _ = gc_generations(&root, keep, false, alloc)
                            .map_err(|e| Broke::Oracle(std::format!("gc failed: {e}")))?;
                    }
                    _ => {
                        let _ = gc_generations(&root, 2, true, alloc)
                            .map_err(|e| Broke::Oracle(std::format!("gc dry-run failed: {e}")))?;
                    }
                }

                // Invariant oracle after EVERY step: if `current` is set, it MUST point to a valid
                // immutable snapshot whose `blaze` bytes match the exact original bytes ever promoted!
                let (gens, cur) = list_generations(&root, alloc).map_err(|e| Broke::Oracle(std::format!("oracle list: {e}")))?;
                if let Some(cur_hash) = cur {
                    let h = hash_str(&cur_hash);
                    let snap = root.snapshot(h);
                    if !snap.join(BLAZE_BIN).is_file() || !snap.join(BINS_META).is_file() {
                        return Err(Broke::Oracle(std::format!("current snapshot {h} missing files")));
                    }
                    let active_bytes = fs::read(root.bin_dir().join(BLAZE_BIN))
                        .map_err(|e| Broke::Oracle(std::format!("bin/blaze unreadable: {e}")))?;
                    if expected_bytes.get(h) != Some(&active_bytes) {
                        return Err(Broke::Oracle(std::format!("bin/blaze bytes drifted for {h}")));
                    }
                    for g in &gens {
                        if !root.snapshot(g.hash()).join(BLAZE_BIN).is_file() {
                            return Err(Broke::Oracle(std::format!("listed gen #{} ({}) missing snapshot dir", g.gen_id, g.hash())));
                        }
                    }
                }
            }
            Ok(())
        });
    }

    #[test]
    fn resolve_canonical_blaze_pins_current_symlink_and_mutable_copy_to_immutable_cas_hash() {
        let base = blaze_core::temp::TempDir::for_test("blaze-bin-shelf-canon-");
        let home = base.join("home");
        let root = ShelfRoot::from_user_home(&home);
        let mutable_dir = base.join("target/release");
        fs::create_dir_all(&mutable_dir).expect("mkdir target/release");

        let mutable_blaze = write_bin(&mutable_dir, "blaze", b"canonical-blaze-bytes");
        let promoted = promote_test(&root, &mutable_blaze, None, "0.2-dev", "src-canon", 42, true, false);
        let expected = fs::canonicalize(root.snapshot(promoted.generation.hash()).join(BLAZE_BIN))
            .expect("canonical snapshot blaze");

        let alloc = test_alloc();
        let home_str = home.to_str().expect("utf8 home");
        let home_root = crate::store::HomeRoot::UserHome(home_str);

        let current_bin = home.join(blaze_paths::home::BINS_CURRENT).join(BLAZE_BIN);
        let from_current = resolve_canonical_blaze(current_bin.to_str().expect("utf8"), home_root, alloc);
        assert!(from_current.0.as_str() == expected.to_str().expect("utf8"));

        let from_mutable = resolve_canonical_blaze(mutable_blaze.to_str().expect("utf8"), home_root, alloc);
        assert!(from_mutable.0.as_str() == expected.to_str().expect("utf8"));

        let blaze_dir_str = root.blaze_dir.to_str().expect("utf8 blaze_dir");
        let from_blaze_home =
            resolve_canonical_blaze(mutable_blaze.to_str().expect("utf8"), crate::store::HomeRoot::BlazeHome(blaze_dir_str), alloc);
        assert!(from_blaze_home.0.as_str() == expected.to_str().expect("utf8"));
    }

    #[test]
    fn self_upgrade_argv_composes_bundle_hot_and_fast_dev_flags() {
        let alloc = test_alloc();
        let hot = self_upgrade_build_argv(Some("/repo"), true, false, Some("pgo.blzpgo"), "/tmp/out", alloc);
        assert_eq!(
            hot.as_slice(),
            &[
                "blaze", "build", "/repo", "-p", "blaze-cli", "--bin", "blaze",
                "--bundle=hot", "--fast-dev", "--pgo-profile", "pgo.blzpgo", "-o", "/tmp/out",
            ]
        );
        let full = self_upgrade_build_argv(None, false, false, None, "/tmp/out2", alloc);
        assert_eq!(
            full.as_slice(),
            &["blaze", "build", "-p", "blaze-cli", "--bin", "blaze", "--bundle=all", "-o", "/tmp/out2"]
        );
    }
}
