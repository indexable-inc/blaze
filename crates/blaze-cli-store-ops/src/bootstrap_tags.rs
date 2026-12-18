//! Writers serialize publication. Readers verify immutable bundles against a single index snapshot.

use core::fmt;
use std::fs;
use std::io::{self, Read as _};
#[cfg(unix)]
use std::io::Write as _;
#[cfg(unix)]
use std::os::unix::fs::{OpenOptionsExt as _, PermissionsExt as _};
use std::path::{Path, PathBuf};

use blaze_own::Alloc;
use blaze_paths::{BLAZE_BIN, FACT_SHIM_BIN, LAUNCHER_BIN};
use crate::bin_shelf::{self as shelf, BinShelfError, ShelfRoot};
#[cfg(unix)]
use crate::bin_shelf::BinShelfIgnore;

mod index;
#[cfg(all(test, unix))]
mod tests;

pub const BOOTSTRAP_TAGS_DIR: &str = "bootstrap-tags";
pub const BOOTSTRAP_TAGS_INDEX: &str = "index.json";
pub const BOOTSTRAP_TAGS_BLOBS: &str = "blobs";
pub const BOOTSTRAP_TAGS_SCHEMA: &str = "blaze-bootstrap-tags/v1";

#[derive(Clone, Debug)]
pub struct BootstrapTagStore {
    store_dir: PathBuf,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BootstrapProvenance {
    FromScratch,
    FromPrior { parent_digest: String },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TaggedBootstrapBin {
    pub version: String,
    pub git_commit: String,
    pub git_commit_short: String,
    pub tree_digest: String,
    pub binary_digest: String,
    pub launcher_digest: Option<String>,
    pub fact_shim_digest: Option<String>,
    pub target_triple: String,
    pub provenance: BootstrapProvenance,
    pub published_at_epoch_s: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BootstrapSelector {
    Latest,
    Ref(String),
}

#[derive(Clone, Debug)]
pub struct PublishBootstrapRequest<'a> {
    pub binary_path: &'a Path,
    pub launcher_path: Option<&'a Path>,
    pub fact_shim_path: Option<&'a Path>,
    pub version: &'a str,
    pub git_commit: &'a str,
    pub tree_digest: &'a str,
    pub target_triple: &'a str,
    pub provenance: BootstrapProvenance,
    pub published_at_epoch_s: u64,
    pub set_latest: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResolvedBootstrapBin {
    pub entry: TaggedBootstrapBin,
    pub binary_path: PathBuf,
    pub launcher_path: Option<PathBuf>,
    pub fact_shim_path: Option<PathBuf>,
}

#[derive(Debug)]
pub enum BootstrapTagError {
    Io { path: PathBuf, source: io::Error },
    InvalidIndex(String),
    InvalidField { field: &'static str },
    Json(String),
    EmptyRegistry,
    TagNotFound { selector: String },
    AmbiguousSelector { selector: String },
    MissingBinary { path: PathBuf },
    InvalidPermissions { path: PathBuf },
    UnsupportedPlatform,
    DigestMismatch { path: PathBuf, expected: String, actual: String },
    BlobConflict { path: PathBuf },
}

use BootstrapTagError as Error;

impl fmt::Display for BootstrapTagError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io { path, source } => write!(f, "{}: {source}", path.display()),
            Self::InvalidIndex(reason) => write!(f, "invalid bootstrap index: {reason}"),
            Self::InvalidField { field } => write!(f, "invalid bootstrap {field}"),
            Self::Json(reason) => write!(f, "bootstrap JSON: {reason}"),
            Self::EmptyRegistry => f.write_str("empty bootstrap registry"),
            Self::TagNotFound { selector } => write!(f, "bootstrap tag not found: {selector}"),
            Self::AmbiguousSelector { selector } => write!(f, "ambiguous bootstrap selector: {selector}"),
            Self::MissingBinary { path } => write!(f, "missing regular bootstrap file {}", path.display()),
            Self::InvalidPermissions { path } => write!(f, "owner cannot execute {}", path.display()),
            Self::UnsupportedPlatform => f.write_str("durable bootstrap publication requires Unix"),
            Self::DigestMismatch { path, expected, actual } => {
                write!(f, "{}: expected BLAKE3 {expected}, got {actual}", path.display())
            }
            Self::BlobConflict { path } => write!(f, "conflicting immutable bootstrap blob {}", path.display()),
        }
    }
}

impl core::error::Error for BootstrapTagError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Io { source, .. } => Some(source),
            Self::InvalidIndex(_) | Self::InvalidField { .. } | Self::Json(_) | Self::EmptyRegistry
            | Self::TagNotFound { .. } | Self::AmbiguousSelector { .. } | Self::MissingBinary { .. }
            | Self::InvalidPermissions { .. } | Self::UnsupportedPlatform | Self::DigestMismatch { .. }
            | Self::BlobConflict { .. } => None,
        }
    }
}

fn io_error(path: &Path, source: io::Error) -> Error {
    Error::Io { path: path.to_owned(), source }
}

fn shelf_io(error: BinShelfError) -> Error {
    if let BinShelfError::Io { path, source, .. } = error {
        return Error::Io { path, source };
    }
    Error::InvalidIndex(error.to_string())
}

fn token(field: &'static str, raw: &str) -> Result<(), Error> {
    if raw.is_empty() || raw.chars().any(|c| c.is_whitespace() || c.is_control()) {
        return Err(Error::InvalidField { field });
    }
    Ok(())
}

fn lower_hex(raw: &str) -> bool {
    raw.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
}

impl BootstrapSelector {
    pub fn parse(raw: &str) -> Result<Self, Error> {
        token("selector", raw)?;
        Ok(if raw == "latest" { Self::Latest } else { Self::Ref(raw.to_owned()) })
    }
}

impl TaggedBootstrapBin {
    fn validate(&self) -> Result<(), Error> {
        if self.version == "0.0.0" {
            return Err(Error::InvalidField { field: "version" });
        }
        token("version", &self.version)?;
        token("target_triple", &self.target_triple)?;
        if !matches!(self.git_commit.len(), 40 | 64) || !lower_hex(&self.git_commit) {
            return Err(Error::InvalidField { field: "git_commit" });
        }
        if !(7..=16).contains(&self.git_commit_short.len()) || !self.git_commit.starts_with(&self.git_commit_short) {
            return Err(Error::InvalidField { field: "git_commit_short" });
        }
        let parent = match &self.provenance {
            BootstrapProvenance::FromScratch => None,
            BootstrapProvenance::FromPrior { parent_digest } => Some(parent_digest),
        };
        for (field, digest) in [
            ("tree_digest", Some(&self.tree_digest)),
            ("binary_digest", Some(&self.binary_digest)),
            ("launcher_digest", self.launcher_digest.as_ref()),
            ("fact_shim_digest", self.fact_shim_digest.as_ref()),
            ("parent_digest", parent),
        ] {
            if digest.is_some_and(|s| s.len() != 64 || !lower_hex(s)) {
                return Err(Error::InvalidField { field });
            }
        }
        Ok(())
    }

    #[cfg(unix)]
    fn same_tag(&self, other: &Self) -> bool {
        self.binary_digest == other.binary_digest && self.version == other.version
            && self.git_commit == other.git_commit && self.tree_digest == other.tree_digest
            && self.target_triple == other.target_triple && self.provenance == other.provenance
    }
}

#[derive(Default)]
struct Index {
    entries: Vec<TaggedBootstrapBin>,
    latest: Option<String>,
}

impl Index {
    fn latest_entry(&self) -> Result<Option<&TaggedBootstrapBin>, Error> {
        let Some(digest) = &self.latest else { return Ok(None) };
        self.entries.iter().rev().find(|e| &e.binary_digest == digest).map(Some)
            .ok_or_else(|| Error::InvalidIndex("latest names no indexed binary".into()))
    }

    fn select(&self, selector: &BootstrapSelector, target: Option<&str>) -> Result<&TaggedBootstrapBin, Error> {
        // A target fallback is valid only if the global pin is absent or resolves.
        let latest = self.latest_entry()?;
        let missing = |s: &str| Error::TagNotFound { selector: s.to_owned() };
        let candidates = self.entries.iter().rev().filter(|e| target.is_none_or(|t| t == e.target_triple));
        if let (BootstrapSelector::Latest, Some(_)) = (selector, target) {
            if let Some(pinned) = candidates.clone().find(|e| Some(&e.binary_digest) == self.latest.as_ref()) {
                return Ok(pinned);
            }
            // max_by_key returns the last equal maximum in publication order.
            return candidates.rev().max_by_key(|e| e.published_at_epoch_s)
                .ok_or_else(|| missing("latest"));
        }
        if self.entries.is_empty() {
            return Err(Error::EmptyRegistry);
        }
        let raw = match selector {
            BootstrapSelector::Latest => {
                return latest.ok_or_else(|| Error::InvalidIndex("missing latest digest".into()));
            }
            BootstrapSelector::Ref(raw) => raw.as_str(),
        };
        token("selector", raw)?;
        let prefix = raw.len() >= 4 && lower_hex(raw);
        let predicates: [fn(&TaggedBootstrapBin, &str) -> bool; 4] = [
            |e, s| e.binary_digest == s,
            |e, s| e.git_commit == s,
            |e, s| e.version == s,
            |e, s| e.binary_digest.starts_with(s) || e.git_commit.starts_with(s) || e.tree_digest.starts_with(s),
        ];
        for predicate in predicates.into_iter().take(if prefix { 4 } else { 3 }) {
            let mut hits = candidates.clone().filter(|e| predicate(e, raw));
            if let Some(first) = hits.next() {
                if hits.any(|e| e.binary_digest != first.binary_digest) {
                    return Err(Error::AmbiguousSelector { selector: raw.to_owned() });
                }
                return Ok(first);
            }
        }
        Err(missing(raw))
    }
}

fn digest(bytes: &[u8]) -> String {
    shelf::hash_str(&shelf::digest(bytes)).to_owned()
}

fn metadata(path: &Path) -> Result<Option<fs::Metadata>, Error> {
    match fs::symlink_metadata(path) {
        Ok(meta) => Ok(Some(meta)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(io_error(path, e)),
    }
}

// symlink_metadata checks the final component only. Check parents first.
fn check_path(path: &Path, kind: fn(&fs::Metadata) -> bool) -> Result<bool, Error> {
    let Some(meta) = metadata(path)? else { return Ok(false) };
    if !kind(&meta) {
        return Err(Error::InvalidIndex(format!("unexpected file type at {}", path.display())));
    }
    Ok(true)
}

#[cfg(unix)]
fn create_dir_durable(path: &Path) -> Result<(), Error> {
    let mut missing = Vec::new();
    let mut parent = Path::new(".");
    for ancestor in path.ancestors() {
        if ancestor.as_os_str().is_empty() {
            break;
        }
        if check_path(ancestor, fs::Metadata::is_dir)? {
            parent = ancestor;
            break;
        }
        missing.push(ancestor);
    }
    // A concurrent creator or a previous failed sync may have left the entry visible.
    if missing.is_empty() {
        let Some(dir) = path.parent() else { return Ok(()) };
        let dir = if dir.as_os_str().is_empty() { Path::new(".") } else { dir };
        return shelf::sync_dir(dir).map_err(shelf_io);
    }
    for child in missing.into_iter().rev() {
        ensure_directory(parent, child)?;
        parent = child;
    }
    Ok(())
}

#[cfg(unix)]
fn ensure_directory(parent: &Path, dir: &Path) -> Result<(), Error> {
    match fs::create_dir(dir) {
        Ok(()) => {}
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
        Err(e) => return Err(io_error(dir, e)),
    }
    if !check_path(dir, fs::Metadata::is_dir)? {
        return Err(Error::InvalidIndex(format!("directory disappeared: {}", dir.display())));
    }
    // Also cover a concurrent creator or a retry after a failed parent sync.
    shelf::sync_dir(parent).map_err(shelf_io)
}

#[cfg(unix)]
fn source_bytes(path: &Path) -> Result<Vec<u8>, Error> {
    if !metadata(path)?.is_some_and(|m| m.is_file()) {
        return Err(Error::MissingBinary { path: path.to_owned() });
    }
    let bytes = shelf::read_binary(path).map_err(shelf_io)?;
    if bytes.is_empty() {
        return Err(Error::InvalidField { field: "empty executable" });
    }
    Ok(bytes)
}

#[cfg(unix)]
struct Bundle {
    binary: Vec<u8>,
    launcher: Option<Vec<u8>>,
    shim: Option<Vec<u8>>,
}

#[cfg(unix)]
impl Bundle {
    fn read(req: &PublishBootstrapRequest<'_>) -> Result<(Self, TaggedBootstrapBin), Error> {
        let git_commit = req.git_commit.to_ascii_lowercase();
        let git_commit_short = git_commit.get(..12).ok_or(Error::InvalidField { field: "git_commit" })?.to_owned();
        let mut provenance = req.provenance.clone();
        if let BootstrapProvenance::FromPrior { parent_digest } = &mut provenance {
            parent_digest.make_ascii_lowercase();
        }
        let bundle = Self {
            binary: source_bytes(req.binary_path)?,
            launcher: req.launcher_path.map(source_bytes).transpose()?,
            shim: req.fact_shim_path.map(source_bytes).transpose()?,
        };
        let entry = TaggedBootstrapBin {
            version: req.version.to_owned(),
            git_commit,
            git_commit_short,
            tree_digest: req.tree_digest.to_ascii_lowercase(),
            binary_digest: digest(&bundle.binary),
            launcher_digest: bundle.launcher.as_deref().map(digest),
            fact_shim_digest: bundle.shim.as_deref().map(digest),
            target_triple: req.target_triple.to_owned(),
            provenance,
            published_at_epoch_s: req.published_at_epoch_s,
        };
        entry.validate()?;
        Ok((bundle, entry))
    }

    fn stage(&self, dir: &Path) -> Result<(), Error> {
        if check_path(dir, fs::Metadata::is_dir)? {
            return Ok(());
        }
        let parent = dir.parent().ok_or_else(|| Error::InvalidIndex("missing blob parent".into()))?;
        let tmp = shelf::temp_path(parent, "bundle");
        fs::create_dir(&tmp).map_err(|e| io_error(&tmp, e))?;
        let install = || -> Result<(), Error> {
            for (name, bytes) in [
                (BLAZE_BIN, Some(&self.binary)),
                (LAUNCHER_BIN, self.launcher.as_ref()),
                (FACT_SHIM_BIN, self.shim.as_ref()),
            ] {
                if let Some(bytes) = bytes {
                    shelf::write_snapshot_file(&tmp, name, bytes, 0o555).map_err(shelf_io)?;
                }
            }
            shelf::sync_dir(&tmp).map_err(shelf_io)?;
            fs::rename(&tmp, dir).map_err(|e| io_error(dir, e))
        };
        if let Err(error) = install() {
            if let Err(clean) = fs::remove_dir_all(&tmp) {
                bstd::error::ignored(clean, BinShelfIgnore::TempCleanup);
            }
            // Another publisher may have installed the same bundle. The caller
            // checks the complete directory before publishing any index entry.
            if !matches!(&error, Error::Io { path, .. } if path == dir) || metadata(dir)?.is_none() {
                return Err(error);
            }
        }
        Ok(())
    }
}

impl BootstrapTagStore {
    pub fn from_user_home(home: &Path) -> Self {
        ShelfRoot::from_user_home(home).bootstrap_tags()
    }

    pub fn from_blaze_dir(dir: &Path) -> Self {
        ShelfRoot::from_blaze_dir(dir.to_owned()).bootstrap_tags()
    }

    pub fn from_store_dir(store_dir: PathBuf) -> Self {
        Self { store_dir }
    }

    pub fn store_dir(&self) -> &Path {
        &self.store_dir
    }

    pub fn tags_root(&self) -> PathBuf {
        self.store_dir.join(BOOTSTRAP_TAGS_DIR)
    }

    pub fn index_path(&self) -> PathBuf {
        self.tags_root().join(BOOTSTRAP_TAGS_INDEX)
    }

    pub fn blob_dir(&self, binary_digest: &str) -> PathBuf {
        self.tags_root().join(BOOTSTRAP_TAGS_BLOBS).join(binary_digest)
    }

    pub fn binary_path(&self, binary_digest: &str) -> PathBuf {
        self.blob_dir(binary_digest).join(BLAZE_BIN)
    }

    fn read_index(&self, alloc: Alloc<'_>) -> Result<Index, Error> {
        if !check_path(&self.store_dir, fs::Metadata::is_dir)? {
            return Ok(Index::default());
        }
        let root = self.tags_root();
        if !check_path(&root, fs::Metadata::is_dir)? {
            return Ok(Index::default());
        }
        check_path(&root.join(BOOTSTRAP_TAGS_BLOBS), fs::Metadata::is_dir)?;
        let path = self.index_path();
        let indexed = check_path(&path, fs::Metadata::is_file)?;
        let lock = root.join(".lock");
        if !check_path(&lock, fs::Metadata::is_file)? && indexed {
            return Err(Error::InvalidIndex(format!("missing lock at {}", lock.display())));
        }
        if !indexed {
            return Ok(Index::default());
        }
        let limit = bstd::json::Limits::SHIPPED.most_bytes;
        let bound = u64::try_from(limit).map_err(|e| Error::InvalidIndex(e.to_string()))?
            .checked_add(1).ok_or_else(|| Error::InvalidIndex("index read limit overflow".into()))?;
        let file = fs::File::open(&path).map_err(|e| io_error(&path, e))?;
        let meta = file.metadata().map_err(|e| io_error(&path, e))?;
        if !meta.is_file() {
            return Err(Error::InvalidIndex(format!("unexpected file type at {}", path.display())));
        }
        let oversized = || Error::InvalidIndex(format!("index.json exceeds {limit} bytes"));
        if meta.len() >= bound {
            return Err(oversized());
        }
        // Keep the read bounded even if the file grows after the metadata check.
        let mut bytes = Vec::new();
        file.take(bound).read_to_end(&mut bytes).map_err(|e| io_error(&path, e))?;
        if bytes.len() > limit {
            return Err(oversized());
        }
        index::decode(&bytes, alloc)
    }

    #[cfg(unix)]
    fn write_index(&self, index: &Index, alloc: Alloc<'_>) -> Result<(), Error> {
        let json = index::encode(index, alloc)?;
        let limit = bstd::json::Limits::SHIPPED.most_bytes;
        if json.len() > limit {
            return Err(Error::Json(format!("index.json is {} bytes, limit is {limit}", json.len())));
        }
        let path = self.index_path();
        let permissions = if let Some(meta) = metadata(&path)? {
            if !meta.is_file() {
                return Err(Error::InvalidIndex(format!("unexpected file type at {}", path.display())));
            }
            let permissions = meta.permissions();
            if permissions.readonly() {
                return Err(io_error(&path, io::Error::new(
                    io::ErrorKind::PermissionDenied,
                    "refusing to overwrite a read-only index.json",
                )));
            }
            Some(permissions)
        } else {
            None
        };
        let root = self.tags_root();
        let tmp = shelf::temp_path(&root, BOOTSTRAP_TAGS_INDEX);
        let mut options = fs::OpenOptions::new();
        options.write(true).create_new(true);
        if permissions.is_some() {
            options.mode(0o600);
        }
        let mut file = options.open(&tmp).map_err(|e| io_error(&tmp, e))?;
        let result = file.write_all(json.as_bytes()).and_then(|()| {
            if let Some(mode) = permissions {
                file.set_permissions(mode)?;
            }
            file.sync_all()
        });
        drop(file);
        if let Err(e) = result {
            if let Err(clean) = fs::remove_file(&tmp) {
                bstd::error::ignored(clean, BinShelfIgnore::TempCleanup);
            }
            return Err(io_error(&tmp, e));
        }
        shelf::publish(&tmp, &path).map_err(shelf_io)?;
        shelf::sync_dir(&root).map_err(shelf_io)
    }

    fn verify(&self, entry: &TaggedBootstrapBin) -> Result<ResolvedBootstrapBin, Error> {
        let dir = self.blob_dir(&entry.binary_digest);
        let binary_path = dir.join(BLAZE_BIN);
        if !metadata(&dir)?.is_some_and(|m| m.is_dir()) {
            return Err(Error::MissingBinary { path: binary_path });
        }
        for (name, expected) in [
            (BLAZE_BIN, Some(&entry.binary_digest)),
            (LAUNCHER_BIN, entry.launcher_digest.as_ref()),
            (FACT_SHIM_BIN, entry.fact_shim_digest.as_ref()),
        ] {
            let path = dir.join(name);
            let meta = metadata(&path)?;
            if let Some(expected) = expected {
                let Some(_file) = meta.filter(fs::Metadata::is_file) else {
                    return Err(Error::MissingBinary { path });
                };
                #[cfg(unix)]
                if _file.permissions().mode() & 0o100 == 0 {
                    return Err(Error::InvalidPermissions { path });
                }
                let bytes = shelf::read_binary(&path).map_err(shelf_io)?;
                let actual = digest(&bytes);
                if actual != *expected || bytes.is_empty() {
                    return Err(Error::DigestMismatch { path, expected: expected.clone(), actual });
                }
            } else if meta.is_some() {
                return Err(Error::BlobConflict { path });
            }
        }
        Ok(ResolvedBootstrapBin {
            entry: entry.clone(),
            binary_path,
            launcher_path: entry.launcher_digest.as_ref().map(|_| dir.join(LAUNCHER_BIN)),
            fact_shim_path: entry.fact_shim_digest.as_ref().map(|_| dir.join(FACT_SHIM_BIN)),
        })
    }

    pub fn list(&self, alloc: Alloc<'_>) -> Result<(Vec<TaggedBootstrapBin>, Option<String>), Error> {
        let index = self.read_index(alloc)?;
        let _ = index.latest_entry()?;
        Ok((index.entries, index.latest))
    }

    pub fn resolve(
        &self,
        selector: &BootstrapSelector,
        target_triple: Option<&str>,
        alloc: Alloc<'_>,
    ) -> Result<ResolvedBootstrapBin, Error> {
        let index = self.read_index(alloc)?;
        self.verify(index.select(selector, target_triple)?)
    }

    #[cfg(not(unix))]
    pub fn publish(
        &self,
        _: &PublishBootstrapRequest<'_>,
        _: Alloc<'_>,
    ) -> Result<ResolvedBootstrapBin, Error> {
        Err(Error::UnsupportedPlatform)
    }

    #[cfg(unix)]
    pub fn publish(
        &self,
        req: &PublishBootstrapRequest<'_>,
        alloc: Alloc<'_>,
    ) -> Result<ResolvedBootstrapBin, Error> {
        let (bundle, entry) = Bundle::read(req)?;
        let root = self.tags_root();
        let blobs = root.join(BOOTSTRAP_TAGS_BLOBS);
        create_dir_durable(&self.store_dir)?;
        ensure_directory(&self.store_dir, &root)?;
        let path = root.join(".lock");
        check_path(&path, fs::Metadata::is_file)?;
        let lock = fs::File::options().read(true).write(true).create(true).truncate(false)
            .open(&path).map_err(|e| io_error(&path, e))?;
        lock.lock().map_err(|e| io_error(&path, e))?;
        ensure_directory(&root, &blobs)?;

        let mut index = self.read_index(alloc)?;
        let _ = index.latest_entry()?;
        let dir = self.blob_dir(&entry.binary_digest);
        for prior in &index.entries {
            if prior.binary_digest == entry.binary_digest
                && (prior.launcher_digest != entry.launcher_digest || prior.fact_shim_digest != entry.fact_shim_digest)
            {
                return Err(Error::BlobConflict { path: dir });
            }
        }
        bundle.stage(&dir)?;
        drop(bundle);
        shelf::sync_dir(&blobs).map_err(shelf_io)?;
        let stored = index.entries.iter().rfind(|prior| prior.same_tag(&entry));
        let resolved = self.verify(stored.unwrap_or(&entry)).map_err(|error| {
            if let Error::MissingBinary { path } | Error::DigestMismatch { path, .. }
                | Error::InvalidPermissions { path } = error
            {
                return Error::BlobConflict { path };
            }
            error
        })?;
        if req.set_latest || index.latest.is_none() {
            index.latest = Some(entry.binary_digest.clone());
        }
        if stored.is_none() {
            index.entries.push(entry);
        }
        self.write_index(&index, alloc)?;
        Ok(resolved)
    }
}
