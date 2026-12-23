//! In-process deterministic Blaze workspace toolchain cutter (mirrors
//! `scripts/release/src/bin/toolchain_cut.rs` bit-for-bit, with zero `Box::leak`, zero panics,
//! zero recursion, and zero subprocesses).
//!
//! Used by [`super::ensure`] when `~/.blaze/toolchain/<PINNED>` is absent locally and the
//! running `blaze` is invoked inside a Blaze checkout whose `crates/blaze-toolchain/PINNED`
//! matches this binary's pinned toolchain ID.

use core::fmt;
use std::collections::BTreeMap;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};

use blaze_fetch::pack::{Builder, Kind, Limits as PackLimits};
use blaze_fetch::tree::{self, Entry as TreeEntry};
use blaze_fetch::unpack::{self, Limits as UnpackLimits};
use blaze_fetch::{Algo, Blake3, Digest, Mode, PackView, SourceId};
use blaze_manifest::layout::{Entry, Layout, Need, Pass as LayoutPass, Units};
use blaze_manifest::lock::{Checksum, Lock, LockId, LockSource};
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_toolchain::implied::{ImplicitSysroot, SysrootUnits, crate_facts, first_in_cycle, implied_edges};
use blaze_toolchain::record::{self, CrateIn, Role, TargetIn, UnitIn, UnitKind};
use blaze_toolchain::side::{SideTriple, TargetSide, cut_triples};
use blaze_toolchain::{ToolchainId, ToolchainView};
use blaze_unit_graph::{Ask, CfgAtom, Package, Pass, Resolution, Resolver, TargetDesc, UnitGraph, UnitKind as GraphKind};

/// Recorded rustc answers path relative to a Blaze repository root.
pub(super) const ANSWERS_PATH: &str = "tools/pins/answers/rustc.json";
/// Recorded Blaze-own target answers path relative to a Blaze repository root.
pub(super) const OWN_TARGETS_PATH: &str = "tools/pins/answers/own_targets.json";

/// Canonical release targets matching `scripts/release/src/bin/toolchain_cut.rs`.
const CANONICAL_RELEASE_TARGETS: &[&str] = &[
    "aarch64-apple-darwin",
    "aarch64-unknown-linux-gnu",
    "x86_64-unknown-linux-gnu",
    "x86_64-pc-windows-msvc",
    "wasm64-blaze-wasip1",
];

/// Features asked of `sysroot` beyond its default (`panic-unwind`), matching `toolchain_cut`.
const SYSROOT_FEATURES: &[&str] = &["backtrace"];

/// Scoped virtual arena reservation for one in-process workspace toolchain cut.
/// `Frame` commits pages lazily on demand and drops cleanly on return.
#[cfg(target_pointer_width = "64")]
const CUT_FRAME_RESERVE: usize = 4 << 30;
#[cfg(not(target_pointer_width = "64"))]
const CUT_FRAME_RESERVE: usize = 1 << 30;

/// Maximum `.crate` archive size accepted when downloading a missing workspace registry crate.
#[cfg(feature = "fetch")]
const MAX_CRATE_ARCHIVE_BYTES: u64 = 128 << 20;
/// Same archive cap as `usize` for in-memory buffer length checks.
#[cfg(feature = "fetch")]
const MAX_CRATE_ARCHIVE_USIZE: usize = 128 << 20;

/// Maximum HTTP stream events per `.crate` download (bounded loop invariant).
#[cfg(feature = "fetch")]
const MAX_HTTP_EVENTS: usize = 1 << 20;

/// Per-chunk and idle timeout for downloading a missing `.crate` archive.
#[cfg(feature = "fetch")]
const CRATE_HTTP_TIMEOUT: core::time::Duration = core::time::Duration::from_secs(60);

/// Typed error from in-process workspace toolchain cutting (Rule 55 / untyped-errors ratchet).
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct CutError {
    pub(crate) detail: String,
}

impl CutError {
    pub(crate) fn new(detail: String) -> CutError {
        CutError { detail }
    }
}

impl fmt::Display for CutError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.detail.as_str())
    }
}

impl core::error::Error for CutError {}

#[derive(Clone, Copy)]
enum CutIgnore {
    Utf8PackFile,
    TomlPackageScan,
    IncludeScanRead,
}

impl bstd::error::Why for CutIgnore {
    fn id(self) -> &'static str {
        match self {
            CutIgnore::Utf8PackFile => "non-UTF-8 file inside a source pack is ignored when reading Cargo.toml",
            CutIgnore::TomlPackageScan => "unparseable Cargo.toml outside the target package is skipped during path scan",
            CutIgnore::IncludeScanRead => "unresolvable or comment-derived include*!() literal skipped during tree scan",
        }
    }
}

/// Inputs for cutting a toolchain shelf from a local Blaze repository checkout.
pub(super) struct CutWorkspaceRequest<'a> {
    pub(super) tree: &'a Path,
    pub(super) sources_dir: Option<&'a Path>,
    pub(super) cargo_home: Option<&'a Path>,
    pub(super) offline: bool,
    #[cfg(feature = "fetch")]
    pub(super) cert_file: Option<&'a str>,
    #[cfg(feature = "fetch")]
    pub(super) cert_dir: Option<&'a str>,
    #[cfg(feature = "fetch")]
    pub(super) heap: &'static blaze_own::Heap,
}

/// Complete, verified output produced by a workspace toolchain cut (or injectable test cutter).
#[derive(Clone, Debug)]
pub(crate) struct CutShelfOutput {
    /// BLAKE3 identity computed from `manifest` (`ToolchainView::id_of_bytes(&manifest)`).
    pub(crate) id: ToolchainId,
    /// Encoded `BLZTCH03` toolchain manifest bytes.
    pub(crate) manifest: Vec<u8>,
    /// Distinct crate source packs keyed by their 32-byte BLAKE3 footer digest.
    pub(crate) packs: BTreeMap<[u8; 32], Vec<u8>>,
}

/// Which tree a crate comes from during toolchain resolution.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Origin {
    Library,
    Workspace,
}

/// A crate's key across targets: its tree and its lock id there.
type CrateKey = (Origin, LockId);

struct CrateFacts {
    name: String,
    version: String,
    edition: String,
    lib: String,
    root: String,
    dir: String,
}

/// Parsed `tools/pins/answers/rustc.json` and `tools/pins/answers/own_targets.json` loaded once per cut.
struct AnswerDocs<'f> {
    rustc_path: PathBuf,
    rustc: blaze_data::Value<Alloc<'f>>,
    own_path: PathBuf,
    own: blaze_data::Value<Alloc<'f>>,
}

impl<'f> AnswerDocs<'f> {
    fn load(tree: &Path, alloc: Alloc<'f>) -> Result<AnswerDocs<'f>, CutError> {
        let rustc_path = tree.join(ANSWERS_PATH);
        let own_path = tree.join(OWN_TARGETS_PATH);
        let rustc = read_json(&rustc_path, alloc)?;
        let own = read_json(&own_path, alloc)?;
        Ok(AnswerDocs { rustc_path, rustc, own_path, own })
    }

    fn entries(&self) -> [(&Path, &blaze_data::Value<Alloc<'f>>); 2] {
        [
            (self.rustc_path.as_path(), &self.rustc),
            (self.own_path.as_path(), &self.own),
        ]
    }
}

/// Lazily initialized shared HTTPS driver reused across missing `.crate` downloads in one cut.
struct CrateHttpClient {
    #[cfg(feature = "fetch")]
    handle: Option<blaze_http::driver::Handle>,
}

impl CrateHttpClient {
    fn new() -> CrateHttpClient {
        CrateHttpClient {
            #[cfg(feature = "fetch")]
            handle: None,
        }
    }

    #[cfg(feature = "fetch")]
    fn download_crate(
        &mut self,
        what: &str,
        name: &str,
        version: &str,
        expected_sha256: [u8; 32],
        req: &CutWorkspaceRequest<'_>,
    ) -> Result<Vec<u8>, CutError> {
        let url = format!("https://static.crates.io/crates/{name}/{name}-{version}.crate");
        let shared = req.heap.shared();
        if self.handle.is_none() {
            let places = blaze_http::roots::Places {
                cert_file: req.cert_file.map(std::ffi::OsStr::new),
                cert_dir: req.cert_dir.map(std::ffi::OsStr::new),
            };
            let tls = blaze_http::roots::system(places, req.heap.alloc())
                .map_err(|e| CutError::new(format!("{what}: TLS roots for {url}: {e}")))?;
            let proxies = blaze_http::proxy_env::from_env(shared)
                .map_err(|e| CutError::new(format!("{what}: HTTP proxy env for {url}: {e}")))?;
            let config = blaze_http::Config {
                proxies,
                ..blaze_http::Config::new(blaze_http::ConfigOpts {
                    tls,
                    user_agent: "blaze-toolchain-ensure",
                    timeout: CRATE_HTTP_TIMEOUT,
                    alloc: shared,
                })
            };
            let spawned = blaze_http::driver::Handle::spawn(blaze_http::Client::new(config), 2)
                .map_err(|e| CutError::new(format!("{what}: HTTP driver spawn for {url}: {e}")))?;
            self.handle = Some(spawned);
        }
        let Some(handle) = self.handle.as_ref() else {
            return Err(CutError::new(format!("{what}: HTTP driver missing for {url}")));
        };
        let request = blaze_http::Request {
            method: blaze_http::Method::Get,
            url: blaze_own::String::from_str_in(&url, shared),
            range: None,
            headers: blaze_own::Vec::new_in(shared),
            body: blaze_own::Vec::new_in(shared),
            gzip: false,
            most: MAX_CRATE_ARCHIVE_BYTES,
            https_only: true,
        };
        let mut answer = handle.ask(request);
        let mut saw_head = false;
        let mut completed = false;
        let mut archive = Vec::new();
        for _ in 0..MAX_HTTP_EVENTS {
            let next = answer
                .next(CRATE_HTTP_TIMEOUT)
                .map_err(|e| CutError::new(format!("{what}: downloading {url}: {e}")))?;
            let Some(event) = next else {
                return Err(CutError::new(format!(
                    "{what}: HTTP driver stopped before completing {url}"
                )));
            };
            match event {
                blaze_http::Event::Head { status, .. } => {
                    saw_head = true;
                    if status != 200 {
                        return Err(CutError::new(format!("{what}: GET {url} returned HTTP {status}")));
                    }
                }
                blaze_http::Event::Body { bytes, .. } => {
                    if !saw_head {
                        return Err(CutError::new(format!(
                            "{what}: received body before HTTP response head for {url}"
                        )));
                    }
                    if archive.len().saturating_add(bytes.len()) > MAX_CRATE_ARCHIVE_USIZE {
                        return Err(CutError::new(format!(
                            "{what}: GET {url} exceeded {MAX_CRATE_ARCHIVE_BYTES} byte archive cap"
                        )));
                    }
                    archive.extend_from_slice(bytes.as_slice());
                }
                blaze_http::Event::Done { .. } => {
                    completed = true;
                    break;
                }
                blaze_http::Event::Failed { error, .. } => {
                    return Err(CutError::new(format!("{what}: GET {url} failed: {error}")));
                }
            }
        }
        if !completed {
            return Err(CutError::new(format!(
                "{what}: GET {url} exceeded {MAX_HTTP_EVENTS} stream events without completing"
            )));
        }
        let found = Digest::of(Algo::Sha256, &archive);
        if found.bytes() != expected_sha256 {
            return Err(CutError::new(format!(
                "{what}: {url} is not the `.crate` the lock pins (its SHA-256 is {})",
                found.hex()
            )));
        }
        Ok(archive)
    }

    #[cfg(not(feature = "fetch"))]
    fn download_crate(
        &mut self,
        what: &str,
        name: &str,
        version: &str,
        _expected_sha256: [u8; 32],
        _req: &CutWorkspaceRequest<'_>,
    ) -> Result<Vec<u8>, CutError> {
        Err(CutError::new(format!(
            "{what}: crate `{name}-{version}.crate` not found locally and this blaze was built without the `fetch` feature"
        )))
    }
}

/// Where a package's files are read from while its manifest layout is resolved.
enum Files<'p> {
    Disk(PathBuf),
    Pack(PackView<'p>),
}

impl Files<'_> {
    fn read(&self, path: &str, alloc: Alloc<'_>) -> Result<Option<String>, CutError> {
        match self {
            Files::Disk(anchor) => {
                let full = anchor.join(path);
                match std::fs::read_to_string(&full) {
                    Ok(text) => Ok(Some(text)),
                    Err(e) if matches!(e.kind(), ErrorKind::NotFound | ErrorKind::NotADirectory) => Ok(None),
                    Err(e) => Err(CutError::new(format!("{}: {e}", full.display()))),
                }
            }
            Files::Pack(view) => {
                let found = view
                    .read(path, alloc)
                    .map_err(|e| CutError::new(format!("{path}: {}", blaze_text::Shown(&e))))?;
                let Some(file) = found else {
                    return Ok(None);
                };
                match String::from_utf8(file.bytes.as_slice().to_vec()) {
                    Ok(text) => Ok(Some(text)),
                    Err(err) => {
                        bstd::error::ignored(err, CutIgnore::Utf8PackFile);
                        Ok(None)
                    }
                }
            }
        }
    }

    fn list(&self, dir: &str) -> Result<Option<Vec<(String, bool)>>, CutError> {
        let mut out = match self {
            Files::Disk(anchor) => {
                let full = anchor.join(dir);
                let entries = match std::fs::read_dir(&full) {
                    Ok(rd) => rd,
                    Err(e) if matches!(e.kind(), ErrorKind::NotFound | ErrorKind::NotADirectory) => {
                        return Ok(None);
                    }
                    Err(e) => return Err(CutError::new(format!("{}: {e}", full.display()))),
                };
                let mut rows = Vec::new();
                for entry_res in entries {
                    let entry = entry_res.map_err(|e| CutError::new(format!("{}: {e}", full.display())))?;
                    let ft = entry
                        .file_type()
                        .map_err(|e| CutError::new(format!("{}: {e}", entry.path().display())))?;
                    rows.push((entry.file_name().to_string_lossy().into_owned(), ft.is_dir()));
                }
                rows
            }
            Files::Pack(view) => {
                let prefix = if dir.is_empty() { String::new() } else { format!("{dir}/") };
                let mut seen = BTreeMap::new();
                for entry in view.entries() {
                    let Some(rest) = entry.path.strip_prefix(prefix.as_str()) else { continue };
                    match rest.split_once('/') {
                        Some((name, _)) => {
                            let _prev = seen.insert(name.to_owned(), true);
                        }
                        None => {
                            let _prev = seen.insert(rest.to_owned(), false);
                        }
                    }
                }
                if seen.is_empty() && !dir.is_empty() {
                    return Ok(None);
                }
                seen.into_iter().collect()
            }
        };
        out.sort();
        Ok(Some(out))
    }
}

/// A `Layout` started at `start` within `files`, run to its end.
fn resolve_layout<'f>(files: &Files<'_>, start: &str, alloc: Alloc<'f>) -> Result<Units<'f>, CutError> {
    let mut reader = Layout::new(start, alloc).map_err(|e| CutError::new(format!("{e}")))?;
    for _ in 0..64 {
        let needs = match reader.pass().map_err(|e| CutError::new(format!("{e}")))? {
            LayoutPass::Done(units) => return Ok(units),
            LayoutPass::Need(needs) => needs,
        };
        for need in needs.iter() {
            match need {
                Need::Manifest(path) => {
                    let text = files.read(path.as_str(), alloc)?;
                    reader
                        .manifest(path, text.as_deref())
                        .map_err(|e| CutError::new(format!("{}: {e}", path.as_str())))?;
                }
                Need::Listing(dir) => {
                    let listed = files.list(dir.as_str())?;
                    let entries: Option<Vec<Entry<'_>>> = listed
                        .as_ref()
                        .map(|l| l.iter().map(|(name, is_dir)| Entry { name, is_dir: *is_dir }).collect());
                    reader.listing(dir, entries.as_deref());
                }
            }
        }
    }
    Err(CutError::new(format!("{start}: no layout after 64 passes")))
}

/// Parses one JSON file under `tree` with `bstd::json::read_in`.
fn read_json<'f>(path: &Path, alloc: Alloc<'f>) -> Result<blaze_data::Value<Alloc<'f>>, CutError> {
    let bytes = std::fs::read(path).map_err(|e| CutError::new(format!("{}: {e}", path.display())))?;
    bstd::json::read_in(&bytes, bstd::json::Limits::SHIPPED, alloc)
        .map_err(|e| CutError::new(format!("{}: {e}", path.display())))
}

/// Targets recorded in `tools/pins/answers/rustc.json` and `tools/pins/answers/own_targets.json`.
fn recorded_targets(answers: &AnswerDocs<'_>) -> Result<Vec<String>, CutError> {
    let mut out = Vec::new();
    for (path, data) in answers.entries() {
        let Some(targets) = data.get("targets").and_then(|t| t.as_map()) else {
            return Err(CutError::new(format!("{}: no `targets` object", path.display())));
        };
        out.extend(targets.iter().map(|(triple, _)| triple.to_owned()));
    }
    out.sort();
    out.dedup();
    Ok(out)
}

/// A target's cfgs from parsed `tools/pins/answers/rustc.json` and `tools/pins/answers/own_targets.json`.
fn target_desc<'f>(
    answers: &AnswerDocs<'_>,
    triple: &str,
    alloc: Alloc<'f>,
) -> Result<(TargetDesc<'f>, Vec<(String, Option<String>)>), CutError> {
    let mut found: Option<(Vec<String>, String)> = None;
    for (path, data) in answers.entries() {
        if let Some(target) = data.get("targets").and_then(|t| t.get(triple)) {
            let strs = |key: &str| -> Result<Vec<String>, CutError> {
                let value = target.get(key);
                if key == "nightly_cfg" && value.is_none() {
                    return Ok(Vec::new());
                }
                let invalid = || CutError::new(format!("{}: {triple} {key} must be a list of strings", path.display()));
                let entries = value.and_then(|v| v.as_list()).ok_or_else(invalid)?;
                entries.iter().map(|s| s.as_str().map(str::to_owned).ok_or_else(invalid)).collect()
            };
            let Some(panic) = target.get("panic").and_then(|p| p.as_str()) else {
                return Err(CutError::new(format!("{}: `{triple}` has no `panic`", path.display())));
            };
            let mut lines = strs("cfg")?;
            lines.extend(strs("nightly_cfg")?);
            found = Some((lines, panic.to_owned()));
            break;
        }
    }
    let Some((mut lines, panic)) = found else {
        return Err(CutError::new(format!(
            "{} / {}: no recorded answers for target `{triple}`",
            answers.rustc_path.display(),
            answers.own_path.display(),
        )));
    };
    lines.push(format!("panic=\"{panic}\""));
    lines.sort();
    lines.dedup();
    let mut atoms: Vec<(String, Option<String>)> = lines
        .iter()
        .map(|line| match line.split_once('=') {
            Some((name, value)) => (name.to_owned(), Some(value.trim_matches('"').to_owned())),
            None => (line.clone(), None),
        })
        .collect();
    atoms.sort();
    atoms.dedup();
    let cfg = atoms.iter().map(|(name, value)| match value {
        Some(value) => CfgAtom::pair(name, value, alloc),
        None => CfgAtom::flag(name, alloc),
    });
    Ok((TargetDesc::new(triple, cfg, alloc), atoms))
}

/// A lock, its tree's layout, and the registry packs made while resolving on it.
struct Side<'f> {
    origin: Origin,
    dir: PathBuf,
    lock: &'f Lock<'f>,
    units: Units<'f>,
    packs: BTreeMap<LockId, &'f [u8]>,
    folders: BTreeMap<LockId, String>,
}

fn load_side<'f>(
    origin: Origin,
    dir: &Path,
    frame: &'f blaze_mem::Frame,
    alloc: Alloc<'f>,
) -> Result<Side<'f>, CutError> {
    let path = dir.join("Cargo.lock");
    let raw = std::fs::read(&path).map_err(|e| CutError::new(format!("{}: {e}", path.display())))?;
    let bytes: &'f [u8] = frame.alloc_slice_copy(&raw);
    let parsed = Lock::read(bytes, alloc).map_err(|e| CutError::new(format!("{}: {e}", path.display())))?;
    let lock: &'f Lock<'f> = frame.alloc(parsed);
    let units = resolve_layout(&Files::Disk(dir.to_path_buf()), "", alloc)
        .map_err(|e| CutError::new(format!("{}: {e}", dir.display())))?;
    Ok(Side {
        origin,
        dir: dir.to_path_buf(),
        lock,
        units,
        packs: BTreeMap::new(),
        folders: BTreeMap::new(),
    })
}

/// Checks Cargo's local `<cargo_home>/registry/cache/*/<name>-<version>.crate` for a matching SHA-256.
fn find_in_cargo_cache(
    cargo_home: &Path,
    name: &str,
    version: &str,
    expected_sha256: [u8; 32],
) -> Result<Option<Vec<u8>>, CutError> {
    let cache_root = cargo_home.join("registry").join("cache");
    let entries = match std::fs::read_dir(&cache_root) {
        Ok(rd) => rd,
        Err(e) if matches!(e.kind(), ErrorKind::NotFound | ErrorKind::NotADirectory) => return Ok(None),
        Err(e) => return Err(CutError::new(format!("{}: {e}", cache_root.display()))),
    };
    let filename = format!("{name}-{version}.crate");
    let mut dirs: Vec<PathBuf> = Vec::new();
    for entry_res in entries {
        let entry = entry_res.map_err(|e| CutError::new(format!("{}: {e}", cache_root.display())))?;
        if entry.file_type().map_err(|e| CutError::new(format!("{}: {e}", entry.path().display())))?.is_dir() {
            dirs.push(entry.path());
        }
    }
    dirs.sort();
    for dir in dirs {
        let candidate = dir.join(&filename);
        let bytes = match std::fs::read(&candidate) {
            Ok(bytes) => bytes,
            Err(e) if e.kind() == ErrorKind::NotFound => continue,
            Err(e) => return Err(CutError::new(format!("{}: {e}", candidate.display()))),
        };
        let found = Digest::of(Algo::Sha256, &bytes);
        if found.bytes() == expected_sha256 {
            return Ok(Some(bytes));
        }
    }
    Ok(None)
}

fn member_named<'f>(units: &Units<'f>, name: &str, alloc: Alloc<'f>) -> Option<Package<'f>> {
    units.members.iter().find(|m| m.name.as_str() == name).map(|m| Package::from_member(m, alloc))
}

fn patched(root: &Path, name: &str, alloc: Alloc<'_>) -> Result<Option<String>, CutError> {
    let path = root.join("Cargo.toml");
    let text = std::fs::read_to_string(&path).map_err(|e| CutError::new(format!("{}: {e}", path.display())))?;
    let found = blaze_toml::Document::with_parsed(&text, blaze_toml::Limits::CARGO, alloc, |doc| {
        let patches = doc.root().get("patch")?;
        patches.children().find_map(|source| source.get(name)?.get("path")?.as_str().map(str::to_owned))
    })
    .map_err(|e| CutError::new(format!("{}: {}", path.display(), e.display(&text))))?;
    Ok(found.map(|dir| dir.trim_start_matches("./").trim_end_matches('/').to_owned()))
}

fn package_folder(root: &Path, name: &str, alloc: Alloc<'_>) -> Result<Option<String>, CutError> {
    let mut found = Vec::new();
    let mut stack = vec![String::new()];
    while let Some(dir) = stack.pop() {
        let at = root.join(&dir);
        let manifest = at.join("Cargo.toml");
        match std::fs::read_to_string(&manifest) {
            Ok(text) => {
                match blaze_toml::Document::with_parsed(&text, blaze_toml::Limits::CARGO, alloc, |doc| {
                    doc.root().get("package").and_then(|p| p.get("name")).and_then(|n| n.as_str()) == Some(name)
                }) {
                    Ok(true) => found.push(dir.clone()),
                    Ok(false) => {}
                    Err(err) => bstd::error::ignored(err, CutIgnore::TomlPackageScan),
                }
            }
            Err(e) if matches!(e.kind(), ErrorKind::NotFound | ErrorKind::NotADirectory) => {}
            Err(e) => return Err(CutError::new(format!("{}: {e}", manifest.display()))),
        }
        let listed = match std::fs::read_dir(&at) {
            Ok(rd) => rd,
            Err(e) if matches!(e.kind(), ErrorKind::NotFound | ErrorKind::NotADirectory) => continue,
            Err(e) => return Err(CutError::new(format!("{}: {e}", at.display()))),
        };
        for entry_res in listed {
            let entry = entry_res.map_err(|e| CutError::new(format!("{}: {e}", at.display())))?;
            let n = entry.file_name().to_string_lossy().into_owned();
            if entry.file_type().is_ok_and(|t| t.is_dir())
                && !n.starts_with('.')
                && n != "target"
                && !(dir.is_empty() && n == "vendor")
            {
                stack.push(if dir.is_empty() { n } else { format!("{dir}/{n}") });
            }
        }
    }
    found.sort();
    match found.as_slice() {
        [] => Ok(None),
        [one] => Ok(Some(one.clone())),
        more => Err(CutError::new(format!(
            "{}: {} folders hold a package `{name}`: {}",
            root.display(),
            more.len(),
            more.join(", ")
        ))),
    }
}

fn answer_need<'f>(
    side: &mut Side<'f>,
    id: LockId,
    req: &CutWorkspaceRequest<'_>,
    http: &mut CrateHttpClient,
    frame: &'f blaze_mem::Frame,
    alloc: Alloc<'f>,
) -> Result<Package<'f>, CutError> {
    let p = side.lock.package(id);
    let (name, version) = (p.name.as_str(), p.version.to_string());
    let what = format!("{name} {version} ({})", side.dir.join("Cargo.lock").display());
    match (&p.source, side.origin) {
        (LockSource::Registry { .. }, Origin::Library) => {
            let dir = side.dir.join("vendor").join(format!("{name}-{version}"));
            let units = resolve_layout(&Files::Disk(dir.clone()), "", alloc)
                .map_err(|e| CutError::new(format!("{what}: {}: {e}", dir.display())))?;
            member_named(&units, name, alloc)
                .ok_or_else(|| CutError::new(format!("{what}: {} holds no package `{name}`", dir.display())))
        }
        (LockSource::Registry { .. }, Origin::Workspace) => {
            let Checksum::Sha256(hex) = &p.checksum else {
                return Err(CutError::new(format!("{what}: the lock has no checksum")));
            };
            let sha256 = blaze_hex::decode_lower_array::<32>(hex.as_str().as_bytes())
                .map_err(|_| CutError::new(format!("{what}: checksum is not 64 hex digits")))?;
            let source_id = SourceId::Crate { name, version: &version, sha256 };

            let existing_source_pack = match req.sources_dir {
                Some(sources) => {
                    let pack_path = sources.join(source_id.key().to_string());
                    match std::fs::read(&pack_path) {
                        Ok(bytes) => Some((sources, bytes)),
                        Err(e) if e.kind() == ErrorKind::NotFound => None,
                        Err(e) => {
                            return Err(CutError::new(format!("{what}: {}: {e}", pack_path.display())));
                        }
                    }
                }
                None => None,
            };

            let (pack, view): (&'f [u8], PackView<'f>) = if let Some((sources, bytes)) = existing_source_pack {
                let pack: &'f [u8] = frame.alloc_slice_copy(&bytes);
                let view = PackView::open_source(&source_id, pack).map_err(|e| {
                    CutError::new(format!(
                        "{what}: source pack in {}: {}",
                        sources.display(),
                        blaze_text::Shown(&e)
                    ))
                })?;
                (pack, view)
            } else {
                let cached = match req.cargo_home {
                    Some(cargo_home) => find_in_cargo_cache(cargo_home, name, &version, sha256)?,
                    None => None,
                };
                let archive = match cached {
                    Some(bytes) => bytes,
                    None if !req.offline => http.download_crate(&what, name, &version, sha256, req)?,
                    None => {
                        return Err(CutError::new(format!(
                            "{what}: crate archive not found in ~/.blaze/sources or CARGO_HOME cache (offline mode)"
                        )));
                    }
                };
                let (unpacked, _) = unpack::crate_record(name, &version, sha256, &archive, &UnpackLimits::REAL, alloc)
                    .map_err(|e| CutError::new(format!("{what}: {}", blaze_text::Shown(&e))))?;
                let pack: &'f [u8] = frame.alloc_slice_copy(unpacked.as_slice());
                let view = PackView::open_verified(pack)
                    .map_err(|e| CutError::new(format!("{what}: {}", blaze_text::Shown(&e))))?;
                (pack, view)
            };
            let units = resolve_layout(&Files::Pack(view), "", alloc)
                .map_err(|e| CutError::new(format!("{what}: {e}")))?;
            let _prev = side.packs.insert(id, pack);
            member_named(&units, name, alloc)
                .ok_or_else(|| CutError::new(format!("{what}: its `.crate` holds no package `{name}`")))
        }
        (LockSource::Git { .. }, _) => Err(CutError::new(format!(
            "{what}: a git package beneath the toolchain; the toolchain takes registry and path packages only"
        ))),
        (LockSource::Path, _) => {
            let dir = match patched(&side.dir, name, alloc)? {
                Some(d) => d,
                None => package_folder(&side.dir, name, alloc)?.ok_or_else(|| {
                    CutError::new(format!(
                        "{what}: path package outside its workspace layout, `[patch]` tables, and folders"
                    ))
                })?,
            };
            let units = resolve_layout(&Files::Disk(side.dir.join(&dir)), "", alloc)
                .map_err(|e| CutError::new(format!("{what}: {dir}: {e}")))?;
            let _prev = side.folders.insert(id, dir.clone());
            member_named(&units, name, alloc)
                .ok_or_else(|| CutError::new(format!("{what}: {dir} holds no package `{name}`")))
        }
    }
}

fn resolve_graph<'f>(
    side: &mut Side<'f>,
    root: &str,
    features: &[&str],
    target: &'f TargetDesc<'f>,
    req: &CutWorkspaceRequest<'_>,
    http: &mut CrateHttpClient,
    frame: &'f blaze_mem::Frame,
    alloc: Alloc<'f>,
) -> Result<UnitGraph<'f>, CutError> {
    let written = side.units.resolver.as_ref().map(|(r, _)| r.as_str());
    let resolver = Resolver::of(written, side.units.root_edition)
        .map_err(|_| CutError::new(format!("{}: unknown resolver {written:?}", side.dir.display())))?;
    let lock = side.lock;
    // Populate the unit graph's own buffers directly, without staging copies.
    let mut ask = Ask {
        roots: with alloc = alloc { blaze_unit_graph::Scratch::from_iter([]) },
        features: with alloc = alloc {
            blaze_unit_graph::Scratch::from_iter(features.iter().map(|f| blaze_unit_graph::Text::from_str_in(f, alloc)))
        },
        all_features: false,
        no_default_features: false,
        tests: false,
    };
    let mut members = Vec::new();
    for m in side.units.members.iter() {
        let version = m.version.as_ref().map_or("0.0.0", |v| v.as_str());
        let Some(id) = lock.named(&m.name).find(|id| {
            let p = lock.package(*id);
            matches!(p.source, LockSource::Path) && p.version.to_string() == version
        }) else {
            continue;
        };
        if m.name.as_str() == root {
            ask.roots.push(id);
        }
        let _prev = side.folders.insert(id, m.dir.as_str().to_owned());
        members.push((id, Package::from_member(m, alloc)));
    }
    if ask.roots.is_empty() {
        return Err(CutError::new(format!("{}: no member `{root}` in its lock", side.dir.display())));
    }
    let ask: &'f Ask<'f> = frame.alloc(ask);
    let mut res = Resolution::new(lock, target, target, ask, resolver, alloc);
    for (id, p) in members {
        res.member(id, p)
            .map_err(|e| CutError::new(format!("{}: {e}", side.dir.display())))?;
    }
    for _ in 0..64 {
        match res.pass().map_err(|e| CutError::new(format!("{}: {e}", side.dir.display())))? {
            Pass::Done(graph) => return Ok(graph),
            Pass::Partial(partial) => {
                let first = partial
                    .missing()
                    .first()
                    .ok_or_else(|| CutError::new(format!("{}: partial graph with empty missing list", side.dir.display())))?;
                let p = lock.package(*first);
                return Err(CutError::new(format!(
                    "{}: no manifest for {} {} ({} package(s) missing in all)",
                    side.dir.display(),
                    p.name,
                    p.version,
                    partial.missing().len()
                )));
            }
            Pass::Need(needs) => {
                for id in needs.iter() {
                    let package = answer_need(side, *id, req, http, frame, alloc)?;
                    res.package(*id, Some(package))
                        .map_err(|e| CutError::new(format!("{}: {e}", side.dir.display())))?;
                }
            }
        }
    }
    Err(CutError::new(format!("{}: no unit graph after 64 passes", side.dir.display())))
}

fn is_executable(meta: &std::fs::Metadata) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        meta.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        let _ = meta;
        false
    }
}

/// Iterative directory walk under `top/start_dir`, matching `toolchain_cut.rs`'s sorted traversal
/// without recursion (respecting `tools/ratchets/recursion.txt`).
fn walk_dir_iterative(top: &Path, start_dir: &str, out: &mut Vec<(String, Vec<u8>, Mode)>) -> Result<(), CutError> {
    let mut stack = vec![start_dir.to_owned()];
    while let Some(dir) = stack.pop() {
        let at = top.join(&dir);
        let entries = std::fs::read_dir(&at).map_err(|e| CutError::new(format!("{}: {e}", at.display())))?;
        let mut listed = Vec::new();
        for entry_res in entries {
            listed.push(entry_res.map_err(|e| CutError::new(format!("{}: {e}", at.display())))?);
        }
        listed.sort_by_key(|e| e.file_name());
        let mut subdirs = Vec::new();
        for entry in listed {
            let name = entry.file_name().into_string()
                .map_err(|name| CutError::new(format!("{}: non-UTF-8 source name {name:?}", at.display())))?;
            let path = if dir.is_empty() { name.clone() } else { format!("{dir}/{name}") };
            let kind = entry
                .file_type()
                .map_err(|e| CutError::new(format!("{}: {e}", entry.path().display())))?;
            if kind.is_dir() {
                if name.starts_with('.') || name == "target" {
                    continue;
                }
                subdirs.push(path);
            } else if kind.is_symlink() {
                let target = std::fs::read_link(entry.path())
                    .map_err(|e| CutError::new(format!("{}: {e}", entry.path().display())))?;
                let target = target.into_os_string().into_string()
                    .map_err(|value| CutError::new(format!("{path}: non-UTF-8 link target {value:?}")))?;
                out.push((path, target.into_bytes(), Mode::Link));
            } else if kind.is_file() {
                let bytes = std::fs::read(entry.path())
                    .map_err(|e| CutError::new(format!("{}: {e}", entry.path().display())))?;
                let meta = entry
                    .metadata()
                    .map_err(|e| CutError::new(format!("{}: {e}", entry.path().display())))?;
                let exec = is_executable(&meta);
                out.push((path, bytes, if exec { Mode::Exec } else { Mode::File }));
            } else {
                return Err(CutError::new(format!("{path}: special file in toolchain source tree")));
            }
        }
        for sub in subdirs.into_iter().rev() {
            stack.push(sub);
        }
    }
    Ok(())
}

fn covered_by_folder(path: &str, folders: &blaze_own::BTreeSet<String, Alloc<'_>>) -> bool {
    if folders.contains("") || folders.contains(path) {
        return true;
    }
    for (at, _) in path.match_indices('/') {
        if folders.contains(&path[..at]) {
            return true;
        }
    }
    false
}

fn join_rel(here: &str, target: &str) -> Option<String> {
    if target.is_empty() || target.starts_with('/') || target.contains(['\\', ':']) || target.chars().any(char::is_control) {
        return None;
    }
    let mut parts: Vec<&str> = here.split('/').filter(|p| !p.is_empty()).collect();
    for part in target.split('/') {
        match part {
            "" | "." => {}
            ".." => {
                let _popped = parts.pop()?;
            }
            other => parts.push(other),
        }
    }
    Some(parts.join("/"))
}

fn package_of(top: &Path, path: &str) -> Option<String> {
    let mut at = path.rsplit_once('/').map(|(d, _)| d.to_owned());
    while let Some(dir) = at {
        if top.join(&dir).join("Cargo.toml").is_file() {
            return Some(dir);
        }
        at = dir.rsplit_once('/').map(|(d, _)| d.to_owned());
    }
    None
}

fn reaches(text: &str) -> Vec<(bool, &str)> {
    let mut out = Vec::new();
    for (opener, attr) in [
        ("#[path = \"", true),
        ("include!(\"", false),
        ("include_str!(\"", false),
        ("include_bytes!(\"", false),
    ] {
        let mut rest = text;
        while let Some(at) = rest.find(opener) {
            rest = &rest[at + opener.len()..];
            if let Some(end) = rest.find('"') {
                out.push((attr, &rest[..end]));
            }
        }
    }
    out
}

fn crate_files(top: &Path, dir: &str, alloc: Alloc<'_>) -> Result<Vec<(String, Vec<u8>, Mode)>, CutError> {
    let mut files: BTreeMap<String, (Vec<u8>, Mode)> = BTreeMap::new();
    let mut folders = vec![dir.to_owned()];
    let mut singles: Vec<String> = Vec::new();
    let mut done_folders = blaze_own::BTreeSet::new_in(alloc);
    while !folders.is_empty() || !singles.is_empty() {
        let mut fresh: Vec<String> = Vec::new();
        for folder in core::mem::take(&mut folders) {
            if covered_by_folder(&folder, &done_folders) {
                continue;
            }
            done_folders.insert(folder.clone());
            let mut found = Vec::new();
            walk_dir_iterative(top, &folder, &mut found)?;
            for (path, bytes, mode) in found {
                fresh.push(path.clone());
                let _prev = files.insert(path, (bytes, mode));
            }
        }
        for single in core::mem::take(&mut singles) {
            if files.contains_key(&single) {
                continue;
            }
            let full = top.join(&single);
            let bytes = match std::fs::read(&full) {
                Ok(bytes) => bytes,
                Err(err) => {
                    bstd::error::ignored(err, CutIgnore::IncludeScanRead);
                    continue;
                }
            };
            fresh.push(single.as_str().to_owned());
            let _prev = files.insert(single, (bytes, Mode::File));
        }
        for path in fresh.iter().filter(|p| p.ends_with(".rs")) {
            let Some((raw_bytes, _)) = files.get(path) else { continue };
            let text = String::from_utf8_lossy(raw_bytes).into_owned();
            let here = path.rsplit_once('/').map_or("", |(d, _)| d);
            for (attr, target) in reaches(&text) {
                let Some(joined) = join_rel(here, target) else { continue };
                if covered_by_folder(&joined, &done_folders) {
                    continue;
                }
                if attr {
                    if let Some(package) = package_of(top, &joined) {
                        folders.push(package);
                    }
                } else {
                    singles.push(joined);
                }
            }
        }
    }
    Ok(files.into_iter().map(|(path, (bytes, mode))| (path, bytes, mode)).collect())
}

fn tree_pack<'f>(
    what: &str,
    files: &[(String, Vec<u8>, Mode)],
    frame: &'f blaze_mem::Frame,
    alloc: Alloc<'f>,
) -> Result<&'f [u8], CutError> {
    let mut entries = Vec::with_capacity(files.len());
    let mut data: u64 = 0;
    for (path, bytes, mode) in files {
        let len = u64::try_from(bytes.len())
            .map_err(|_| CutError::new(format!("{what}: file length overflows u64")))?;
        data = data
            .checked_add(len)
            .ok_or_else(|| CutError::new(format!("{what}: total pack length overflows u64")))?;
        entries.push(TreeEntry {
            path: path.clone(),
            kind: *mode,
            blake3: Blake3::of(bytes),
            len,
        });
    }
    let listing = tree::listing(&mut entries).map_err(|e| CutError::new(format!("{what}: {e:?}")))?;
    let source = Blake3::of(&listing).0;
    let limits = PackLimits { most_files: 200_000, most_bytes: 1 << 30, most_path: 4096 };
    let mut builder = Builder::new(Kind::Tree, source, limits, data, alloc)
        .map_err(|e| CutError::new(format!("{what}: {}", blaze_text::Shown(&e))))?;
    for (path, bytes, mode) in files {
        builder
            .file(path, *mode, bytes)
            .map_err(|e| CutError::new(format!("{what}: {path}: {}", blaze_text::Shown(&e))))?;
    }
    let built = builder
        .finish()
        .map_err(|e| CutError::new(format!("{what}: {}", blaze_text::Shown(&e))))?;
    Ok(frame.alloc_slice_copy(built.as_slice()))
}

fn role_of(origin: Origin, name: &str, source: &LockSource<'_>) -> Role {
    match (origin, name, source) {
        (Origin::Library, "core", _) => Role::Core,
        (Origin::Library, "alloc", _) => Role::Alloc,
        (Origin::Library, "std", _) => Role::Std,
        (Origin::Library, "proc_macro", _) => Role::ProcMacro,
        (Origin::Library, _, _) => Role::Library,
        (Origin::Workspace, "blaze-std", _) => Role::Bstd,
        (Origin::Workspace, _, LockSource::Registry { .. }) => Role::Registry,
        (Origin::Workspace, _, LockSource::Path | LockSource::Git { .. }) => Role::Blaze,
    }
}

fn kind_of(kind: &GraphKind<'_>) -> Option<UnitKind> {
    match kind {
        GraphKind::Lib => Some(UnitKind::Lib),
        GraphKind::ProcMacro => Some(UnitKind::ProcMacro),
        GraphKind::BuildScript => Some(UnitKind::BuildScript),
        GraphKind::Bin(_)
        | GraphKind::Test { .. }
        | GraphKind::IntegrationTest(_)
        | GraphKind::Example(_)
        | GraphKind::Bench(_) => None,
    }
}

fn edition_text(edition: edition::PackageEdition) -> String {
    match edition.blaze {
        Some(blaze) => blaze.manifest().to_owned(),
        None => edition.syntax.to_string(),
    }
}

struct CutUnit {
    root: String,
    features: Vec<String>,
    deps: Vec<(String, u32)>,
    krate: CrateKey,
    kind: UnitKind,
    for_host: bool,
    sysroot: Option<ImplicitSysroot>,
}

fn cut_target<'f>(
    graphs: &[(Origin, &UnitGraph<'f>, &Side<'f>)],
    facts: &mut BTreeMap<CrateKey, CrateFacts>,
) -> Result<Vec<CutUnit>, CutError> {
    let mut out = Vec::new();
    for (origin, graph, side) in graphs {
        let base = u32::try_from(out.len())
            .map_err(|_| CutError::new(String::from("unit count overflows u32")))?;
        let mut index = vec![None; graph.units.len()];
        let mut kept: u32 = 0;
        for (slot, u) in index.iter_mut().zip(graph.units.iter()) {
            if kind_of(&u.kind).is_some() {
                let target_idx = base
                    .checked_add(kept)
                    .ok_or_else(|| CutError::new(String::from("unit index overflows u32")))?;
                *slot = Some(target_idx);
                kept = kept
                    .checked_add(1)
                    .ok_or_else(|| CutError::new(String::from("kept unit count overflows u32")))?;
            }
        }
        for u in graph.units.iter() {
            let Some(kind) = kind_of(&u.kind) else { continue };
            let key = (*origin, u.package);
            let p = side.lock.package(u.package);
            let dir = match (origin, &p.source) {
                (Origin::Library, LockSource::Registry { .. }) => format!("vendor/{}-{}", p.name, p.version),
                (Origin::Workspace, LockSource::Registry { .. }) => String::new(),
                (Origin::Library | Origin::Workspace, LockSource::Path | LockSource::Git { .. }) => side
                    .folders
                    .get(&u.package)
                    .cloned()
                    .ok_or_else(|| CutError::new(format!("{} {}: path package with no folder", p.name, p.version)))?,
            };
            if kind == UnitKind::Lib || kind == UnitKind::ProcMacro {
                let _prev = facts.insert(
                    key,
                    CrateFacts {
                        name: u.name.to_string(),
                        version: u.version.to_string(),
                        edition: edition_text(u.edition),
                        lib: u.crate_name.to_string(),
                        root: u.root.to_string(),
                        dir,
                    },
                );
            } else {
                let _entry = facts.entry(key).or_insert_with(|| CrateFacts {
                    name: u.name.to_string(),
                    version: u.version.to_string(),
                    edition: edition_text(u.edition),
                    lib: String::new(),
                    root: String::new(),
                    dir,
                });
            }
            let mut deps = Vec::with_capacity(u.deps.len());
            for d in u.deps.iter() {
                let dep_idx = index
                    .get(d.unit.index())
                    .copied()
                    .flatten()
                    .ok_or_else(|| CutError::new(format!("{}: dependency on a unit that is no library", u.name)))?;
                deps.push((d.name.to_string(), dep_idx));
            }
            out.push(CutUnit {
                krate: key,
                kind,
                for_host: u.for_host,
                root: u.root.to_string(),
                features: u.features.iter().map(|f| f.to_string()).collect(),
                deps,
                sysroot: None,
            });
        }
    }
    Ok(out)
}

fn pack_footer(pack: &[u8]) -> Result<[u8; 32], CutError> {
    let at = pack
        .len()
        .checked_sub(32)
        .ok_or_else(|| CutError::new(String::from("pack is shorter than its 32-byte BLAKE3 footer")))?;
    pack[at..]
        .try_into()
        .map_err(|_| CutError::new(String::from("pack footer slice is not 32 bytes")))
}

/// Resolves the canonical pack slice (`&'f [u8]`) and pack kind (`1` registry / `3` tree) for `key`,
/// preserving the arena lifetime `'f` independently of `key` (avoiding borrow-checker `E0597`).
fn pack_of<'f>(
    key: CrateKey,
    shared_packs: &BTreeMap<CrateKey, &'f [u8]>,
    workspace_packs: &BTreeMap<LockId, &'f [u8]>,
    tree_packs: &BTreeMap<CrateKey, &'f [u8]>,
) -> Result<(&'f [u8], u8), CutError> {
    if let Some(&pack) = shared_packs.get(&key) {
        return Ok((pack, 1));
    }
    if key.0 == Origin::Workspace {
        if let Some(&pack) = workspace_packs.get(&key.1) {
            return Ok((pack, 1));
        }
    }
    tree_packs
        .get(&key)
        .copied()
        .map(|pack| (pack, 3))
        .ok_or_else(|| CutError::new(format!("missing built pack for crate key {key:?}")))
}

/// Cuts the canonical Blaze toolchain from workspace checkout `req.tree` completely in-process.
pub(super) fn cut_workspace_toolchain(req: &CutWorkspaceRequest<'_>) -> Result<CutShelfOutput, CutError> {
    let frame = blaze_mem::Frame::with_reserve(CUT_FRAME_RESERVE, blaze_mem::Tag::Other)
        .map_err(|e| CutError::new(format!("toolchain cut frame: {e:?}")))?;
    let frame_ref: &blaze_mem::Frame = &frame;
    let alloc: Alloc<'_> = frame_ref.alloc(blaze_own::Erased::new(frame_ref)).handle();

    let answers = AnswerDocs::load(req.tree, alloc)?;
    let mut http = CrateHttpClient::new();
    let mut library = load_side(Origin::Library, &req.tree.join("library"), frame_ref, alloc)?;
    let mut workspace = load_side(Origin::Workspace, req.tree, frame_ref, alloc)?;

    let mut facts: BTreeMap<CrateKey, CrateFacts> = BTreeMap::new();
    let mut cut: Vec<(String, Vec<CutUnit>)> = Vec::new();
    let mut target_cfgs: Vec<Vec<(String, Option<String>)>> = Vec::new();

    let recorded_owned = recorded_targets(&answers)?;
    let recorded: Vec<&str> = recorded_owned.iter().map(String::as_str).collect();
    let asked: Vec<SideTriple<'_, TargetSide>> =
        CANONICAL_RELEASE_TARGETS.iter().map(|t| SideTriple::target(*t)).collect();
    let triples =
        cut_triples(&asked, Some(SideTriple::macros()), &recorded, alloc).map_err(|e| CutError::new(format!("{e}")))?;

    let triples = LinearGuard::new(triples, move |v| v.drop_with(alloc));
    for triple in triples.as_slice().iter().copied() {
        let (desc, atoms) = target_desc(&answers, triple, alloc)?;
        target_cfgs.push(atoms);
        let target: &TargetDesc<'_> = frame_ref.alloc(desc);
        let lib_graph = resolve_graph(&mut library, "sysroot", SYSROOT_FEATURES, target, req, &mut http, frame_ref, alloc)?;
        let ws_graph = resolve_graph(&mut workspace, "blaze-std", &[], target, req, &mut http, frame_ref, alloc)?;
        let units = cut_target(&[(Origin::Library, &lib_graph, &library), (Origin::Workspace, &ws_graph, &workspace)], &mut facts)?;
        cut.push((triple.to_owned(), units));
    }

    // Deduplicate vendored registry crates in `library/` against identical SHA-256 registry packs
    // from `workspace`, matching `toolchain_cut.rs` bit-for-bit.
    let mut ws_registry_by_pin: BTreeMap<(String, String, String), &[u8]> = BTreeMap::new();
    for (&ws_id, &pack) in &workspace.packs {
        let p = workspace.lock.package(ws_id);
        if let Checksum::Sha256(hex) = &p.checksum {
            let _prev = ws_registry_by_pin.insert(
                (p.name.as_str().to_owned(), p.version.to_string(), hex.as_str().to_owned()),
                pack,
            );
        }
    }
    let mut shared_packs: BTreeMap<CrateKey, &[u8]> = BTreeMap::new();
    for (key, row) in facts.iter_mut() {
        if key.0 == Origin::Library {
            let p = library.lock.package(key.1);
            if !matches!(p.source, LockSource::Registry { .. }) {
                continue;
            }
            let Checksum::Sha256(hex) = &p.checksum else { continue };
            if let Some(&pack) = ws_registry_by_pin.get(&(
                    p.name.as_str().to_owned(),
                    p.version.to_string(),
                    hex.as_str().to_owned(),
                ))
            {
                row.dir.clear();
                let _prev = shared_packs.insert(*key, pack);
            }
        }
    }

    let mut tree_packs: BTreeMap<CrateKey, &[u8]> = BTreeMap::new();
    for (key, row) in &facts {
        if (key.0 == Origin::Workspace && workspace.packs.contains_key(&key.1)) || shared_packs.contains_key(key) {
            continue;
        }
        let top = match key.0 {
            Origin::Library => library.dir.as_path(),
            Origin::Workspace => req.tree,
        };
        let files = crate_files(top, &row.dir, alloc)?;
        let label = format!("{} {} ({})", row.name, row.version, row.dir);
        let packed = tree_pack(&label, &files, frame_ref, alloc)?;
        let _prev = tree_packs.insert(*key, packed);
    }

    let keys: Vec<CrateKey> = facts.keys().copied().collect();
    let mut crates: Vec<CrateIn<'_>> = Vec::with_capacity(facts.len());
    for (key, row) in &facts {
        let (pack, pack_kind) = pack_of(*key, &shared_packs, &workspace.packs, &tree_packs)?;
        let source = match key.0 {
            Origin::Library => &library.lock.package(key.1).source,
            Origin::Workspace => &workspace.lock.package(key.1).source,
        };
        let pack_len = u64::try_from(pack.len())
            .map_err(|_| CutError::new(String::from("pack length overflows u64")))?;
        crates.push(CrateIn {
            name: row.name.as_str(),
            version: row.version.as_str(),
            edition: row.edition.as_str(),
            lib: row.lib.as_str(),
            root: row.root.as_str(),
            dir: row.dir.as_str(),
            role: role_of(key.0, row.name.as_str(), source),
            pack_kind,
            pack_len,
            pack: pack_footer(pack)?,
        });
    }

    let index_of = |key: CrateKey| -> Result<u32, CutError> {
        let pos = keys
            .binary_search(&key)
            .map_err(|_| CutError::new(format!("unit crate key {key:?} missing from crate table")))?;
        u32::try_from(pos).map_err(|_| CutError::new(String::from("crate index overflows u32")))
    };

    let mut opened: BTreeMap<CrateKey, PackView<'_>> = BTreeMap::new();
    for (t, (triple, units)) in cut.iter_mut().enumerate() {
        let atoms = target_cfgs.get(t).ok_or_else(|| CutError::new(format!("{triple}: missing target cfg")))?;
        let find_role = |role: Role| -> Result<u32, CutError> {
            for (at, u) in units.iter().enumerate() {
                if u.kind == UnitKind::Lib && !u.for_host {
                    let crate_idx = usize::try_from(index_of(u.krate)?)
                        .map_err(|_| CutError::new(String::from("crate index overflows usize")))?;
                    if crates.get(crate_idx).map_or(false, |c| c.role == role) {
                        return u32::try_from(at)
                            .map_err(|_| CutError::new(String::from("unit index overflows u32")));
                    }
                }
            }
            Err(CutError::new(format!("{triple}: sysroot graph has no {role:?} library unit")))
        };
        let sys = SysrootUnits {
            core: find_role(Role::Core)?,
            alloc: find_role(Role::Alloc)?,
            std: find_role(Role::Std)?,
        };
        for u in units.iter_mut() {
            let key = u.krate;
            let row = facts
                .get(&key)
                .ok_or_else(|| CutError::new(format!("missing facts for {key:?}")))?;
            let view = if let Some(&cached) = opened.get(&key) {
                cached
            } else {
                let (pack, _) = pack_of(key, &shared_packs, &workspace.packs, &tree_packs)?;
                let v = PackView::open_verified(pack)
                    .map_err(|e| CutError::new(format!("{} {}: {}", row.name, row.version, blaze_text::Shown(&e))))?;
                let _prev = opened.insert(key, v);
                v
            };
            let dir = row.dir.as_str();
            let path = join_rel(dir, &u.root)
                .filter(|path| {
                    path != dir && (dir.is_empty() || path.strip_prefix(dir).is_some_and(|rest| rest.starts_with('/')))
                })
                .ok_or_else(|| CutError::new(format!(
                    "{} {}: unit root {:?} is invalid or outside package {dir:?}", row.name, row.version, u.root
                )))?;
            let mut cfg: Vec<(&str, Option<&str>)> =
                atoms.iter().map(|(n, v)| (n.as_str(), v.as_deref())).collect();
            cfg.extend(u.features.iter().map(|f| ("feature", Some(f.as_str()))));
            // crate_facts accepts only optional text. Report the first pack refusal before any scan error.
            let refused = core::cell::OnceCell::new();
            let file = |p: &str| {
                if refused.get().is_some() {
                    return None;
                }
                match view.read_str_slice(p, frame_ref) {
                    Ok(text) => text,
                    Err(err) => {
                        refused.get_or_init(|| CutError::new(format!(
                            "{triple}: {} {}: {p}: {}", row.name, row.version, blaze_text::Shown(&err)
                        )));
                        None
                    }
                }
            };
            let read = crate_facts(&path, file, &cfg, alloc);
            if let Some(err) = refused.into_inner() {
                return Err(err);
            }
            let read = read
                .map_err(|e| CutError::new(format!("{triple}: {} {} (root {path}): {e}", row.name, row.version)))?;
            u.sysroot = Some(read.sysroot);
            if u.kind == UnitKind::Lib && !u.for_host {
                let explicit: Vec<String> = u.deps.iter().map(|(n, _)| n.clone()).collect();
                for (edge, unit) in implied_edges(&read, sys, |n| explicit.iter().any(|e| e == n)).into_iter().flatten() {
                    u.deps.push((edge.to_owned(), unit));
                }
            }
        }
        let deps: Vec<Vec<u32>> = units.iter().map(|u| u.deps.iter().map(|(_, d)| *d).collect()).collect();
        let slices: Vec<&[u32]> = deps.iter().map(Vec::as_slice).collect();
        if let Some(at) = first_in_cycle(&slices, alloc).map_err(|e| CutError::new(format!("{e}")))? {
            let key = units.get(at).ok_or_else(|| CutError::new(format!("{triple}: invalid cycle index {at}")))?.krate;
            let row = facts
                .get(&key)
                .ok_or_else(|| CutError::new(format!("missing facts for {key:?}")))?;
            return Err(CutError::new(format!(
                "{triple}: {} {} is on or above a dependency cycle once implied sysroot edges are added",
                row.name, row.version
            )));
        }
    }

    let unit_rows: Vec<(Vec<Vec<&str>>, Vec<Vec<(&str, u32)>>)> = cut
        .iter()
        .map(|(_, units)| {
            (
                units.iter().map(|u| u.features.iter().map(String::as_str).collect()).collect(),
                units.iter().map(|u| u.deps.iter().map(|(n, i)| (n.as_str(), *i)).collect()).collect(),
            )
        })
        .collect();

    let mut targets_units: Vec<Vec<UnitIn<'_>>> = Vec::with_capacity(cut.len());
    for ((_, units), (features, deps)) in cut.iter().zip(&unit_rows) {
        let mut target_units = Vec::with_capacity(units.len());
        for ((u, features), deps) in units.iter().zip(features).zip(deps) {
            let sysroot = u
                .sysroot
                .ok_or_else(|| CutError::new(String::from("unit missing computed implicit sysroot")))?;
            target_units.push(UnitIn {
                krate: index_of(u.krate)?,
                kind: u.kind,
                for_host: u.for_host,
                root: u.root.as_str(),
                features: features.as_slice(),
                deps: deps.as_slice(),
                sysroot,
            });
        }
        targets_units.push(target_units);
    }

    let cfg_rows: Vec<Vec<(&str, Option<&str>)>> = target_cfgs
        .iter()
        .map(|atoms| atoms.iter().map(|(name, value)| (name.as_str(), value.as_deref())).collect())
        .collect();
    let targets: Vec<TargetIn<'_>> = cut
        .iter()
        .zip(&targets_units)
        .zip(&cfg_rows)
        .map(|(((triple, _), units), cfg)| TargetIn {
            triple: triple.as_str(),
            units: units.as_slice(),
            cfg: cfg.as_slice(),
        })
        .collect();

    let manifest_buf = record::write(&crates, &targets, alloc).map_err(|e| CutError::new(format!("{e}")))?;
    let manifest_buf = LinearGuard::new(manifest_buf, move |v| v.drop_with(alloc));
    let manifest_bytes = manifest_buf.as_slice().to_vec();
    let id = ToolchainView::id_of_bytes(&manifest_bytes);
    let _view = ToolchainView::open(&manifest_bytes, id)
        .map_err(|e| CutError::new(format!("freshly cut manifest failed verification: {e}")))?;

    let mut packs: BTreeMap<[u8; 32], Vec<u8>> = BTreeMap::new();
    for key in &keys {
        let (pack, _) = pack_of(*key, &shared_packs, &workspace.packs, &tree_packs)?;
        let digest = pack_footer(pack)?;
        let _entry = packs.entry(digest).or_insert_with(|| pack.to_vec());
    }

    Ok(CutShelfOutput {
        id,
        manifest: manifest_bytes,
        packs,
    })
}
