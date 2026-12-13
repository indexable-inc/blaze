#![forbid(unsafe_code)]

//! `toolchain_cut <json>`: cuts the toolchain from a blaze tree (docs/plan/design/toolchain.md).
//! A script, not library code: it runs once at install, so it lives here with the repository's
//! other tools, beside the reader it writes for (crates/blaze-toolchain, which opens no file).
//!
//! ```text
//! {"tree": "/path/to/blaze", "shelf": "/tmp/tc-shelf", "registry": "/tmp/tc-registry",
//!  "write_pin": true, "fetch": true}
//! ```
//!
//! - Resolves, per target, the sysroot's units with blaze-unit-graph: `sysroot` (its default
//!   features and `SYSROOT_FEATURES`, as rustc's own build of std asks them) on
//!   `library/Cargo.lock`, and `blaze-std` (its default features) on the tree's
//!   `Cargo.lock`. A target's cfgs are those rustc printed for it, as `harness/answers.py`
//!   recorded them in `pins/answers/rustc.json` (no compiler is asked).
//! - Packs: one of `library/` (kind 3), one of the blaze crates beneath bstd (kind 3, each
//!   crate's folder under its path in the tree), and one per registry crate beneath bstd, made
//!   from the `.crate` the lock pins exactly as `Fetch` makes it (kind 1).
//! - Writes the manifest and every pack to the shelf (each file by its BLAKE3, written to a
//!   temporary name and renamed; a file already there is read and its digest compared), and
//!   with `write_pin` the id to `crates/blaze-toolchain/PINNED`.
//! - With `check`, writes nothing and fails when `PINNED` is not the id the tree cuts to.
//!   Both pin operations require the release targets and macro side, which are the defaults.
//! - With `macro_side`, also cuts the macro side, `wasm32-wasip1` (blaze_toolchain::side): the
//!   library proc macros and build scripts are built against, kept apart from the target side's
//!   by type. The triples cut are the targets and the macro side's, sorted, each once; one not
//!   among the pinned nightly's recorded targets is refused by name before anything is resolved.
//! - With `cfront`, the path of an unpacked blaze LLVM prefix (`llvm.py fetch`), also puts its
//!   C toolchain helper on the shelf (D174, docs/plan/design/c.md "The toolchain side"):
//!   `bin/blaze-cfront`, checked against `pins/cfront.json` for the prefix's target, as
//!   `<shelf>/cfront/<sha256>/blaze-cfront`, beside the clang shelf's `<shelf>/clang/<sha256>/`.

use std::collections::BTreeMap;
use std::fs;
use std::io::{self, BufRead, Read, Seek, Write};
use std::path::{Path, PathBuf};
use std::time::Instant;

use blaze_fetch::pack::{Builder, Codec, Kind, Limits as PackLimits};
use blaze_fetch::tree::{self, Entry as TreeEntry};
use blaze_fetch::unpack::{self, Limits as UnpackLimits};
use blaze_fetch::{Blake3, Mode, PackView, SourceId};
use blaze_manifest::layout::{Entry, Layout, Need, Pass as LayoutPass, Units};
use blaze_manifest::lock::{Checksum, Lock, LockId, LockSource};
use blaze_mem::{Kept, Tag};
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_script::input::{self, Fields, Input, InputError};
use blaze_toolchain::implied::{ImplicitSysroot, SysrootUnits, crate_facts, first_in_cycle, implied_edges};
use blaze_toolchain::record::{self, CrateIn, Role, TargetIn, UnitIn, UnitKind};
use blaze_toolchain::side::{CANONICAL_RELEASE_TARGETS, SideTriple, TargetSide, cut_triples};
use blaze_toolchain::ToolchainView;
use blaze_unit_graph::{Ask, CfgAtom, Package, Pass, Resolution, Resolver, TargetDesc, UnitGraph, UnitKind as GraphKind};

#[path = "../regular.rs"]
mod regular;
#[path = "../staging.rs"]
mod staging;

const SCRIPT: &str = "toolchain_cut";
const TREE_LIMITS: PackLimits = PackLimits { most_files: 200_000, most_bytes: 1 << 30, most_path: 4096 };
const CANONICAL_RELEASE_TARGETS: &[&str] = &[
    "aarch64-apple-darwin",
    "aarch64-pc-windows-msvc",
    "aarch64-unknown-linux-gnu",
    "x86_64-unknown-linux-gnu",
    "x86_64-pc-windows-msvc",
    "wasm64-blaze-wasip1",
];

struct Args {
    tree: String,
    targets: Vec<String>,
    registry: String,
    /// Optional path to blaze's fetched source packs (`$HOME/.blaze/sources`). When present,
    /// workspace registry crates already stored there are verified with `PackView::open_source`
    /// and reused without `.crate` archives.
    sources: String,
    /// When `true`, download any missing workspace registry `.crate` directly from
    /// `https://static.crates.io/crates/<name>/<name>-<version>.crate` into `registry`, verifying
    /// its SHA-256 against `Cargo.lock` before use (zero cargo required).
    fetch: bool,
    shelf: String,
    write_pin: bool,
    check: bool,
    macro_side: bool,
    /// D174: an unpacked blaze LLVM prefix whose `bin/blaze-cfront` is put on the shelf
    /// (`place_cfront`); empty for none.
    cfront: String,
}

impl Input for Args {
    const FIELDS: &'static [&'static str] =
        &["tree", "targets", "registry", "sources", "fetch", "shelf", "write_pin", "check", "macro_side", "cfront"];
    fn parse(f: &Fields<'_>) -> Result<Args, InputError> {
        let mut targets = if f.get("targets").is_some() {
            f.strs("targets")?
        } else {
            CANONICAL_RELEASE_TARGETS.iter().map(|target| (*target).to_owned()).collect()
        };
        targets.sort_unstable();
        targets.dedup();
        let macro_side = f.bool("macro_side", Some(true))?;
        let write_pin = f.bool("write_pin", Some(false))?;
        let check = f.bool("check", Some(false))?;
        if check && write_pin {
            return Err(InputError("check and write_pin are mutually exclusive".to_string()));
        }
        let canonical_targets = targets.len() == CANONICAL_RELEASE_TARGETS.len()
            && targets.iter().all(|target| CANONICAL_RELEASE_TARGETS.contains(&target.as_str()));
        if (write_pin || check) && (!macro_side || !canonical_targets) {
            return Err(InputError(format!(
                "write_pin and check require macro_side: true and the canonical release targets {CANONICAL_RELEASE_TARGETS:?}; omit both fields to use these defaults"
            )));
        }
        let tree = f.str("tree", None)?;
        let shelf = f.str("shelf", None)?;
        if tree.is_empty() || (!check && shelf.is_empty()) {
            return Err(InputError("tree and output shelf must be nonempty paths".to_string()));
        }
        Ok(Args {
            tree,
            targets,
            registry: f.str("registry", Some(""))?,
            sources: f.str("sources", Some(""))?,
            fetch: f.bool("fetch", Some(false))?,
            shelf,
            write_pin,
            check,
            macro_side,
            cfront: f.str("cfront", Some(""))?,
        })
    }
}

/// Where workspace registry crates come from while resolving `blaze-std`.
struct RegistrySource<'a> {
    registry: Option<&'a Path>,
    sources: Option<&'a Path>,
    fetch: bool,
    cache_downloads: bool,
}

fn fail(message: &str) -> ! {
    blaze_script::fail(SCRIPT, message)
}

fn report(args: std::fmt::Arguments<'_>) {
    writeln!(io::stdout().lock(), "{args}").unwrap_or_else(|e| fail(&format!("writing stdout: {e}")));
}

/// Only a missing file or directory is an absent input.
fn optional<T>(path: &Path, result: io::Result<T>) -> Option<T> {
    match result {
        Ok(value) => Some(value),
        Err(e) if e.kind() == io::ErrorKind::NotFound => None,
        Err(e) => fail(&format!("{}: {e}", path.display())),
    }
}

fn open_input(path: &Path) -> Option<(fs::File, fs::Metadata)> {
    let expected = optional(path, fs::symlink_metadata(path))?;
    let file = regular::open_regular(path, &expected).unwrap_or_else(|e| fail(&e));
    Some((file, expected))
}

fn finish_read(path: &Path, expected: &fs::Metadata) {
    let current = fs::symlink_metadata(path).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
    if !regular::same_file(expected, &current) {
        fail(&format!("{}: file changed during read", path.display()));
    }
}

/// Take length and executable bits from the file verified against the open handle.
fn read_limited(path: &Path, limit: u64) -> Option<(Vec<u8>, fs::Metadata)> {
    let (file, meta) = open_input(path)?;
    if meta.len() > limit {
        fail(&format!("{}: expected a regular file of at most {limit} bytes", path.display()));
    }
    let mut bytes = Vec::new();
    let cap = limit.checked_add(1).unwrap_or_else(|| fail("invalid file size limit"));
    file.take(cap).read_to_end(&mut bytes).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
    let actual = u64::try_from(bytes.len()).unwrap_or_else(|e| fail(&format!("{}: file length: {e}", path.display())));
    if actual != meta.len() {
        fail(&format!("{}: file length changed during read", path.display()));
    }
    finish_read(path, &meta);
    Some((bytes, meta))
}

fn required_bytes(path: &Path, limit: u64) -> Vec<u8> {
    read_limited(path, limit).unwrap_or_else(|| fail(&format!("{}: missing file", path.display()))).0
}

fn read_text(path: &Path) -> Option<String> {
    let (bytes, _) = read_limited(path, TREE_LIMITS.most_bytes)?;
    Some(String::from_utf8(bytes).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display()))))
}

fn required_text(path: &Path) -> String {
    read_text(path).unwrap_or_else(|| fail(&format!("{}: missing file", path.display())))
}

/// The caller chooses the parent directory. Reject a redirected root even
/// with a trailing slash or dot, before opening or creating anything under it.
fn directory_root(path: &str) -> PathBuf {
    let root: PathBuf = Path::new(path).components().collect();
    if let Some(meta) = optional(&root, fs::symlink_metadata(&root)) {
        if !meta.is_dir() {
            fail(&format!("{}: expected a directory, not a symlink or file", root.display()));
        }
    }
    root
}

/// Manifest and source paths are slash-separated relative names. Never follow a
/// symlink on the way to a file we will include in a pack or overwrite.
fn under(root: &Path, relative: &str) -> PathBuf {
    let mut path = root.to_path_buf();
    if relative.is_empty() {
        return path;
    }
    for part in relative.split('/') {
        if matches!(part, "" | "." | "..") || part.contains(['\\', ':', '\0']) || part.chars().any(char::is_control) {
            fail(&format!("{}: invalid relative path {relative:?}", root.display()));
        }
        path.push(part);
        if let Some(meta) = optional(&path, fs::symlink_metadata(&path)) {
            if !meta.is_file() && !meta.is_dir() {
                fail(&format!("{}: unexpected symlink or special file", path.display()));
            }
        }
    }
    path
}

fn entry_info(entry: &fs::DirEntry) -> (String, fs::FileType) {
    let name = entry.file_name().into_string().unwrap_or_else(|_| fail(&format!("non-UTF-8 path: {:?}", entry.path())));
    if name.contains(['\\', ':']) || name.chars().any(char::is_control) {
        fail(&format!("invalid path component: {:?}", entry.path()));
    }
    let kind = entry.file_type().unwrap_or_else(|e| fail(&format!("{}: {e}", entry.path().display())));
    (name, kind)
}

/// Where a package's files are read from while its manifest is resolved.
enum Files<'p> {
    Disk(PathBuf),
    /// A registry crate's pack: its paths are relative to the crate's top.
    Pack(PackView<'p>),
}

impl Files<'_> {
    fn read(&self, path: &str) -> Option<String> {
        match self {
            Files::Disk(anchor) => {
                let file = under(anchor, path);
                read_text(&file)
            }
            Files::Pack(view) => {
                let file = view.read(path, Kept(Tag::Store))
                    .unwrap_or_else(|e| fail(&format!("{path}: {}", blaze_text::Shown(&e))))?;
                Some(String::from_utf8(file.bytes.as_slice().to_vec()).unwrap_or_else(|e| fail(&format!("{path}: {e}"))))
            }
        }
    }

    /// `dir`'s entries, sorted: (name, is a directory).
    fn list(&self, dir: &str) -> Option<Vec<(String, bool)>> {
        let mut out = match self {
            Files::Disk(anchor) => {
                let path = under(anchor, dir);
                optional(&path, fs::read_dir(&path))?
                    .map(|entry| {
                        let entry = entry.unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
                        let (name, kind) = entry_info(&entry);
                        (name, kind.is_dir())
                    })
                    .collect::<Vec<_>>()
            }
            Files::Pack(view) => {
                let prefix = if dir.is_empty() { String::new() } else { format!("{dir}/") };
                let mut seen = BTreeMap::new();
                for entry in view.entries() {
                    let Some(rest) = entry.path.strip_prefix(prefix.as_str()) else { continue };
                    match rest.split_once('/') {
                        Some((name, _)) => seen.insert(name.to_string(), true),
                        None => seen.insert(rest.to_string(), false),
                    };
                }
                if seen.is_empty() && !dir.is_empty() {
                    return None;
                }
                seen.into_iter().collect()
            }
        };
        out.sort();
        Some(out)
    }
}

/// A `Layout` started at `start` within `files`, run to its end.
fn layout(files: &Files<'_>, start: &str, alloc: Alloc<'static>) -> Result<Units<'static>, String> {
    let mut reader = Layout::new(start, alloc).map_err(|e| e.to_string())?;
    for _ in 0..64 {
        let needs = match reader.pass().map_err(|e| e.to_string())? {
            LayoutPass::Done(units) => return Ok(units),
            LayoutPass::Need(needs) => needs,
        };
        for need in needs.iter() {
            match need {
                Need::Manifest(path) => {
                    let text = files.read(path.as_str());
                    reader.manifest(path, text.as_deref()).map_err(|e| format!("{}: {e}", path.as_str()))?;
                }
                Need::Listing(dir) => {
                    let listed = files.list(dir.as_str());
                    let entries: Option<Vec<Entry<'_>>> = listed.as_ref().map(|l| l.iter().map(|(name, is_dir)| Entry { name, is_dir: *is_dir }).collect());
                    reader.listing(dir, entries.as_deref());
                }
            }
        }
    }
    Err(format!("{start}: no layout after 64 passes"))
}

/// A target's cfgs from the recorded answers (`pins/answers/rustc.json`, plus blaze's own
/// targets in `pins/answers/own_targets.json`): as
/// blaze-unit-graph takes them, and as the record holds them ((name, value), sorted, each once).
fn target_desc(tree: &Path, triple: &str, alloc: Alloc<'static>) -> (TargetDesc<'static>, Vec<(String, Option<String>)>) {
    let mut found = None;
    for rel in [blaze_pins::ANSWERS_PATH, blaze_pins::OWN_TARGETS_PATH] {
        let path = under(tree, rel);
        let text = required_text(&path);
        let data = blaze_script::json::parse(&text).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
        if let Some(target) = data.get("targets").and_then(|t| t.get(triple)) {
            found = Some((path, target.clone()));
            break;
        }
    }
    let Some((path, target)) = found else {
        fail(&format!(
            "{} / {}: no recorded answers for the target `{triple}`",
            tree.join(blaze_pins::ANSWERS_PATH).display(),
            tree.join(blaze_pins::OWN_TARGETS_PATH).display(),
        ))
    };
    let strs = |key: &str| -> Vec<String> {
        if key == "nightly_cfg" && target.get(key).is_none() {
            return Vec::new();
        }
        let invalid = || -> ! { fail(&format!("{}: {triple} {key} must be a list of strings", path.display())) };
        let entries = target.get(key).and_then(|v| v.as_list()).unwrap_or_else(|| invalid());
        entries.iter().map(|s| s.as_str().unwrap_or_else(|| invalid()).to_string()).collect()
    };
    let Some(panic) = target.get("panic").and_then(|p| p.as_str()) else { fail(&format!("{}: `{triple}` has no `panic`", path.display())) };
    let mut lines = strs("cfg");
    lines.extend(strs("nightly_cfg"));
    lines.push(format!("panic=\"{panic}\""));
    lines.sort();
    lines.dedup();
    let mut atoms: Vec<(String, Option<String>)> = lines
        .iter()
        .map(|line| match line.split_once('=') {
            Some((name, value)) => (name.to_string(), Some(value.trim_matches('"').to_string())),
            None => (line.clone(), None),
        })
        .collect();
    atoms.sort();
    atoms.dedup();
    let cfg = atoms.iter().map(|(name, value)| match value {
        Some(value) => CfgAtom::pair(name, value, alloc),
        None => CfgAtom::flag(name, alloc),
    });
    (TargetDesc::new(triple, cfg, alloc), atoms)
}

/// The targets whose answers are recorded in `rustc.json` and `own_targets.json` (the same files
/// `target_desc` reads a target's cfgs from).
fn recorded_targets(tree: &Path) -> Vec<String> {
    let mut out = Vec::new();
    for rel in [blaze_pins::ANSWERS_PATH, blaze_pins::OWN_TARGETS_PATH] {
        let path = under(tree, rel);
        let text = required_text(&path);
        let data = blaze_script::json::parse(&text).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())));
        let Some(targets) = data.get("targets").and_then(|t| t.as_map()) else {
            fail(&format!("{}: no `targets` object", path.display()))
        };
        out.extend(targets.iter().map(|(triple, _)| triple.to_owned()));
    }
    out.sort();
    out.dedup();
    out
}

/// Which tree a crate is from.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Origin {
    Library,
    Workspace,
}

/// A lock, its tree's layout, and the registry packs made while resolving on it.
struct Side {
    origin: Origin,
    dir: PathBuf,
    lock: &'static Lock<'static>,
    units: Units<'static>,
    /// A registry crate's pack, by lock id, with its manifest's layout.
    packs: BTreeMap<LockId, &'static [u8]>,
    /// A path package that is no member, by lock id: its folder under `dir`.
    folders: BTreeMap<LockId, String>,
}

fn side(origin: Origin, dir: &Path, alloc: Alloc<'static>) -> Side {
    let path = under(dir, "Cargo.lock");
    let bytes: &'static [u8] = required_bytes(&path, TREE_LIMITS.most_bytes).leak();
    let lock: &'static Lock<'static> = match Lock::read(bytes, alloc) {
        Ok(lock) => Box::leak(Box::new(lock)),
        Err(e) => fail(&format!("{}: {e}", path.display())),
    };
    let units = layout(&Files::Disk(dir.to_path_buf()), "", alloc).unwrap_or_else(|e| fail(&format!("{}: {e}", dir.display())));
    Side { origin, dir: dir.to_path_buf(), lock, units, packs: BTreeMap::new(), folders: BTreeMap::new() }
}

/// The name and version each occupy a single unescaped URL and filesystem component.
fn registry_components(name: &str, version: &str) -> bool {
    let ordinary = |b: u8| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_');
    !name.is_empty() && name.bytes().all(ordinary)
        && !version.is_empty() && version.bytes().all(|b| ordinary(b) || matches!(b, b'.' | b'+'))
}

/// Allow the three HTTP status digits and probe one byte beyond the limit.
fn read_response(input: impl Read, limit: u64) -> io::Result<Vec<u8>> {
    let cap = limit.checked_add(4).ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "invalid response limit"))?;
    let mut bytes = Vec::new();
    input.take(cap).read_to_end(&mut bytes)?;
    if u64::try_from(bytes.len()).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))? == cap {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "oversized curl response"));
    }
    Ok(bytes)
}

/// Keep curl away from the filesystem. A failed attempt cannot leave a partial
/// cache file. Only publish the SHA-256 checked archive in `answer`.
fn fetch_crate(what: &str, name: &str, version: &str) -> Vec<u8> {
    let url = format!("https://static.crates.io/crates/{name}/{name}-{version}.crate");
    let limit = blaze_fetch::Limits::REAL.crate_most.to_string();
    let mut command = std::process::Command::new("curl");
    command
        .args(["-q", "--globoff", "--proto", "=https", "--proto-redir", "=https", "--tlsv1.2",
               "-fsSL", "--max-time", "60", "--max-filesize", &limit,
               "--write-out", "%{http_code}", "--", &url])
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::inherit());
    // A pipe cannot rewind partial responses between curl retries.
    let mut delays = [1u64, 2, 4].into_iter();
    let mut output = loop {
        let mut child = command.spawn().unwrap_or_else(|e| fail(&format!("{what}: running curl for {url}: {e}")));
        // Drop the read end and reap before reporting any pipe or size error.
        let response = child.stdout.take().ok_or_else(|| io::Error::other("missing curl stdout"))
            .and_then(|stdout| read_response(stdout, blaze_fetch::Limits::REAL.crate_most));
        let status = child.wait().unwrap_or_else(|e| fail(&format!("{what}: waiting for curl for {url}: {e}")));
        let attempt = response.unwrap_or_else(|e| fail(&format!("{what}: reading curl for {url}: {e}")));
        if status.success() {
            break attempt;
        }
        let http = match attempt.last_chunk::<3>() {
            Some(code) if code.iter().all(u8::is_ascii_digit) => std::str::from_utf8(code).unwrap_or_else(|e| fail(&format!("{what}: curl {url}: invalid HTTP status: {e}"))),
            Some(_) => fail(&format!("{what}: curl {url} exited with {status} and an invalid HTTP status")),
            None => "unknown",
        };
        let transient = match status.code() {
            Some(22) => matches!(http, "408" | "429" | "500" | "502" | "503" | "504"),
            Some(6 | 7 | 18 | 28 | 52 | 55 | 56 | 92) => true,
            Some(_) | None => false,
        };
        let Some(delay) = delays.next().filter(|_| transient) else {
            fail(&format!("{what}: curl {url} exited with {status} (HTTP {http})"));
        };
        drop(attempt);
        std::thread::sleep(std::time::Duration::from_secs(delay));
    };
    // curl --fail still accepts a redirect without a Location. A complete
    // static.crates.io archive request must end in HTTP 200.
    let Some(archive) = output.strip_suffix(b"200") else {
        let digits = output.last_chunk::<3>().unwrap_or_else(|| fail(&format!("{what}: curl returned no HTTP status")));
        if !digits.iter().all(u8::is_ascii_digit) {
            fail(&format!("{what}: curl {url}: invalid HTTP status"));
        }
        let status = std::str::from_utf8(digits).unwrap_or_else(|e| fail(&format!("{what}: invalid HTTP status: {e}")));
        fail(&format!("{what}: curl {url}: HTTP {status}"));
    };
    let length = archive.len();
    let bytes = u64::try_from(length).unwrap_or_else(|e| fail(&format!("{what}: curl {url}: archive length {length}: {e}")));
    if bytes == 0 || bytes > blaze_fetch::Limits::REAL.crate_most {
        fail(&format!("{what}: curl {url}: invalid archive length {length} (limit {limit})"));
    }
    output.truncate(length);
    output
}

/// The package a need names: a vendored copy under `library/vendor`, or a registry crate's
/// pack made from the `.crate` the lock pins (or read directly from blaze's verified source packs).
fn answer(side: &mut Side, id: LockId, source: &RegistrySource<'_>, alloc: Alloc<'static>) -> Package<'static> {
    let p = side.lock.package(id);
    let (name, version) = (p.name.as_str(), p.version.to_string());
    let what = format!("{name} {version} ({})", side.dir.join("Cargo.lock").display());
    if matches!(p.source, LockSource::Registry { .. }) && !registry_components(name, &version) {
        fail(&format!("{what}: invalid registry crate name or version"));
    }
    match (&p.source, side.origin) {
        (LockSource::Registry { .. }, Origin::Library) => {
            let dir = under(&side.dir, &format!("vendor/{name}-{version}"));
            let units = layout(&Files::Disk(dir.clone()), "", alloc).unwrap_or_else(|e| fail(&format!("{what}: {}: {e}", dir.display())));
            member_named(&units, name, &version, alloc).unwrap_or_else(|| fail(&format!("{what}: {} holds no matching package", dir.display())))
        }
        (LockSource::Registry { .. }, Origin::Workspace) => {
            let Checksum::Sha256(hex) = &p.checksum else { fail(&format!("{what}: the lock has no checksum")) };
            let sha256 = blaze_hex::decode_lower_array::<32>(hex.as_str().as_bytes())
                .unwrap_or_else(|e| fail(&format!("{what}: invalid Cargo.lock checksum: {e}")));
            let source_id = SourceId::Crate { name, version: &version, sha256 };
            let cached = || source.sources.and_then(|sources| {
                let path = under(sources, &format!("{:x}", source_id.key()));
                read_limited(&path, UnpackLimits::REAL.pack.most_bytes).map(|(bytes, _)| (path, bytes))
            });
            // Use the same verified snapshot for every target in this cut.
            let (pack, view): (&'static [u8], PackView<'static>) = if let Some(&pack) = side.packs.get(&id) {
                let view = PackView::open_source_put(&source_id, pack)
                    .unwrap_or_else(|e| fail(&format!("{what}: {}", blaze_text::Shown(&e))));
                (pack, view)
            } else if let Some((path, bytes)) = cached() {
                let pack: &'static [u8] = bytes.leak();
                let view = PackView::open_source(&source_id, pack)
                    .unwrap_or_else(|e| fail(&format!("{what}: source pack {}: {}", path.display(), blaze_text::Shown(&e))));
                let count = u32::try_from(view.len())
                    .unwrap_or_else(|e| fail(&format!("{what}: source pack {} file count {}: {e}", path.display(), view.len())));
                if view.raw_data_len() > UnpackLimits::REAL.most_inflated || count > UnpackLimits::REAL.pack.most_files {
                    fail(&format!("{what}: source pack {} exceeds crate limits", path.display()));
                }
                // open_source verifies raw bytes, but compressed entries (including
                // link targets) are only checked on read. Publish none unchecked.
                for entry in view.entries() {
                    if entry.codec != Codec::Raw || entry.mode == Mode::Submodule {
                        entry.read_in(Kept(Tag::Store))
                            .unwrap_or_else(|e| fail(&format!("{what}: {}: {}: {}", path.display(), entry.path, blaze_text::Shown(&e))));
                    }
                }
                (pack, view)
            } else {
                let Some(registry) = source.registry else {
                    fail(&format!("{what}: not found in `sources` and `registry` was not provided"));
                };
                let file = under(registry, &format!("{name}-{version}.crate"));
                let cached = read_limited(&file, blaze_fetch::Limits::REAL.crate_most);
                let publish = cached.is_none() && source.cache_downloads;
                let archive = match cached {
                    Some((bytes, _)) => bytes,
                    None if source.fetch && p.source.is_crates_io() => fetch_crate(&what, name, &version),
                    None if source.fetch => fail(&format!("{what}: cannot download an alternate registry crate from crates.io")),
                    None => fail(&format!("{what}: {} not found and fetch disabled", file.display())),
                };
                let found = blaze_fetch::Digest::of(blaze_fetch::Algo::Sha256, &archive);
                if found.bytes() != sha256 {
                    fail(&format!("{what}: {} does not match Cargo.lock (SHA-256 {})", file.display(), found.hex()));
                }
                let (pack, _) = unpack::crate_record(name, &version, sha256, &archive, &UnpackLimits::REAL, alloc)
                    .unwrap_or_else(|e| fail(&format!("{what}: {}", blaze_text::Shown(&e))));
                if publish {
                    staging::create_dir_all(registry).unwrap_or_else(|e| fail(&e));
                    publish_file(&file, &archive, false);
                }
                let pack: &'static [u8] = pack.leak_static();
                let view = PackView::open_source_put(&source_id, pack).unwrap_or_else(|e| fail(&format!("{what}: {}", blaze_text::Shown(&e))));
                (pack, view)
            };
            let units = layout(&Files::Pack(view), "", alloc).unwrap_or_else(|e| fail(&format!("{what}: {e}")));
            side.packs.insert(id, pack);
            member_named(&units, name, &version, alloc).unwrap_or_else(|| fail(&format!("{what}: its `.crate` holds no matching package")))
        }
        (LockSource::Git { .. }, Origin::Library | Origin::Workspace) => fail(&format!("{what}: a git package beneath the toolchain; the toolchain takes registry and path packages only")),
        (LockSource::Path, Origin::Library | Origin::Workspace) => {
            // A path package that is no member (a `[patch]`, or a path dependency of one): the
            // one folder under the tree whose manifest is that package.
            let Some(dir) = patched(&side.dir, name, alloc).or_else(|| package_folder(&side.dir, name, alloc)) else {
                fail(&format!("{what}: a path package outside its workspace's layout, its `[patch]` tables and its folders"))
            };
            // Read anchored at its own folder: a patch is no member of the root's workspace.
            let units = layout(&Files::Disk(under(&side.dir, &dir)), "", alloc).unwrap_or_else(|e| fail(&format!("{what}: {dir}: {e}")));
            side.folders.insert(id, dir.clone());
            member_named(&units, name, &version, alloc).unwrap_or_else(|| fail(&format!("{what}: {dir} holds no matching package")))
        }
    }
}

/// The one folder under `root` (outside `vendor`, `target` and dot folders) whose `Cargo.toml`
/// has `[package] name = "<name>"`; two such folders stop the tool.
fn package_folder(root: &Path, name: &str, alloc: Alloc<'_>) -> Option<String> {
    let mut found = Vec::new();
    let mut stack = vec![String::new()];
    while let Some(dir) = stack.pop() {
        let at = under(root, &dir);
        let manifest = under(&at, "Cargo.toml");
        if let Some(text) = read_text(&manifest) {
            let matches_name = blaze_toml::Document::with_parsed(&text, blaze_toml::Limits::CARGO, alloc, |doc| {
                doc.root().get("package").and_then(|p| p.get("name")).and_then(|n| n.as_str()) == Some(name)
            }).unwrap_or_else(|e| fail(&format!("{}: {}", manifest.display(), e.display(&text))));
            if matches_name {
                found.push(dir.clone());
            }
        }
        let listed = fs::read_dir(&at).unwrap_or_else(|e| fail(&format!("{}: {e}", at.display())));
        for entry in listed {
            let entry = entry.unwrap_or_else(|e| fail(&format!("{}: {e}", at.display())));
            let (n, kind) = entry_info(&entry);
            if kind.is_dir() && !n.starts_with('.') && n != "target" && !(dir.is_empty() && n == "vendor") {
                stack.push(if dir.is_empty() { n } else { format!("{dir}/{n}") });
            }
        }
    }
    found.sort();
    match found.as_slice() {
        [] => None,
        [one] => Some(one.clone()),
        more => fail(&format!("{}: {} folders hold a package `{name}`: {}", root.display(), more.len(), more.join(", "))),
    }
}

/// The folder (relative to `root`) a `[patch.<source>]` table of `root/Cargo.toml` gives `name`.
fn patched(root: &Path, name: &str, alloc: Alloc<'_>) -> Option<String> {
    let path = under(root, "Cargo.toml");
    let text = required_text(&path);
    let found = blaze_toml::Document::with_parsed(&text, blaze_toml::Limits::CARGO, alloc, |doc| {
        let patches = doc.root().get("patch")?;
        patches.children().find_map(|source| source.get(name)?.get("path")?.as_str().map(str::to_string))
    })
    .unwrap_or_else(|e| fail(&format!("{}: {}", path.display(), e.display(&text))));
    found.map(|dir| join("", &dir).unwrap_or_else(|| fail(&format!("{}: invalid patch path {dir:?}", path.display()))))
}

fn member_named(units: &Units<'static>, name: &str, version: &str, alloc: Alloc<'static>) -> Option<Package<'static>> {
    units.members.iter().find(|m| {
        m.dir.as_str().is_empty() && m.name.as_str() == name && m.version.as_ref().map_or("0.0.0", |v| v.as_str()) == version
    }).map(|m| Package::from_member(m, alloc))
}

/// The features asked of `sysroot` beyond its default (`panic-unwind`): those rustc's own build of
/// the prebuilt std turns on for every target (bootstrap's `std_features`: `backtrace` while
/// `rust.backtrace` is on, its default). std has no `default` feature of its own, so only an ask
/// turns `backtrace` on; it is `std/backtrace`, whose `addr2line/rustc-dep-of-std`,
/// `object/rustc-dep-of-std` and `miniz_oxide/rustc-dep-of-std` turn on those optional
/// dependencies (and through them `gimli` and `adler2`). Without it std's
/// `backtrace_rs::symbolize::gimli` names `addr2line`, which its extern prelude lacks.
/// `compiler-builtins-c` is left off: it compiles C, which the cut does not.
const SYSROOT_FEATURES: &[&str] = &["backtrace"];

/// `root`'s unit graph on `side` for `target`, with `features` asked of it besides its
/// default ones: what the sysroot's part from that tree is.
fn resolve(side: &mut Side, root: &str, features: &[&str], target: &'static TargetDesc<'static>, source: &RegistrySource<'_>, alloc: Alloc<'static>) -> UnitGraph<'static> {
    let written = side.units.resolver.as_ref().map(|(r, _)| r.as_str());
    let resolver = Resolver::of(written, side.units.root_edition).unwrap_or_else(|_| fail(&format!("{}: an unknown resolver {written:?}", side.dir.display())));
    let lock = side.lock;
    let mut roots = blaze_unit_graph::scratch(alloc);
    let mut members = Vec::new();
    for m in side.units.members.iter() {
        let version = m.version.as_ref().map_or("0.0.0", |v| v.as_str());
        let Some(id) = lock.named(&m.name).find(|id| {
            let p = lock.package(*id);
            matches!(p.source, LockSource::Path) && p.version.to_string() == version
        }) else { continue };
        if m.name.as_str() == root {
            roots.push(id);
        }
        members.push((id, Package::from_member(m, alloc)));
    }
    if roots.is_empty() {
        fail(&format!("{}: no member `{root}` in its lock", side.dir.display()));
    }
    let mut asked = blaze_unit_graph::scratch(alloc);
    for f in features {
        asked.push(blaze_own::String::from_str_in(f, alloc));
    }
    let ask: &'static Ask<'static> = Box::leak(Box::new(Ask { roots, features: asked, all_features: false, no_default_features: false, tests: false }));
    let mut res = Resolution::new(lock, target, target, ask, resolver, alloc);
    for (id, p) in members {
        res.member(id, p).unwrap_or_else(|e| fail(&format!("{}: {e}", side.dir.display())));
    }
    for _ in 0..64 {
        match res.pass().unwrap_or_else(|e| fail(&format!("{}: {e}", side.dir.display()))) {
            Pass::Done(graph) => return graph,
            // A package the graph reaches has no manifest: the cut cannot be made (the graph
            // offers no units then; blaze-unit-graph `PartialGraph`).
            Pass::Partial(partial) => {
                let id = partial.missing().first().unwrap_or_else(|| fail("partial graph lists no missing package"));
                let p = lock.package(*id);
                fail(&format!("{}: no manifest for {} {} ({} package(s) missing in all)", side.dir.display(), p.name, p.version, partial.missing().len()));
            }
            Pass::Need(needs) => {
                for id in needs.iter() {
                    let package = answer(side, *id, source, alloc);
                    res.package(*id, Some(package)).unwrap_or_else(|e| fail(&format!("{}: {e}", side.dir.display())));
                }
            }
        }
    }
    fail(&format!("{}: no unit graph after 64 passes", side.dir.display()))
}

/// Whether a host file carries a POSIX execute bit (always `false` on non-Unix hosts such as
/// Windows, where executable status is not stored in mode bits).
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

/// Match exact bytes, including EOF, without allocating another pack-sized buffer.
fn verify_bytes(input: impl Read, mut expected: &[u8]) -> io::Result<()> {
    let mut reader = io::BufReader::new(input);
    loop {
        let chunk = reader.fill_buf()?;
        if chunk.is_empty() {
            return if expected.is_empty() {
                Ok(())
            } else {
                Err(io::Error::new(io::ErrorKind::UnexpectedEof, "truncated file"))
            };
        }
        expected = expected.strip_prefix(chunk)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "file differs from verified bytes"))?;
        let consumed = chunk.len();
        reader.consume(consumed);
    }
}

fn verify_existing(path: &Path, bytes: &[u8]) -> Option<fs::Metadata> {
    let (file, meta) = open_input(path)?;
    verify_bytes(file, bytes).unwrap_or_else(|e| fail(&format!("{}: shelf verification: {e}", path.display())));
    finish_read(path, &meta);
    Some(meta)
}

/// Keep script failure (process exit) outside the staging guard's lifetime.
fn publish_file(path: &Path, bytes: &[u8], executable: bool) {
    staging::stage(path, |file| {
        let context = |e: io::Error| format!("staging {}: {e}", path.display());
        file.write_all(bytes).map_err(context)?;
        file.rewind().map_err(context)?;
        verify_bytes(&mut *file, bytes).map_err(context)?;
        #[cfg(unix)]
        if executable {
            use std::os::unix::fs::PermissionsExt;
            file.set_permissions(fs::Permissions::from_mode(0o755)).map_err(context)?;
        }
        #[cfg(not(unix))]
        let _ = executable;
        Ok(())
    })
    .and_then(|file| file.publish())
    .unwrap_or_else(|e| fail(&e));
}

/// Strips a single trailing `\r\n` or `\n` from `crates/blaze-toolchain/PINNED`.
fn strip_pin_newline(bytes: &[u8]) -> &[u8] {
    bytes.strip_suffix(b"\r\n").or_else(|| bytes.strip_suffix(b"\n")).unwrap_or(bytes)
}

/// Skip build output at package roots. A nested src/target can be a Rust module.
fn walk(top: &Path, package: &str, out: &mut Vec<(String, Vec<u8>, Mode)>) {
    let mut pending = vec![package.to_string()];
    while let Some(dir) = pending.pop() {
        let at = under(top, &dir);
        let listed = fs::read_dir(&at).unwrap_or_else(|e| fail(&format!("{}: {e}", at.display())));
        // crate_files orders the collected paths in a BTreeMap.
        for entry in listed {
            let entry = entry.unwrap_or_else(|e| fail(&format!("{}: {e}", at.display())));
            let (name, kind) = entry_info(&entry);
            let path = if dir.is_empty() { name.clone() } else { format!("{dir}/{name}") };
            if kind.is_dir() {
                if name.starts_with('.') {
                    continue;
                }
                if name == "target" {
                    let manifest = at.join("Cargo.toml");
                    if dir == package || optional(&manifest, fs::symlink_metadata(&manifest)).is_some() {
                        continue;
                    }
                }
                pending.push(path);
            } else if kind.is_symlink() {
                let target = std::fs::read_link(entry.path()).unwrap_or_else(|e| fail(&format!("{}: {e}", entry.path().display())));
                let target = target.to_str().unwrap_or_else(|| fail(&format!("{path}: non-UTF-8 symlink target")));
                out.push((path, target.as_bytes().to_vec(), Mode::Link));
            } else if kind.is_file() {
                let (bytes, meta) = read_limited(&entry.path(), TREE_LIMITS.most_bytes).unwrap_or_else(|| fail(&format!("{path}: file disappeared during walk")));
                let exec = is_executable(&meta);
                out.push((path, bytes, if exec { Mode::Exec } else { Mode::File }));
            } else {
                fail(&format!("{path}: unsupported file type"));
            }
        }
    }
}

/// A tree crate's files: its folder `dir` under `top`, and what its sources reach outside it,
/// found by their text: a `#[path = ".."]` module brings the package folder holding its file (a
/// module tree: core's `stdarch/crates/core_arch`), an `include!`, `include_str!` or
/// `include_bytes!` brings its one file (std's `core/src/primitive_docs.rs`). What is brought is
/// read the same way, to a fixed point. Paths are relative to `top`; sorted, each once.
fn crate_files(top: &Path, dir: &str) -> Vec<(String, Vec<u8>, Mode)> {
    let mut files: BTreeMap<String, (Vec<u8>, Mode)> = BTreeMap::new();
    let mut folders = vec![dir.to_string()];
    let mut singles: Vec<String> = Vec::new();
    let mut done_folders: Vec<String> = Vec::new();
    while !folders.is_empty() || !singles.is_empty() {
        let mut fresh: Vec<String> = Vec::new();
        for folder in core::mem::take(&mut folders) {
            if done_folders.iter().any(|done| within(&folder, done)) {
                continue;
            }
            done_folders.push(folder.clone());
            let mut found = Vec::new();
            walk(top, &folder, &mut found);
            for (path, bytes, mode) in found {
                fresh.push(path.clone());
                files.insert(path, (bytes, mode));
            }
        }
        for single in core::mem::take(&mut singles) {
            if files.contains_key(&single) {
                continue;
            }
            // Textual matches include examples and cfg-disabled includes.
            let path = under(top, &single);
            let Some((bytes, _)) = read_limited(&path, TREE_LIMITS.most_bytes) else { continue };
            files.insert(single.clone(), (bytes, Mode::File));
            fresh.push(single);
        }
        for path in fresh.iter().filter(|p| p.ends_with(".rs")) {
            let (bytes, _) = files.get(path).unwrap_or_else(|| fail(&format!("{path}: missing collected source")));
            let text = std::str::from_utf8(bytes).unwrap_or_else(|e| fail(&format!("{path}: {e}")));
            let here = path.rsplit_once('/').map_or("", |(d, _)| d);
            for (attr, target) in reaches(text) {
                let Some(joined) = join(here, target) else { continue };
                if done_folders.iter().any(|done| within(&joined, done)) {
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
    files.into_iter().map(|(path, (bytes, mode))| (path, bytes, mode)).collect()
}

/// Whether `path` is `folder` or beneath it.
fn within(path: &str, folder: &str) -> bool {
    folder.is_empty() || path == folder || path.strip_prefix(folder).is_some_and(|rest| rest.starts_with('/'))
}

/// Unlike explicit source includes, unit roots must be covered by the package walk.
fn unit_path(dir: &str, root: &str) -> Option<String> {
    join(dir, root).filter(|path| path != dir && within(path, dir))
}

/// `here/target` with `.` and `..` resolved; `None` above the top.
fn join(here: &str, target: &str) -> Option<String> {
    if target.is_empty() || target.starts_with('/') || target.contains(['\\', ':']) || target.chars().any(char::is_control) {
        return None;
    }
    let mut parts: Vec<&str> = here.split('/').filter(|p| !p.is_empty()).collect();
    for part in target.split('/') {
        match part {
            "" | "." => {}
            ".." => {
                parts.pop()?;
            }
            _ => parts.push(part),
        }
    }
    Some(parts.join("/"))
}

/// The nearest folder at or above `path`'s holding a `Cargo.toml`, under `top`.
fn package_of(top: &Path, path: &str) -> Option<String> {
    let mut at = path.rsplit_once('/').map(|(d, _)| d.to_string());
    while let Some(dir) = at {
        let manifest = under(top, &format!("{dir}/Cargo.toml"));
        if optional(&manifest, fs::metadata(&manifest)).is_some_and(|meta| meta.is_file()) {
            return Some(dir);
        }
        at = dir.rsplit_once('/').map(|(d, _)| d.to_string());
    }
    None
}

/// The string literals of a file's `#[path = "…"]` (true) and `include*!("…")` (false).
fn reaches(text: &str) -> Vec<(bool, &str)> {
    let mut out = Vec::new();
    for (opener, attr) in [("#[path = \"", true), ("include!(\"", false), ("include_str!(\"", false), ("include_bytes!(\"", false)] {
        let mut rest = text;
        while let Some((_, after)) = rest.split_once(opener) {
            let Some((target, _)) = after.split_once('"') else { break };
            out.push((attr, target));
            // A comment can contain an unclosed opener before a real include.
            rest = after;
        }
    }
    out
}

/// Check the vendor inventory against the exact bytes included in the tree
/// pack. The inventory detects drift; its package digest is pinned by the lock.
fn verify_vendor(dir: &str, pin: &Checksum<'_>, files: &[(String, Vec<u8>, Mode)]) {
    let Checksum::Sha256(pin) = pin else { fail(&format!("{dir}: no registry checksum in Cargo.lock")) };
    let inventory = format!("{dir}/.cargo-checksum.json");
    let (_, bytes, kind) = files.iter().find(|(path, _, _)| path == &inventory)
        .unwrap_or_else(|| fail(&format!("{inventory}: missing vendor inventory")));
    if !matches!(kind, Mode::File | Mode::Exec) {
        fail(&format!("{inventory}: expected a regular inventory file"));
    }
    let text = std::str::from_utf8(bytes).unwrap_or_else(|e| fail(&format!("{inventory}: {e}")));
    let data = blaze_script::json::parse(text).unwrap_or_else(|e| fail(&format!("{inventory}: {e}")));
    if data.get("package").and_then(blaze_script::Value::as_str) != Some(pin.as_str()) {
        fail(&format!("{inventory}: package checksum differs from Cargo.lock"));
    }
    let expected = data.get("files").and_then(|v| v.as_map()).unwrap_or_else(|| fail(&format!("{inventory}: missing files map")));
    let prefix = format!("{dir}/");
    for (path, bytes, mode) in files {
        if path == &inventory {
            continue;
        }
        let name = path.strip_prefix(prefix.as_str()).unwrap_or_else(|| fail(&format!("{path}: outside {dir}")));
        let hash = expected.get(name).and_then(blaze_script::Value::as_str).unwrap_or_else(|| fail(&format!("{path}: absent from {inventory}")));
        if *mode == Mode::Link {
            fail(&format!("{path}: symlink in {inventory}"));
        }
        let checksum = blaze_hex::decode_lower_array::<32>(hash.as_bytes())
            .unwrap_or_else(|e| fail(&format!("{path}: invalid checksum in {inventory}: {e}")));
        if checksum != blaze_sha256::digest(bytes) {
            fail(&format!("{path}: checksum mismatch against {inventory}"));
        }
    }
    for (name, _) in expected.iter() {
        // The package walk omits hidden directories and build output.
        if name.starts_with("target/") || name.rsplit_once('/').is_some_and(|(parent, _)| parent.split('/').any(|p| p.starts_with('.'))) {
            continue;
        }
        let path = format!("{prefix}{name}");
        if files.binary_search_by(|(p, _, _)| p.cmp(&path)).is_err() {
            fail(&format!("{path}: missing file listed in {inventory}"));
        }
    }
}

/// A kind-3 pack of `files`: its source digest is its own listing's BLAKE3.
fn tree_pack(what: &str, files: &[(String, Vec<u8>, Mode)], alloc: Alloc<'static>) -> &'static [u8] {
    let mut entries: Vec<TreeEntry> =
        files.iter().map(|(path, bytes, mode)| TreeEntry { path: path.clone(), kind: *mode, blake3: Blake3::of(bytes), len: u64::try_from(bytes.len()).unwrap_or_else(|e| fail(&format!("{path}: {e}"))) }).collect();
    let listing = tree::listing(&mut entries).unwrap_or_else(|e| fail(&format!("{what}: {e:?}")));
    let source = Blake3::of(&listing).0;
    let data = entries.iter().map(|entry| entry.len).try_fold(0u64, u64::checked_add)
        .unwrap_or_else(|| fail(&format!("{what}: tree data exceeds u64")));
    let mut builder = Builder::new(Kind::Tree, source, TREE_LIMITS, data, alloc).unwrap_or_else(|e| fail(&format!("{what}: {}", blaze_text::Shown(&e))));
    for (path, bytes, mode) in files {
        builder.file(path, *mode, bytes).unwrap_or_else(|e| fail(&format!("{what}: {path}: {}", blaze_text::Shown(&e))));
    }
    builder.finish().unwrap_or_else(|e| fail(&format!("{what}: {}", blaze_text::Shown(&e)))).leak_static()
}

/// A crate's key across targets: its tree and its lock id there.
type CrateKey = (Origin, LockId);

fn role_of(origin: Origin, name: &str, source: &LockSource<'_>) -> Role {
    match origin {
        Origin::Library => match name {
            "core" => Role::Core,
            "alloc" => Role::Alloc,
            "std" => Role::Std,
            "proc_macro" => Role::ProcMacro,
            _ => Role::Library,
        },
        Origin::Workspace if name == "blaze-std" => Role::Bstd,
        Origin::Workspace => match source {
            LockSource::Registry { .. } => Role::Registry,
            LockSource::Path => Role::Blaze,
            LockSource::Git { .. } => fail(&format!("{name}: unsupported git source")),
        },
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
        Some(blaze) => blaze.manifest().to_string(),
        None => edition.syntax.to_string(),
    }
}

/// A unit as the record holds it, before crate indices are known.
struct CutUnit {
    krate: CrateKey,
    kind: UnitKind,
    for_host: bool,
    root: String,
    features: Vec<String>,
    deps: Vec<(String, u32)>,
    /// Read from its root's text once the packs are made (`main`).
    sysroot: Option<ImplicitSysroot>,
}

/// One target's units: library's, then the workspace's, dependency indices made one list's.
fn cut_target(graphs: &[(Origin, &UnitGraph<'static>, &Side)], facts: &mut BTreeMap<CrateKey, (String, String, String, String, String, String)>) -> Vec<CutUnit> {
    let mut out = Vec::new();
    for (origin, graph, side) in graphs {
        let mut next = u32::try_from(out.len()).unwrap_or_else(|e| fail(&format!("unit count: {e}")));
        // Old unit id -> new index, for the units kept.
        let mut index = Vec::with_capacity(graph.units.len().min(4096));
        for u in graph.units.iter() {
            if kind_of(&u.kind).is_some() {
                index.push(Some(next));
                next = next.checked_add(1).unwrap_or_else(|| fail("unit count exceeds u32"));
            } else {
                index.push(None);
            }
        }
        for u in graph.units.iter() {
            let Some(kind) = kind_of(&u.kind) else { continue };
            let key = (*origin, u.package);
            let p = side.lock.package(u.package);
            let member = side.units.members.iter().find(|m| {
                m.name.as_str() == p.name.as_str() && m.version.as_ref().map_or("0.0.0", |v| v.as_str()) == u.version.as_str()
            });
            let dir = match (origin, &p.source) {
                (Origin::Library, LockSource::Registry { .. }) => format!("vendor/{}-{}", p.name, p.version),
                (Origin::Workspace, LockSource::Registry { .. }) => String::new(),
                (Origin::Library | Origin::Workspace, LockSource::Git { .. }) => fail(&format!("{}: unsupported git source", p.name)),
                (Origin::Library | Origin::Workspace, LockSource::Path) => member.map(|m| m.dir.as_str().to_string()).or_else(|| side.folders.get(&u.package).cloned()).unwrap_or_else(|| fail(&format!("{} {}: a path package with no folder", p.name, p.version))),
            };
            if kind == UnitKind::Lib || kind == UnitKind::ProcMacro {
                facts.insert(key, (u.name.to_string(), u.version.to_string(), edition_text(u.edition), u.crate_name.to_string(), u.root.to_string(), dir));
            } else {
                facts.entry(key).or_insert_with(|| (u.name.to_string(), u.version.to_string(), edition_text(u.edition), String::new(), String::new(), dir));
            }
            let deps = u
                .deps
                .iter()
                .map(|d| (d.name.to_string(), index.get(d.unit.index()).copied().flatten().unwrap_or_else(|| fail(&format!("{}: a dependency on a unit that is no library", u.name)))))
                .collect();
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
    out
}

/// `bytes` on the shelf under its digest: written to a temporary name and renamed, or, when a
/// file of that name is there, read and compared.
fn place(shelf: &Path, digest: &[u8; 32], bytes: &[u8]) -> bool {
    let name = blaze_hex::Hex(digest);
    let path = under(shelf, &name.to_string());
    if verify_existing(&path, bytes).is_some() {
        return false;
    }
    publish_file(&path, bytes, false);
    true
}

/// D174: the blaze-cfront helper of the unpacked blaze LLVM prefix `prefix` on the shelf, as
/// `<shelf>/cfront/<sha256>/blaze-cfront` (mode 0755 on Unix). The prefix's `blaze-llvm.json`
/// names its target; `pins/cfront.json` pins the helper's sha256 for that target, which the bytes
/// must have. Written to a temporary name and renamed; a helper already there is compared.
fn place_cfront(tree: &Path, shelf: &Path, prefix: &Path) -> String {
    let json = |path: &Path| -> blaze_script::Value {
        let text = required_text(path);
        blaze_script::json::parse(&text).unwrap_or_else(|e| fail(&format!("{}: {e}", path.display())))
    };
    let marker = under(prefix, "blaze-llvm.json");
    let built = json(&marker);
    let Some(target) = built.get("target").and_then(blaze_script::Value::as_str) else {
        fail(&format!("{}: no `target`: not a blaze LLVM prefix", marker.display()))
    };
    let pin_path = under(tree, "pins/cfront.json");
    let pin = json(&pin_path);
    let Some(member) = pin.get("member").and_then(blaze_script::Value::as_str) else { fail(&format!("{}: no `member`", pin_path.display())) };
    let Some(want) = pin.get("targets").and_then(|it| it.get(target)).and_then(|it| it.get("sha256")).and_then(blaze_script::Value::as_str) else {
        fail(&format!(
            "{} pins no helper for {target}: build the LLVM archive with the llvm workflow, then `llvm.py pin`",
            pin_path.display()
        ))
    };
    let from = under(prefix, member);
    let bytes = required_bytes(&from, TREE_LIMITS.most_bytes);
    let got = blaze_hex::Hex(&blaze_sha256::digest(&bytes)).to_string();
    if got.as_str() != want {
        fail(&format!("{}: sha256 {got}, {} pins {want} for {target}", from.display(), pin_path.display()));
    }
    let dir = under(shelf, &format!("cfront/{want}"));
    staging::create_dir_all(&dir).unwrap_or_else(|e| fail(&e));
    let path = under(&dir, "blaze-cfront");
    if let Some(meta) = verify_existing(&path, &bytes) {
        #[cfg(unix)]
        let usable = {
            use std::os::unix::fs::PermissionsExt;
            meta.permissions().mode() & 0o7777 == 0o755
        };
        #[cfg(not(unix))]
        let usable = meta.is_file();
        if usable {
            staging::sync_dir(&dir).unwrap_or_else(|e| fail(&e));
            return format!("{} (already there)", path.display());
        }
    }
    publish_file(&path, &bytes, true);
    path.display().to_string()
}

fn pack_footer(pack: &[u8]) -> Option<[u8; 32]> {
    pack.last_chunk::<{ blaze_fetch::pack::FOOTER }>().copied()
}

fn main() {
    let mut arguments = std::env::args_os().skip(1);
    let (Some(argument), None) = (arguments.next(), arguments.next()) else { fail("usage: toolchain_cut <json>") };
    let argument = argument.into_string().unwrap_or_else(|_| fail("expected UTF-8 input argument"));
    let args: Args = input::parse(&argument, SCRIPT);
    // An entry that takes no grant yet (a plain `fn main`): the run's memory is one frame
    // taken from the OS here, kept for the process's life since the graphs below are
    // `'static`, and handed down.
    let reserve = 1usize.checked_shl(36).unwrap_or_else(|| fail("toolchain_cut needs a 64-bit address space"));
    let frame: &'static blaze_mem::Frame =
        Box::leak(Box::new(blaze_mem::Frame::with_reserve(reserve, blaze_mem::Tag::Other).unwrap_or_else(|e| fail(&format!("the entry's frame: {e:?}")))));
    let erased: &'static blaze_own::Erased<&'static blaze_mem::Frame> = Box::leak(Box::new(blaze_own::Erased::new(frame)));
    let alloc: Alloc<'static> = erased.handle();
    let started = Instant::now();
    let tree = directory_root(&args.tree);
    let registry_buf = (!args.registry.is_empty()).then(|| directory_root(&args.registry));
    let sources_buf = (!args.sources.is_empty()).then(|| directory_root(&args.sources));
    let source = RegistrySource {
        registry: registry_buf.as_deref(),
        sources: sources_buf.as_deref(),
        fetch: args.fetch,
        cache_downloads: !args.check,
    };
    let mut library = side(Origin::Library, &under(&tree, "library"), alloc);
    let mut workspace = side(Origin::Workspace, &tree, alloc);

    // Per target: the two graphs, cut into one list of units.
    let mut facts = BTreeMap::new();
    let mut cut: Vec<(String, Vec<CutUnit>)> = Vec::new();
    let mut target_cfgs: Vec<Vec<(String, Option<String>)>> = Vec::new();
    let recorded = recorded_targets(&tree);
    let recorded: Vec<&str> = recorded.iter().map(String::as_str).collect();
    let asked: Vec<SideTriple<'_, TargetSide>> = args.targets.iter().map(|t| SideTriple::target(t.as_str())).collect();
    let triples = cut_triples(&asked, args.macro_side.then(SideTriple::macros), &recorded, alloc).unwrap_or_else(|e| fail(&e.to_string()));
    let triples = LinearGuard::new(triples, move |v| v.drop_with(alloc));
    for triple in triples.as_slice().iter().copied() {
        let (desc, atoms) = target_desc(&tree, triple, alloc);
        target_cfgs.push(atoms);
        let target: &'static TargetDesc<'static> = Box::leak(Box::new(desc));
        let lib_graph = resolve(&mut library, "sysroot", SYSROOT_FEATURES, target, &source, alloc);
        let ws_graph = resolve(&mut workspace, "blaze-std", &[], target, &source, alloc);
        let units = cut_target(&[(Origin::Library, &lib_graph, &library), (Origin::Workspace, &ws_graph, &workspace)], &mut facts);
        cut.push((triple.to_string(), units));
    }
    let resolved = started.elapsed();

    // Deduplicate vendored registry crates in `library/` against identical SHA-256 registry packs
    // already unpacked from `.crate` archives on the workspace side (e.g., `libc`), so the shelf
    // keeps one content-addressed pack instead of two copies (tree + crate).
    let mut ws_registry_by_pin: BTreeMap<(String, String, String), &'static [u8]> = BTreeMap::new();
    for (&ws_id, &pack) in &workspace.packs {
        let p = workspace.lock.package(ws_id);
        if let Checksum::Sha256(hex) = &p.checksum {
            ws_registry_by_pin.insert((p.name.as_str().to_string(), p.version.to_string(), hex.as_str().to_string()), pack);
        }
    }
    let mut shared_packs: BTreeMap<CrateKey, &'static [u8]> = BTreeMap::new();
    for (key, row) in facts.iter_mut() {
        if key.0 == Origin::Library {
            let p = library.lock.package(key.1);
            let (LockSource::Registry { .. }, Checksum::Sha256(hex)) = (&p.source, &p.checksum) else { continue };
            if let Some(&pack) = ws_registry_by_pin.get(&(p.name.as_str().to_string(), p.version.to_string(), hex.as_str().to_string())) {
                // Resolution used the vendored manifest. Sharing a pack must
                // not silently substitute different package declarations.
                let view = PackView::open_verified(pack).unwrap_or_else(|e| fail(&format!("{}: {}", row.5, blaze_text::Shown(&e))));
                let manifest = Files::Pack(view).read("Cargo.toml").unwrap_or_else(|| fail(&format!("{}: shared pack has no Cargo.toml", row.5)));
                let path = under(&library.dir, &format!("{}/Cargo.toml", row.5));
                if required_text(&path) != manifest {
                    fail(&format!("{}: vendored manifest differs from shared registry pack", path.display()));
                }
                row.5.clear();
                shared_packs.insert(*key, pack);
            }
        }
    }

    // The packs, one per crate: a registry crate's from its `.crate`; a tree crate's folder,
    // with what its sources reach outside it (`crate_files`), at paths relative to its tree.
    let mut tree_packs: BTreeMap<CrateKey, &'static [u8]> = BTreeMap::new();
    for (key, facts) in &facts {
        if (key.0 == Origin::Workspace && workspace.packs.contains_key(&key.1)) || shared_packs.contains_key(key) {
            continue;
        }
        let top = match key.0 {
            Origin::Library => &library.dir,
            Origin::Workspace => &tree,
        };
        let files = crate_files(top, &facts.5);
        if key.0 == Origin::Library {
            let p = library.lock.package(key.1);
            if matches!(p.source, LockSource::Registry { .. }) {
                verify_vendor(&facts.5, &p.checksum, &files);
            }
        }
        tree_packs.insert(*key, tree_pack(&format!("{} {} ({})", facts.0, facts.1, facts.5), &files, alloc));
    }
    let pack_of = |key: &CrateKey| -> (&'static [u8], u8) {
        if let Some(&pack) = shared_packs.get(key) {
            return (pack, 1);
        }
        match (key.0, workspace.packs.get(&key.1)) {
            (Origin::Workspace, Some(pack)) => (pack, 1),
            (Origin::Library, Some(_) | None) | (Origin::Workspace, None) => {
                let pack = tree_packs.get(key).unwrap_or_else(|| fail(&format!("{key:?}: no tree pack")));
                (*pack, 3)
            }
        }
    };

    // The crates, in key order; then each target's units by crate index.
    let keys: Vec<CrateKey> = facts.keys().copied().collect();
    let mut packs: BTreeMap<[u8; 32], &[u8]> = BTreeMap::new();
    let crates: Vec<CrateIn<'_>> = facts
        .iter()
        .map(|(key, (name, version, edition, lib, root, dir))| {
            let (pack, pack_kind) = pack_of(key);
            let source = match key.0 {
                Origin::Library => &library.lock.package(key.1).source,
                Origin::Workspace => &workspace.lock.package(key.1).source,
            };
            let digest = pack_footer(pack).unwrap_or_else(|| fail(&format!("{name} {version}: truncated pack footer")));
            packs.insert(digest, pack);
            CrateIn {
                name,
                version,
                edition,
                lib,
                root,
                dir,
                role: role_of(key.0, name, source),
                pack_kind,
                pack_len: u64::try_from(pack.len()).unwrap_or_else(|e| fail(&format!("{name} {version}: pack size: {e}"))),
                pack: digest,
            }
        })
        .collect();
    let index_of = |key: &CrateKey| keys.binary_search(key).unwrap_or_else(|_| fail(&format!("{key:?}: missing crate facts")));
    // The implicit sysroot, a fact of each unit's root text (blaze_toolchain::implied): its
    // value on the unit's row, and the sysroot crates a target-side library names as real
    // edges, so a reader opens Rust's std exactly when a crate of its closure names it.
    let mut opened: BTreeMap<CrateKey, PackView<'static>> = BTreeMap::new();
    let crate_of = |key: &CrateKey| crates.get(index_of(key)).unwrap_or_else(|| fail(&format!("{key:?}: missing crate row")));
    for ((triple, units), atoms) in cut.iter_mut().zip(&target_cfgs) {
        let role_at = |role: Role| units.iter().position(|u| u.kind == UnitKind::Lib && !u.for_host && crate_of(&u.krate).role == role)
            .map(|at| u32::try_from(at).unwrap_or_else(|e| fail(&format!("{triple}: unit index: {e}"))));
        let (Some(core), Some(alloc_unit), Some(std_unit)) = (role_at(Role::Core), role_at(Role::Alloc), role_at(Role::Std)) else {
            fail(&format!("{triple}: its sysroot graph has no core, alloc or std library unit"));
        };
        let sys = SysrootUnits { core, alloc: alloc_unit, std: std_unit };
        for u in units.iter_mut() {
            let key = u.krate;
            let row = crate_of(&key);
            let (name, version, dir) = (row.name, row.version, row.dir);
            let view = *opened.entry(key).or_insert_with(|| {
                let (pack, _) = pack_of(&key);
                PackView::open_verified(pack).unwrap_or_else(|e| fail(&format!("{name} {version}: {}", blaze_text::Shown(&e))))
            });
            let path = unit_path(dir, &u.root)
                .unwrap_or_else(|| fail(&format!("{name} {version}: unit root {:?} is invalid or outside package {dir:?}", u.root)));
            let mut cfg: Vec<(&str, Option<&str>)> = atoms.iter().map(|(n, v)| (n.as_str(), v.as_deref())).collect();
            cfg.extend(u.features.iter().map(|f| ("feature", Some(f.as_str()))));
            // Every module file of the crate, from its root (an `extern crate` asks for its
            // crate in any module: bstd's `extern crate std;` is in `mod rt`).
            let file = |p: &str| view.read_str_slice(p, frame)
                .unwrap_or_else(|e| fail(&format!("{triple}: {name} {version}: {p}: {}", blaze_text::Shown(&e))));
            let read = crate_facts(&path, file, &cfg, alloc).unwrap_or_else(|e| fail(&format!("{triple}: {name} {version} (root {path}): {e}")));
            u.sysroot = Some(read.sysroot);
            if u.kind == UnitKind::Lib && !u.for_host {
                let explicit: Vec<String> = u.deps.iter().map(|(n, _)| n.clone()).collect();
                for (edge, unit) in implied_edges(&read, sys, |n| explicit.iter().any(|e| e == n)).into_iter().flatten() {
                    u.deps.push((edge.to_string(), unit));
                }
            }
        }
        let deps: Vec<Vec<u32>> = units.iter().map(|u| u.deps.iter().map(|(_, d)| *d).collect()).collect();
        let slices: Vec<&[u32]> = deps.iter().map(Vec::as_slice).collect();
        if let Some(at) = first_in_cycle(&slices, alloc).unwrap_or_else(|e| fail(&e.to_string())) {
            let unit = units.get(at).unwrap_or_else(|| fail(&format!("{triple}: invalid cycle index {at}")));
            let row = crate_of(&unit.krate);
            fail(&format!("{triple}: {} {} is on or above a dependency cycle once each crate's implied sysroot edges are added", row.name, row.version));
        }
    }
    let unit_rows: Vec<(String, Vec<Vec<&str>>, Vec<Vec<(&str, u32)>>)> = cut
        .iter()
        .map(|(triple, units)| {
            (
                triple.clone(),
                units.iter().map(|u| u.features.iter().map(String::as_str).collect()).collect(),
                units.iter().map(|u| u.deps.iter().map(|(n, i)| (n.as_str(), *i)).collect()).collect(),
            )
        })
        .collect();
    let targets_units: Vec<Vec<UnitIn<'_>>> = cut
        .iter()
        .zip(&unit_rows)
        .map(|((_, units), (_, features, deps))| {
            units
                .iter()
                .zip(features)
                .zip(deps)
                .map(|((u, features), deps)| UnitIn {
                    krate: u32::try_from(index_of(&u.krate)).unwrap_or_else(|e| fail(&format!("crate index: {e}"))),
                    kind: u.kind,
                    for_host: u.for_host,
                    root: &u.root,
                    features,
                    deps,
                    sysroot: u.sysroot.unwrap_or_else(|| fail(&format!("{}: missing sysroot facts", u.root))),
                })
                .collect()
        })
        .collect();
    let cfg_rows: Vec<Vec<(&str, Option<&str>)>> =
        target_cfgs.iter().map(|atoms| atoms.iter().map(|(name, value)| (name.as_str(), value.as_deref())).collect()).collect();
    let targets: Vec<TargetIn<'_>> =
        cut.iter().zip(&targets_units).zip(&cfg_rows).map(|(((triple, _), units), cfg)| TargetIn { triple, units, cfg }).collect();
    let record = record::write(&crates, &targets, alloc).unwrap_or_else(|e| fail(&e.to_string()));
    let record = LinearGuard::new(record, move |v| v.drop_with(alloc));
    let manifest = record.as_slice();
    let id = ToolchainView::id_of_bytes(manifest);
    let view = ToolchainView::open(manifest, id).unwrap_or_else(|e| fail(&format!("the manifest just written: {e}")));
    let pack_bytes = packs.values().map(|p| p.len()).try_fold(0usize, usize::checked_add)
        .unwrap_or_else(|| fail("sum of pack lengths exceeds usize"));
    report(format_args!("toolchain     {id}"));
    report(format_args!(
        "crates        {} ({} from library/, {} from the workspace)",
        crates.len(),
        keys.iter().filter(|k| k.0 == Origin::Library).count(),
        keys.iter().filter(|k| k.0 == Origin::Workspace).count(),
    ));
    // Read back from the record as written: what a reader of it sees.
    for triple in view.triples() {
        let units = view.units(triple).map_or(0, Iterator::count);
        let cfg: Vec<String> = view
            .cfg(triple)
            .into_iter()
            .flatten()
            .filter(|(name, _)| matches!(*name, "target_os" | "target_arch" | "panic"))
            .map(|(name, value)| format!("{name}={}", value.unwrap_or("")))
            .collect();
        report(format_args!(
            "target        {triple}: {units} units, {} cfg atoms ({})",
            view.cfg(triple).map_or(0, Iterator::count),
            cfg.join(" "),
        ));
    }
    // Round to tenths of a MiB, ties to even as in Rust's decimal formatting.
    let scaled = u128::try_from(pack_bytes).unwrap_or_else(|e| fail(&format!("pack size: {e}")))
        .checked_mul(10).unwrap_or_else(|| fail("scaled pack size exceeds u128"));
    let tenths = scaled >> 20;
    let remainder = scaled % 1_048_576;
    let round_up = remainder > 524_288 || (remainder == 524_288 && tenths % 2 == 1);
    let rounded = tenths.checked_add(u128::from(round_up)).unwrap_or_else(|| fail("rounded pack size exceeds u128"));
    report(format_args!(
        "packs         {} ({}.{} MiB), manifest {} bytes",
        packs.len(),
        rounded / 10,
        rounded % 10,
        manifest.len(),
    ));
    report(format_args!(
        "time          {:.0} ms resolving, {:.0} ms in all",
        resolved.as_secs_f64() * 1e3,
        started.elapsed().as_secs_f64() * 1e3,
    ));

    let pinned_path = under(&tree, "crates/blaze-toolchain/PINNED");
    if args.check {
        let pinned = required_bytes(&pinned_path, 66);
        // The pin file is the 64 digits and an optional LF or CRLF newline.
        let pin = blaze_hex::decode_lower_array::<32>(strip_pin_newline(&pinned))
            .unwrap_or_else(|e| fail(&format!("{}: invalid toolchain pin: {e}", pinned_path.display())));
        if pin != id.0 {
            fail(&format!("{} is not {id}: rerun toolchain_cut with \"check\": false and \"write_pin\": true", pinned_path.display()));
        }
        report(format_args!("check         {} is the tree's toolchain", pinned_path.display()));
        return;
    }
    let shelf = directory_root(&args.shelf);
    staging::create_dir_all(&shelf).unwrap_or_else(|e| fail(&e));
    let mut written = 0usize;
    for (digest, pack) in &packs {
        if place(&shelf, digest, pack) {
            written = written.checked_add(1).unwrap_or_else(|| fail("shelf file count exceeds usize"));
        }
    }
    let cfront = (!args.cfront.is_empty()).then(|| place_cfront(&tree, &shelf, &directory_root(&args.cfront)));
    let existing = packs.len().checked_sub(written).unwrap_or_else(|| fail("inconsistent shelf file count"));
    // A retry may reuse files whose rename succeeded but directory sync failed.
    if written == 0 {
        staging::sync_dir(&shelf).unwrap_or_else(|e| fail(&e));
    }
    let added = place(&shelf, &id.0, manifest);
    written = written.checked_add(usize::from(added)).unwrap_or_else(|| fail("shelf file count exceeds usize"));
    let existing = existing.checked_add(usize::from(!added)).unwrap_or_else(|| fail("shelf file count exceeds usize"));
    report(format_args!("shelf         {}: {written} files written, {existing} already there", shelf.display()));
    if let Some(status) = cfront {
        report(format_args!("cfront        {status}"));
    }
    if args.write_pin {
        publish_file(&pinned_path, format!("{id}\n").as_bytes(), false);
        report(format_args!("pinned        {}", pinned_path.display()));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn curl_limit_includes_only_three_status_digits() -> io::Result<()> {
        assert_eq!(read_response(b"abc200".as_slice(), 3)?.as_slice(), b"abc200".as_slice());
        assert!(read_response(b"abcd200".as_slice(), 3).is_err());
        assert!(read_response(b"".as_slice(), u64::MAX).is_err());
        Ok(())
    }

    #[test]
    fn shelf_bytes_require_exact_contents_and_eof() -> io::Result<()> {
        let bytes = vec![42u8; 65_537];
        verify_bytes(bytes.as_slice(), &bytes)?;
        verify_bytes(b"".as_slice(), b"")?;
        assert!(verify_bytes(b"pa".as_slice(), b"pack").is_err());
        assert!(verify_bytes(b"pack!".as_slice(), b"pack").is_err());
        assert!(verify_bytes(b"pAck".as_slice(), b"pack").is_err());
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn cfront_republishes_matching_bytes_without_execute_bits() -> io::Result<()> {
        use std::os::unix::fs::PermissionsExt;

        let temp = blaze_script::TempDir::new("toolchain-cut-cfront-")?;
        let tree = temp.path();
        fs::create_dir(tree.join("pins"))?;
        let bytes = b"helper";
        let digest = blaze_hex::Hex(&blaze_sha256::digest(bytes)).to_string();
        fs::write(tree.join("helper"), bytes)?;
        fs::write(tree.join("blaze-llvm.json"), r#"{"target":"test"}"#)?;
        fs::write(tree.join("pins/cfront.json"), format!(r#"{{"member":"helper","targets":{{"test":{{"sha256":"{digest}"}}}}}}"#))?;
        let cached = tree.join("cfront").join(digest).join("blaze-cfront");
        place_cfront(tree, tree, tree);
        fs::set_permissions(&cached, fs::Permissions::from_mode(0o644))?;
        place_cfront(tree, tree, tree);
        assert!(is_executable(&fs::metadata(&cached)?));
        assert_eq!(fs::read(cached)?, bytes);
        Ok(())
    }

    #[test]
    fn short_packs_and_unsafe_paths_are_refused() {
        assert_eq!(pack_footer(&[]), None);
        assert_eq!(pack_footer(&[0; 31]), None);
        assert_eq!(pack_footer(&[1; 32]), Some([1; 32]));
        assert!(registry_components("a_b-c", "1.2.3-rc.1+meta"));
        assert!(!registry_components("../x", "1.0.0"));
        assert!(!registry_components("x", "1.0.0?query"));
        assert_eq!(join("a", "../b"), Some("b".to_owned()));
        assert_eq!(unit_path("a", "../ab/lib.rs"), None);
        assert_eq!(unit_path("a", "src/../../b.rs"), None);
        assert_eq!(unit_path("a", "src/../lib.rs").as_deref(), Some("a/lib.rs"));
        assert_eq!(unit_path("", "src/lib.rs").as_deref(), Some("src/lib.rs"));
        for target in ["", "bad\nname", "/etc/passwd", "../../x", "C:/x", "..\\x"] {
            assert_eq!(join("a", target), None);
        }
        assert_eq!(join("core", "core/lib.rs").as_deref(), Some("core/core/lib.rs"));
    }

    #[test]
    fn commented_opener_does_not_hide_a_real_include() {
        assert!(reaches("// include!(\"\ninclude!(\"../real.rs\")").contains(&(false, "../real.rs")));
    }

    #[test]
    fn source_target_is_distinct_from_build_output() -> io::Result<()> {
        let temp = blaze_script::TempDir::new("toolchain-cut-target-")?;
        let tree = temp.path();
        for dir in ["crate/target", "crate/src/target", "crate/nested/target"] {
            fs::create_dir_all(tree.join(dir))?;
            fs::write(tree.join(dir).join("mod.rs"), b"")?;
        }
        fs::write(tree.join("crate/nested/Cargo.toml"), b"")?;
        let files = crate_files(tree, "crate");
        let paths: Vec<&str> = files.iter().map(|(path, _, _)| path.as_str()).collect();
        assert_eq!(paths, ["crate/nested/Cargo.toml", "crate/src/target/mod.rs"]);
        Ok(())
    }

    /// An input field the cut does not take is refused by its name, before anything is read.
    #[test]
    fn an_unknown_field_is_refused_by_name() {
        let given = blaze_script::json::parse(r#"{"tree": ".", "targets": ["x"], "shelf": "s", "shelves": "t"}"#)
            .expect("valid test input");
        let said = input::of::<Args>(&given, "").err().expect("an unknown field is refused").0;
        assert!(said.starts_with("no field shelves (the fields are "), "{said}");
    }

    #[test]
    fn pin_operations_require_the_canonical_cut() {
        for json in [
            r#"{"tree": "", "shelf": "s"}"#,
            r#"{"tree": ".", "shelf": ""}"#,
            r#"{"tree": ".", "shelf": "s", "write_pin": true, "check": true}"#,
        ] {
            let given = blaze_script::json::parse(json).expect("valid test input");
            assert!(input::of::<Args>(&given, "").is_err(), "{json}");
        }
        for operation in ["write_pin", "check"] {
            for (overrides, accepted) in [
                ("", true),
                (r#", "targets": ["aarch64-apple-darwin"]"#, false),
                (r#", "targets": []"#, false),
                (r#", "macro_side": false"#, false),
            ] {
                let json =
                    format!(r#"{{"tree": ".", "shelf": "s", "{operation}": true{overrides}}}"#);
                let given = blaze_script::json::parse(&json).expect("valid test input");
                assert_eq!(input::of::<Args>(&given, "").is_ok(), accepted, "{json}");
            }
        }
    }

    /// The tree's `library/` resolved as the cut resolves it, for `triple`, with `features`
    /// asked of `sysroot`: std's target library unit's dependency names, and every unit's
    /// package name.
    fn std_deps(features: &[&str], triple: &str) -> (Vec<String>, Vec<String>) {
        // The test's one frame (memory from the OS), kept for the process's life since the
        // graph is `'static`.
        let frame: &'static blaze_mem::Frame = Box::leak(Box::new(blaze_mem::Frame::with_reserve(1 << 34, blaze_mem::Tag::Other).expect("the test's frame")));
        let erased: &'static blaze_own::Erased<&'static blaze_mem::Frame> = Box::leak(Box::new(blaze_own::Erased::new(frame)));
        let alloc: Alloc<'static> = erased.handle();
        let tree = Path::new(env!("CARGO_MANIFEST_DIR")).parent().expect("scripts-release/ is a folder of the tree");
        let mut library = side(Origin::Library, &tree.join("library"), alloc);
        let (desc, _) = target_desc(tree, triple, alloc);
        let target: &'static TargetDesc<'static> = Box::leak(Box::new(desc));
        // The library side reads its registry crates from `library/vendor`, never the registry.
        let unused = RegistrySource { registry: None, sources: None, fetch: false, cache_downloads: false };
        let graph = resolve(&mut library, "sysroot", features, target, &unused, alloc);
        let std = graph
            .units
            .iter()
            .find(|u| u.name.as_str() == "std" && matches!(u.kind, GraphKind::Lib) && !u.for_host)
            .expect("the sysroot graph has std's library unit");
        let deps = std.deps.iter().map(|d| d.name.to_string()).collect();
        let names = graph.units.iter().map(|u| u.name.to_string()).collect();
        (deps, names)
    }

    /// The cut's ask turns on std's `backtrace`, so std's library unit depends on `addr2line`,
    /// `miniz_oxide` and `object`, and `gimli` and `adler2` are in the graph; the default ask
    /// alone (the cause removed) has none of them. Prints, per triple,
    /// `<triple>: std -> addr2line, miniz_oxide, object; gimli, adler2 in the graph; none without backtrace`.
    #[test]
    fn sysroot_ask_brings_std_backtrace_crates() {
        for triple in ["aarch64-apple-darwin", "aarch64-unknown-linux-gnu", "wasm32-wasip1"] {
            let (deps, names) = std_deps(SYSROOT_FEATURES, triple);
            for dep in ["addr2line", "miniz_oxide", "object"] {
                assert!(deps.iter().any(|d| d == dep), "{triple}: std has no dependency `{dep}`: {deps:?}");
            }
            for unit in ["gimli", "adler2"] {
                assert!(names.iter().any(|n| n == unit), "{triple}: no `{unit}` unit: {names:?}");
            }
            let (bare, _) = std_deps(&[], triple);
            assert!(!bare.iter().any(|d| d == "addr2line"), "{triple}: std has `addr2line` with `backtrace` off: {bare:?}");
            println!("{triple}: std -> addr2line, miniz_oxide, object; gimli, adler2 in the graph; none without backtrace");
        }
    }

    /// Windows MSVC targets are recorded in `pins/answers/rustc.json`, accepted by `cut_triples`,
    /// and resolve `library/` sysroot units with `windows_link` (without `libc`, since MSVC std
    /// uses Win32 APIs directly).
    #[test]
    fn windows_msvc_targets_are_recorded_and_resolve_sysroot() {
        let tree = Path::new(env!("CARGO_MANIFEST_DIR")).parent().expect("scripts-release/ is a folder of the tree");
        let recorded = recorded_targets(tree);
        let recorded_refs: Vec<&str> = recorded.iter().map(String::as_str).collect();
        let frame = blaze_mem::Frame::with_reserve(1 << 20, blaze_mem::Tag::Other).expect("the test's frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        for triple in ["x86_64-pc-windows-msvc", "aarch64-pc-windows-msvc"] {
            assert!(CANONICAL_RELEASE_TARGETS.contains(&triple), "release shelf missing `{triple}`");
            assert!(recorded_refs.contains(&triple), "recorded targets missing `{triple}`");
            let cut = cut_triples(&[SideTriple::target(triple)], Some(SideTriple::macros()), &recorded_refs, alloc)
                .unwrap_or_else(|e| panic!("{triple}: cut_triples failed: {e}"));
            let cut = LinearGuard::new(cut, move |v| v.drop_with(alloc));
            assert!(cut.as_slice().contains(&triple), "{triple} missing from cut_triples: {:?}", cut.as_slice());

            let (deps, names) = std_deps(SYSROOT_FEATURES, triple);
            assert!(deps.iter().any(|d| d == "windows_link"), "{triple}: std missing `windows_link`: {deps:?}");
            assert!(!deps.iter().any(|d| d == "libc"), "{triple}: MSVC std unexpectedly depends on `libc`: {deps:?}");
            for unit in ["core", "alloc", "std", "panic_unwind", "windows-link"] {
                assert!(names.iter().any(|n| n == unit), "{triple}: sysroot graph missing `{unit}`: {names:?}");
            }
        }
    }

    #[test]
    fn strip_pin_newline_handles_lf_and_crlf() {
        assert_eq!(strip_pin_newline(b"deadbeef\n"), b"deadbeef");
        assert_eq!(strip_pin_newline(b"deadbeef\r\n"), b"deadbeef");
        assert_eq!(strip_pin_newline(b"deadbeef"), b"deadbeef");
    }
}
