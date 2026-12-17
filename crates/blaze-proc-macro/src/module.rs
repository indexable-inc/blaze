//! The module record: a proc-macro crate built for `wasm32-wasip1` with blaze's shim linked in,
//! found by the crate's identity. A bootstrap builder writes it (decision D52:
//! scripts/src/bin/proc_macro_modules.rs), never `blaze`; a call whose record is absent is
//! [`ModuleError::Missing`], a finding naming the crate.
//!
//! The key is the SHA-256 of [`identity`]: the name, version and [`Source`] of the crate (the
//! lock's checksum, a git commit and path, or a path package's [`files_digest`]), the
//! dependencies the lock pins under it ([`LockedPackages::closure`]: two locks pinning another syn under
//! one serde_derive are two modules),
//! its features (the host side's unified set, sorted), the toolchain, the digests of the target
//! JSON and of the shim, and the builder. The builder computes the same text; the example
//! `tempo_derives` finds each built module by the key computed here.
//!
//! `<store>/proc-macro/modules/<key>/` holds `identity`, `module.wasm`, `wasm-sha256`,
//! `macros` (one line per macro: its index in the module, `derive`, `attr` or `bang`, its name,
//! a derive's helpers joined by commas) and `decls` (the exported global holding the list).
//! The runtime keeps the module's machine code apart, in the store's one compiled folder
//! `<store>/proc-macro/compiled/<code key>` and its `.seal`, keyed by the wasm's digest and the
//! runtime ([`COMPILED_DIR`]; `host.rs`, "Compiled records").

#![blaze::host_glue]

use std::fs::{File, read_dir};
use std::io::{Error as IoError, ErrorKind, Read};
use std::path::{Path, PathBuf};

use blaze_build_script::guarded::GuardedVec;
use blaze_build_script::served::{InPackage, in_package};
use blaze_expand::ProcKind;
use blaze_manifest::lock::{Checksum, Lock, LockSource};
use blaze_own::Alloc;
use blaze_own::cap::String as CapString;
#[cfg(feature = "runtime")]
use blaze_own::cap::Vec as CapVec;

use crate::guarded::{Scratch, format_into, format_scratch, guard};

#[cfg(feature = "runtime")]
#[derive(Clone, Copy)]
enum MatchedRoot {
    Exact(usize),
    Superset(usize),
}

/// A proc-macro crate as the lock and the unit graph name it.
#[derive(Clone, Debug)]
pub struct CrateId<'s> {
    pub name: &'s str,
    pub version: &'s str,
    /// Where its sources are, as what pins their bytes.
    pub source: Source<'s>,
    /// [`LockedPackages::closure`] of it: the dependencies the lock pins under it.
    pub deps: &'s str,
    /// The features the host side of the graph unifies to.
    pub features: &'s [&'s str],
    /// Identity of the compiler/producer (`blaze` front-end + codegen + native module builder)
    /// that compiled this proc-macro module (Rule 21: upgrading `blaze` never reuses an older
    /// `blaze`'s `module.dylib`/`module.so` or baked-in unbuilt-function stubs).
    pub compiler: &'s str,
}

/// What pins a proc-macro crate's sources: the line of [`identity`] that names them.
#[derive(Clone, Copy, Debug)]
pub enum Source<'s> {
    /// From a registry: the lock's `checksum` of the package (`checksum <hex>`).
    Registry { checksum: &'s str },
    /// From a git repository: the commit the lock pins and the package's folder in it, `.` at
    /// the root (`git <commit> <path>`).
    Git { commit: &'s str, path: &'s str },
    /// A workspace or path package: [`files_digest`] of its folder as it is
    /// (`files <hex>`), so an edit to the macro crate makes a new module.
    Path { files_sha256: &'s str },
}

/// Why a macro crate's dependency closure could not be read from a lock. A malformed lock never
/// reaches here: blaze-manifest's one reader ([`Lock::read`]) refuses it first, naming the line
/// of the entry (rule 30: one lock reader; rule 3: never a package named "").
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ClosureError {
    /// The lock has no package of this name and version.
    NotLocked { name: String, version: String },
    /// A path package in the closure: its sources are pinned by nothing in the lock.
    Unpinned { name: String, version: String },
    /// The resolved unit graph has no unique `ProcMacro` unit matching this
    /// package and containing its requested feature set.
    ProcMacroRootMissing { name: String, version: String },
}

impl core::fmt::Display for ClosureError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ClosureError::NotLocked { name, version } => write!(f, "the lock has no package {name} {version}"),
            ClosureError::Unpinned { name, version } => {
                write!(f, "{name} {version} is a path package under a proc-macro crate: the lock pins nothing of its sources")
            }
            ClosureError::ProcMacroRootMissing { name, version } => {
                write!(f, "{name} {version}: no unique matching ProcMacro unit containing requested features in the unit graph")
            }
        }
    }
}

/// A lock's packages as blaze-manifest read them ([`Lock::read`], read once a command), under
/// the source corrections: what [`LockedPackages::closure`] walks for every macro crate of the
/// lock.
///
/// `A` is the allocator the corrections table and each walk's scratch live in, the caller's
/// ([`LockedPackages::of_in`]). The default `A` only keeps the old [`LockedPackages::of`]'s
/// outside callers compiling until they name theirs (`tools/switches.txt`).
pub struct LockedPackages<'l, 'a, A: core::alloc::Allocator + Copy = std::alloc::Global> {
    lock: &'l Lock<'a>,
    /// The source corrections (D58): a package a row corrects is pinned by its checksum and
    /// the row's digest.
    corrections: blaze_fetch::correct::Table<A>,
    /// Where a walk's scratch (the seen bits, the stack, the lines) is made.
    alloc: A,
}

impl<'l, 'a> LockedPackages<'l, 'a> {
    /// The packages of `lock`, under the checked-in source corrections, in `Global`. The old
    /// form: its callers move to [`LockedPackages::of_in`] with their allocator, then it goes.
    pub fn of(lock: &'l Lock<'a>) -> LockedPackages<'l, 'a> {
        LockedPackages::of_in(lock, std::alloc::Global)
    }
}

impl<'l, 'a, A: core::alloc::Allocator + Copy> LockedPackages<'l, 'a, A> {
    /// The packages of `lock`, under the checked-in source corrections read into `alloc`.
    pub fn of_in(lock: &'l Lock<'a>, alloc: A) -> LockedPackages<'l, 'a, A> {
        LockedPackages::of_with(lock, blaze_fetch::correct::Table::checked_in(alloc), alloc)
    }

    /// [`LockedPackages::of_in`] under another table of corrections (a test's edited row).
    pub fn of_with(lock: &'l Lock<'a>, corrections: blaze_fetch::correct::Table<A>, alloc: A) -> LockedPackages<'l, 'a, A> {
        LockedPackages { lock, corrections, alloc }
    }

    pub(crate) fn has_registry_checksum(&self, name: &str, version: &str, checksum: &str) -> bool {
        self.lock.named(name).any(|id| {
            let package = self.lock.package(id);
            match (&package.source, &package.checksum) {
                (LockSource::Registry { .. }, Checksum::Sha256(sum)) => {
                    sum.as_str() == checksum && display_eq(&package.version, version)
                }
                (LockSource::Registry { .. }, Checksum::Absent)
                | (LockSource::Path | LockSource::Git { .. }, Checksum::Sha256(_) | Checksum::Absent) => false,
            }
        })
    }

    /// The digest of the macro crate `name` `version`'s dependency closure as the lock pins it
    /// (the `deps` line of [`identity`]): every package reachable from it through the lock's
    /// `dependencies` lists, the crate itself left out, each as `name version pin` (the
    /// checksum, else the source as written), sorted, one a line, SHA-256. The lock lists every
    /// kind of dependency of every feature, so the closure is a superset of what a build links,
    /// keyed from the lock's text alone. The builder computes the same
    /// (`scripts/src/bin/proc_macro_modules.rs`). Two packages of one name and version (two
    /// sources): the first in the file's order is the root, as it was before (`Lock::named`
    /// keeps the file's order within a name).
    pub fn closure(&self, name: &str, version: &str) -> Result<String, ClosureError> {
        match self.closure_with(name, version, |_| Ok::<Option<String>, core::convert::Infallible>(None)) {
            Ok(result) => result,
            Err(never) => match never {},
        }
    }

    /// Like [`Self::closure`], but allows pinning workspace/path dependencies in the transitive
    /// closure via `path_pin(dep_lock_id)` (returning `Some(files_sha256)`). Any path dependency
    /// for which `path_pin` returns `None` is still refused as [`ClosureError::Unpinned`].
    pub fn closure_with<D: AsRef<str>, E>(
        &self,
        name: &str,
        version: &str,
        path_pin: impl FnMut(blaze_manifest::lock::LockId) -> Result<Option<D>, E>,
    ) -> Result<Result<String, ClosureError>, E> {
        let lock = self.lock;
        let Some(root) = lock
            .named(name)
            .find(|id| display_eq(&lock.package(*id).version, version))
        else {
            return Ok(Err(ClosureError::NotLocked { name: name.to_owned(), version: version.to_owned() }));
        };
        let alloc = self.alloc;
        let scratch = blaze_own::Erased::new(alloc);
        let seen = with alloc = scratch.handle() {
            let mut seen = blaze_own::BTreeSet::new_in(self.alloc);
            seen.insert(root);
            let mut stack = crate::guarded::Scratch::new();
            stack.push(root);
            while let Some(at) = stack.pop() {
                let Some(package) = lock.packages.get(at.index()) else {
                    return Ok(Err(ClosureError::NotLocked { name: format!("lock index {}", at.index()), version: String::new() }));
                };
                for dep in package.deps.iter() {
                    if seen.insert(*dep) {
                        stack.push(*dep);
                    }
                }
            }
            seen
        };
        match self.closure_of_packages(root, seen, path_pin, alloc)? {
            Ok(hex) => Ok(Ok(hex.as_str().to_owned())),
            Err(err) => Ok(Err(err)),
        }
    }

    /// Like [`Self::closure_with`], but hashes only the explicitly supplied dependency packages
    /// (`dep_packages`, excluding `root`) rather than walking `Cargo.lock`'s `dependencies` lists
    /// (which include `dev-dependencies` and inactive optional/target dependencies of workspace
    /// path packages).
    pub fn closure_of_packages<D: AsRef<str>, E, B: core::alloc::Allocator + Copy>(
        &self,
        root: blaze_manifest::lock::LockId,
        dep_packages: impl IntoIterator<Item = blaze_manifest::lock::LockId>,
        mut path_pin: impl FnMut(blaze_manifest::lock::LockId) -> Result<Option<D>, E>,
        alloc: B,
    ) -> Result<Result<blaze_own::String<B>, ClosureError>, E> {
        let lock = self.lock;
        let scratch = blaze_own::Erased::new(alloc);
        let scratch_alloc = scratch.handle();
        let digest = with alloc = scratch_alloc {
            // Preserve lock order for path_pin without scanning unrelated packages.
            let mut deps = Scratch::new();
            deps.extend_from_iter(dep_packages);
            deps.sort_unstable();
            deps.dedup();
            let mut lines = Scratch::new();
            let mut version = guard(CapString::new(), scratch_alloc);
            let mut owned_path_pin = guard(CapString::new(), scratch_alloc);
            for &id in deps.iter() {
                if id == root {
                    continue;
                }
                let Some(package) = lock.packages.get(id.index()) else {
                    return Ok(Err(ClosureError::NotLocked { name: format!("lock index {}", id.index()), version: String::new() }));
                };
                // A parsed semver displays as the lock writes it.
                version.0.clear();
                format_into(&mut version.0, format_args!("{}", package.version));
                let pin: &str = match (&package.checksum, &package.source) {
                    (Checksum::Sha256(sum), LockSource::Path | LockSource::Registry { .. } | LockSource::Git { .. }) => sum.as_str(),
                    (Checksum::Absent, LockSource::Path) => {
                        match path_pin(id)? {
                            Some(files_sha256) => {
                                owned_path_pin.0.clear();
                                format_into(&mut owned_path_pin.0, format_args!("files:{}", files_sha256.as_ref()));
                                owned_path_pin.0.as_str()
                            }
                            None => {
                                return Ok(Err(ClosureError::Unpinned {
                                    name: package.name.as_str().to_owned(),
                                    version: version.0.as_str().to_owned(),
                                }));
                            }
                        }
                    }
                    (Checksum::Absent, LockSource::Registry { .. } | LockSource::Git { .. }) => package.source_text.as_str(),
                };
                let pin = self.corrections.pin(package.name.as_str(), version.0.as_str(), pin);
                lines.push(format_scratch(scratch_alloc, format_args!("{} {} {pin}", package.name, version.0.as_str())));
            }
            lines.sort_unstable_by(|a, b| a.0.as_str().cmp(b.0.as_str()));
            let mut joined = guard(CapString::new(), scratch_alloc);
            for (i, line) in lines.iter().enumerate() {
                if i > 0 {
                    joined.0.push('\n');
                }
                joined.0.push_str(line.0.as_str());
            }
            blaze_sha256::digest(joined.0.as_bytes())
        };
        Ok(Ok(blaze_hex::encode_in(&digest, alloc)))
    }
}

fn display_eq(value: &impl core::fmt::Display, expected: &str) -> bool {
    struct EqWriter<'a> {
        rest: &'a [u8],
        ok: bool,
    }
    impl core::fmt::Write for EqWriter<'_> {
        fn write_str(&mut self, s: &str) -> core::fmt::Result {
            let bytes = s.as_bytes();
            if let Some(tail) = self.rest.strip_prefix(bytes) {
                self.rest = tail;
            } else {
                self.ok = false;
            }
            Ok(())
        }
    }
    use core::fmt::Write as _;
    let mut writer = EqWriter { rest: expected.as_bytes(), ok: true };
    write!(writer, "{value}").is_ok() && writer.ok && writer.rest.is_empty()
}

/// Streaming SHA-256 hasher for [`files_digest`]: feeds each `(path, bytes)` entry in sorted
/// byte order of `path` as `path || 0u8 || le64(bytes.len()) || bytes` without
/// concatenating file contents into a buffer.
pub struct FilesHasher {
    hasher: blaze_sha256::Sha256,
}

impl Default for FilesHasher {
    fn default() -> Self {
        Self::new()
    }
}

impl FilesHasher {
    pub const fn new() -> Self {
        Self { hasher: blaze_sha256::Sha256::new() }
    }

    /// Starts streaming one regular file entry with its raw `/`-separated relative path bytes and
    /// declared byte length. Callers must follow with [`Self::update_chunk`] calls totaling
    /// exactly `len` bytes.
    pub fn begin_file(&mut self, path_bytes: &[u8], len: u64) {
        self.hasher.update(path_bytes);
        self.hasher.update(&[0]);
        self.hasher.update(&len.to_le_bytes());
    }

    /// Streams a chunk of bytes for the file started with [`Self::begin_file`].
    pub fn update_chunk(&mut self, chunk: &[u8]) {
        self.hasher.update(chunk);
    }

    /// Feeds one regular file entry by its raw `/`-separated relative path bytes. Callers must
    /// pass entries in ascending byte order of `path_bytes` to match [`package_files_digest_in`]
    /// and [`files_digest`].
    pub fn update_file_bytes(&mut self, path_bytes: &[u8], bytes: &[u8]) {
        let len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
        self.begin_file(path_bytes, len);
        self.update_chunk(bytes);
    }

    /// Feeds one regular file entry. Callers must pass entries in ascending byte order of `path`
    /// to match [`files_digest`].
    pub fn update_file(&mut self, path: &str, bytes: &[u8]) {
        self.update_file_bytes(path.as_bytes(), bytes);
    }

    pub fn finish(self) -> [u8; 32] {
        self.hasher.finish()
    }

    pub fn finish_hex_in<A: core::alloc::Allocator>(self, alloc: A) -> blaze_own::String<A> {
        blaze_hex::encode_in(&self.hasher.finish(), alloc)
    }
}

/// The digest a path package's sources are pinned by: SHA-256 over its files, in the byte
/// order of their paths relative to the package's folder, each as the path, a zero byte, its
/// length as 8 little-endian bytes and its bytes. `files` holds every regular file of the
/// package by the one package rule (blaze-build-script `served::in_package`); the builder and
/// blaze walk it alike (`examples/tempo_derives.rs` computes it from the checkout and finds the
/// builder's module by it).
pub fn files_digest<B: core::ops::Deref<Target = [u8]>>(files: &mut [(String, B)]) -> String {
    files.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
    let mut hasher = FilesHasher::new();
    for (path, bytes) in files.iter() {
        hasher.update_file(path.as_str(), bytes);
    }
    blaze_hex::Hex(&hasher.finish()).to_string()
}

fn io_err(path: &Path, error: IoError) -> ModuleError {
    ModuleError::Io { path: PathBuf::from(path), error }
}

/// Walks `dir` by the one package rule (`served::in_package`), collecting `(raw_rel_bytes, full_path)`
/// for every regular file and sorting strictly by ascending `raw_rel_bytes` (`/`-separated raw
/// encoded OS filename bytes, never lossy UTF-8) so ordering is unique and filesystem-independent.
fn walk_package_entries<'a>(
    dir: &Path,
) -> Result<Scratch<'a, (Scratch<'a, u8>, PathBuf)>, ModuleError> using alloc: Alloc<'a> {
    let mut files = Scratch::new();
    let mut folders = Scratch::new();
    folders.push((Scratch::new(), PathBuf::from(dir)));
    while let Some((relative, folder)) = folders.pop() {
        for entry in read_dir(&folder).map_err(|e| io_err(&folder, e))? {
            let entry = entry.map_err(|e| io_err(&folder, e))?;
            let file_name = entry.file_name();
            let raw_name = crate::sandbox::os_bytes(&file_name);
            let path = entry.path();
            let kind = entry.file_type().map_err(|e| io_err(&path, e))?;
            let place = if relative.is_empty() { InPackage::Root } else { InPackage::Beneath };
            if !in_package(raw_name, kind.is_dir(), place) {
                continue;
            }
            let mut at = Scratch::with_capacity(relative.len() + usize::from(!relative.is_empty()) + raw_name.len());
            if !relative.is_empty() {
                at.extend_from_slice(relative.as_slice());
                at.push(b'/');
            }
            at.extend_from_slice(raw_name);
            if kind.is_dir() {
                folders.push((at, path));
            } else if kind.is_file() {
                files.push((at, path));
            }
        }
    }
    files.sort_unstable_by(|a, b| a.0.as_slice().cmp(b.0.as_slice()));
    Ok(files)
}

/// Streams one regular file from `reader` directly into `hasher` in fixed `chunk`-sized pieces
/// without retaining the file's full contents in memory, verifying that the observed byte count
/// matches `expected_len` (Rule 3: never hash a concurrent grow/shrink under a stale length).
fn stream_file_into_hasher(
    hasher: &mut FilesHasher,
    rel_bytes: &[u8],
    reader: &mut impl Read,
    expected_len: u64,
    chunk: &mut [u8],
) -> Result<(), IoError> {
    hasher.begin_file(rel_bytes, expected_len);
    stream_package_file(reader, expected_len, chunk, |bytes| hasher.update_chunk(bytes))
}

fn stream_package_file(
    reader: &mut impl Read,
    expected_len: u64,
    chunk: &mut [u8],
    mut consume: impl FnMut(&[u8]),
) -> Result<(), IoError> {
    let mut total: u64 = 0;
    loop {
        match reader.read(chunk) {
            Ok(0) => break,
            Ok(n) => {
                let slice = chunk.get(..n).ok_or_else(|| IoError::new(ErrorKind::InvalidData, "invalid package read length"))?;
                let len = u64::try_from(n).map_err(|error| IoError::new(ErrorKind::InvalidData, error))?;
                total = total.checked_add(len)
                    .ok_or_else(|| IoError::new(ErrorKind::InvalidData, "package file size overflow"))?;
                if total > expected_len {
                    return Err(IoError::new(
                        ErrorKind::InvalidData,
                        "file grew while reading package contents",
                    ));
                }
                consume(slice);
            }
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            Err(e) => return Err(e),
        }
    }
    if total != expected_len {
        return Err(IoError::new(
            ErrorKind::UnexpectedEof,
            "file shrank while reading package contents",
        ));
    }
    Ok(())
}

/// Computes the canonical package-wide files digest directly from `dir`, streaming one file at a
/// time in bounded 64 KiB chunks into [`FilesHasher`] in strict ascending byte order of raw
/// `/`-separated relative paths (`as_encoded_bytes()`, bit-for-bit identical to [`files_digest`]
/// for UTF-8 paths and uniquely ordered for distinct non-UTF-8 Unix filenames). Allocates the
/// returned 64-byte hex digest in `alloc` with zero per-file heap or frame buffering.
pub fn package_files_digest_in<A: core::alloc::Allocator>(dir: &Path, alloc: A) -> Result<blaze_own::String<A>, ModuleError> {
    let frame = bstd::mem::Frame::new(bstd::mem::Tag::Other)
        .map_err(|error| io_err(dir, IoError::new(ErrorKind::OutOfMemory, error)))?;
    let scratch = blaze_own::Erased::new(&frame);
    let files = with alloc = scratch.handle() { walk_package_entries(dir)? };
    let mut hasher = FilesHasher::new();
    let mut chunk = [0u8; 64 * 1024];
    for (rel_bytes, full_path) in files.iter() {
        let mut file = File::open(full_path).map_err(|e| io_err(full_path, e))?;
        let expected_len = file.metadata().map_err(|e| io_err(full_path, e))?.len();
        stream_file_into_hasher(&mut hasher, rel_bytes.as_slice(), &mut file, expected_len, &mut chunk)
            .map_err(|e| io_err(full_path, e))?;
    }
    Ok(hasher.finish_hex_in(alloc))
}

/// The files of the package at `dir` that [`files_digest`] covers, by their UTF-8 paths relative
/// to it (`/`-separated): each entry `served::in_package` takes. Fails cleanly on non-UTF-8
/// filenames instead of corrupting them lossily; callers computing a package's digest should use
/// [`package_files_digest_in`] directly.
pub fn package_files<'a>(dir: &Path) -> Result<GuardedVec<'a, (String, GuardedVec<'a, u8>)>, ModuleError> using alloc: Alloc<'a> {
    let files = walk_package_entries(dir)?;
    let mut out = GuardedVec::with_capacity(files.len());
    let mut chunk = [0u8; 64 * 1024];
    for (rel_bytes, path) in files.iter() {
        let at = core::str::from_utf8(rel_bytes.as_slice())
            .map(str::to_owned)
            .map_err(|error| io_err(path, IoError::new(ErrorKind::InvalidData, format!("non-UTF-8 path in package_files; use package_files_digest_in: {error}"))))?;
        let mut file = File::open(path).map_err(|e| io_err(path, e))?;
        let len = file.metadata().map_err(|e| io_err(path, e))?.len();
        let mut bytes = GuardedVec::new();
        stream_package_file(&mut file, len, &mut chunk, |part| bytes.extend_from_slice(part))
            .map_err(|e| io_err(path, e))?;
        out.push((at, bytes));
    }
    Ok(out)
}

/// The SHA-256 of `bytes`, as hex.
pub fn sha256_hex(bytes: &[u8]) -> String {
    blaze_hex::Hex(&blaze_sha256::digest(bytes)).to_string()
}

/// Current proc-macro module identity header (`blaze proc-macro module native 1`): host-arch
/// and OS-keyed native shared library (`module.dylib` on macOS, `module.so` on Linux) executed
/// directly in-process via `dlopen` + `dlsym` over `BlazePmHostCallbacks`. Stale `.wasm`
/// records from pre-native homes (`wasm64 12` and earlier) have distinct keys and are never
/// loaded as native libraries (Rule 21).
pub const MODULE_HEADER: &str = "blaze proc-macro module native 1";

/// Filename of the compiled native proc-macro shared library inside `<store>/proc-macro/modules/<key>/`.
pub const NATIVE_MODULE_FILE: &str = if cfg!(target_os = "macos") {
    "module.dylib"
} else if cfg!(target_os = "windows") {
    "module.dll"
} else {
    "module.so"
};

/// Result of comparing a candidate `wasm_graph` unit's feature set against the requested
/// `host_graph` feature set (`want_sorted_dedup`, sorted and deduplicated).
#[cfg(feature = "runtime")]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FeatureMatch {
    /// Candidate is missing at least one requested feature.
    Missing,
    /// Candidate has the exact same feature set (`got == want`).
    Exact,
    /// Candidate contains every requested feature plus WASI-added features (`got ⊃ want`).
    Superset,
}

/// Classifies `unit.features` against `want_sorted_dedup` without global heap allocation.
#[cfg(feature = "runtime")]
pub(crate) fn classify_unit_features(
    unit: &blaze_unit_graph::Unit<'_>,
    want_sorted_dedup: &[&str],
) -> FeatureMatch using alloc: Alloc<'_> {
    if unit.features.len() < want_sorted_dedup.len() {
        return FeatureMatch::Missing;
    }
    let got = sorted_unit_features(unit);
    if got.len() < want_sorted_dedup.len() {
        return FeatureMatch::Missing;
    }
    let mut gi = 0usize;
    for &want in want_sorted_dedup {
        while let Some(&g) = got.get(gi) {
            if g < want {
                gi += 1;
            } else {
                break;
            }
        }
        if got.get(gi).copied() != Some(want) {
            return FeatureMatch::Missing;
        }
        gi += 1;
    }
    if got.len() == want_sorted_dedup.len() {
        FeatureMatch::Exact
    } else {
        FeatureMatch::Superset
    }
}

#[cfg(feature = "runtime")]
pub(crate) fn sorted_unit_features<'u, 'a>(
    unit: &'u blaze_unit_graph::Unit<'_>,
) -> Scratch<'a, &'u str> using alloc: Alloc<'a> {
    let mut features = Scratch::with_capacity(unit.features.len());
    features.extend_from_iter(unit.features.iter().map(|feature| feature.as_str()));
    features.sort_unstable();
    features.dedup();
    features
}

/// Folds the host root's effective edition and the dependency closure's editions and features (bound to
/// each package's source pin — registry checksum/source, git commit+URL, or path files digest)
/// into a proc-macro crate's `deps` digest so enabling, removing, or swapping features across
/// dependencies (including same-name/same-version packages from different sources and dependency
/// build-script closures) invalidates the module key (rule 21).
///
/// Prefers a unique exact `(package, UnitKind::ProcMacro, features)` match in `unit_graph`, else
/// accepts a unique feature superset when target-gated dependencies unify extra features onto
/// the proc-macro unit (folding those extra root features into the digest, rule 21). Returns
/// [`ClosureError::ProcMacroRootMissing`] when missing or ambiguous, and refuses any reachable
/// `LockSource::Path` dependency whose digest cannot be supplied ([`ClosureError::Unpinned`],
/// rule 3).
#[cfg(feature = "runtime")]
pub fn deps_with_unit_features<S: AsRef<str>, D: AsRef<str>, A: core::alloc::Allocator + Copy>(
    lock_deps: &str,
    lock: &Lock<'_>,
    unit_graph: &blaze_unit_graph::UnitGraph<'_>,
    package: blaze_manifest::lock::LockId,
    features: &[S],
    mut path_files: impl FnMut(blaze_manifest::lock::LockId) -> Option<D>,
    alloc: A,
) -> Result<blaze_own::String<A>, ClosureError> {
    let scratch = blaze_own::Erased::new(alloc);
    let scratch_alloc = scratch.handle();
    let Some(root_pkg) = lock.packages.get(package.index()) else {
        return Err(ClosureError::NotLocked { name: format!("lock index {}", package.index()), version: String::new() });
    };
    let mut path_cache = blaze_own::BTreeMap::new_in(alloc);
    let digest = with alloc = scratch_alloc {
        let mut want_feats = Scratch::with_capacity(features.len());
        want_feats.extend_from_iter(features.iter().map(|f| f.as_ref()));
        want_feats.sort_unstable();
        want_feats.dedup();
        let mut exact_idx: Option<usize> = None;
        let mut exact_count: usize = 0;
        let mut superset_idx: Option<usize> = None;
        let mut superset_count: usize = 0;
        for (i, u) in unit_graph.units.iter().enumerate() {
            if u.package != package || u.kind != blaze_unit_graph::UnitKind::ProcMacro {
                continue;
            }
            match classify_unit_features(u, want_feats.as_slice()) {
                FeatureMatch::Missing => {}
                FeatureMatch::Exact => {
                    exact_idx.get_or_insert(i);
                    exact_count += 1;
                }
                FeatureMatch::Superset => {
                    superset_idx.get_or_insert(i);
                    superset_count += 1;
                }
            }
        }
        let matched = if exact_count == 1 {
            exact_idx.map(MatchedRoot::Exact)
        } else if exact_count == 0 && superset_count == 1 {
            superset_idx.map(MatchedRoot::Superset)
        } else {
            None
        };
        let missing_root = || {
            let version = format_scratch(scratch_alloc, format_args!("{}", root_pkg.version));
            ClosureError::ProcMacroRootMissing {
                name: root_pkg.name.as_str().to_owned(),
                version: version.0.as_str().to_owned(),
            }
        };
        let matched_root = matched.ok_or_else(missing_root)?;
        let root_idx = match matched_root {
            MatchedRoot::Exact(i) | MatchedRoot::Superset(i) => i,
        };
        let mut visited = Scratch::with_capacity(unit_graph.units.len());
        visited.resize(unit_graph.units.len(), false);
        let mut stack = Scratch::new();
        let push_deps = |u: &blaze_unit_graph::Unit<'_>,
                         visited: &mut [bool],
                         stack: &mut CapVec<usize>| -> Result<(), ClosureError> {
            with alloc = scratch_alloc {
                for dep in u.deps.iter() {
                    let didx = dep.unit.index();
                    let du = unit_graph.units.get(didx).ok_or_else(missing_root)?;
                    let seen = visited.get_mut(didx).ok_or_else(missing_root)?;
                    if matches!(du.kind, blaze_unit_graph::UnitKind::Lib | blaze_unit_graph::UnitKind::ProcMacro)
                        && !*seen
                    {
                        *seen = true;
                        stack.push(didx);
                    }
                }
            }
            Ok(())
        };
        // Both matches carry an index from enumerating this same immutable graph.
        let root_u = unit_graph.units.get(root_idx).ok_or_else(missing_root)?;
        *visited.get_mut(root_idx).ok_or_else(missing_root)? = true;
        let mut rows = Scratch::new();
        // PackageEdition has two independent inputs to compilation. Preserve both even
        // when a Blaze edition shares its Rust syntax year with another edition.
        let append_inputs = |row: &mut CapString, unit: &blaze_unit_graph::Unit<'_>| {
            with alloc = scratch_alloc {
                format_into(row, format_args!("{}", unit.edition.syntax));
                if let Some(blaze) = unit.edition.blaze {
                    format_into(row, format_args!("/{blaze}"));
                }
                // Graph cfg atoms are sorted. Length-prefix each name and value,
                // distinguishing a bare flag from a key with an empty value.
                for atom in unit.cfg.iter() {
                    let name = atom.name.as_str();
                    format_into(row, format_args!(" cfg:{}:{name}", name.len()));
                    if let Some(value) = &atom.value {
                        let value = value.as_str();
                        format_into(row, format_args!("={}:{value}", value.len()));
                    }
                }
            }
        };
        // A build script shares its owner's source pin, but compiles as a separate unit.
        // Bind its edition to every owner even when its dependencies were visited already.
        let visit_unit = |row: &mut CapString, u: &blaze_unit_graph::Unit<'_>,
                          visited: &mut [bool], stack: &mut CapVec<usize>| -> Result<(), ClosureError> {
            append_inputs(row, u);
            push_deps(u, visited, stack)?;
            if let Some(id) = u.build_script {
                let script = unit_graph.units.get(id.index()).ok_or_else(missing_root)?;
                with alloc = scratch_alloc {
                    row.push_str(" build-script-edition:");
                }
                append_inputs(row, script);
                with alloc = scratch_alloc {
                    for feature in sorted_unit_features(script).iter() {
                        format_into(row, format_args!(" script-feature:{}:{feature}", feature.len()));
                    }
                }
                let seen = visited.get_mut(id.index()).ok_or_else(missing_root)?;
                if !*seen {
                    *seen = true;
                    push_deps(script, visited, stack)?;
                }
            }
            Ok(())
        };
        let mut edition = guard(CapString::from_str("root-unit-edition "), scratch_alloc);
        visit_unit(&mut edition.0, root_u, &mut visited, &mut stack)?;
        rows.push(edition);
        if matches!(matched_root, MatchedRoot::Superset(_)) {
            let rfeats = sorted_unit_features(root_u);
            let mut row = guard(CapString::from_str("root-unit-features "), scratch_alloc);
            for (i, f) in rfeats.iter().enumerate() {
                if i > 0 {
                    row.0.push(',');
                }
                row.0.push_str(f);
            }
            rows.push(row);
        }
        while let Some(idx) = stack.pop() {
            let u = unit_graph.units.get(idx).ok_or_else(missing_root)?;
            let ufeats = sorted_unit_features(u);
            use blaze_unit_graph::UnitKind;
            let kind_word = match u.kind {
                UnitKind::ProcMacro => "proc-macro",
                UnitKind::Lib => "lib",
                UnitKind::Bin(_) | UnitKind::BuildScript | UnitKind::Test { .. }
                | UnitKind::IntegrationTest(_) | UnitKind::Example(_) | UnitKind::Bench(_) => return Err(missing_root()),
            };
            let pkg = lock.packages.get(u.package.index()).ok_or_else(missing_root)?;
            let mut row = format_scratch(scratch_alloc, format_args!("{} {} {} edition:", u.name.as_str(), u.version.as_str(), kind_word));
            visit_unit(&mut row.0, u, &mut visited, &mut stack)?;
            row.0.push(' ');
            match (&pkg.checksum, &pkg.source) {
                (Checksum::Sha256(sum), LockSource::Path | LockSource::Registry { .. } | LockSource::Git { .. }) => {
                    format_into(&mut row.0, format_args!("checksum:{} {}", sum.as_str(), pkg.source_text.as_str()));
                }
                (Checksum::Absent, LockSource::Path) => {
                    let cached = path_cache.entry(u.package).or_insert_with(|| path_files(u.package));
                    match cached.as_ref() {
                        Some(hex) => {
                            format_into(&mut row.0, format_args!("files:{}", hex.as_ref()));
                        }
                        None => {
                            let version = format_scratch(scratch_alloc, format_args!("{}", pkg.version));
                            return Err(ClosureError::Unpinned {
                                name: pkg.name.as_str().to_owned(),
                                version: version.0.as_str().to_owned(),
                            });
                        }
                    }
                }
                (Checksum::Absent, LockSource::Git { commit, .. }) => {
                    format_into(&mut row.0, format_args!("git:{} {}", commit.as_str(), pkg.source_text.as_str()));
                }
                (Checksum::Absent, LockSource::Registry { .. }) => {
                    format_into(&mut row.0, format_args!("source:{}", pkg.source_text.as_str()));
                }
            }
            row.0.push(' ');
            for (i, f) in ufeats.iter().enumerate() {
                if i > 0 {
                row.0.push(',');
                }
                row.0.push_str(f);
            }
            rows.push(row);
        }
        rows.sort_unstable_by(|a, b| a.0.as_str().cmp(b.0.as_str()));
        let mut joined = guard(CapString::new(), scratch_alloc);
        joined.0.push_str(lock_deps);
        joined.0.push_str("\nproc-macro-dep-features\n");
        let mut previous = None;
        for row in rows.iter() {
            let row = row.0.as_str();
            if previous == Some(row) {
                continue;
            }
            if previous.is_some() {
                joined.0.push('\n');
            }
            joined.0.push_str(row);
            previous = Some(row);
        }
        blaze_sha256::digest(joined.0.as_bytes())
    };
    Ok(blaze_hex::encode_in(&digest, alloc))
}

/// The crate's identity as text: what the module key is the digest of.
pub fn identity(id: &CrateId<'_>) -> String {
    let storage = blaze_own::Erased::new(std::alloc::Global);
    let mut features = GuardedVec::from_slice_in(id.features, storage.handle());
    features.sort_unstable();
    features.dedup();
    let source = match id.source {
        Source::Registry { checksum } => format!("checksum {checksum}"),
        Source::Git { commit, path } => format!("git {commit} {path}"),
        Source::Path { files_sha256 } => format!("files {files_sha256}"),
    };
    format!(
        // Native form 1: direct in-process native shared library (`module.dylib` on macOS,
        // `module.so` on Linux), keyed by host arch+OS and the producing compiler identity so stale
        // `.wasm` files, cross-architecture libraries, or older blaze builds never collide (Rule 21).
        "{MODULE_HEADER}\nhost {}-{}\nname {}\nversion {}\n{source}\ndeps {}\nfeatures {}\ntoolchain {}\ncompiler {}\nprofile debug-assertions std-release ub-checks-off\nbuilder native\n",
        std::env::consts::ARCH,
        std::env::consts::OS,
        id.name,
        id.version,
        id.deps,
        features.as_slice().join(","),
        // The pinned nightly: the bridge's sources and the std a module is built with.
        blaze_pins::TOOLCHAIN,
        id.compiler,
    )
}

/// The module record's key.
pub fn module_key(id: &CrateId<'_>) -> String {
    sha256_hex(identity(id).as_bytes())
}

/// One macro a module exports.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Exported {
    /// Its index in the harness's list, which the shim runs.
    pub index: u32,
    pub kind: ProcKind,
    pub name: String,
    /// A derive's helper attributes.
    pub helpers: Vec<String>,
}

/// A module's identity, exports and digest. [`ModuleRecord::module_bytes`] reads and
/// verifies the native library on demand.
#[derive(Debug)]
pub struct ModuleRecord {
    pub key: String,
    pub name: String,
    pub version: String,
    /// The digest of the native library. [`ModuleRecord::module_bytes`]
    /// checks the bytes against it when it reads them.
    pub wasm_sha256: String,
    pub macros: Vec<Exported>,
    /// The name of the global holding the address of the harness's list.
    pub decls: String,
    /// The record's folder in the module store, `<store>/proc-macro/modules/<key>`.
    pub dir: PathBuf,
    /// The store's folder of compiled code, `<store>/`[`COMPILED_DIR`]: where the runtime keeps
    /// the module's machine code, keyed by what it is made from (host.rs `Runtime::code_key`),
    /// not by this record's key.
    pub compiled: PathBuf,
}

/// Name of the safety classification marker file written alongside `module.dylib` / `module.so`.
pub const SAFETY_MARKER_FILE: &str = "safety";

/// Execution tier selected upfront for a compiled native proc-macro module from its published
/// `<module_dir>/safety` marker (Rules 3, 9, 74).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ProcMacroExecTier {
    /// Verified zero-`unsafe` closure (`verified-safe <64-hex>`): executes directly in-process via
    /// `dlopen` + `dlsym` (~2 ns call overhead) with traced `host_comptime_frame` + `Sandbox`.
    InProcVerifiedSafe,
    /// Lean-4 SFI-verified in-process executor (`sfi-verified <64-hex>`): reserved slot for
    /// SFI-sandboxed in-process execution.
    InProcSfiVerified,
    /// Any proc macro containing `unsafe` (`mem-unsafe-only` / `native-ffi`) or lacking an
    /// explicit verified-safe proof: executes inside a pooled per-module OS-confined worker
    /// child process over an FD-4 `socketpair` (macOS Seatbelt SBPL / Linux Landlock + seccomp).
    ConfinedWorker,
}

fn is_valid_proof_marker(trimmed: &str, prefix: &str) -> bool {
    if trimmed == prefix {
        return true;
    }
    let Some(rest) = trimmed.strip_prefix(prefix) else {
        return false;
    };
    let Some(proof_hex) = rest.strip_prefix(' ') else {
        return false;
    };
    proof_hex.len() == 64 && proof_hex.bytes().all(|b| b.is_ascii_hexdigit())
}

/// Classifies the contents of `<module_dir>/safety` into a [`ProcMacroExecTier`].
///
/// Fails closed to [`ProcMacroExecTier::ConfinedWorker`] for any marker that is not an explicit
/// `verified-safe` or `sfi-verified` proof (Rule 9).
pub fn classify_safety_marker(text: &str) -> ProcMacroExecTier {
    let trimmed = text.trim();
    if is_valid_proof_marker(trimmed, "verified-safe") {
        ProcMacroExecTier::InProcVerifiedSafe
    } else if is_valid_proof_marker(trimmed, "sfi-verified") {
        ProcMacroExecTier::InProcSfiVerified
    } else {
        ProcMacroExecTier::ConfinedWorker
    }
}

/// A store's folder of compiled module code, under the store (host.rs, "Compiled records").
pub const COMPILED_DIR: &str = "proc-macro/compiled";

impl ModuleRecord {
    /// The macro `name` of `kind`.
    pub fn find(&self, kind: ProcKind, name: &str) -> Option<&Exported> {
        self.macros.iter().find(|it| it.kind == kind && it.name == name)
    }

    /// Reads `<dir>/safety` to determine this module's [`ProcMacroExecTier`].
    ///
    /// A missing `safety` file fails closed to [`ProcMacroExecTier::ConfinedWorker`] (Rule 9);
    /// any other I/O error is returned explicitly (Rule 3).
    pub fn exec_tier(&self) -> Result<ProcMacroExecTier, std::io::Error> {
        let path = self.dir.join(SAFETY_MARKER_FILE);
        match module_text(&path, 4096) {
            Ok(text) => Ok(classify_safety_marker(&text)),
            Err(err) if err.kind() == ErrorKind::NotFound => Ok(ProcMacroExecTier::ConfinedWorker),
            Err(err) => Err(err),
        }
    }

    /// Path to the native shared library (`module.dylib` on macOS, `module.so` on Linux) in
    /// this record's folder.
    pub fn module_path(&self) -> PathBuf {
        self.dir.join(NATIVE_MODULE_FILE)
    }

    /// Reads the native shared library bytes at [`Self::module_path`] and verifies their
    /// SHA-256 against [`Self::wasm_sha256`].
    pub fn module_bytes(&self) -> Result<Vec<u8>, ModuleError> {
        verify_includes(&self.dir)?;
        let path = self.module_path();
        let bytes = crate::include_reads::read_artifact(&path).map_err(|error| ModuleError::Io { path, error })?;
        let found = sha256_hex(&bytes);
        if found != self.wasm_sha256 {
            return Err(ModuleError::Digest { key: self.key.clone(), held: self.wasm_sha256.clone(), found });
        }
        Ok(bytes)
    }
}

/// Why a module could not be had.
#[derive(Debug)]
pub enum ModuleError {
    /// No record under the crate's key: built by nobody yet.
    Missing { name: String, version: String, key: String },
    /// A file of the record could not be read.
    Io { path: PathBuf, error: std::io::Error },
    /// The record's wasm is not the bytes its digest names.
    Digest { key: String, held: String, found: String },
    /// A line of `macros` that is not one.
    Macros { key: String, line: String, index_error: Option<core::num::ParseIntError> },
}

impl core::fmt::Display for ModuleError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ModuleError::Missing { name, version, key } => write!(
                f,
                "{name} {version}: no compiled module in the store or the cache (module key {key}); build it with scripts/src/bin/proc_macro_modules.rs (D52)"
            ),
            ModuleError::Io { path, error } => write!(f, "{}: {error}", path.display()),
            ModuleError::Digest { key, held, found } => {
                write!(f, "module {key}: its recorded digest says {held}, its {} is {found}", NATIVE_MODULE_FILE)
            }
            ModuleError::Macros { key, line, index_error: Some(error) } => {
                write!(f, "module {key}: invalid macro index in {line:?}: {error}")
            }
            ModuleError::Macros { key, line, index_error: None } => write!(f, "module {key}: `macros` has the line {line:?}, which lists no macro"),
        }
    }
}

impl core::error::Error for ModuleError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Io { error, .. } => Some(error),
            Self::Macros { index_error: Some(error), .. } => Some(error),
            Self::Macros { index_error: None, .. } | Self::Missing { .. } | Self::Digest { .. } => None,
        }
    }
}

pub(crate) fn verify_includes(dir: &Path) -> Result<(), ModuleError> {
    crate::include_reads::verify_sidecar(dir).map_err(|error| ModuleError::Io {
        path: dir.join(crate::include_reads::SIDECAR),
        error,
    })
}

fn native_dylib_filename() -> &'static str {
    if cfg!(target_os = "macos") {
        "native.dylib"
    } else if cfg!(target_os = "windows") {
        "native.dll"
    } else {
        "native.so"
    }
}

fn module_text(path: &Path, limit: u64) -> Result<String, IoError> {
    let (file, meta) = crate::include_reads::open_artifact(path)?;
    if meta.len() > limit {
        return Err(IoError::new(ErrorKind::InvalidData, "module metadata exceeds size limit"));
    }
    String::from_utf8(crate::include_reads::read_bytes(file, &meta)?)
        .map_err(|error| IoError::new(ErrorKind::InvalidData, error.utf8_error()))
}

fn module_digest(dir: &Path, key: &str, name: &str, version: &str) -> Result<String, ModuleError> {
    for file in ["dylib-sha256", "module-sha256", "wasm-sha256"] {
        let path = dir.join(file);
        match module_text(&path, 4096) {
            Ok(held) => {
                if file == "dylib-sha256" {
                    let native = dir.join(native_dylib_filename());
                    match crate::include_reads::open_artifact(&native) {
                        Ok(_) => {}
                        Err(error) if error.kind() == ErrorKind::NotFound => continue,
                        Err(error) => return Err(io_err(&native, error)),
                    }
                }
                return Ok(held.trim().to_owned());
            }
            Err(error) if error.kind() == ErrorKind::NotFound => {}
            Err(error) => return Err(io_err(&path, error)),
        }
    }
    Err(ModuleError::Missing { name: name.to_owned(), version: version.to_owned(), key: key.to_owned() })
}

/// Whether `store` holds `id`'s module, by its key: returns `(key, sha256_hex)`.
pub fn find_module(store: &Path, id: &CrateId<'_>) -> Result<(String, String), ModuleError> {
    let key = module_key(id);
    let dir = store.join("proc-macro/modules").join(&key);
    verify_includes(&dir)?;
    let held = module_digest(&dir, &key, id.name, id.version)?;
    Ok((key, held))
}

/// The record of `id` in `store`.
pub fn read_module(store: &Path, id: &CrateId<'_>) -> Result<ModuleRecord, ModuleError> {
    read_module_by_key(store, module_key(id), id.name, id.version)
}

/// The record for `key` (`name` `version`) in `store`. Used both on initial registration
/// ([`read_module`]) and when a `MacroModule` task self-compiles and publishes the module later
/// in the same command.
pub fn read_module_by_key(store: &Path, key: String, name: &str, version: &str) -> Result<ModuleRecord, ModuleError> {
    let dir = store.join("proc-macro/modules").join(&key);
    let held = module_digest(&dir, &key, name, version)?;
    verify_includes(&dir)?;
    let text = |file: &str, limit: u64| -> Result<String, ModuleError> {
        let path = dir.join(file);
        module_text(&path, limit).map_err(|error| ModuleError::Io { path, error })
    };
    let mut macros = Vec::new();
    // Bound both the serialized catalog and the number of owned names it expands into.
    let mut names_left = 65_536usize;
    for line in text("macros", 8 * 1024 * 1024)?.lines() {
        let invalid = |index_error| ModuleError::Macros { key: key.clone(), line: line.to_owned(), index_error };
        let bad = || invalid(None);
        let mut parts = line.split(' ');
        let index = parts.next().ok_or_else(bad)?.parse().map_err(|error| invalid(Some(error)))?;
        let kind = match parts.next() {
            Some("derive") => ProcKind::Derive,
            Some("attr") => ProcKind::Attr,
            Some("bang") => ProcKind::FnLike,
            Some(_) | None => return Err(bad()),
        };
        let macro_name = parts.next().filter(|it| !it.is_empty()).ok_or_else(bad)?;
        let helpers = parts.next().unwrap_or("").split(',').filter(|it| !it.is_empty());
        if parts.next().is_some() {
            return Err(bad());
        }
        names_left = names_left.checked_sub(1 + helpers.clone().count()).ok_or_else(bad)?;
        let macro_name = macro_name.to_owned();
        let helpers = helpers.map(str::to_owned).collect();
        macros.push(Exported { index, kind, name: macro_name, helpers });
    }
    let decls = text("decls", 4096)?.trim().to_owned();
    Ok(ModuleRecord { key, name: name.to_owned(), version: version.to_owned(), wasm_sha256: held, macros, decls, dir, compiled: store.join(COMPILED_DIR) })
}

#[cfg(test)]
#[path = "module_lock_tests.rs"]
mod lock_tests;

#[cfg(test)]
mod header_tests {
    #[cfg(feature = "runtime")]
    use blaze_unit_graph::scratch as graph_column;
    use std::{env, fs, process};
    #[cfg(unix)]
    use std::{ffi::OsStr, os::unix::ffi::OsStrExt as _};

    use crate::TestValue as _;
    use super::{
        CrateId, ErrorKind, FilesHasher, MODULE_HEADER, ModuleError, NATIVE_MODULE_FILE, Path,
        Source, files_digest, find_module, identity, module_key, package_files,
        package_files_digest_in, read_module, sha256_hex, stream_file_into_hasher,
    };
    #[cfg(feature = "runtime")]
    use super::{Alloc, ClosureError, Lock, deps_with_unit_features};

    #[test]
    fn proc_macro_module_identity_uses_native_form_1_and_misses_stale_wasm_store_entries() {
        let id = CrateId {
            name: "demo_derive",
            version: "0.1.0",
            source: Source::Registry { checksum: "a0" },
            deps: "deps-hash",
            features: &["default"],
            compiler: "compiler-v1",
        };
        let native_identity = identity(&id);
        assert_eq!(MODULE_HEADER, "blaze proc-macro module native 1");
        assert_eq!(native_identity.lines().next(), Some(MODULE_HEADER));
        let host_line = format!("host {}-{}", std::env::consts::ARCH, std::env::consts::OS);
        assert!(native_identity.lines().any(|l| l == host_line), "native identity must carry host arch+os");
        assert!(native_identity.lines().any(|l| l == "compiler compiler-v1"), "native identity must carry compiler identity");
        let stale_headers = [
            "blaze proc-macro module wasm64 12",
            "blaze proc-macro module wasm64 11",
            "blaze proc-macro module wasm64 10",
            "blaze proc-macro module wasm64 9",
            "blaze proc-macro module wasm64 8",
            "blaze proc-macro module wasm32 7",
            "blaze proc-macro module 7",
            "blaze proc-macro module 6",
            "blaze proc-macro module 5",
            "blaze proc-macro module 4",
        ];
        let native_key = module_key(&id);
        let stale_entries: Vec<(String, String)> = stale_headers
            .iter()
            .map(|h| {
                let text = native_identity.replacen(MODULE_HEADER, h, 1);
                let key = sha256_hex(text.as_bytes());
                assert_ne!(key, native_key, "native form 1 key must differ from stale {h}");
                (key, text)
            })
            .collect();

        let store = env::temp_dir().join(format!("blaze-pm-module-native1-test-{}", process::id()));
        let _ = fs::remove_dir_all(&store);
        let write_entry = |dir: &Path, id_text: &str, digest_file: &str, digest: &str, macros: &str| {
            fs::create_dir_all(dir).required("create module dir");
            for (name, body) in [
                ("identity", id_text),
                (digest_file, digest),
                ("macros", macros),
                ("decls", "__rustc_proc_macro_decls_blaze__\n"),
            ] {
                fs::write(dir.join(name), body).required(name);
            }
        };
        for (i, (stale_key, stale_identity)) in stale_entries.iter().enumerate() {
            write_entry(&store.join("proc-macro/modules").join(stale_key), stale_identity, "wasm-sha256", &format!("dead{i:04}\n"), "");
        }

        // Lookup by current native form 1 misses stale wasm64/wasm32/form 4..12 directories cleanly.
        assert!(matches!(find_module(&store, &id), Err(ModuleError::Missing { ref key, .. }) if key == &native_key));
        assert!(matches!(read_module(&store, &id), Err(ModuleError::Missing { ref key, .. }) if key == &native_key));

        // Publishing native form 1 alongside stale entries resolves uniquely to native form 1.
        let native_dir = store.join("proc-macro/modules").join(&native_key);
        write_entry(&native_dir, &native_identity, "module-sha256", "cafebabe\n", "0 derive Demo\n");

        let (found_key, digest) = find_module(&store, &id).required("find native v1 module");
        assert_eq!(found_key, native_key);
        assert_eq!(digest, "cafebabe");
        let rec = read_module(&store, &id).required("read native v1 module");
        assert_eq!(rec.key, native_key);
        assert_eq!(rec.wasm_sha256, "cafebabe");
        assert_eq!(rec.module_path(), native_dir.join(NATIVE_MODULE_FILE));
        assert_eq!(rec.macros.len(), 1);
        assert_eq!(rec.macros[0].name, "Demo");

        let _ = fs::remove_dir_all(&store);
    }

    /// Regression for indexable-inc/blaze#3075 (Rule 21): changing the producing compiler identity
    /// moves the proc-macro module key so upgrading `blaze` never reuses an older `blaze`'s
    /// compiled `module.dylib`/`module.so` (or baked-in unbuilt-function stubs).
    #[test]
    fn proc_macro_module_key_changes_with_compiler_identity() {
        let base = CrateId {
            name: "variadics_please",
            version: "1.1.0",
            source: Source::Registry { checksum: "a0" },
            deps: "deps-hash",
            features: &["default"],
            compiler: "blaze-compiler-old-0001",
        };
        let upgraded = CrateId { compiler: "blaze-compiler-new-0002", ..base.clone() };
        let old_identity = identity(&base);
        let new_identity = identity(&upgraded);
        let old_key = module_key(&base);
        let new_key = module_key(&upgraded);
        assert_ne!(old_identity, new_identity, "identity text must include compiler identity");
        assert_ne!(old_key, new_key, "module_key must change when compiler identity changes (Rule 21)");
        assert_eq!(module_key(&base), old_key, "identical compiler identity must be deterministic");

        // Publish under the old compiler; lookup under the upgraded compiler must miss cleanly.
        let store = env::temp_dir().join(format!("blaze-pm-module-compiler-id-test-{}", process::id()));
        let _ = fs::remove_dir_all(&store);
        let old_dir = store.join("proc-macro/modules").join(&old_key);
        fs::create_dir_all(&old_dir).required("create old module dir");
        for (name, body) in [
            ("identity", old_identity.as_str()),
            ("module-sha256", "deadbeef\n"),
            ("macros", "0 bang all_tuples\n"),
            ("decls", "__rustc_proc_macro_decls_blaze__\n"),
        ] {
            fs::write(old_dir.join(name), body).required(name);
        }

        assert!(find_module(&store, &base).is_ok(), "old compiler hits its own cached module");
        assert!(
            matches!(find_module(&store, &upgraded), Err(ModuleError::Missing { ref key, .. }) if key == &new_key),
            "upgraded compiler must NOT reuse older compiler's module record",
        );
        assert!(
            matches!(read_module(&store, &upgraded), Err(ModuleError::Missing { ref key, .. }) if key == &new_key),
            "read_module under upgraded compiler must miss older compiler's module record",
        );

        let _ = fs::remove_dir_all(&store);
    }

    #[cfg(feature = "runtime")]
    fn demo_graph<'a>(alloc: Alloc<'a>) -> (Lock<'a>, blaze_unit_graph::UnitGraph<'a>) {
        use blaze_manifest::lock::LockId;
        use blaze_unit_graph::{Resolver, Text, Unit, UnitDep, UnitGraph, UnitId, UnitKind};

        let lock_text = "version = 4\n\n\
            [[package]]\nname = \"demo_pm\"\nversion = \"0.1.0\"\ndependencies = [\"dep_helper\"]\n\n\
            [[package]]\nname = \"dep_helper\"\nversion = \"0.1.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"1111111111111111111111111111111111111111111111111111111111111111\"\n";
        let lock = Lock::read(lock_text.as_bytes(), alloc).required("lock");

        let graph = {
            let mut pm_deps = graph_column(alloc);
            pm_deps.push(UnitDep { name: Text::from_str_in("dep_helper", alloc), unit: UnitId(1) });
            let mut units = graph_column(alloc);
            units.push(Unit {
                package: LockId(0),
                name: Text::from_str_in("demo_pm", alloc),
                version: Text::from_str_in("0.1.0", alloc),
                kind: UnitKind::ProcMacro,
                for_host: true,
                feature_side: blaze_unit_graph::HostFeatureSide::Host,
                edition: edition::PackageEdition::of_manifest("2021").required("2021"),
                crate_name: Text::from_str_in("demo_pm", alloc),
                root: Text::from_str_in("src/lib.rs", alloc),
                features: graph_column(alloc),
                cfg: graph_column(alloc),
                deps: pm_deps,
                build_script: None,
                links: None,
            });
            units.push(Unit {
                package: LockId(1),
                name: Text::from_str_in("dep_helper", alloc),
                version: Text::from_str_in("0.1.0", alloc),
                kind: UnitKind::Lib,
                for_host: true,
                feature_side: blaze_unit_graph::HostFeatureSide::Host,
                edition: edition::PackageEdition::of_manifest("2021").required("2021"),
                crate_name: Text::from_str_in("dep_helper", alloc),
                root: Text::from_str_in("src/lib.rs", alloc),
                features: graph_column(alloc),
                cfg: graph_column(alloc),
                deps: graph_column(alloc),
                build_script: None,
                links: None,
            });
            UnitGraph { units, resolver: Resolver::V2, meta: graph_column(alloc), left_out: graph_column(alloc) }
        };

        (lock, graph)
    }

    #[cfg(feature = "runtime")]
    #[test]
    fn deps_with_unit_features_invalidates_when_dep_feature_changes() {
        use blaze_manifest::lock::LockId;
        let alloc = blaze_own::testing::heap().alloc();
        let (lock, mut graph) = demo_graph(alloc);
        let d_off = deps_with_unit_features("same-lock-closure", &lock, &graph, LockId(0), &[] as &[&str], |_| None::<&str>, alloc).required("d_off");
        graph.units[1].features.push(blaze_unit_graph::Text::from_str_in("extra_feat", alloc));
        let d_on = deps_with_unit_features("same-lock-closure", &lock, &graph, LockId(0), &[] as &[&str], |_| None::<&str>, alloc).required("d_on");
        assert_ne!(d_on.as_str(), d_off.as_str(), "proc-macro deps digest must change when a dep feature toggles");
        graph.units[1].cfg.push(blaze_unit_graph::CfgAtom::flag("debug_assertions", alloc));
        let changed = deps_with_unit_features("same-lock-closure", &lock, &graph, LockId(0), &[] as &[&str], |_| None::<&str>, alloc).required("cfg");
        assert_ne!(changed.as_str(), d_on.as_str());
        graph.units[0].deps[0].unit = blaze_unit_graph::UnitId(u32::MAX);
        assert!(deps_with_unit_features("same-lock-closure", &lock, &graph, LockId(0), &[] as &[&str], |_| None::<&str>, alloc).is_err());
    }

    #[cfg(feature = "runtime")]
    #[test]
    fn effective_editions_invalidate_deps_and_module_key_for_exact_and_superset_roots() {
        use blaze_manifest::lock::LockId;
        use blaze_unit_graph::{Text, UnitGraph};
        let alloc = blaze_own::testing::heap().alloc();
        let (lock, mut graph) = demo_graph(alloc);
        let keys = |graph: &UnitGraph<'_>| {
            let deps = deps_with_unit_features(
                "same-lock-closure", &lock, graph, LockId(0), &[] as &[&str], |_| None::<&str>, alloc,
            ).required("demo host closure");
            let key = module_key(&CrateId {
                name: "demo_pm",
                version: "0.1.0",
                source: Source::Path { files_sha256: "unchanged" },
                deps: deps.as_str(),
                features: &[],
                compiler: "same-compiler",
            });
            (deps, key)
        };
        for superset in [false, true] {
            if superset {
                graph.units[0].features.push(Text::from_str_in("unified", alloc));
            }
            let (deps, key) = keys(&graph);
            for index in [0, 1] {
                let old = graph.units[index].edition;
                graph.units[index].edition = edition::PackageEdition::of_manifest("2024").required("2024");
                let (changed_deps, changed_key) = keys(&graph);
                assert_ne!(deps.as_str(), changed_deps.as_str(), "unit {index}, superset {superset}");
                assert_ne!(key, changed_key, "unit {index}, superset {superset}");
                graph.units[index].edition = old;
            }
        }
    }

    #[cfg(feature = "runtime")]
    #[test]
    fn deps_with_unit_features_distinguishes_same_name_version_different_source_feature_swap() {
        use blaze_manifest::lock::LockId;
        use blaze_unit_graph::{Resolver, Text, Unit, UnitDep, UnitGraph, UnitId, UnitKind};
        let alloc = blaze_own::testing::heap().alloc();

        // Two dependencies with the EXACT same name ("dup") and version ("0.1.0"), from two
        // different sources (registry checksum vs git commit). Swapping feature sets A and B
        // between them must produce a distinct digest even with identical `lock_deps`.
        let lock_text = "version = 4\n\n\
            [[package]]\nname = \"demo_pm\"\nversion = \"0.1.0\"\ndependencies = [\n \"dup 0.1.0 (registry+https://github.com/rust-lang/crates.io-index)\",\n \"dup 0.1.0 (git+https://example.com/dup.git#aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)\",\n]\n\n\
            [[package]]\nname = \"dup\"\nversion = \"0.1.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"1111111111111111111111111111111111111111111111111111111111111111\"\n\n\
            [[package]]\nname = \"dup\"\nversion = \"0.1.0\"\nsource = \"git+https://example.com/dup.git#aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\"\n";
        let lock = Lock::read(lock_text.as_bytes(), alloc).required("lock");

        let mk_unit_graph = |feats_reg: &[&str], feats_git: &[&str]| {
            let mut pm_deps = graph_column(alloc);
            pm_deps.push(UnitDep { name: Text::from_str_in("dup_reg", alloc), unit: UnitId(1) });
            pm_deps.push(UnitDep { name: Text::from_str_in("dup_git", alloc), unit: UnitId(2) });
            let mk_feats = |fs: &[&str]| {
                let mut v = graph_column(alloc);
                for f in fs {
                    v.push(Text::from_str_in(f, alloc));
                }
                v
            };
            let mut units = graph_column(alloc);
            units.push(Unit {
                package: LockId(0),
                name: Text::from_str_in("demo_pm", alloc),
                version: Text::from_str_in("0.1.0", alloc),
                kind: UnitKind::ProcMacro,
                for_host: true,
                feature_side: blaze_unit_graph::HostFeatureSide::Host,
                edition: edition::PackageEdition::of_manifest("2021").required("2021"),
                crate_name: Text::from_str_in("demo_pm", alloc),
                root: Text::from_str_in("src/lib.rs", alloc),
                features: graph_column(alloc),
                cfg: graph_column(alloc),
                deps: pm_deps,
                build_script: None,
                links: None,
            });
            units.push(Unit {
                package: LockId(1),
                name: Text::from_str_in("dup", alloc),
                version: Text::from_str_in("0.1.0", alloc),
                kind: UnitKind::Lib,
                for_host: true,
                feature_side: blaze_unit_graph::HostFeatureSide::Host,
                edition: edition::PackageEdition::of_manifest("2021").required("2021"),
                crate_name: Text::from_str_in("dup", alloc),
                root: Text::from_str_in("src/lib.rs", alloc),
                features: mk_feats(feats_reg),
                cfg: graph_column(alloc),
                deps: graph_column(alloc),
                build_script: None,
                links: None,
            });
            units.push(Unit {
                package: LockId(2),
                name: Text::from_str_in("dup", alloc),
                version: Text::from_str_in("0.1.0", alloc),
                kind: UnitKind::Lib,
                for_host: true,
                feature_side: blaze_unit_graph::HostFeatureSide::Host,
                edition: edition::PackageEdition::of_manifest("2021").required("2021"),
                crate_name: Text::from_str_in("dup", alloc),
                root: Text::from_str_in("src/lib.rs", alloc),
                features: mk_feats(feats_git),
                cfg: graph_column(alloc),
                deps: graph_column(alloc),
                build_script: None,
                links: None,
            });
            UnitGraph { units, resolver: Resolver::V2, meta: graph_column(alloc), left_out: graph_column(alloc) }
        };

        let ug_ab = mk_unit_graph(&["feat_a"], &["feat_b"]);
        let ug_ba = mk_unit_graph(&["feat_b"], &["feat_a"]);
        let d_ab = deps_with_unit_features("same-lock-closure", &lock, &ug_ab, LockId(0), &[] as &[&str], |_| None::<&str>, alloc).required("d_ab");
        let d_ba = deps_with_unit_features("same-lock-closure", &lock, &ug_ba, LockId(0), &[] as &[&str], |_| None::<&str>, alloc).required("d_ba");
        assert_ne!(
            d_ab.as_str(),
            d_ba.as_str(),
            "swapping features A and B between two same-name/version packages from different sources must change the digest"
        );
    }

    #[cfg(feature = "runtime")]
    #[test]
    fn deps_with_unit_features_rejects_mismatched_root_traverses_dep_build_scripts_and_refuses_unpinned_paths() {
        use blaze_manifest::lock::LockId;
        use blaze_unit_graph::{Resolver, Text, Unit, UnitDep, UnitGraph, UnitId, UnitKind};
        let alloc = blaze_own::testing::heap().alloc();

        // Packages:
        //   0: demo_pm (proc-macro)
        //   1: dep_lib (registry lib with a build.rs)
        //   2: bs_helper (path build-dependency of dep_lib's build.rs)
        let lock_text = "version = 4\n\n\
            [[package]]\nname = \"demo_pm\"\nversion = \"0.1.0\"\ndependencies = [\"dep_lib\"]\n\n\
            [[package]]\nname = \"dep_lib\"\nversion = \"0.1.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"1111111111111111111111111111111111111111111111111111111111111111\"\ndependencies = [\"bs_helper\"]\n\n\
            [[package]]\nname = \"bs_helper\"\nversion = \"0.1.0\"\n";
        let lock = Lock::read(lock_text.as_bytes(), alloc).required("lock");

        let mk_unit = |pkg: u32, name: &str, kind: UnitKind<'static>, feats: &[&str], deps: &[(&str, u32)], bs: Option<u32>| {
            let mut d = graph_column(alloc);
            for &(dn, du) in deps {
                d.push(UnitDep { name: Text::from_str_in(dn, alloc), unit: UnitId(du) });
            }
            let mut f = graph_column(alloc);
            for &feat in feats {
                f.push(Text::from_str_in(feat, alloc));
            }
            let root = if kind == UnitKind::BuildScript { "build.rs" } else { "src/lib.rs" };
            Unit {
                package: LockId(pkg),
                name: Text::from_str_in(name, alloc),
                version: Text::from_str_in("0.1.0", alloc),
                kind,
                for_host: true,
                feature_side: blaze_unit_graph::HostFeatureSide::Host,
                edition: edition::PackageEdition::of_manifest("2021").required("2021"),
                crate_name: Text::from_str_in(name, alloc),
                root: Text::from_str_in(root, alloc),
                features: f,
                cfg: graph_column(alloc),
                deps: d,
                build_script: bs.map(UnitId),
                links: None,
            }
        };

        // unit_graph:
        //   0: demo_pm (ProcMacro, features=["feat_a"]) -> [1 (dep_lib)]
        //   1: dep_lib (Lib, build_script=Some(2))
        //   2: dep_lib (BuildScript) -> [3 (bs_helper)]
        //   3: bs_helper (Lib, path)
        let mut units = graph_column(alloc);
        units.push(mk_unit(0, "demo_pm", UnitKind::ProcMacro, &["feat_a"], &[("dep_lib", 1)], None));
        units.push(mk_unit(1, "dep_lib", UnitKind::Lib, &[], &[], Some(2)));
        units.push(mk_unit(1, "dep_lib", UnitKind::BuildScript, &[], &[("bs_helper", 3)], None));
        units.push(mk_unit(2, "bs_helper", UnitKind::Lib, &[], &[], None));
        let mut ug = UnitGraph { units, resolver: Resolver::V2, meta: graph_column(alloc), left_out: graph_column(alloc) };

        // 1. Mismatched feature set (asking for ["feat_b"] when unit_graph only has ["feat_a"])
        //    must return `Err(ClosureError::ProcMacroRootMissing)` instead of folding another variant.
        let err_mismatch = deps_with_unit_features("base", &lock, &ug, LockId(0), &["feat_b"], |_| Some("helper-v1"), alloc)
            .expect_err("mismatched proc-macro features must be rejected");
        assert_eq!(
            err_mismatch,
            ClosureError::ProcMacroRootMissing { name: "demo_pm".to_owned(), version: "0.1.0".to_owned() }
        );

        // 2. Reachable dep's `build_script` path build-dep MUST enter and invalidate the key.
        let d_v1 = deps_with_unit_features("base", &lock, &ug, LockId(0), &["feat_a"], |id| (id == LockId(2)).then_some("helper-v1"), alloc)
            .required("d_v1");
        let d_v2 = deps_with_unit_features("base", &lock, &ug, LockId(0), &["feat_a"], |id| (id == LockId(2)).then_some("helper-v2"), alloc)
            .required("d_v2");
        assert_ne!(
            d_v1.as_str(),
            d_v2.as_str(),
            "editing a dependency build-script's path helper must move the proc-macro key"
        );
        let original = ug.units[2].edition;
        ug.units[2].edition = edition::PackageEdition::of_manifest("2024").required("2024");
        let script_changed = deps_with_unit_features(
            "base", &lock, &ug, LockId(0), &["feat_a"], |id| (id == LockId(2)).then_some("helper-v1"), alloc,
        ).required("changed build-script edition");
        assert_ne!(d_v1.as_str(), script_changed.as_str(), "linked build-script edition must enter the digest");
        ug.units[2].edition = original;
        for owner in [0, 1] {
            let original = ug.units[owner].build_script;
            ug.units[owner].build_script = Some(UnitId(4));
            let missing = deps_with_unit_features("base", &lock, &ug, LockId(0), &["feat_a"], |_| Some("helper-v1"), alloc)
                .expect_err("dangling build-script link must be rejected");
            assert_eq!(missing, err_mismatch);
            ug.units[owner].build_script = original;
        }

        // 3. Unpinned/missing digest for a reachable path dependency must return `Err(ClosureError::Unpinned)`
        //    instead of silently succeeding with `"path:unpinned"`.
        let err_unpinned = deps_with_unit_features("base", &lock, &ug, LockId(0), &["feat_a"], |_| None::<&str>, alloc)
            .expect_err("missing digest for reachable path dep must be refused");
        assert_eq!(
            err_unpinned,
            ClosureError::Unpinned { name: "bs_helper".to_owned(), version: "0.1.0".to_owned() }
        );

        // 4. Unified superset feature on ProcMacro root succeeds and invalidates the key (rule 21),
        //    while missing requested features and ambiguous supersets still return `ProcMacroRootMissing`.
        let mut ug_sup_units = graph_column(alloc);
        ug_sup_units.push(mk_unit(0, "demo_pm", UnitKind::ProcMacro, &["feat_a", "extra_unified"], &[("dep_lib", 1)], None));
        ug_sup_units.push(mk_unit(1, "dep_lib", UnitKind::Lib, &[], &[], Some(2)));
        ug_sup_units.push(mk_unit(1, "dep_lib", UnitKind::BuildScript, &[], &[("bs_helper", 3)], None));
        ug_sup_units.push(mk_unit(2, "bs_helper", UnitKind::Lib, &[], &[], None));
        let ug_sup = UnitGraph { units: ug_sup_units, resolver: Resolver::V2, meta: graph_column(alloc), left_out: graph_column(alloc) };

        let d_sup = deps_with_unit_features("base", &lock, &ug_sup, LockId(0), &["feat_a"], |id| (id == LockId(2)).then_some("helper-v1"), alloc)
            .required("unique feature superset must succeed");
        assert_ne!(
            d_sup.as_str(),
            d_v1.as_str(),
            "unified extra root feature on ProcMacro must invalidate the module key (rule 21)"
        );

        let err_sup_missing = deps_with_unit_features("base", &lock, &ug_sup, LockId(0), &["feat_a", "missing"], |id| (id == LockId(2)).then_some("helper-v1"), alloc)
            .expect_err("missing requested feature must still fail closed");
        assert_eq!(
            err_sup_missing,
            ClosureError::ProcMacroRootMissing { name: "demo_pm".to_owned(), version: "0.1.0".to_owned() }
        );

        let mut ug_ambig_units = graph_column(alloc);
        ug_ambig_units.push(mk_unit(0, "demo_pm", UnitKind::ProcMacro, &["feat_a", "extra_x"], &[], None));
        ug_ambig_units.push(mk_unit(0, "demo_pm", UnitKind::ProcMacro, &["feat_a", "extra_y"], &[], None));
        let ug_ambig = UnitGraph { units: ug_ambig_units, resolver: Resolver::V2, meta: graph_column(alloc), left_out: graph_column(alloc) };
        let err_ambig = deps_with_unit_features("base", &lock, &ug_ambig, LockId(0), &["feat_a"], |_| None::<&str>, alloc)
            .expect_err("ambiguous superset units must fail closed");
        assert_eq!(
            err_ambig,
            ClosureError::ProcMacroRootMissing { name: "demo_pm".to_owned(), version: "0.1.0".to_owned() }
        );
    }

    #[test]
    fn streaming_files_digest_and_package_files_digest_match_exact_wire_format() {
        let alloc = blaze_own::testing::heap().alloc();
        let dir = env::temp_dir().join(format!("blaze-module-streaming-digest-test-{}", process::id()));
        let _ = fs::remove_dir_all(&dir);
        for sub in ["src/nested", "target/ignored"] {
            fs::create_dir_all(dir.join(sub)).required("mkdir");
        }
        for (rel, body) in [
            ("Cargo.toml", &b"[package]\nname = \"demo\"\n"[..]),
            ("src/lib.rs", &b"pub fn a() -> u32 { 1 }\n"[..]),
            ("src/nested/mod.rs", &b"pub const X: &[u8] = b\"\x00\xff\";\n"[..]),
            ("target/ignored/out.bin", &b"must be excluded"[..]),
        ] {
            fs::write(dir.join(rel), body).required("write");
        }

        // Reference oracle using explicit `path || 0u8 || len_le64 || bytes` concatenation.
        let mut expected_entries = [
            ("Cargo.toml", &b"[package]\nname = \"demo\"\n"[..]),
            ("src/lib.rs", &b"pub fn a() -> u32 { 1 }\n"[..]),
            ("src/nested/mod.rs", &b"pub const X: &[u8] = b\"\x00\xff\";\n"[..]),
        ];
        expected_entries.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
        let wire = with alloc = alloc {
            let mut wire = crate::guarded::Scratch::new();
            for (path, bytes) in &expected_entries {
                wire.extend_from_slice(path.as_bytes());
                wire.push(0);
                wire.extend_from_slice(&u64::try_from(bytes.len()).required("fixture byte count").to_le_bytes());
                wire.extend_from_slice(bytes);
            }
            wire
        };
        let oracle = sha256_hex(wire.as_slice());

        // `files_digest` (unsorted input) must match oracle bit-for-bit.
        let mut unsorted = [
            ("src/nested/mod.rs".to_owned(), b"pub const X: &[u8] = b\"\x00\xff\";\n".to_vec()),
            ("src/lib.rs".to_owned(), b"pub fn a() -> u32 { 1 }\n".to_vec()),
            ("Cargo.toml".to_owned(), b"[package]\nname = \"demo\"\n".to_vec()),
        ];
        assert_eq!(files_digest(&mut unsorted), oracle);

        // `package_files` + `files_digest` must match oracle.
        let mut collected = with alloc = alloc { package_files(&dir).required("package_files") };
        assert_eq!(files_digest(collected.as_mut_slice()), oracle);

        // `FilesHasher::finish_hex_in` and `package_files_digest_in` must match oracle as well.
        let mut hasher = FilesHasher::new();
        for (path, bytes) in &expected_entries {
            hasher.update_file(path, bytes);
        }
        assert_eq!(hasher.finish_hex_in(alloc).as_str(), oracle);
        assert_eq!(package_files_digest_in(&dir, alloc).required("package_files_digest_in").as_str(), oracle);

        let _ = fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn package_files_digest_in_orders_colliding_non_utf8_paths_canonically() {
        let alloc = blaze_own::testing::heap().alloc();
        let dir = env::temp_dir().join(format!("blaze-module-non-utf8-order-test-{}", process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).required("mkdir");
        // Both filenames collapse to `bad_\u{FFFD}.rs` under `to_string_lossy()`, so raw byte
        // ordering (`0xfe < 0xff`) must distinguish and order them deterministically.
        for (raw, body) in [(&b"bad_\xff.rs"[..], &b"ff-bytes"[..]), (&b"bad_\xfe.rs"[..], &b"fe-bytes"[..])] {
            fs::write(dir.join(OsStr::from_bytes(raw)), body).required("write non-utf8");
        }

        let wire = with alloc = alloc {
            let mut wire = crate::guarded::Scratch::new();
            for (rel, bytes) in [(&b"bad_\xfe.rs"[..], &b"fe-bytes"[..]), (&b"bad_\xff.rs"[..], &b"ff-bytes"[..])] {
                wire.extend_from_slice(rel);
                wire.push(0);
                wire.extend_from_slice(&u64::try_from(bytes.len()).required("fixture byte count").to_le_bytes());
                wire.extend_from_slice(bytes);
            }
            wire
        };
        let oracle = sha256_hex(wire.as_slice());
        assert_eq!(
            package_files_digest_in(&dir, alloc).required("digest").as_str(),
            oracle,
            "package_files_digest_in must sort and hash colliding non-UTF-8 names by raw relative bytes"
        );
        let files = with alloc = alloc { package_files(&dir) };
        assert!(files.is_err(), "package_files must refuse non-UTF-8 paths instead of lossy replacement");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn chunked_file_streaming_matches_update_file_bytes_and_detects_size_mismatch() {
        let alloc = blaze_own::testing::heap().alloc();
        let payload = with alloc = alloc {
            let mut payload = crate::guarded::Scratch::with_capacity(200_000);
            payload.extend_from_iter((0..200_000usize).map(|i| i.wrapping_mul(31).to_le_bytes()[0]));
            payload
        };
        let payload_len = u64::try_from(payload.len()).required("fixture byte count");
        let mut expected = FilesHasher::new();
        expected.update_file_bytes(b"assets/large.bin", payload.as_slice());

        let mut streamed = FilesHasher::new();
        let mut small_chunk = [0u8; 4096];
        let mut cursor = payload.as_slice();
        stream_file_into_hasher(&mut streamed, b"assets/large.bin", &mut cursor, payload_len, &mut small_chunk)
            .required("chunked streaming must succeed when observed length matches expected_len");
        assert_eq!(streamed.finish(), expected.finish(), "chunked streaming digest must match update_file_bytes bit-for-bit");

        // Negative control 1: file grew beyond declared metadata length.
        let mut grew = FilesHasher::new();
        let mut cur_grew = payload.as_slice();
        let err_grew = stream_file_into_hasher(&mut grew, b"assets/large.bin", &mut cur_grew, payload_len - 1, &mut small_chunk)
            .expect_err("file growth beyond expected_len must fail");
        assert_eq!(err_grew.kind(), ErrorKind::InvalidData);

        // Negative control 2: file shrank below declared metadata length.
        let mut shrank = FilesHasher::new();
        let mut cur_shrank = payload.as_slice();
        let err_shrank = stream_file_into_hasher(&mut shrank, b"assets/large.bin", &mut cur_shrank, payload_len + 1, &mut small_chunk)
            .expect_err("file shrink below expected_len must fail");
        assert_eq!(err_shrank.kind(), ErrorKind::UnexpectedEof);
    }
}
