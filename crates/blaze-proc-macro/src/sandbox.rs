//! The macro's view of the world: WASI preview 1 answered with no ambient authority.
//!
//! - The clock reads 0 and randomness is zeros: an expansion is a function of its inputs.
//! - There are no arguments, no environment list and no network. A variable is read one at a
//!   time through the shim's `getenv`, from the calling crate's variables the caller gave
//!   ([`PackageEnv`]: set, unset, or unknown), and each answered read is recorded; a read of an
//!   unknown one stops the run, naming it ([`EnvRefused`], package_env.rs).
//! - Files are served at the package's mount row, [`Files::seen`] (decision D96): a fetched
//!   package's own files at [`PACKAGE`], nothing above it; a workspace member's workspace at
//!   `/workspace`, the member at its dir in it (no machine path reaches a key or an output).
//!   `CARGO_MANIFEST_DIR` and `CARGO_MANIFEST_PATH` are derived from that row and nothing else
//!   (`seen_env`), and the macro runs in it. Each path opened or looked at is recorded by its
//!   path from the served tree's root with the digest of what was found. A path that leaves the
//!   tree (by `..` or a link) stops the run with [`ProcLimit::Paths`], naming the path.
//! - Standard output and error are dropped.

#![blaze::host_glue]

#[cfg(unix)]
use std::os::unix::ffi::OsStrExt;
use std::{
    ffi::{OsStr, OsString},
    fs,
    io::{Error, ErrorKind},
    path::{Component, Path, PathBuf},
    sync::Arc,
};

use blaze_expand::{
    ProcLimit,
    seen::{MemberDirError, RepoDirError, SeenRoot},
};
use blaze_ids::ContentId;
use crate::vfs::{self, filestat, Answer, Dirent, Errno, Fdstat, Filestat, Filetype, Open, ROOT_FD, Stop, System};

use crate::package_env::{EnvAnswer, EnvRefused, PackageEnv};

// Live package reads use the same ceilings as fetched packages.
pub(crate) const MAX_DIRECTORY_ENTRIES: u32 = blaze_fetch::unpack::Limits::REAL.pack.most_files;
pub(crate) const MAX_INPUT_BYTES: u64 = blaze_fetch::unpack::Limits::REAL.most_inflated;

pub(crate) fn read_input(file: fs::File, meta: &fs::Metadata) -> std::io::Result<Vec<u8>> {
    if meta.len() > MAX_INPUT_BYTES {
        return Err(Error::new(ErrorKind::InvalidData, format!("sandbox input exceeds {MAX_INPUT_BYTES} bytes")));
    }
    crate::include_reads::read_bytes(file, meta)
}

/// What a script or proc macro sees as its package's root (decisions D96, D230): a registry
/// dependency's package is the tree, served at `/package`; a git dependency's repository is the
/// tree, served at `/repo`, the package at its dir in it; a member's workspace is the tree, served
/// at `/workspace`, the member at its dir in it. Read only through [`ScriptRoot::seen`], so the
/// mount points keep one home (`blaze_expand::seen`, rule 30).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScriptRoot {
    at: RootAt,
}

/// Where [`ScriptRoot`]'s tree is: each dir checked by `SeenRoot::git` or `SeenRoot::member`.
#[derive(Clone, Debug, PartialEq, Eq)]
enum RootAt {
    Package,
    Git(Arc<str>),
    Member(Arc<str>),
}

impl blaze_own::Share for ScriptRoot {}

impl ScriptRoot {
    /// A registry or toolchain dependency's script: it sees `/package`.
    pub const fn package() -> ScriptRoot {
        ScriptRoot { at: RootAt::Package }
    }

    /// A git dependency's script, its package at `dir` in its repository (`""`: at its root):
    /// it sees `/repo/<dir>` with the repository at `/repo` (D230); a `dir` that is not a
    /// plain path under it is refused by name.
    pub fn git(dir: &str) -> Result<ScriptRoot, RepoDirError<'_>> {
        SeenRoot::git(dir)?;
        Ok(ScriptRoot { at: RootAt::Git(Arc::from(dir)) })
    }

    /// A workspace member's script at `dir` under the workspace (`""`: its root package); a
    /// `dir` that is not a plain path under it is refused by name.
    pub fn member(dir: &str) -> Result<ScriptRoot, MemberDirError<'_>> {
        SeenRoot::member(dir)?;
        Ok(ScriptRoot { at: RootAt::Member(Arc::from(dir)) })
    }

    pub fn seen(&self) -> SeenRoot<'_> {
        match &self.at {
            RootAt::Package => SeenRoot::Package,
            RootAt::Git(dir) => SeenRoot::Git { dir },
            RootAt::Member(dir) => SeenRoot::Member { dir },
        }
    }
}

/// Preserve the platform encoding in digests and listings, including non-UTF-8
/// Unix names. The Stage-0 Unix build uses the older OS string extensions.
pub(crate) fn os_bytes(name: &OsStr) -> &[u8] {
    #[cfg(unix)]
    { name.as_bytes() }
    #[cfg(not(unix))]
    { name.as_encoded_bytes() }
}

pub(crate) fn into_os_bytes(name: OsString) -> Vec<u8> {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStringExt as _;
        name.into_vec()
    }
    #[cfg(not(unix))]
    { name.into_encoded_bytes() }
}

/// Converts raw path component bytes into an `OsString` (lossless on Unix, UTF-8 on non-Unix).
fn bytes_to_os_string(bytes: &[u8]) -> OsString {
    #[cfg(unix)]
    {
        OsStr::from_bytes(bytes).to_os_string()
    }
    #[cfg(not(unix))]
    {
        OsString::from(String::from_utf8_lossy(bytes).into_owned())
    }
}

/// WASI preview 1 `RIGHTS_PATH_OPEN` (bit 13).
const RIGHT_PATH_OPEN: u64 = 1 << 13;
/// WASI preview 1 `RIGHTS_PATH_FILESTAT_GET` (bit 18).
const RIGHT_PATH_FILESTAT_GET: u64 = 1 << 18;

/// The virtual folder a fetched package's files are served at, and its `CARGO_MANIFEST_DIR`
/// (a member's is `/workspace/<dir>`: [`Files::seen`]).
pub const PACKAGE: &str = "/package";

pub mod seen_env;
pub use seen_env::SeenMismatch;

/// File bytes in a [`Files::Listed`] sandbox tree: zero-copy static slice for raw files,
/// owned bytes when decompressed from a `BLZFPK05` pack, or an unpopulated git submodule.
#[derive(Debug, PartialEq, Eq)]
pub enum ListedBytes {
    Static(&'static [u8]),
    Owned(blaze_own::Vec<u8, blaze_own::SharedAlloc<'static>>),
    /// An unpopulated git submodule (`0o160000`) pinned at this 20-byte commit SHA-1.
    Submodule([u8; 20]),
}

impl ListedBytes {
    pub fn as_slice(&self) -> &[u8] {
        match self {
            ListedBytes::Static(s) => s,
            ListedBytes::Owned(s) => s.as_slice(),
            ListedBytes::Submodule(_) => &[],
        }
    }
}

impl core::ops::Deref for ListedBytes {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        self.as_slice()
    }
}

impl AsRef<[u8]> for ListedBytes {
    fn as_ref(&self) -> &[u8] {
        self.as_slice()
    }
}

impl From<&'static [u8]> for ListedBytes {
    fn from(s: &'static [u8]) -> Self {
        ListedBytes::Static(s)
    }
}

impl From<blaze_own::Vec<u8, blaze_own::SharedAlloc<'static>>> for ListedBytes {
    fn from(s: blaze_own::Vec<u8, blaze_own::SharedAlloc<'static>>) -> Self {
        ListedBytes::Owned(s)
    }
}

impl PartialEq<[u8]> for ListedBytes {
    fn eq(&self, other: &[u8]) -> bool {
        self.as_slice() == other
    }
}

impl PartialEq<&[u8]> for ListedBytes {
    fn eq(&self, other: &&[u8]) -> bool {
        self.as_slice() == *other
    }
}

/// A package's own files, the only ones its macros see.
#[derive(Clone)]
pub enum Files {
    /// A folder on disk: a workspace member's own.
    Folder(PathBuf),
    /// A record's files (a fetched package's, read in place from its fetch record), by their
    /// path from the package's folder, sorted by path, each once.
    Listed(Arc<[(String, ListedBytes)]>),
    /// A git package's record whole (D230): its repository's files by their path from the
    /// repository's root, sorted by path, each once, served at `/repo` with the package at
    /// `root`'s dir in it: the root its crate's `CARGO_MANIFEST_DIR` and its build script
    /// (`script_sandbox::fetched_tree`) see, as Cargo's checkout of the repository gives it.
    Repo { files: Arc<[(String, ListedBytes)]>, root: ScriptRoot },
    /// A workspace member's (D96 (3)): its workspace's folder on disk, served at `/workspace`
    /// with the member at `root`'s dir in it; paths are from the workspace's folder.
    Member { workspace: PathBuf, root: ScriptRoot },
}

impl core::fmt::Debug for Files {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Files::Folder(dir) => write!(f, "Folder({})", dir.display()),
            Files::Listed(files) => write!(f, "Listed({} files)", files.len()),
            Files::Repo { files, root } => write!(f, "Repo({} files at {})", files.len(), root.seen()),
            Files::Member { workspace, root } => write!(f, "Member({} at {})", workspace.display(), root.seen()),
        }
    }
}

/// What a path of a package is.
enum Found {
    Folder,
    File(u64),
    Link(u64),
    Loop,
}

/// Outcome of resolving a disk path inside the served tree.
enum Real {
    Found(PathBuf, PathBuf),
    Missing,
    Loop,
}

impl Files {
    /// What a macro served these files sees as its package's root (D96): `/package` for a
    /// registry dependency's, `/repo/<dir>` for a git one's (D230), `/workspace/<dir>` for a
    /// member's.
    pub fn seen(&self) -> blaze_expand::seen::SeenRoot<'_> {
        match self {
            Files::Folder(_) | Files::Listed(_) => blaze_expand::seen::SeenRoot::Package,
            Files::Member { root, .. } | Files::Repo { root, .. } => root.seen(),
        }
    }

    /// The canonical path on disk of `rel` (a path from the served tree's root `root`) together
    /// with the canonicalized `root`, when it is inside the served tree. `Err`: a link out of the
    /// tree, named by the path as the macro saw it (rule 25: no path of this machine in the words,
    /// which a names record's row may hold).
    ///
    /// `root` may be relative to the folder blaze was started in, and `""` IS that folder: the
    /// checkout's form (`FetchEnv::checkout`, "" when blaze runs in the workspace's root), which
    /// a member's `Files::Member { workspace, .. }` is (blaze-cli proc_callers.rs `shown`). The OS names it `.`: `canonicalize("")` is
    /// `ENOENT`, which refused every file of every member of a checkout so started, `chdir` into
    /// `/workspace/<dir>` first (the shim's, at each call; MX 2026-11-17).
    fn real(&self, root: &Path, rel: &Path) -> Result<Real, String> {
        let root = if root.as_os_str().is_empty() { Path::new(".") } else { root };
        let seen = self.seen();
        let shown = || {
            if rel.as_os_str().is_empty() {
                seen.mount().to_owned()
            } else {
                format!("{}/{}", seen.mount(), rel.to_string_lossy())
            }
        };
        let real = match fs::canonicalize(&root.join(rel)) {
            Ok(real) => real,
            Err(err) if err.raw_os_error() == Some(i32::from(blaze_sys::Errno::Loop.raw())) => return Ok(Real::Loop),
            Err(err) if matches!(err.kind(), ErrorKind::NotFound | ErrorKind::NotADirectory) => return Ok(Real::Missing),
            Err(err) => return Err(format!("cannot resolve {}: {err}", shown())),
        };
        let top = fs::canonicalize(root).map_err(|err| format!("cannot resolve {}: {err}", seen.mount()))?;
        if !real.starts_with(&top) {
            return Err(format!("opened {}, a link out of {}, the tree the macro is served", shown(), seen.mount()));
        }
        Ok(Real::Found(real, top))
    }

    /// The listed files under the folder `rel` (`""`: the package's).
    fn under<'f>(files: &'f [(String, ListedBytes)], rel: &'f str) -> impl Iterator<Item = (&'f str, &'f ListedBytes)> + 'f {
        let start = if rel.is_empty() {
            0
        } else {
            files.partition_point(|(path, _)| {
                path.as_bytes().iter().copied().lt(rel.as_bytes().iter().copied().chain(core::iter::once(b'/')))
            })
        };
        files.iter().skip(start).map_while(move |(path, bytes)| {
            if rel.is_empty() {
                Some((path.as_str(), bytes))
            } else {
                path.strip_prefix(rel)?.strip_prefix('/').map(|rest| (rest, bytes))
            }
        })
    }

    fn submodule_covering(&self, rel: &str) -> Option<(&str, [u8; 20])> {
        let (Files::Listed(files) | Files::Repo { files, .. }) = self else { return None };
        // Listed paths are sorted and unique. Only the path and its component
        // prefixes can cover it, regardless of the size of the checkout.
        for end in rel.match_indices('/').map(|(at, _)| at).chain(core::iter::once(rel.len())) {
            let prefix = rel.get(..end)?;
            if let Ok(at) = files.binary_search_by(|(path, _)| path.as_str().cmp(prefix)) {
                if let (path, ListedBytes::Submodule(commit)) = files.get(at)? {
                    return Some((path.as_str(), *commit));
                }
            }
        }
        None
    }

    fn find(&self, rel: &Path, follow: bool) -> Result<Option<Found>, String> {
        let mount = self.seen().mount();
        match self {
            Files::Folder(root) | Files::Member { workspace: root, .. } => {
                if follow {
                    return Ok(match self.real(root, rel)? {
                        Real::Found(real, top) => stat_of(&real, true, &top, mount, rel)?,
                        Real::Loop => Some(Found::Loop),
                        Real::Missing => None,
                    });
                }
                if rel.as_os_str().is_empty() {
                    return Ok(match self.real(root, rel)? {
                        Real::Found(..) => Some(Found::Folder),
                        Real::Loop => Some(Found::Loop),
                        Real::Missing => None,
                    });
                }
                if rel.is_absolute() {
                    return Ok(match self.real(root, rel)? {
                        Real::Found(real, top) => stat_of(&real, true, &top, mount, rel)?,
                        Real::Loop => Some(Found::Loop),
                        Real::Missing => None,
                    });
                }
                let (Some(parent), Some(name)) = (rel.parent(), rel.file_name()) else {
                    return Ok(match self.real(root, rel)? {
                        Real::Found(real, top) => stat_of(&real, true, &top, mount, rel)?,
                        Real::Loop => Some(Found::Loop),
                        Real::Missing => None,
                    });
                };
                Ok(match self.real(root, parent)? {
                    Real::Found(parent_real, top) => stat_of(&parent_real.join(name), false, &top, mount, rel)?,
                    Real::Loop => Some(Found::Loop),
                    Real::Missing => None,
                })
            }
            Files::Listed(files) | Files::Repo { files, .. } => {
                let Some(rel) = rel.to_str() else { return Ok(None) };
                if let Some((path, commit)) = self.submodule_covering(rel) {
                    return Err(format!("`{rel}` is inside unpopulated git submodule `{path}` at commit {}", blaze_hex::Hex(&commit)));
                }
                if let Ok(at) = files.binary_search_by(|(path, _)| path.as_str().cmp(rel)) {
                    let (_, bytes) = files.get(at).ok_or_else(|| format!("invalid listing index for {rel}"))?;
                    return Ok(Some(Found::File(crate::wire_len(bytes.len()))));
                }
                Ok((rel.is_empty() || Files::under(files, rel).next().is_some()).then_some(Found::Folder))
            }
        }
    }

    /// The bytes of the file `rel`; `None` when absent.
    fn bytes(&self, rel: &Path) -> Result<Option<Vec<u8>>, String> {
        match self {
            Files::Folder(root) | Files::Member { workspace: root, .. } => Ok(match self.real(root, rel)? {
                Real::Found(real, top) => match stat_of(&real, true, &top, self.seen().mount(), rel)? {
                    Some(Found::File(_)) => {
                        let relative = real.strip_prefix(&top).map_err(|e| e.to_string())?;
                        let read = || -> std::io::Result<Option<Vec<u8>>> {
                            let dir = crate::include_reads::open_root(&top)?;
                            let Some(file) = crate::include_reads::open_native(&dir, relative)? else { return Ok(None) };
                            let meta = file.metadata()?;
                            read_input(file, &meta).map(Some)
                        };
                        read().map_err(|error| format!("cannot read `{}/{}`: {error}", self.seen().mount(), rel.display()))?
                    }
                    Some(Found::Folder | Found::Link(_) | Found::Loop) | None => None,
                },
                Real::Missing | Real::Loop => None,
            }),
            Files::Listed(files) | Files::Repo { files, .. } => {
                let Some(rel) = rel.to_str() else { return Ok(None) };
                if let Some((path, commit)) = self.submodule_covering(rel) {
                    return Err(format!("`{rel}` is inside unpopulated git submodule `{path}` at commit {}", blaze_hex::Hex(&commit)));
                }
                Ok(match files.binary_search_by(|(path, _)| path.as_str().cmp(rel)) {
                    Ok(at) => {
                        let (_, bytes) = files.get(at).ok_or_else(|| format!("invalid listing index for {rel}"))?;
                        Some(bytes.to_vec())
                    }
                    Err(_) => None,
                })
            }
        }
    }

    /// The canonical in-tree path and entries of the folder `rel`, sorted by name.
    fn listing(&self, rel: &Path) -> Result<(PathBuf, CompleteListing), String> {
        match self {
            Files::Folder(root) | Files::Member { workspace: root, .. } => match self.real(root, rel)? {
                Real::Found(real, top) => {
                    let canon = real.strip_prefix(&top).map_err(|e| format!("cannot resolve `{}`: {e}", rel.display()))?;
                    let entries = listing(&real).map_err(|e| format!("cannot list `{}`: {e}", rel.display()))?;
                    Ok((canon.to_path_buf(), entries))
                }
                Real::Missing => Err(format!("cannot list missing directory `{}`", rel.display())),
                Real::Loop => Err(format!("symlink loop listing `{}`", rel.display())),
            },
            Files::Listed(files) | Files::Repo { files, .. } => {
                let rel = rel.to_str().ok_or_else(|| format!("non-UTF-8 directory path {rel:?}"))?;
                if let Some((path, commit)) = self.submodule_covering(rel) {
                    return Err(format!("`{rel}` is inside unpopulated git submodule `{path}` at commit {}", blaze_hex::Hex(&commit)));
                }
                let mut entries: Vec<(Vec<u8>, Filetype)> = Vec::new();
                for (rest, bytes) in Files::under(files, rel) {
                    let (name, filetype) = match rest.split_once('/') {
                        Some((name, _)) => (name, Filetype::Directory),
                        None if matches!(bytes, ListedBytes::Submodule(_)) => (rest, Filetype::Directory),
                        None => (rest, Filetype::RegularFile),
                    };
                    if entries.last().map(|(last, _)| last.as_slice()) != Some(name.as_bytes()) {
                        entries.push((name.as_bytes().to_vec(), filetype));
                    }
                }
                if entries.is_empty() && !rel.is_empty() {
                    return Err(format!("no listed directory `{rel}`"));
                }
                // Sorted by full path, a folder's `name/` sorts after `name.x`: sort by name.
                entries.sort_by(|a, b| a.0.cmp(&b.0));
                entries.dedup_by(|a, b| a.0 == b.0);
                Ok((PathBuf::from(rel), CompleteListing(entries)))
            }
        }
    }
}

/// What kind of lookup [`Sandbox::comptime_look`] is answering.
#[cfg(feature = "runtime")]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ComptimeWant {
    Read,
    Stat,
    List,
}

/// Answer returned by [`Sandbox::comptime_look`].
#[cfg(feature = "runtime")]
pub(crate) enum ComptimeFound {
    File(Vec<u8>),
    StatFile(u64),
    StatDir,
    /// Sorted NUL-terminated UTF-8 directory entry names.
    Listing(Vec<u8>),
    NotFound,
    IsADir,
    NotADir,
}

/// What a run read, in the order of its first read: a subject and the digest of its answer
/// (`None`: absent).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Read {
    pub subject: String,
    pub digest: Option<ContentId>,
}

/// The package a call is expanded in.
#[derive(Clone, Debug)]
pub struct Package {
    /// The package's files, served at their row ([`Files::seen`]); the path variables are that
    /// row's (`seen_env`). Made by [`Package::new`].
    pub files: Files,
    /// The variables of the calling crate the macro may read (cargo's `CARGO_*` of the crate
    /// and the like, paths in them under the root it is served), each set, unset or unknown
    /// (package_env.rs; the truth's home is blaze-scope's `CrateEnv`).
    pub env: PackageEnv,
}

impl Package {
    /// The folder the macro runs in: the root it sees (`CARGO_MANIFEST_DIR`, D96).
    pub fn cwd(&self) -> String {
        self.files.seen().to_string()
    }

    /// Merge the sorted package variables and row names, emitting shared names once.
    pub(crate) fn env_names(&self) -> impl Iterator<Item = &str> {
        let mut vars = self.env.vars().map(|(name, _)| name).peekable();
        let mut rows = seen_env::ROW_VARS.into_iter().peekable();
        core::iter::from_fn(move || {
            let Some(&row) = rows.peek() else { return vars.next() };
            let Some(&var) = vars.peek() else { return rows.next() };
            match var.cmp(row) {
                core::cmp::Ordering::Less => vars.next(),
                core::cmp::Ordering::Greater => rows.next(),
                core::cmp::Ordering::Equal => rows.next().and(vars.next()),
            }
        })
    }
}

fn env_names_digest(package: &Package) -> ContentId {
    let mut hasher = blaze_ids::Hasher::new(READ_DOMAIN);
    for name in package.env_names() {
        hasher.update(&crate::wire_len(name.len()).to_le_bytes()).update(name.as_bytes());
    }
    hasher.finish()
}

/// A file or folder the macro opened.
struct Opened {
    /// Its whole bytes, read when opened.
    bytes: Vec<u8>,
    pos: u64,
    /// WASI base and inheriting rights granted when this descriptor was opened.
    rights_base: u64,
    rights_inheriting: u64,
    /// A folder's canonical in-tree path (`""` for the root) and its sorted entries.
    dir: Option<(PathBuf, Vec<(Vec<u8>, Filetype)>)>,
}

/// One run's sandbox.
pub struct Sandbox {
    package: Arc<Package>,
    files: Vec<Option<Opened>>,
    pub(crate) reads: Vec<Read>,
    // Keep first-observation order in reads while indexing repeats independently.
    read_index: std::collections::BTreeMap<String, Option<ContentId>>,
    /// Why the sandbox stopped the run, when a limit did.
    pub(crate) refused: Option<(ProcLimit, String)>,
    /// The first variable read whose value this build does not know: the run stops with it.
    pub(crate) env_refused: Option<EnvRefused>,
}

const READ_DOMAIN: &str = "blaze proc-macro read";

fn digest(bytes: &[u8]) -> ContentId {
    ContentId::of(READ_DOMAIN, bytes)
}

fn disk_metadata(path: &Path, follow: bool) -> Result<fs::Metadata, Error> {
    if follow { fs::metadata(path) } else { fs::symlink_metadata(path) }
}

fn read_normalized_link(top: &Path, path: &Path) -> Result<Option<(bool, PathBuf)>, Error> {
    let target = fs::read_link(path)?;
    Ok(normalize_link_target(top, &target))
}

/// Only complete, name-sorted directories can be recorded as reads.
struct CompleteListing(Vec<(Vec<u8>, Filetype)>);

impl CompleteListing {
    fn as_slice(&self) -> &[(Vec<u8>, Filetype)] {
        &self.0
    }

    fn into_entries(self) -> Vec<(Vec<u8>, Filetype)> {
        self.0
    }
}

fn collect_complete_listing<T>(
    dir: impl IntoIterator<Item = Result<T, Error>>,
    inspect: impl Fn(T) -> Result<(Vec<u8>, Filetype), Error>,
) -> Result<CompleteListing, Error> {
    let mut entries = Vec::new();
    for entry in dir {
        let entry = entry?;
        if entries.len() >= crate::wide(MAX_DIRECTORY_ENTRIES) {
            return Err(Error::new(ErrorKind::InvalidData, format!("directory exceeds {MAX_DIRECTORY_ENTRIES} entries")));
        }
        entries.push(inspect(entry)?);
    }
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(CompleteListing(entries))
}

fn listing(real: &Path) -> Result<CompleteListing, Error> {
    collect_complete_listing(fs::read_dir(real)?, |entry| {
        let ft = entry.file_type()?;
        let filetype = if ft.is_symlink() {
            Filetype::SymbolicLink
        } else if ft.is_dir() {
            Filetype::Directory
        } else if ft.is_file() {
            Filetype::RegularFile
        } else {
            Filetype::Unknown
        };
        Ok((into_os_bytes(entry.file_name()), filetype))
    })
}

/// What a folder's read is answered by: its canonical in-tree path and its names, in order.
fn listing_digest(canon: &Path, entries: &CompleteListing) -> ContentId {
    let mut hasher = blaze_ids::Hasher::new(READ_DOMAIN);
    hasher.update(os_bytes(canon.as_os_str())).update(&[0]);
    for (name, filetype) in entries.as_slice() {
        hasher.update(name).update(&[0, filetype.byte()]);
    }
    hasher.finish()
}

/// What a stat is answered by: the type and the size.
fn stat_digest(filetype: Filetype, size: u64) -> ContentId {
    let mut hasher = blaze_ids::Hasher::new(READ_DOMAIN);
    hasher.update(&[filetype.byte()]).update(&size.to_le_bytes());
    hasher.finish()
}

/// Virtualized byte length of a symlink target: relative targets keep their byte length;
/// absolute in-tree targets report the length of their virtual `{mount}/{rel}` pathname so
/// `lstat` sizes and digests are independent of the host checkout path; out-of-tree absolute
/// targets report `0`.
fn virtual_link_len(top: &Path, mount: &str, path: &Path) -> Result<u64, Error> {
    let len = match read_normalized_link(top, path)? {
        Some((false, rel)) => os_bytes(rel.as_os_str()).len(),
        Some((true, norm)) => {
            let n = os_bytes(norm.as_os_str()).len();
            if n == 0 { mount.len() } else { mount.len() + 1 + n }
        }
        None => return Ok(0),
    };
    Ok(crate::wire_len(len))
}

fn stat_of(path: &Path, follow: bool, top: &Path, mount: &str, rel: &Path) -> Result<Option<Found>, String> {
    let meta = match disk_metadata(path, follow) {
        Ok(meta) => meta,
        Err(err) if matches!(err.kind(), ErrorKind::NotFound | ErrorKind::NotADirectory) => return Ok(None),
        Err(err) => return Err(format!("cannot stat {mount}/{}: {err}", rel.display())),
    };
    let ft = meta.file_type();
    Ok(Some(if ft.is_symlink() {
        Found::Link(virtual_link_len(top, mount, path).map_err(|err| format!("cannot read link {mount}/{}: {err}", rel.display()))?)
    } else if ft.is_dir() {
        Found::Folder
    } else if ft.is_file() {
        Found::File(meta.len())
    } else {
        return Err(format!("unsupported special file {mount}/{}", rel.display()));
    }))
}

/// The subject of the read `Span::file` makes (server.rs): the file holding the call, as the
/// host shows it (blaze-expand `ProcCall::file`, D96). A fact of the call, not of the package:
/// [`answer_now`] knows no answer to it, and the table values it against the call it finds a
/// row for (table.rs `list_holds`).
pub const CALL_FILE: &str = "place:file";

/// What the read [`CALL_FILE`] is answered by: the shown path's bytes. The path is the
/// member's workspace-relative one or a dependency's `<name>-<version>/<path>`, never the
/// machine's folder (rule 25).
pub fn call_file_digest(shown: &str) -> ContentId {
    digest(shown.as_bytes())
}

/// Why a read's subject has no answer now: a subject of no known form, or a variable whose
/// value this build does not know in the package (package_env.rs).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct UnknownSubject(pub String);

fn decode_hex_path(hex: &str) -> Result<PathBuf, UnknownSubject> {
    // Transfer the decoded storage directly to the platform path.
    let mut bytes = Vec::new();
    let len = hex.len() / 2;
    bytes.try_reserve_exact(len).map_err(|error| UnknownSubject(format!("allocating {len} path bytes: {error}")))?;
    bytes.resize(len, 0);
    blaze_hex::decode_into(hex.as_bytes(), &mut bytes)
        .map_err(|error| UnknownSubject(format!("invalid hex path {hex:?}: {error}")))?;
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStringExt as _;
        Ok(PathBuf::from(OsString::from_vec(bytes)))
    }
    #[cfg(not(unix))]
    {
        String::from_utf8(bytes).map(PathBuf::from)
            .map_err(|error| UnknownSubject(format!("invalid UTF-8 in hex path {hex:?}: {error}")))
    }
}

/// Canonical in-tree normalization of a symlink `target` relative to `top`: absolute targets
/// inside `top` (including dangling targets under a host-symlinked workspace root) are stripped
/// to their `top`-relative path (machine-independent); absolute targets outside `top` or climbing
/// above `top` return `None`.
fn normalize_link_target(top: &Path, target: &Path) -> Option<(bool, PathBuf)> {
    if !target.is_absolute() {
        return Some((false, target.to_path_buf()));
    }
    let mut comps = target.components();
    let canon = loop {
        if let Ok(canon) = fs::canonicalize(comps.as_path()) {
            break canon;
        }
        comps.next_back()?;
    };
    let base = canon.strip_prefix(top).ok()?;
    let mut out = base.to_path_buf();
    let mut depth = base.components().count();
    for comp in target.strip_prefix(comps.as_path()).ok()?.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                if depth == 0 {
                    return None;
                }
                depth -= 1;
                out.push("..");
            }
            Component::Normal(seg) => {
                depth += 1;
                out.push(seg);
            }
            Component::RootDir | Component::Prefix(_) => return None,
        }
    }
    Some((true, out))
}

/// Deterministic digest of a normalized symlink target (`is_abs`, `target`), independent of
/// the machine checkout path.
fn link_target_digest(is_abs: bool, target: &Path) -> ContentId {
    let mut hasher = blaze_ids::Hasher::new(READ_DOMAIN);
    hasher.update(&[u8::from(is_abs)]).update(os_bytes(target.as_os_str()));
    hasher.finish()
}

/// A component must remain one ordinary filename when pushed onto a host path.
/// Unix symlinks can contain literal backslashes and non-UTF-8 names.
fn plain_component(name: &OsStr) -> bool {
    let bytes = os_bytes(name);
    !bytes.iter().any(u8::is_ascii_control)
        && !matches!(bytes, [drive, b':', ..] if drive.is_ascii_alphabetic())
        && !name.to_str().is_some_and(|text| text.chars().any(char::is_control))
        && matches!(Path::new(name).components().next(), Some(Component::Normal(part)) if part == name)
}

/// What the read `subject` (as a [`Read`] names it) is answered by now, in `package`: the
/// same answer a run would record. `None`: absent.
pub fn answer_now(package: &Package, subject: &str) -> Result<Option<ContentId>, UnknownSubject> {
    let unknown = || UnknownSubject(subject.to_owned());
    let (raw_kind, rest) = subject.split_once(':').ok_or_else(unknown)?;
    let files = &package.files;
    if subject == "env-names:" {
        return Ok(Some(env_names_digest(package)));
    }
    if raw_kind == "env" {
        return Ok(if let Some(row) = package.row_var(rest) {
            Some(digest(row.as_bytes()))
        } else {
            match package.env.get(rest) {
                EnvAnswer::Set(value) => Some(digest(value.as_bytes())),
                EnvAnswer::Unset => None,
                EnvAnswer::Unknown => return Err(unknown()),
            }
        });
    }
    let (kind, decoded);
    let path = if let Some(base) = raw_kind.strip_suffix("-hex") {
        kind = base;
        decoded = decode_hex_path(rest)?;
        decoded.as_path()
    } else {
        kind = raw_kind;
        Path::new(rest)
    };
    // Replay receives resolved, mount-relative subjects. Reject other spellings
    // before any host lookup, including when the original name was hex encoded.
    if !path.components().all(|part| matches!(part, Component::Normal(name) if plain_component(name))) {
        return Err(unknown());
    }
    Ok(match kind {
        "file" => files.bytes(path).map_err(UnknownSubject)?.map(|bytes| digest(&bytes)),
        "dir" => match files.find(path, true).map_err(UnknownSubject)? {
            Some(Found::Folder) => {
                let (canon, entries) = files.listing(path).map_err(UnknownSubject)?;
                Some(listing_digest(&canon, &entries))
            }
            Some(Found::File(_) | Found::Link(_) | Found::Loop) | None => None,
        },
        "stat" | "lstat" if path.as_os_str().is_empty() => Some(stat_digest(Filetype::Directory, 0)),
        "stat" | "lstat" => match files.find(path, kind == "stat").map_err(UnknownSubject)? {
            Some(Found::Folder) => Some(stat_digest(Filetype::Directory, 0)),
            Some(Found::File(size)) => Some(stat_digest(Filetype::RegularFile, size)),
            Some(Found::Link(size)) => Some(stat_digest(Filetype::SymbolicLink, size)),
            Some(Found::Loop) => Some(stat_digest(Filetype::Unknown, 0)),
            None => None,
        },
        "link" => match files {
            Files::Folder(root) | Files::Member { workspace: root, .. } => {
                if path.as_os_str().is_empty() || path.is_absolute() {
                    None
                } else if let (Some(parent), Some(name)) = (path.parent(), path.file_name()) {
                    match files.real(root, parent).map_err(UnknownSubject)? {
                        Real::Found(parent_real, top) => match read_normalized_link(&top, &parent_real.join(name)) {
                            Ok(Some((is_abs, norm))) => Some(link_target_digest(is_abs, &norm)),
                            Ok(None) => return Err(unknown()),
                            Err(err) if matches!(err.kind(), ErrorKind::NotFound | ErrorKind::NotADirectory | ErrorKind::InvalidInput) => None,
                            Err(err) => return Err(UnknownSubject(format!("cannot read link {}/{}: {err}", files.seen().mount(), path.display()))),
                        },
                        Real::Missing | Real::Loop => None,
                    }
                } else {
                    None
                }
            }
            Files::Listed(_) | Files::Repo { .. } => None,
        },
        _ => return Err(unknown()),
    })
}

impl Sandbox {
    pub fn new(package: Arc<Package>) -> Sandbox {
        Sandbox { package, files: Vec::new(), reads: Vec::new(), read_index: std::collections::BTreeMap::new(), refused: None, env_refused: None }
    }

    pub fn package(&self) -> &Package {
        &self.package
    }

    fn record(&mut self, subject: String, digest: Option<ContentId>) {
        if self.read_index.get(&subject) == Some(&digest) {
            return;
        }
        // Preserve conflicting observations. A cache hit must satisfy both.
        self.read_index.insert(subject.clone(), digest);
        self.reads.push(Read { subject, digest });
    }

    pub(crate) fn track_cwd(&mut self) -> String {
        let cwd = self.package.cwd();
        self.record("env:CARGO_MANIFEST_DIR".to_owned(), Some(digest(cwd.as_bytes())));
        cwd
    }

    #[cfg(feature = "runtime")]
    pub(crate) fn track_env_names(&mut self) -> Arc<Package> {
        self.record("env-names:".to_owned(), Some(env_names_digest(&self.package)));
        // Callers record individual reads while iterating the same package.
        Arc::clone(&self.package)
    }

    /// Formats a path read subject (`kind:rel`, or `kind-hex:<hex>` when `rel` is not UTF-8).
    fn subject(kind: &str, rel: &Path) -> String {
        match rel.to_str() {
            Some(s) => format!("{kind}:{s}"),
            None => format!("{kind}-hex:{}", blaze_hex::Hex(os_bytes(rel.as_os_str()))),
        }
    }

    /// The variable `name`, recorded: `Ok(Some(value))` set, `Ok(None)` unset (the macro's
    /// `Err(NotPresent)`). One whose value this build does not know is never answered: it is
    /// not recorded, the sandbox keeps the first such refusal for the run's error, and the
    /// caller stops the run with it.
    pub fn var(&mut self, name: &str) -> Result<Option<String>, EnvRefused> {
        // D96: `CARGO_MANIFEST_DIR` / `_PATH` from the package's mount row, the one fact the
        // sandbox serves its files by (seen_env.rs), never a value given apart from it.
        let value = match self.package.row_var(name) {
            Some(value) => Some(value),
            None => match self.package.env.get(name) {
                EnvAnswer::Set(value) => Some(value.to_owned()),
                EnvAnswer::Unset => None,
                EnvAnswer::Unknown => {
                    let refused = EnvRefused { name: name.to_owned(), krate: self.package.env.crate_name().map(str::to_owned) };
                    self.env_refused.get_or_insert_with(|| refused.clone());
                    return Err(refused);
                }
            },
        };
        self.record(format!("env:{name}"), value.as_deref().map(|it| digest(it.as_bytes())));
        Ok(value)
    }

    fn resolve_guest_path(&mut self, path: &str) -> Answer<(PathBuf, u64)> {
        let absolute;
        let path = if path.starts_with('/') {
            path
        } else {
            absolute = format!("{}/{path}", self.track_cwd());
            absolute.as_str()
        };
        match self.resolve_at(ROOT_FD, path.trim_start_matches('/').as_bytes(), RIGHT_PATH_OPEN, None)? {
            Ok(resolved) => Ok(Ok(resolved)),
            Err(errno) if errno == Errno::NOENT || errno == Errno::NOTDIR || errno == Errno::LOOP => Ok(Err(errno)),
            Err(errno) => Err(self.refuse(format!("cannot resolve `{path}`: {errno:?}"))),
        }
    }

    /// A `track_path` of the macro: the file's digest, recorded like an open.
    pub fn track_path(&mut self, path: &str) -> Result<(), Stop> {
        let Ok((rel, _)) = self.resolve_guest_path(path)? else {
            return Ok(());
        };
        match self.found(&rel, true)? {
            Some(Found::Folder) => {
                let (canon, entries) = self.package.files.listing(&rel).map_err(|why| self.refuse(why))?;
                self.record(Self::subject("dir", &rel), Some(listing_digest(&canon, &entries)));
            }
            Some(Found::File(_)) => {
                let bytes = self.package.files.bytes(&rel).map_err(|why| self.refuse(why))?
                    .ok_or_else(|| self.refuse(format!("cannot read tracked file {}", rel.display())))?;
                self.record(Self::subject("file", &rel), Some(digest(&bytes)));
            }
            Some(Found::Loop | Found::Link(_)) => return Err(self.refuse(format!("cannot resolve tracked file {}", rel.display()))),
            None => self.record(Self::subject("stat", &rel), None),
        }
        Ok(())
    }

    /// Serves a `blaze-comptime` `Call::Look` for a `VerifiedSafe` in-process proc macro: resolves
    /// `path` inside the served tree (refusing escapes with [`ProcLimit::Paths`]) and records the
    /// exact `file:`, `stat:`, or `dir:` read matching [`answer_now`].
    #[cfg(feature = "runtime")]
    pub(crate) fn comptime_look(&mut self, path: &[u8], want: ComptimeWant) -> Result<ComptimeFound, Stop> {
        let raw = core::str::from_utf8(path).map_err(|error| {
            self.refuse(format!("named the path {:?}, which is not UTF-8: {error}", String::from_utf8_lossy(path)))
        })?;
        let Ok((rel, _)) = self.resolve_guest_path(raw)? else {
            return Ok(ComptimeFound::NotFound);
        };
        // Negative answers depend on the path's type, too. A missing file
        // becoming a directory changes Read, and the converse changes List.
        match self.found(&rel, true)? {
            Some(Found::Folder) => {
                if want == ComptimeWant::List {
                    let (canon, entries) = self.package.files.listing(&rel).map_err(|w| self.refuse(w))?;
                    self.record(Self::subject("dir", &rel), Some(listing_digest(&canon, &entries)));
                    return Ok(ComptimeFound::Listing(vfs::pack_dir_words(entries.as_slice())));
                }
                self.record(Self::subject("stat", &rel), Some(stat_digest(Filetype::Directory, 0)));
                Ok(if want == ComptimeWant::Read { ComptimeFound::IsADir } else { ComptimeFound::StatDir })
            }
            Some(Found::File(size)) => {
                if want == ComptimeWant::Read {
                    let bytes = self.package.files.bytes(&rel).map_err(|w| self.refuse(w))?
                        .ok_or_else(|| self.refuse(format!("cannot read {}", rel.display())))?;
                    self.record(Self::subject("file", &rel), Some(digest(&bytes)));
                    return Ok(ComptimeFound::File(bytes));
                }
                self.record(Self::subject("stat", &rel), Some(stat_digest(Filetype::RegularFile, size)));
                Ok(if want == ComptimeWant::List { ComptimeFound::NotADir } else { ComptimeFound::StatFile(size) })
            }
            Some(Found::Link(size)) => {
                self.record(Self::subject("stat", &rel), Some(stat_digest(Filetype::SymbolicLink, size)));
                Ok(ComptimeFound::NotFound)
            }
            Some(Found::Loop) => {
                self.record(Self::subject("stat", &rel), Some(stat_digest(Filetype::Unknown, 0)));
                Ok(ComptimeFound::NotFound)
            }
            None => {
                self.record(Self::subject("stat", &rel), None);
                Ok(ComptimeFound::NotFound)
            }
        }
    }

    fn refuse(&mut self, why: String) -> Stop {
        let stop = Stop(why.clone());
        self.refused.get_or_insert((ProcLimit::Paths, why));
        stop
    }

    fn refuse_link_out(&mut self, mount: &str, link: &Path) -> Stop {
        self.refuse(format!("opened {mount}/{}, a link out of {mount}, the tree the macro is served", link.to_string_lossy()))
    }

    fn refuse_escape(&mut self, mount: &str, raw_shown: &str, last_link: Option<&Path>) -> Stop {
        match last_link {
            Some(link) => self.refuse_link_out(mount, link),
            None => self.refuse(format!("named {raw_shown}, outside {mount}, the tree the macro is served, the only one it may read")),
        }
    }

    /// `path`, named from the directory descriptor `at` (`ROOT_FD` for `/`, or an open folder's
    /// descriptor), as a path from the served tree's root together with `at`'s inheriting rights:
    /// walks components in POSIX/WASI order so intermediate symlinks expand before `..` is
    /// applied; verifies `at` holds `required_right` (and, when `child_rights` is given, that
    /// requested base/inheriting rights do not exceed `at`'s inheriting rights); a path that
    /// leaves the tree, climbs above `/`, or passes an absolute path to a non-root descriptor is
    /// refused, naming it.
    fn resolve_at(&mut self, at: u32, path: &[u8], required_right: u64, child_rights: Option<(u64, u64)>) -> Answer<(PathBuf, u64)> {
        const MAX_SYMLINK_HOPS: u8 = 40;
        let mount = self.package.files.seen().mount();
        let mount_name = OsStr::new(mount.trim_start_matches('/'));
        let top = match &self.package.files {
            Files::Folder(root) | Files::Member { workspace: root, .. } => {
                let root = if root.as_os_str().is_empty() { Path::new(".") } else { root.as_path() };
                match fs::canonicalize(root) {
                    Ok(top) => Some(top),
                    Err(err) => return Err(self.refuse(format!("cannot resolve {mount}: {err}"))),
                }
            }
            Files::Listed(_) | Files::Repo { .. } => None,
        };
        let mut parts: Vec<OsString> = Vec::new();
        let mut pending = [OsString::new(); 0].to_vec();
        let has_trailing_slash = path.ends_with(b"/");
        let (parent_inheriting, raw_shown) = if at == ROOT_FD {
            let text = core::str::from_utf8(path).map_err(|error| {
                self.refuse(format!("named the path {:?}, which is not UTF-8: {error}", String::from_utf8_lossy(path)))
            })?;
            for part in text.split('/').rev() {
                if !part.is_empty() {
                    pending.push(OsString::from(part));
                }
            }
            let slash = if text.starts_with('/') { "" } else { "/" };
            (u64::MAX, format!("{slash}{text}"))
        } else {
            let slot = at.checked_sub(ROOT_FD + 1).and_then(|i| usize::try_from(i).ok());
            let (folder, rights_base, rights_inheriting) = match slot.and_then(|i| self.files.get(i)).and_then(Option::as_ref) {
                Some(Opened { rights_base, rights_inheriting, dir: Some((folder, _)), .. }) => (folder.as_path(), *rights_base, *rights_inheriting),
                Some(_) => return Ok(Err(Errno::NOTDIR)),
                None => return Ok(Err(Errno::BADF)),
            };
            if rights_base & required_right == 0 {
                return Ok(Err(Errno::NOTCAPABLE));
            }
            if let Some((req_base, req_inheriting)) = child_rights {
                if (req_base & !rights_inheriting) != 0 || (req_inheriting & !rights_inheriting) != 0 {
                    return Ok(Err(Errno::NOTCAPABLE));
                }
            }
            if path.starts_with(b"/") {
                let shown = String::from_utf8_lossy(path);
                return Err(self.refuse(format!("named absolute path {shown} from a directory descriptor, outside {mount}, the tree the macro is served")));
            }
            if path.is_empty() {
                return Ok(Err(Errno::NOENT));
            }
            parts.push(mount_name.to_os_string());
            for comp in folder.components() {
                if let Component::Normal(seg) = comp {
                    parts.push(seg.to_os_string());
                }
            }
            for part in path.split(|&b| b == b'/').rev() {
                if !part.is_empty() {
                    pending.push(bytes_to_os_string(part));
                }
            }
            let shown_dir = folder.to_string_lossy();
            let shown_path = String::from_utf8_lossy(path);
            let sep = if shown_dir.is_empty() { "" } else { "/" };
            let shown = format!("{mount}/{shown_dir}{sep}{shown_path}");
            (rights_inheriting, shown)
        };

        let mut hops: u8 = 0;
        let mut last_link: Option<PathBuf> = None;
        while let Some(seg) = pending.pop() {
            if seg.is_empty() || seg.as_os_str() == OsStr::new(".") {
                continue;
            }
            if seg.as_os_str() == OsStr::new("..") {
                if parts.len() == 1 {
                    return Err(self.refuse_escape(mount, &raw_shown, last_link.as_deref()));
                }
                if parts.pop().is_none() {
                    return Err(self.refuse(format!("named {raw_shown:?}, which leaves the root")));
                }
                continue;
            }
            if !plain_component(&seg) {
                return Err(self.refuse(format!("invalid path component {seg:?} under {mount}")));
            }
            if parts.is_empty() && seg.as_os_str() != mount_name {
                return Err(self.refuse_escape(mount, &raw_shown, last_link.as_deref()));
            }
            parts.push(seg);
            let is_intermediate = !pending.is_empty() || has_trailing_slash;
            if is_intermediate && parts.len() > 1 && parts.first().map(OsString::as_os_str) == Some(mount_name) {
                let mut cur_rel = PathBuf::new();
                for s in parts.iter().skip(1) {
                    cur_rel.push(s);
                }
                if let Some(top_dir) = &top {
                    let cur_disk = top_dir.join(&cur_rel);
                    match disk_metadata(&cur_disk, false) {
                        Ok(meta) => {
                            if meta.file_type().is_symlink() {
                                hops += 1;
                                if hops > MAX_SYMLINK_HOPS {
                                    let len = virtual_link_len(top_dir, mount, &cur_disk)
                                        .map_err(|err| self.refuse(format!("cannot read link {mount}/{}: {err}", cur_rel.display())))?;
                                    self.record(Self::subject("lstat", &cur_rel), Some(stat_digest(Filetype::SymbolicLink, len)));
                                    return Ok(Err(Errno::LOOP));
                                }
                                let (is_abs, norm) = match read_normalized_link(top_dir, &cur_disk) {
                                    Ok(Some(resolved)) => resolved,
                                    Ok(None) => return Err(self.refuse_link_out(mount, &cur_rel)),
                                    Err(err) => return Err(self.refuse(format!("cannot resolve {mount}/{}: {err}", cur_rel.display()))),
                                };
                                self.record(Self::subject("link", &cur_rel), Some(link_target_digest(is_abs, &norm)));
                                last_link = Some(cur_rel);
                                parts.pop();
                                if is_abs {
                                    parts.truncate(1);
                                }
                                // The link text is a host path. A backslash on Unix
                                // belongs to the filename, not to a path separator.
                                for part in norm.components().rev() {
                                    pending.push(part.as_os_str().to_os_string());
                                }
                            } else if meta.file_type().is_dir() {
                                // A later ".." can erase this component from the final subject.
                                self.record(Self::subject("lstat", &cur_rel), Some(stat_digest(Filetype::Directory, 0)));
                            } else {
                                self.record(Self::subject("stat", &cur_rel), Some(stat_digest(Filetype::RegularFile, meta.len())));
                                return Ok(Err(Errno::NOTDIR));
                            }
                        }
                        Err(err) if err.kind() == ErrorKind::NotFound => {
                            self.record(Self::subject("lstat", &cur_rel), None);
                            return Ok(Err(Errno::NOENT));
                        }
                        Err(err) if err.kind() == ErrorKind::NotADirectory => return Ok(Err(Errno::NOTDIR)),
                        Err(err) => return Err(self.refuse(format!("cannot resolve {mount}/{}: {err}", cur_rel.display()))),
                    }
                } else if matches!(&self.package.files, Files::Listed(_) | Files::Repo { .. }) {
                    match self.package.files.find(&cur_rel, true).map_err(|why| self.refuse(why))? {
                        Some(Found::Folder) => {
                            self.record(Self::subject("lstat", &cur_rel), Some(stat_digest(Filetype::Directory, 0)));
                        }
                        Some(Found::File(size)) => {
                            self.record(Self::subject("stat", &cur_rel), Some(stat_digest(Filetype::RegularFile, size)));
                            return Ok(Err(Errno::NOTDIR));
                        }
                        None => {
                            self.record(Self::subject("lstat", &cur_rel), None);
                            return Ok(Err(Errno::NOENT));
                        }
                        Some(Found::Link(_) | Found::Loop) => return Ok(Err(Errno::LOOP)),
                    }
                }
            }
        }
        if parts.first().map(OsString::as_os_str) != Some(mount_name) {
            return Err(self.refuse_escape(mount, &raw_shown, last_link.as_deref()));
        }
        let mut rel = PathBuf::new();
        for seg in parts.iter().skip(1) {
            rel.push(seg);
        }
        Ok(Ok((rel, parent_inheriting)))
    }

    /// What `rel` is in the package, refused when a link takes it out of the package.
    fn found(&mut self, rel: &Path, follow: bool) -> Result<Option<Found>, Stop> {
        self.package.files.find(rel, follow).map_err(|why| self.refuse(why))
    }
}

impl System for Sandbox {
    fn args(&mut self) -> Result<(&[u8], usize), Stop> {
        Ok((&[], 0))
    }

    fn environ(&mut self) -> Result<(&[u8], usize), Stop> {
        // The variables are read one at a time (`getenv`); the list is empty, so a macro that
        // walks it reads nothing unrecorded.
        Ok((&[], 0))
    }

    fn close(&mut self, fd: u32) -> Answer<()> {
        vfs::close(&mut self.files, fd)
    }

    fn write(&mut self, fd: u32, bytes: &[u8]) -> Answer<usize> {
        match fd {
            1 | 2 => Ok(Ok(bytes.len())),
            _ => Ok(Err(Errno::BADF)),
        }
    }

    fn read(&mut self, fd: u32, into: &mut [u8]) -> Answer<usize> {
        let Some(file) = vfs::opened(&mut self.files, fd) else { return Ok(Err(Errno::BADF)) };
        if file.dir.is_some() {
            return Ok(Err(Errno::ISDIR));
        }
        vfs::read_bytes(&file.bytes, &mut file.pos, into)
    }

    fn fd_fdstat(&mut self, fd: u32) -> Answer<Fdstat> {
        Ok(match fd {
            0..=2 => Ok(Fdstat { filetype: Filetype::CharacterDevice, rights_base: u64::MAX, rights_inheriting: u64::MAX }),
            ROOT_FD => Ok(Fdstat { filetype: Filetype::Directory, rights_base: u64::MAX, rights_inheriting: u64::MAX }),
            _ => match vfs::opened(&mut self.files, fd) {
                Some(file) => Ok(Fdstat {
                    filetype: if file.dir.is_some() { Filetype::Directory } else { Filetype::RegularFile },
                    rights_base: file.rights_base,
                    rights_inheriting: file.rights_inheriting,
                }),
                None => Err(Errno::BADF),
            },
        })
    }

    fn seek(&mut self, fd: u32, offset: i64, whence: u32) -> Answer<u64> {
        let Some(file) = vfs::opened(&mut self.files, fd) else { return Ok(Err(Errno::BADF)) };
        vfs::seek(&mut file.pos, crate::wire_len(file.bytes.len()), offset, whence)
    }

    fn fd_stat(&mut self, fd: u32) -> Answer<Filestat> {
        Ok(match fd {
            0..=2 => Ok(filestat(Filetype::CharacterDevice, 0)),
            ROOT_FD => Ok(filestat(Filetype::Directory, 0)),
            _ => match vfs::opened(&mut self.files, fd) {
                Some(file) if file.dir.is_some() => Ok(filestat(Filetype::Directory, 0)),
                Some(file) => Ok(filestat(Filetype::RegularFile, crate::wire_len(file.bytes.len()))),
                None => Err(Errno::BADF),
            },
        })
    }

    fn open(&mut self, at: u32, path: &[u8], how: Open) -> Answer<u32> {
        let (rel, parent_inheriting) = match self.resolve_at(at, path, RIGHT_PATH_OPEN, Some((how.rights_base, how.rights_inheriting)))? {
            Ok(resolved) => resolved,
            Err(errno) => return Ok(Err(errno)),
        };
        if how.create() || how.truncate() || how.write() || how.append() {
            return Ok(Err(Errno::ROFS));
        }
        let follow = how.follow() || path.ends_with(b"/");
        let Some(found) = self.found(&rel, follow)? else {
            let kind = if follow { "stat" } else { "lstat" };
            self.record(Self::subject(kind, &rel), None);
            return Ok(Err(Errno::NOENT));
        };
        let rights_base = how.rights_base & parent_inheriting;
        let rights_inheriting = how.rights_inheriting & parent_inheriting;
        if !follow {
            // A replacement link to identical contents still changes a no-follow open.
            match &found {
                Found::Folder => self.record(Self::subject("lstat", &rel), Some(stat_digest(Filetype::Directory, 0))),
                Found::File(size) => self.record(Self::subject("lstat", &rel), Some(stat_digest(Filetype::RegularFile, *size))),
                Found::Link(_) | Found::Loop => {}
            }
        }
        let opened = match found {
            Found::Folder => {
                let (canon, entries) = self.package.files.listing(&rel).map_err(|why| self.refuse(why))?;
                self.record(Self::subject("dir", &rel), Some(listing_digest(&canon, &entries)));
                Opened { bytes: Vec::new(), pos: 0, rights_base, rights_inheriting, dir: Some((canon, entries.into_entries())) }
            }
            Found::File(size) => {
                if how.directory() {
                    let kind = if follow { "stat" } else { "lstat" };
                    self.record(Self::subject(kind, &rel), Some(stat_digest(Filetype::RegularFile, size)));
                    return Ok(Err(Errno::NOTDIR));
                }
                let Some(bytes) = self.package.files.bytes(&rel).map_err(|why| self.refuse(why))? else {
                    // A later absent path would return NOENT, not this run's IO.
                    // No single read can witness the change between stat and read.
                    return Err(self.refuse(format!("file changed while opening {}", rel.display())));
                };
                self.record(Self::subject("file", &rel), Some(digest(&bytes)));
                Opened { bytes, pos: 0, rights_base, rights_inheriting, dir: None }
            }
            Found::Link(size) => {
                self.record(Self::subject("lstat", &rel), Some(stat_digest(Filetype::SymbolicLink, size)));
                return Ok(Err(Errno::LOOP));
            }
            Found::Loop => {
                self.record(Self::subject("stat", &rel), Some(stat_digest(Filetype::Unknown, 0)));
                return Ok(Err(Errno::LOOP));
            }
        };
        vfs::insert(&mut self.files, opened)
    }

    fn path_stat(&mut self, at: u32, path: &[u8], follow: bool) -> Answer<Filestat> {
        let (rel, _) = match self.resolve_at(at, path, RIGHT_PATH_FILESTAT_GET, None)? {
            Ok(resolved) => resolved,
            Err(errno) => return Ok(Err(errno)),
        };
        if rel.as_os_str().is_empty() {
            return Ok(Ok(filestat(Filetype::Directory, 0)));
        }
        let follow = follow || path.ends_with(b"/");
        let found = match self.found(&rel, follow)? {
            Some(Found::Folder) => Some((Filetype::Directory, 0)),
            Some(Found::File(size)) => Some((Filetype::RegularFile, size)),
            Some(Found::Link(size)) => Some((Filetype::SymbolicLink, size)),
            Some(Found::Loop) => {
                self.record(Self::subject("stat", &rel), Some(stat_digest(Filetype::Unknown, 0)));
                return Ok(Err(Errno::LOOP));
            }
            None => None,
        };
        let kind = if follow { "stat" } else { "lstat" };
        self.record(Self::subject(kind, &rel), found.map(|(filetype, size)| stat_digest(filetype, size)));
        Ok(match found {
            Some((filetype, size)) => Ok(filestat(filetype, size)),
            None => Err(Errno::NOENT),
        })
    }

    fn dir_entry(&mut self, fd: u32, cookie: u64) -> Answer<Option<Dirent<'_>>> {
        let Some(file) = vfs::opened(&mut self.files, fd) else { return Ok(Err(Errno::BADF)) };
        let Some((_, entries)) = &file.dir else { return Ok(Err(Errno::NOTDIR)) };
        let Ok(index) = usize::try_from(cookie) else { return Ok(Ok(None)) };
        Ok(Ok(entries.get(index).map(|(name, filetype)| Dirent { ino: 0, filetype: *filetype, name })))
    }

    fn poll_oneoff(&mut self) -> Stop {
        Stop("waited (`poll_oneoff`, as `thread::sleep` does), which an expansion may not".to_owned())
    }

    fn exit(&mut self, code: u32) -> Stop {
        Stop(format!("exited with code {code} (`std::process::exit`), which an expansion may not"))
    }
}

#[cfg(test)]
mod seen_tests {
    use crate::TestValue as _;
    use super::{Arc, Files, ListedBytes, Package, Path, PathBuf, Sandbox, ScriptRoot};
    use crate::package_env::PackageEnv;

    fn wrap(pkg: Package) -> Sandbox {
        Sandbox::new(Arc::new(pkg))
    }

    #[test]
    fn refuse_invalid_components_in_guest_and_replayed_paths() {
        let package = Package::new(Files::Listed(Arc::from([])), PackageEnv::default()).required("package");
        for path in ["/package/../package/file", "/other/../package/file", "/package/x\0y", "/package/a\nb", "/package/C:/file"] {
            let mut sandbox = wrap(package.clone());
            assert!(sandbox.track_path(path).is_err(), "{path:?}");
            assert!(matches!(sandbox.refused, Some((blaze_expand::ProcLimit::Paths, _))));
        }
        for subject in ["file:/absolute", "stat:../file", "dir:C:/folder", "lstat:x\0y", "file-hex:2e2e2f78"] {
            assert!(super::answer_now(&package, subject).is_err(), "{subject:?}");
        }
        assert_eq!(super::answer_now(&package, "file:ordinary"), Ok(None));
    }

    #[cfg(feature = "runtime")]
    #[test]
    fn enumeration_and_relative_lookup_invalidate_when_the_package_changes() {
        let package = Package::new(Files::Listed(Arc::from([])), PackageEnv::default()).required("package");
        let mut sandbox = wrap(package.clone());
        assert!(sandbox.track_env_names().env_names().eq(["CARGO_MANIFEST_DIR", "CARGO_MANIFEST_PATH"]));
        assert!(matches!(sandbox.comptime_look(b"later", super::ComptimeWant::Read), Ok(super::ComptimeFound::NotFound)));
        assert!(matches!(sandbox.comptime_look(b"other", super::ComptimeWant::List), Ok(super::ComptimeFound::NotFound)));
        let changed = Package::new(
            Files::Listed(Arc::from([
                ("later/child".into(), ListedBytes::Static(b"")),
                ("other".into(), ListedBytes::Static(b"")),
            ])),
            PackageEnv::set_only(vec![("ADDED".to_owned(), String::new())]).required("env"),
        ).required("changed package");
        for subject in ["env-names:", "stat:later", "stat:other"] {
            let read = sandbox.reads.iter().find(|r| r.subject == subject).required("recorded");
            assert_eq!(super::answer_now(&package, subject), Ok(read.digest));
            assert_ne!(super::answer_now(&changed, subject), Ok(read.digest));
        }
        assert!(sandbox.reads.iter().any(|r| r.subject == "env:CARGO_MANIFEST_DIR"));
    }

    /// D96 (3): a member's macro runs in `/workspace/<dir>` and opens its workspace's files by
    /// their path from the workspace's folder; `/package` is not its tree. A dependency's runs
    /// in `/package`. The cargo book: "CARGO_MANIFEST_DIR — The directory containing the
    /// manifest of your package." No macro runs (plan only). Expected line:
    /// `test sandbox::seen_tests::a_member_s_macro_runs_in_its_workspace_dir ... ok`.
    #[test]
    fn a_member_s_macro_runs_in_its_workspace_dir() {
        let root = ScriptRoot::member("crates/m").unwrap_or_else(|e| panic!("{e}"));
        let workspace = super::seen_env::tests::workspace();
        let member = Package::new(Files::Member { workspace: workspace.clone(), root }, PackageEnv::default()).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(member.cwd(), "/workspace/crates/m");
        let dependency = Package::new(
            Files::Listed(Arc::from([("src/lib.rs".into(), ListedBytes::Static(b""))])),
            PackageEnv::default(),
        )
        .unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(dependency.cwd(), "/package");
        let mut sandbox = wrap(member);
        assert_eq!(
            sandbox.resolve_at(crate::vfs::ROOT_FD, b"/workspace/crates/m/Cargo.toml", super::RIGHT_PATH_OPEN, None).ok().and_then(Result::ok).map(|(p, _)| p),
            Some(PathBuf::from("crates/m/Cargo.toml"))
        );
        assert_eq!(
            sandbox.resolve_at(crate::vfs::ROOT_FD, b"workspace/Cargo.toml", super::RIGHT_PATH_OPEN, None).ok().and_then(Result::ok).map(|(p, _)| p),
            Some(PathBuf::from("Cargo.toml"))
        );
        assert!(sandbox.resolve_at(crate::vfs::ROOT_FD, b"/package/Cargo.toml", super::RIGHT_PATH_OPEN, None).is_err(), "a member's macro is not served /package");
        std::fs::remove_dir_all(workspace).required("remove test workspace");
        let mut dep = wrap(dependency);
        assert_eq!(
            dep.resolve_at(crate::vfs::ROOT_FD, b"/package/src/lib.rs", super::RIGHT_PATH_OPEN, None).ok().and_then(Result::ok).map(|(p, _)| p),
            Some(PathBuf::from("src/lib.rs"))
        );
        assert!(dep.resolve_at(crate::vfs::ROOT_FD, b"/workspace/x", super::RIGHT_PATH_OPEN, None).is_err());

        // Package-local submodules in `Files::Listed` appear as directories in parent listings
        // and fail closed on find/bytes/listing.
        let oid = [0xcd; 20];
        let with_sub = Files::Listed(Arc::from([
            ("Cargo.toml".into(), ListedBytes::Static(b"[package]\n")),
            ("v8".into(), ListedBytes::Submodule(oid)),
        ]));
        assert!(with_sub.bytes(Path::new("Cargo.toml")).required("manifest").is_some());
        let (_, root_list) = with_sub.listing(Path::new("")).required("root listing");
        assert!(root_list.as_slice().iter().any(|(name, ft)| name.as_slice() == b"v8" && *ft == crate::vfs::Filetype::Directory));
        for bad in ["v8", "v8/include/v8.h"] {
            let bad_p = Path::new(bad);
            assert!(with_sub.find(bad_p, true).is_err(), "{bad} find must fail closed");
            assert!(with_sub.find(bad_p, false).is_err(), "{bad} lstat find must fail closed");
            assert!(with_sub.bytes(bad_p).is_err(), "{bad} bytes must fail closed");
            assert!(with_sub.listing(bad_p).is_err(), "{bad} listing must fail closed");
        }
        let sub_pkg = Package::new(with_sub, PackageEnv::default()).unwrap_or_else(|e| panic!("{e}"));
        assert!(super::answer_now(&sub_pkg, "file:v8/include/v8.h").is_err(), "answer_now file must propagate submodule refusal");
        assert!(super::answer_now(&sub_pkg, "dir:v8").is_err(), "answer_now dir must propagate submodule refusal");
        assert!(super::answer_now(&sub_pkg, "stat:v8").is_err(), "answer_now stat must propagate submodule refusal");
        assert!(super::answer_now(&sub_pkg, "lstat:v8").is_err(), "answer_now lstat must propagate submodule refusal");
    }

    /// MX (2026-11-17): every proc-macro call written in a workspace member at a non-empty dir
    /// was refused, `Limit(Paths)` (port27/mini/serde: `crates/app` deriving `Serialize`; tempo:
    /// 321 call groups), while the same crate as a root package expanded. The command serves a
    /// member's workspace from the checkout as `FetchEnv::checkout` names it, `""` when blaze
    /// runs in the workspace's root (blaze-cli proc_callers.rs `shown`), and the shim, at each
    /// call, enters `CARGO_MANIFEST_DIR` (`std::env::set_current_dir("/workspace/<dir>")`, which
    /// wasi-libc's `chdir` asks as `path_filestat_get(root fd, "workspace/<dir>")`). For dir `""`
    /// that stat is the tree's root and asks no file; for `crates/app` it asked `Files::real`,
    /// whose `canonicalize("")` is `ENOENT`: refused. The Reference, "Procedural Macros": a proc
    /// macro is run on the crate that invokes it; cargo's `CARGO_MANIFEST_DIR` is "the directory
    /// containing the manifest of your package", wherever the package is in its workspace.
    ///
    /// Here the workspace is `""` as the command gives it: cargo runs a test in its package's
    /// folder (crates/blaze-proc-macro), so the member is its `src`. The shim's calls, in order:
    /// the stat of the member's folder, an open of a file the macro names relative to it (as
    /// wasi-libc joins it to its cwd), a stat of the member's folder by its absolute path.
    /// CONTROLS: a path above the workspace is still refused by name, as the macro wrote it;
    /// with `Files::real`'s `""` arm taken out the first assertion fails with "cannot be
    /// resolved". Expected line:
    /// `test sandbox::seen_tests::a_member_of_a_checkout_named_here_is_entered_and_read ... ok`.
    #[test]
    fn a_member_of_a_checkout_named_here_is_entered_and_read() {
        use crate::vfs::{Filetype, Open, ROOT_FD, System};
        let root = ScriptRoot::member("src").unwrap_or_else(|e| panic!("{e}"));
        let member = Package::new(Files::Member { workspace: PathBuf::new(), root }, PackageEnv::default()).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(member.cwd(), "/workspace/src");
        let mut sandbox = wrap(member);
        let entered = sandbox.path_stat(ROOT_FD, b"workspace/src", true);
        assert!(
            matches!(&entered, Ok(Ok(stat)) if stat.filetype == Filetype::Directory),
            "the shim's chdir into the member's folder: {:?}, refused {:?}",
            entered.as_ref().map_err(|stop| &stop.0).map(|it| it.as_ref().map(|s| s.filetype)),
            sandbox.refused
        );
        let how = Open { dirflags: 1, oflags: 0, rights_base: 1 << 1, rights_inheriting: 0, fdflags: 0 };
        let fd = sandbox.open(ROOT_FD, b"workspace/src/sandbox.rs", how);
        let Ok(Ok(fd)) = fd else { panic!("the member's file: {:?}, refused {:?}", fd.map_err(|stop| stop.0), sandbox.refused) };
        let mut head = [0u8; 3];
        assert!(matches!(sandbox.read(fd, &mut head), Ok(Ok(3))));
        assert_eq!(&head, b"//!", "the member's own file is read");
        assert!(matches!(sandbox.path_stat(ROOT_FD, b"/workspace/src", true), Ok(Ok(_))));
        assert!(sandbox.refused.is_none(), "{:?}", sandbox.refused);
        // The controls: climbing out of the workspace is refused, naming the path as written.
        let above = sandbox.path_stat(ROOT_FD, b"/workspace/../etc/passwd", true);
        let Err(stop) = above else { panic!("a path above the workspace was answered") };
        assert!(stop.0.contains("/workspace/../etc/passwd") && stop.0.contains("outside /workspace"), "{}", stop.0);
        assert!(!stop.0.contains(env!("CARGO_MANIFEST_DIR")), "the words hold no path of this machine: {}", stop.0);
    }
}

#[cfg(test)]
mod dir_fd_tests {
    use crate::TestValue as _;
    use core::str::from_utf8;
    use core::sync::atomic::{AtomicU32, Ordering};
    use std::{env, process};
    #[cfg(unix)]
    use std::os::unix::fs::symlink;

    use blaze_expand::ProcLimit;
    use crate::guarded::Scratch;
    use crate::vfs::{Errno, Filetype, Open, ROOT_FD, System};

    #[cfg(unix)]
    use super::{OsStr, OsStrExt};
    use super::{Arc, Files, ListedBytes, Package, PathBuf, RIGHT_PATH_FILESTAT_GET, RIGHT_PATH_OPEN, Sandbox, ScriptRoot, answer_now, fs};
    use crate::package_env::PackageEnv;

    const RIGHT_FD_READ: u64 = 1 << 1;
    const RIGHT_FD_READDIR: u64 = 1 << 14;
    const READ_ONLY: Open = Open {
        dirflags: 1,
        oflags: 0,
        rights_base: RIGHT_FD_READ | RIGHT_PATH_OPEN | RIGHT_FD_READDIR | RIGHT_PATH_FILESTAT_GET,
        rights_inheriting: u64::MAX,
        fdflags: 0,
    };
    const WRITE_ONLY: Open = Open { dirflags: 1, oflags: 1, rights_base: 1 << 6, rights_inheriting: 0, fdflags: 0 };

    type Entry = (Scratch<'static, u8>, Filetype);

    fn read_all(sandbox: &mut Sandbox, fd: u32) -> Scratch<'static, u8> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut out = with alloc = alloc { Scratch::new() };
        let mut buf = [0u8; 64];
        loop {
            match sandbox.read(fd, &mut buf) {
                Ok(Ok(0)) => return out,
                Ok(Ok(n)) => {
                    with alloc = alloc { out.extend_from_slice(&buf[..n]); }
                }
                other => panic!("unexpected read result: {other:?}"),
            }
        }
    }

    fn collect_dir_entries(sandbox: &mut Sandbox, fd: u32) -> Scratch<'static, Entry> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut out = with alloc = alloc { Scratch::new() };
        let mut cookie = 0u64;
        loop {
            match sandbox.dir_entry(fd, cookie) {
                Ok(Ok(Some(ent))) => {
                    with alloc = alloc {
                        let mut name = Scratch::new();
                        name.extend_from_slice(ent.name);
                        out.push((name, ent.filetype));
                    }
                    cookie += 1;
                }
                Ok(Ok(None)) => return out,
                Ok(Err(errno)) => panic!("unexpected dir_entry errno: {errno:?}"),
                Err(stop) => panic!("unexpected dir_entry stop: {stop}"),
            }
        }
    }

    fn assert_entries(actual: &[Entry], expected: &[(&[u8], Filetype)]) {
        assert_eq!(actual.len(), expected.len(), "expected entries: {expected:?}");
        for ((name, ft), (exp_name, exp_ft)) in actual.iter().zip(expected.iter()) {
            assert_eq!(name.as_slice(), *exp_name);
            assert_eq!(ft, exp_ft);
        }
    }

    struct TempTree {
        base: PathBuf,
        ws: PathBuf,
    }

    impl Drop for TempTree {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.base);
        }
    }

    fn make_workspace(tag: &str) -> TempTree {
        static COUNT: AtomicU32 = AtomicU32::new(0);
        let n = COUNT.fetch_add(1, Ordering::Relaxed);
        let base = env::temp_dir().join(format!("blaze-sandbox-dirfd-{}-{tag}-{n}", process::id()));
        let _ = fs::remove_dir_all(&base);
        let ws = base.join("ws");
        fs::create_dir_all(base.join("outside")).required("outside dir");
        fs::write(base.join("outside/secret.txt"), b"top-secret").required("outside file");
        for (rel, content) in [
            ("Cargo.toml", b"[workspace]\nmembers = [\"crates/m\"]\n".as_slice()),
            ("crates/m/Cargo.toml", b"[package]\nname = \"m\"\n".as_slice()),
            ("crates/m/parts/a.rs", b"pub fn a() {}\n".as_slice()),
            ("crates/m/parts/sub/b.rs", b"pub fn b() {}\n".as_slice()),
            ("crates/m/parts/sub/deep/c.rs", b"pub fn c() {}\n".as_slice()),
        ] {
            let at = ws.join(rel);
            fs::create_dir_all(at.parent().required("parent")).required("dir");
            fs::write(&at, content).required("file");
        }
        #[cfg(unix)]
        {
            symlink("sub/b.rs", ws.join("crates/m/parts/inside_link")).required("inside symlink");
            symlink("../../../../outside/secret.txt", ws.join("crates/m/parts/escape")).required("escape symlink");
        }
        TempTree { base, ws }
    }

    fn member_sandbox_at(workspace: PathBuf) -> (Arc<Package>, Sandbox) {
        let root = ScriptRoot::member("crates/m").unwrap_or_else(|e| panic!("{e}"));
        let pkg = Arc::new(Package::new(Files::Member { workspace, root }, PackageEnv::default()).unwrap_or_else(|e| panic!("{e}")));
        let sandbox = Sandbox::new(Arc::clone(&pkg));
        (pkg, sandbox)
    }

    fn member_sandbox(tree: &TempTree) -> (Arc<Package>, Sandbox) {
        member_sandbox_at(tree.ws.clone())
    }

    #[test]
    fn listing_requires_an_existing_directory() {
        let tree = make_workspace("listing");
        let (pkg, _) = member_sandbox(&tree);
        for rel in ["missing", "Cargo.toml"] {
            assert!(super::listing(&tree.ws.join(rel)).is_err());
            assert!(pkg.files.listing(super::Path::new(rel)).is_err());
        }
    }

    #[cfg(unix)]
    #[test]
    fn invalid_directory_paths_cannot_be_empty_listings() {
        let (listed, _) = listed_sandbox(&[("dir/file", b"")]);
        assert!(listed.files.listing(super::Path::new(OsStr::from_bytes(b"\xff"))).is_err());
        assert!(listed.files.listing(super::Path::new("missing")).is_err());
        let tree = make_workspace("listing_loop");
        symlink("cycle", tree.ws.join("cycle")).required("cyclic symlink");
        let (pkg, _) = member_sandbox(&tree);
        assert!(pkg.files.listing(super::Path::new("cycle")).is_err());
    }

    #[test]
    fn incomplete_directory_never_yields_a_listing() {
        use super::{Error, ErrorKind, collect_complete_listing};

        let inspect = |name| Ok(([name].to_vec(), Filetype::RegularFile));
        let dir = [Ok(b'a'), Err(Error::from(ErrorKind::Interrupted)), Ok(b'c')];
        assert!(matches!(collect_complete_listing(dir, inspect), Err(e) if e.kind() == ErrorKind::Interrupted));

        let dir = [Ok(b'a'), Ok(b'b'), Ok(b'c')];
        let result = collect_complete_listing(dir, |name| {
            if name == b'b' { Err(Error::from(ErrorKind::PermissionDenied)) } else { inspect(name) }
        });
        assert!(matches!(result, Err(e) if e.kind() == ErrorKind::PermissionDenied));
    }

    #[cfg(unix)]
    #[test]
    fn unreadable_directory_cannot_record_a_digest() {
        use std::os::unix::fs::PermissionsExt;

        struct RestorePerms<'a> {
            path: &'a super::Path,
            perms: fs::Permissions,
        }
        impl Drop for RestorePerms<'_> {
            fn drop(&mut self) {
                let _ = fs::set_permissions(self.path, self.perms.clone());
            }
        }

        let tree = make_workspace("unreadable");
        let (pkg, mut sandbox) = member_sandbox(&tree);
        let rel = super::Path::new("crates/m/parts");
        let dir = tree.ws.join(rel);
        let saved = fs::metadata(&dir).required("metadata").permissions();
        fs::set_permissions(&dir, fs::Permissions::from_mode(0)).required("deny directory reads");
        let restore = RestorePerms { path: &dir, perms: saved };
        let readable = fs::read_dir(&dir).is_ok();
        let listing = super::listing(&dir);
        let files = pkg.files.listing(rel);
        let digest = answer_now(&pkg, "dir:crates/m/parts");
        let opened = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY);
        drop(restore);
        if readable {
            return; // Privileged users can still enumerate the directory.
        }
        assert!(listing.is_err());
        assert!(files.is_err());
        assert!(digest.is_err());
        assert!(opened.is_err());
        assert!(!sandbox.reads.iter().any(|r| r.subject == "dir:crates/m/parts"));
    }

    fn listed_sandbox(entries: &[(&str, &'static [u8])]) -> (Arc<Package>, Sandbox) {
        let listed = Files::Listed(entries.iter().map(|&(p, b)| (p.into(), ListedBytes::Static(b))).collect());
        let pkg = Arc::new(Package::new(listed, PackageEnv::default()).unwrap_or_else(|e| panic!("{e}")));
        let sandbox = Sandbox::new(Arc::clone(&pkg));
        (pkg, sandbox)
    }

    /// Positive: open a directory via `ROOT_FD`, iterate `fd_readdir`, then call `path_stat` and
    /// `open` relative to the opened dir fd on a child file and nested subdirectories
    /// (`dir_fd -> sub_fd -> deep_fd -> c.rs`), verifying bytes AND Rule 21 recorded read parity.
    #[test]
    fn dir_fd_readdir_stat_and_nested_open_record_normalized_reads() {
        let tree = make_workspace("pos");
        let (pkg, mut sandbox) = member_sandbox(&tree);

        let dir_fd = sandbox
            .open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY)
            .required("not stopped")
            .required("parts dir opens");
        let entries = collect_dir_entries(&mut sandbox, dir_fd);
        assert!(entries.as_slice().iter().any(|(name, ft)| name.as_slice() == b"a.rs" && *ft == Filetype::RegularFile));
        assert!(entries.as_slice().iter().any(|(name, ft)| name.as_slice() == b"sub" && *ft == Filetype::Directory));

        // Child file: path_stat + open relative to dir_fd
        let a_stat = sandbox.path_stat(dir_fd, b"a.rs", false).required("not stopped").required("a.rs stat");
        assert_eq!(a_stat.filetype, Filetype::RegularFile);
        assert_eq!(a_stat.size, u64::try_from(b"pub fn a() {}\n".len()).required("file length"));
        let a_fd = sandbox.open(dir_fd, b"a.rs", READ_ONLY).required("not stopped").required("a.rs open");
        assert_eq!(read_all(&mut sandbox, a_fd).as_slice(), b"pub fn a() {}\n");

        // Nested subdir: dir_fd -> sub_fd -> b.rs AND sub_fd -> deep_fd -> c.rs
        let sub_stat = sandbox.path_stat(dir_fd, b"sub", false).required("not stopped").required("sub stat");
        assert_eq!(sub_stat.filetype, Filetype::Directory);
        let sub_fd = sandbox.open(dir_fd, b"sub", READ_ONLY).required("not stopped").required("sub open");
        let sub_entries = collect_dir_entries(&mut sandbox, sub_fd);
        assert_entries(sub_entries.as_slice(), &[(b"b.rs", Filetype::RegularFile), (b"deep", Filetype::Directory)]);

        let b_fd = sandbox.open(sub_fd, b"b.rs", READ_ONLY).required("not stopped").required("b.rs open");
        assert_eq!(read_all(&mut sandbox, b_fd).as_slice(), b"pub fn b() {}\n");

        let deep_fd = sandbox.open(sub_fd, b"deep", READ_ONLY).required("not stopped").required("deep open");
        let c_stat = sandbox.path_stat(deep_fd, b"c.rs", true).required("not stopped").required("c.rs stat");
        assert_eq!(c_stat.filetype, Filetype::RegularFile);
        assert_eq!(c_stat.size, u64::try_from(b"pub fn c() {}\n".len()).required("file length"));
        let c_fd = sandbox.open(deep_fd, b"c.rs", READ_ONLY).required("not stopped").required("c.rs open");
        assert_eq!(read_all(&mut sandbox, c_fd).as_slice(), b"pub fn c() {}\n");

        // Inside-workspace symlink relative to dir_fd succeeds and records normalized path.
        #[cfg(unix)]
        {
            let link_fd = sandbox.open(dir_fd, b"inside_link", READ_ONLY).required("not stopped").required("inside symlink");
            assert_eq!(read_all(&mut sandbox, link_fd).as_slice(), b"pub fn b() {}\n");
        }

        // Absent child file/stat relative to dir_fd returns ENOENT and records type-sensitive absence.
        assert_eq!(sandbox.open(dir_fd, b"missing.rs", READ_ONLY).required("not stopped"), Err(Errno::NOENT));
        assert_eq!(sandbox.path_stat(dir_fd, b"missing_stat.rs", true).required("not stopped"), Err(Errno::NOENT));

        // Normalized read tracking and Rule 21 `answer_now` parity.
        for expected in [
            "dir:crates/m/parts",
            "lstat:crates/m/parts/a.rs",
            "file:crates/m/parts/a.rs",
            "lstat:crates/m/parts/sub",
            "dir:crates/m/parts/sub",
            "file:crates/m/parts/sub/b.rs",
            "dir:crates/m/parts/sub/deep",
            "stat:crates/m/parts/sub/deep/c.rs",
            "file:crates/m/parts/sub/deep/c.rs",
            "stat:crates/m/parts/missing.rs",
            "stat:crates/m/parts/missing_stat.rs",
        ] {
            assert!(sandbox.reads.iter().any(|r| r.subject == expected), "missing recorded read {expected:?} in {:?}", sandbox.reads);
        }
        for read in &sandbox.reads {
            assert_eq!(
                answer_now(&pkg, &read.subject),
                Ok(read.digest),
                "answer_now parity mismatch for {}",
                read.subject
            );
        }
        assert!(sandbox.refused.is_none(), "{:?}", sandbox.refused);
    }

    /// Positive: opening `"."` at the mount root (via `ROOT_FD` and via an open root dir fd where
    /// `folder` is empty) and relative to a subdirectory fd works cleanly on `Files::Listed`,
    /// while `open(ROOT_FD, b".")` stays refused (outside `/package`).
    #[test]
    fn dot_open_and_stat_work_at_mount_root_and_subdir_fd() {
        let (pkg, mut sandbox) = listed_sandbox(&[
            ("Cargo.toml", b"[package]\nname = \"dep\"\n"),
            ("src/lib.rs", b"pub mod sub;\n"),
            ("src/sub/mod.rs", b"pub const X: u32 = 1;\n"),
        ]);

        // Opening `/package/.` via ROOT_FD opens the package root (folder == "").
        let root_fd = sandbox.open(ROOT_FD, b"/package/.", READ_ONLY).required("not stopped").required("package/. opens");
        let root_entries = collect_dir_entries(&mut sandbox, root_fd);
        let expected: &[(&[u8], Filetype)] = &[(b"Cargo.toml", Filetype::RegularFile), (b"src", Filetype::Directory)];
        assert_entries(root_entries.as_slice(), expected);

        // Opening and statting "." relative to the root dir fd (empty folder).
        let dot_root_fd = sandbox.open(root_fd, b".", READ_ONLY).required("not stopped").required("root_fd . opens");
        assert_entries(collect_dir_entries(&mut sandbox, dot_root_fd).as_slice(), expected);
        let dot_root_stat = sandbox.path_stat(root_fd, b".", true).required("not stopped").required("root_fd . stat");
        assert_eq!(dot_root_stat.filetype, Filetype::Directory);

        let manifest_fd = sandbox.open(root_fd, b"Cargo.toml", READ_ONLY).required("not stopped").required("Cargo.toml");
        assert_eq!(read_all(&mut sandbox, manifest_fd).as_slice(), b"[package]\nname = \"dep\"\n");

        // Opening and statting "." relative to a subdirectory fd, plus nested traversal.
        let src_fd = sandbox.open(root_fd, b"src", READ_ONLY).required("not stopped").required("src opens");
        let dot_src_fd = sandbox.open(src_fd, b".", READ_ONLY).required("not stopped").required("src_fd . opens");
        assert_entries(
            collect_dir_entries(&mut sandbox, dot_src_fd).as_slice(),
            &[(b"lib.rs", Filetype::RegularFile), (b"sub", Filetype::Directory)],
        );
        let dot_src_stat = sandbox.path_stat(src_fd, b".", true).required("not stopped").required("src_fd . stat");
        assert_eq!(dot_src_stat.filetype, Filetype::Directory);

        let sub_fd = sandbox.open(src_fd, b"sub", READ_ONLY).required("not stopped").required("sub opens");
        let mod_fd = sandbox.open(sub_fd, b"mod.rs", READ_ONLY).required("not stopped").required("mod.rs opens");
        assert_eq!(read_all(&mut sandbox, mod_fd).as_slice(), b"pub const X: u32 = 1;\n");

        // `answer_now` parity for all recorded reads.
        for read in &sandbox.reads {
            assert_eq!(answer_now(&pkg, &read.subject), Ok(read.digest), "parity for {}", read.subject);
        }

        // Control: `ROOT_FD` itself is `/`, outside `/package`, so `open(ROOT_FD, b".")` stays refused.
        let Err(stop) = sandbox.open(ROOT_FD, b".", READ_ONLY) else {
            panic!("opening `/` via ROOT_FD `.` must be refused");
        };
        assert!(stop.0.contains("outside /package"), "{}", stop.0);
        assert!(matches!(sandbox.refused, Some((ProcLimit::Paths, _))));
    }

    /// Negative security controls: invalid/closed fd (`BADF`), regular file fd (`NOTDIR`),
    /// empty path (`NOENT`), write flags (`ROFS`), `..` traversal outside workspace, absolute
    /// path via subdir fd, and symlink inside subdir pointing outside workspace are all blocked.
    #[test]
    fn dir_fd_negative_security_controls() {
        let tree = make_workspace("neg");
        let ws_str = tree.ws.to_string_lossy().into_owned();

        // 1. Invalid, stdio, and closed fds -> Errno::BADF; regular file fd -> Errno::NOTDIR;
        //    empty path -> Errno::NOENT; write flags -> Errno::ROFS.
        {
            let (_pkg, mut sandbox) = member_sandbox(&tree);
            for bad_fd in [0, 1, 2, 99] {
                assert_eq!(sandbox.open(bad_fd, b"a.rs", READ_ONLY).required("not stopped"), Err(Errno::BADF));
                assert_eq!(sandbox.path_stat(bad_fd, b"a.rs", true).required("not stopped"), Err(Errno::BADF));
            }
            let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).required("not stopped").required("dir");
            let file_fd = sandbox.open(dir_fd, b"a.rs", READ_ONLY).required("not stopped").required("file");

            // Regular file fd used as dir fd -> NOTDIR.
            assert_eq!(sandbox.open(file_fd, b"b.rs", READ_ONLY).required("not stopped"), Err(Errno::NOTDIR));
            assert_eq!(sandbox.path_stat(file_fd, b"b.rs", true).required("not stopped"), Err(Errno::NOTDIR));

            // Empty path on dir fd -> NOENT; write flags on dir fd -> ROFS.
            assert_eq!(sandbox.open(dir_fd, b"", READ_ONLY).required("not stopped"), Err(Errno::NOENT));
            assert_eq!(sandbox.path_stat(dir_fd, b"", true).required("not stopped"), Err(Errno::NOENT));
            assert_eq!(sandbox.open(dir_fd, b"a.rs", WRITE_ONLY).required("not stopped"), Err(Errno::ROFS));

            // Closed dir fd -> BADF.
            assert_eq!(sandbox.close(dir_fd).required("not stopped"), Ok(()));
            assert_eq!(sandbox.open(dir_fd, b"a.rs", READ_ONLY).required("not stopped"), Err(Errno::BADF));
            assert_eq!(sandbox.path_stat(dir_fd, b"a.rs", true).required("not stopped"), Err(Errno::BADF));
            assert!(sandbox.refused.is_none());
        }

        // 2. Path traversal (`..`) escaping `/workspace` via subdir fd -> refused with ProcLimit::Paths.
        for escape_path in [b"../../../../outside/secret.txt".as_slice(), b"../../../../../../../etc/passwd".as_slice()] {
            let (_pkg, mut sandbox) = member_sandbox(&tree);
            let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).required("not stopped").required("dir");
            let Err(open_stop) = sandbox.open(dir_fd, escape_path, READ_ONLY) else {
                panic!("traversal open {:?} must be refused", from_utf8(escape_path));
            };
            assert!(!open_stop.0.contains(&ws_str), "must not leak host path: {}", open_stop.0);
            assert!(matches!(sandbox.refused, Some((ProcLimit::Paths, _))));

            let (_pkg, mut sandbox) = member_sandbox(&tree);
            let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).required("not stopped").required("dir");
            let Err(stat_stop) = sandbox.path_stat(dir_fd, escape_path, true) else {
                panic!("traversal stat {:?} must be refused", from_utf8(escape_path));
            };
            assert!(!stat_stop.0.contains(&ws_str), "must not leak host path: {}", stat_stop.0);
            assert!(matches!(sandbox.refused, Some((ProcLimit::Paths, _))));
        }

        // 3. Traversal escaping `/workspace` from root dir fd (`folder == ""`) -> refused.
        {
            let (_pkg, mut sandbox) = member_sandbox(&tree);
            let root_dir_fd = sandbox.open(ROOT_FD, b"/workspace", READ_ONLY).required("not stopped").required("ws root");
            let Err(stop) = sandbox.open(root_dir_fd, b"../outside/secret.txt", READ_ONLY) else {
                panic!("root dir fd `..` escape must be refused");
            };
            assert!(stop.0.contains("outside /workspace"), "{}", stop.0);
            assert!(matches!(sandbox.refused, Some((ProcLimit::Paths, _))));
        }

        // 4. Absolute paths via subdir fd -> refused (even if pointing under `/workspace`).
        for abs_path in [b"/etc/passwd".as_slice(), b"/workspace/crates/m/parts/a.rs".as_slice()] {
            let (_pkg, mut sandbox) = member_sandbox(&tree);
            let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).required("not stopped").required("dir");
            let Err(open_stop) = sandbox.open(dir_fd, abs_path, READ_ONLY) else {
                panic!("absolute open {:?} via dir_fd must be refused", from_utf8(abs_path));
            };
            assert!(open_stop.0.contains("absolute path"), "{}", open_stop.0);
            assert!(matches!(sandbox.refused, Some((ProcLimit::Paths, _))));

            let (_pkg, mut sandbox) = member_sandbox(&tree);
            let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).required("not stopped").required("dir");
            let Err(stat_stop) = sandbox.path_stat(dir_fd, abs_path, true) else {
                panic!("absolute stat {:?} via dir_fd must be refused", from_utf8(abs_path));
            };
            assert!(stat_stop.0.contains("absolute path"), "{}", stat_stop.0);
            assert!(matches!(sandbox.refused, Some((ProcLimit::Paths, _))));
        }

        // 5. Symlink inside subdir pointing outside workspace accessed via subdir fd:
        //    `open` and `path_stat(..., follow=true)` are refused; `path_stat(..., follow=false)`
        //    preserves final-component symlink metadata without dereferencing the target.
        #[cfg(unix)]
        {
            let (_pkg, mut sandbox) = member_sandbox(&tree);
            let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).required("not stopped").required("dir");
            let Err(stat_stop) = sandbox.path_stat(dir_fd, b"escape", true) else {
                panic!("symlink escape stat (follow=true) must be refused");
            };
            assert!(stat_stop.0.contains("a link out of /workspace"), "{}", stat_stop.0);
            assert!(!stat_stop.0.contains(&ws_str), "must not leak host path: {}", stat_stop.0);
            assert!(matches!(sandbox.refused, Some((ProcLimit::Paths, _))));

            let (_pkg, mut sandbox) = member_sandbox(&tree);
            let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).required("not stopped").required("dir");
            let lstat = sandbox.path_stat(dir_fd, b"escape", false).required("lstat does not dereference target").required("symlink exists");
            assert_eq!(lstat.filetype, Filetype::SymbolicLink);
            assert_eq!(lstat.size, u64::try_from(b"../../../../outside/secret.txt".len()).required("target length"), "WASI lstat size is target pathname byte length");

            let (_pkg, mut sandbox) = member_sandbox(&tree);
            let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).required("not stopped").required("dir");
            let Err(open_stop) = sandbox.open(dir_fd, b"escape", READ_ONLY) else {
                panic!("symlink escape open must be refused");
            };
            assert!(open_stop.0.contains("a link out of /workspace"), "{}", open_stop.0);
            assert!(!open_stop.0.contains(&ws_str), "must not leak host path: {}", open_stop.0);
            assert!(matches!(sandbox.refused, Some((ProcLimit::Paths, _))));
        }
    }

    /// Codex P1: an absent `open` (via `ROOT_FD` or via dir-fd) records a type-sensitive `stat:`
    /// read so that when the absent path later becomes a directory (or file), `answer_now` changes
    /// and invalidates any cached expansion. Likewise `O_DIRECTORY` on a regular file (`NOTDIR`)
    /// records a type-sensitive `stat:` read that changes if replaced by a directory.
    #[test]
    fn absent_open_and_notdir_record_type_sensitive_reads_that_invalidate_on_dir_creation() {
        let tree = make_workspace("absent_becomes_dir");
        let (pkg, mut sandbox) = member_sandbox(&tree);
        let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).required("not stopped").required("dir");

        // Probe absent paths via both dir-fd and ROOT_FD.
        assert_eq!(sandbox.open(dir_fd, b"future_dir", READ_ONLY).required("not stopped"), Err(Errno::NOENT));
        assert_eq!(sandbox.open(ROOT_FD, b"/workspace/crates/m/parts/future_root_dir", READ_ONLY).required("not stopped"), Err(Errno::NOENT));

        // Probe regular file with O_DIRECTORY -> NOTDIR.
        let dir_only = Open { dirflags: 1, oflags: 2, rights_base: 1 << 1, rights_inheriting: 0, fdflags: 0 };
        assert_eq!(sandbox.open(dir_fd, b"a.rs", dir_only).required("not stopped"), Err(Errno::NOTDIR));

        let future_dir_read = sandbox.reads.iter().find(|r| r.subject == "stat:crates/m/parts/future_dir").required("stat read for dir-fd absent open").clone();
        let future_root_read = sandbox.reads.iter().find(|r| r.subject == "stat:crates/m/parts/future_root_dir").required("stat read for ROOT_FD absent open").clone();
        let notdir_read = sandbox.reads.iter().find(|r| r.subject == "stat:crates/m/parts/a.rs").required("stat read for NOTDIR open").clone();
        assert_eq!(future_dir_read.digest, None);
        assert_eq!(future_root_read.digest, None);
        assert!(notdir_read.digest.is_some());
        assert_eq!(answer_now(&pkg, &future_dir_read.subject), Ok(None));
        assert_eq!(answer_now(&pkg, &future_root_read.subject), Ok(None));
        assert_eq!(answer_now(&pkg, &notdir_read.subject), Ok(notdir_read.digest));

        // Turn both absent paths into directories, and replace `a.rs` with a directory.
        fs::create_dir(tree.ws.join("crates/m/parts/future_dir")).required("create future_dir");
        fs::create_dir(tree.ws.join("crates/m/parts/future_root_dir")).required("create future_root_dir");
        fs::remove_file(tree.ws.join("crates/m/parts/a.rs")).required("remove a.rs");
        fs::create_dir(tree.ws.join("crates/m/parts/a.rs")).required("dir at a.rs");

        // Every recorded read must now disagree with `answer_now` (cache invalidation!).
        assert_ne!(answer_now(&pkg, &future_dir_read.subject), Ok(future_dir_read.digest), "absent dir-fd open must invalidate when path becomes a directory");
        assert_ne!(answer_now(&pkg, &future_root_read.subject), Ok(future_root_read.digest), "absent ROOT_FD open must invalidate when path becomes a directory");
        assert_ne!(answer_now(&pkg, &notdir_read.subject), Ok(notdir_read.digest), "NOTDIR open must invalidate when file becomes a directory");
    }

    /// Codex P2 (symlink dir-fd `..` resolution): opening a directory through an in-tree symlink
    /// `alias -> real/sub` stores the canonical in-tree target `crates/m/real/sub` on the opened
    /// dir fd, so `../sibling.txt` resolves to `crates/m/real/sibling.txt` (NOT `crates/m/sibling.txt`),
    /// retargeting `alias` invalidates the `dir:` digest even if the entries are identical, and
    /// `..` climbing out of `/workspace` is still refused.
    #[cfg(unix)]
    #[test]
    fn symlink_dir_fd_resolves_dotdot_from_canonical_target_and_blocks_escapes() {
        let tree = make_workspace("symlink_dirfd");
        let m = tree.ws.join("crates/m");
        fs::create_dir_all(m.join("real/sub")).required("real/sub");
        fs::create_dir_all(m.join("other/sub")).required("other/sub");
        fs::write(m.join("real/sub/item.rs"), b"real item").required("real item");
        fs::write(m.join("other/sub/item.rs"), b"other item").required("other item");
        fs::write(m.join("real/sibling.txt"), b"from-real-sibling").required("real sibling");
        fs::write(m.join("sibling.txt"), b"from-wrong-lexical-sibling").required("lexical sibling");
        symlink("real/sub", m.join("alias")).required("alias symlink");

        let (pkg, mut sandbox) = member_sandbox(&tree);
        let alias_fd = sandbox
            .open(ROOT_FD, b"/workspace/crates/m/alias", READ_ONLY)
            .required("not stopped")
            .required("alias dir opens");

        // `../sibling.txt` relative to `alias` (`-> real/sub`) must read `real/sibling.txt`, NOT `sibling.txt`.
        let sib_fd = sandbox.open(alias_fd, b"../sibling.txt", READ_ONLY).required("not stopped").required("../sibling.txt opens");
        assert_eq!(read_all(&mut sandbox, sib_fd).as_slice(), b"from-real-sibling");
        assert!(
            sandbox.reads.iter().any(|r| r.subject == "file:crates/m/real/sibling.txt"),
            "read key must record resolved target path, got {:?}",
            sandbox.reads
        );
        assert!(
            !sandbox.reads.iter().any(|r| r.subject == "file:crates/m/sibling.txt"),
            "must not read lexical sibling"
        );
        for read in &sandbox.reads {
            assert_eq!(answer_now(&pkg, &read.subject), Ok(read.digest), "parity for {}", read.subject);
        }

        // Retargeting `alias` to `other/sub` (which has the exact same entry name `item.rs`!)
        // must still change `answer_now("dir:crates/m/alias")` so cached expansions invalidate.
        let alias_dir_read = sandbox.reads.iter().find(|r| r.subject == "dir:crates/m/alias").required("dir read").clone();
        fs::remove_file(m.join("alias")).required("unlink alias");
        symlink("other/sub", m.join("alias")).required("retarget alias");
        assert_ne!(
            answer_now(&pkg, &alias_dir_read.subject),
            Ok(alias_dir_read.digest),
            "retargeting directory symlink must invalidate dir read even when listings match"
        );

        // Escape control: climbing past `/workspace` via `alias_fd` (canonical depth 4:
        // `crates/m/real/sub`) is still refused.
        let Err(stop) = sandbox.open(alias_fd, b"../../../../../outside/secret.txt", READ_ONLY) else {
            panic!("escape via symlink dir fd must be refused");
        };
        assert!(stop.0.contains("outside /workspace"), "{}", stop.0);
        assert!(matches!(sandbox.refused, Some((ProcLimit::Paths, _))));
    }

    /// Codex P2 (`follow=false` on `path_stat`): `path_stat(..., follow=false)` preserves
    /// final-component `Filetype::SymbolicLink` for directory symlinks and dangling symlinks
    /// (both via `ROOT_FD` and via dir-fd), while `follow=true` follows directory symlinks to
    /// `Directory`, reports `NOENT` for dangling symlinks, and refuses out-of-tree targets.
    /// Intermediate directory symlinks escaping the tree are refused even when `follow=false`.
    #[cfg(unix)]
    #[test]
    fn path_stat_honors_no_follow_for_dir_and_dangling_symlinks_and_blocks_intermediate_escapes() {
        let tree = make_workspace("nofollow");
        let ws_str = tree.ws.to_string_lossy().into_owned();
        let parts = tree.ws.join("crates/m/parts");
        symlink("sub", parts.join("dir_link")).required("dir symlink");
        symlink("does_not_exist", parts.join("dangling")).required("dangling symlink");
        symlink("../../../../outside", parts.join("out_dir_link")).required("out-of-tree dir symlink");

        let (pkg, mut sandbox) = member_sandbox(&tree);
        let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).required("not stopped").required("dir");

        // `fd_readdir` listing also reports symlinks as `SymbolicLink`, not `Directory`/`RegularFile`.
        let entries = collect_dir_entries(&mut sandbox, dir_fd);
        assert!(entries.as_slice().iter().any(|(n, ft)| n.as_slice() == b"dir_link" && *ft == Filetype::SymbolicLink));
        assert!(entries.as_slice().iter().any(|(n, ft)| n.as_slice() == b"dangling" && *ft == Filetype::SymbolicLink));

        // Directory symlink: follow=false -> SymbolicLink (`lstat:`), follow=true -> Directory (`stat:`).
        let lstat_dir = sandbox.path_stat(dir_fd, b"dir_link", false).required("not stopped").required("dir_link lstat");
        assert_eq!(lstat_dir.filetype, Filetype::SymbolicLink);
        let stat_dir = sandbox.path_stat(dir_fd, b"dir_link", true).required("not stopped").required("dir_link stat");
        assert_eq!(stat_dir.filetype, Filetype::Directory);
        // Same via ROOT_FD.
        let root_lstat_dir = sandbox.path_stat(ROOT_FD, b"/workspace/crates/m/parts/dir_link", false).required("not stopped").required("root dir_link lstat");
        assert_eq!(root_lstat_dir.filetype, Filetype::SymbolicLink);

        // Dangling symlink: follow=false -> SymbolicLink (`lstat:`), follow=true -> NOENT (`stat:`).
        let lstat_dangling = sandbox.path_stat(dir_fd, b"dangling", false).required("not stopped").required("dangling lstat");
        assert_eq!(lstat_dangling.filetype, Filetype::SymbolicLink);
        assert_eq!(sandbox.path_stat(dir_fd, b"dangling", true).required("not stopped"), Err(Errno::NOENT));

        // Verify both `lstat:` and `stat:` subjects are recorded and match `answer_now`.
        for expected in [
            "lstat:crates/m/parts/dir_link",
            "stat:crates/m/parts/dir_link",
            "lstat:crates/m/parts/dangling",
            "stat:crates/m/parts/dangling",
        ] {
            assert!(sandbox.reads.iter().any(|r| r.subject == expected), "missing {expected:?} in {:?}", sandbox.reads);
        }
        for read in &sandbox.reads {
            assert_eq!(answer_now(&pkg, &read.subject), Ok(read.digest), "parity for {}", read.subject);
        }

        // Security control: intermediate out-of-tree directory symlink is STILL refused even with follow=false.
        for follow in [false, true] {
            let (_pkg, mut sb) = member_sandbox(&tree);
            let fd = sb.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).required("not stopped").required("dir");
            let Err(stop) = sb.path_stat(fd, b"out_dir_link/secret.txt", follow) else {
                panic!("intermediate out-of-tree symlink stat (follow={follow}) must be refused");
            };
            assert!(stop.0.contains("a link out of /workspace"), "{}", stop.0);
            assert!(!stop.0.contains(&ws_str), "must not leak host path: {}", stop.0);
            assert!(matches!(sb.refused, Some((ProcLimit::Paths, _))));
        }

        // Security control: crafted `lstat:..` directly into `answer_now` cannot escape `top`.
        assert!(answer_now(&pkg, "lstat:..").is_err(), "crafted `lstat:..` must fail closed");
    }

    /// Codex Round 2 P2 #1 (`O_NOFOLLOW`): opening a symlink via a dir fd with `how.follow() == false`
    /// returns `Errno::LOOP` and records a type-sensitive `lstat:` read, while `how.follow() == true`
    /// reads the target.
    #[cfg(unix)]
    #[test]
    fn open_honors_o_nofollow_on_symlinks_via_dir_fd() {
        let tree = make_workspace("o_nofollow");
        let parts = tree.ws.join("crates/m/parts");
        symlink("sub", parts.join("dir_link")).required("dir symlink");
        symlink("does_not_exist", parts.join("dangling")).required("dangling symlink");

        let (pkg, mut sandbox) = member_sandbox(&tree);
        let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).required("not stopped").required("dir");

        let nofollow = Open { dirflags: 0, ..READ_ONLY };
        // Regular file with O_NOFOLLOW still opens cleanly.
        let reg_fd = sandbox.open(dir_fd, b"a.rs", nofollow).required("not stopped").required("regular file opens with O_NOFOLLOW");
        assert_eq!(read_all(&mut sandbox, reg_fd).as_slice(), b"pub fn a() {}\n");

        // File symlink, directory symlink, and dangling symlink with O_NOFOLLOW all return ELOOP.
        assert_eq!(sandbox.open(dir_fd, b"inside_link", nofollow).required("not stopped"), Err(Errno::LOOP));
        assert_eq!(sandbox.open(dir_fd, b"dir_link", nofollow).required("not stopped"), Err(Errno::LOOP));
        assert_eq!(sandbox.open(dir_fd, b"dangling", nofollow).required("not stopped"), Err(Errno::LOOP));

        // Out-of-tree symlink with O_NOFOLLOW also returns ELOOP without dereferencing the target.
        assert_eq!(sandbox.open(dir_fd, b"escape", nofollow).required("not stopped"), Err(Errno::LOOP));

        // Same in-tree symlink with follow=true succeeds and reads the target.
        let followed_fd = sandbox.open(dir_fd, b"inside_link", READ_ONLY).required("not stopped").required("followed symlink");
        assert_eq!(read_all(&mut sandbox, followed_fd).as_slice(), b"pub fn b() {}\n");

        // Verify type-sensitive `lstat:` reads were recorded and match `answer_now`.
        for expected in ["lstat:crates/m/parts/inside_link", "lstat:crates/m/parts/dir_link", "lstat:crates/m/parts/dangling"] {
            let read = sandbox.reads.iter().find(|r| r.subject == expected).unwrap_or_else(|| panic!("missing {expected}"));
            assert_eq!(answer_now(&pkg, &read.subject), Ok(read.digest), "parity for {expected}");
        }
    }

    /// Codex Round 2 P2 #2 (non-UTF-8 canonical directory target): a UTF-8 symlink pointing to
    /// an in-tree directory whose real name contains non-UTF-8 bytes opens, lists via `fd_readdir`,
    /// resolves children and `..` siblings relative to that dir fd, records hex-encoded subjects
    /// with full `answer_now` parity, and still blocks escapes past `/workspace`.
    #[cfg(unix)]
    #[test]
    fn symlink_to_non_utf8_dir_opens_lists_and_reads_children_via_dir_fd() {
        let tree = make_workspace("non_utf8_dir");
        let m = tree.ws.join("crates/m");
        let non_utf8_parent = m.join(OsStr::from_bytes(b"real_\xff"));
        let non_utf8_sub = non_utf8_parent.join("sub");
        fs::create_dir_all(&non_utf8_sub).required("non-utf8 dir");
        fs::write(non_utf8_sub.join("child.txt"), b"from-non-utf8-child").required("child");
        fs::write(non_utf8_parent.join("sibling.txt"), b"from-non-utf8-sibling").required("sibling");
        symlink(OsStr::from_bytes(b"real_\xff/sub"), m.join("utf8_alias")).required("utf8 symlink to non-utf8 dir");

        let (pkg, mut sandbox) = member_sandbox(&tree);
        let alias_fd = sandbox
            .open(ROOT_FD, b"/workspace/crates/m/utf8_alias", READ_ONLY)
            .required("not stopped")
            .required("utf8 alias to non-utf8 dir opens");

        let entries = collect_dir_entries(&mut sandbox, alias_fd);
        assert_entries(entries.as_slice(), &[(b"child.txt", Filetype::RegularFile)]);

        let child_fd = sandbox.open(alias_fd, b"child.txt", READ_ONLY).required("not stopped").required("child opens");
        assert_eq!(read_all(&mut sandbox, child_fd).as_slice(), b"from-non-utf8-child");

        let sib_fd = sandbox.open(alias_fd, b"../sibling.txt", READ_ONLY).required("not stopped").required("sibling opens");
        assert_eq!(read_all(&mut sandbox, sib_fd).as_slice(), b"from-non-utf8-sibling");

        // All recorded reads (including `-hex:` subjects for non-UTF-8 paths) match `answer_now`.
        assert!(sandbox.reads.iter().any(|r| r.subject.starts_with("file-hex:")), "expected hex subject in {:?}", sandbox.reads);
        for read in &sandbox.reads {
            assert_eq!(answer_now(&pkg, &read.subject), Ok(read.digest), "parity for {}", read.subject);
        }

        // Security control: climbing past `/workspace` from the non-UTF-8 canonical dir is still refused.
        let Err(stop) = sandbox.open(alias_fd, b"../../../../../outside/secret.txt", READ_ONLY) else {
            panic!("escape past /workspace via non-utf8 dir fd must be refused");
        };
        assert!(stop.0.contains("outside /workspace"), "{}", stop.0);
        assert!(matches!(sandbox.refused, Some((ProcLimit::Paths, _))));
    }

    /// Codex Round 2 P2 #3 (WASI descriptor rights): opening a directory with restricted
    /// `rights_base` or `rights_inheriting` retains those limits and returns `Errno::NOTCAPABLE`
    /// when child `open` or `path_stat` exceeds them, while full read-only dir rights succeed.
    #[test]
    fn dir_fd_enforces_base_and_inheriting_wasi_rights() {
        let tree = make_workspace("rights");
        let (_pkg, mut sandbox) = member_sandbox(&tree);

        // 1. Directory opened with only `FD_READDIR` (no `PATH_OPEN`, no `PATH_FILESTAT_GET`):
        //    `dir_entry` works, but child `open` and `path_stat` both fail with `ENOTCAPABLE`.
        let list_only = Open { dirflags: 1, oflags: 0, rights_base: RIGHT_FD_READDIR, rights_inheriting: u64::MAX, fdflags: 0 };
        let list_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", list_only).required("not stopped").required("list_only dir");
        assert!(!collect_dir_entries(&mut sandbox, list_fd).is_empty());
        assert_eq!(sandbox.open(list_fd, b"a.rs", READ_ONLY).required("not stopped"), Err(Errno::NOTCAPABLE));
        assert_eq!(sandbox.path_stat(list_fd, b"a.rs", true).required("not stopped"), Err(Errno::NOTCAPABLE));

        // 2. Directory opened with `PATH_OPEN | PATH_FILESTAT_GET` but `rights_inheriting = 0`:
        //    `path_stat` works, but child `open` requesting `RIGHT_FD_READ` fails with `ENOTCAPABLE`.
        let no_inherit = Open {
            dirflags: 1,
            oflags: 0,
            rights_base: RIGHT_PATH_OPEN | RIGHT_PATH_FILESTAT_GET,
            rights_inheriting: 0,
            fdflags: 0,
        };
        let no_inherit_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", no_inherit).required("not stopped").required("no_inherit dir");
        assert_eq!(sandbox.path_stat(no_inherit_fd, b"a.rs", true).required("not stopped").required("stat ok").filetype, Filetype::RegularFile);
        let read_file = Open { dirflags: 1, oflags: 0, rights_base: RIGHT_FD_READ, rights_inheriting: 0, fdflags: 0 };
        assert_eq!(sandbox.open(no_inherit_fd, b"a.rs", read_file).required("not stopped"), Err(Errno::NOTCAPABLE));

        // 3. Directory opened with `rights_inheriting = RIGHT_PATH_FILESTAT_GET` only:
        //    opening nested `sub` with `RIGHT_PATH_OPEN` fails (`ENOTCAPABLE`), opening `sub`
        //    with `RIGHT_PATH_FILESTAT_GET` succeeds, and `sub` can `path_stat` but not `open`.
        let stat_inherit = Open {
            dirflags: 1,
            oflags: 0,
            rights_base: RIGHT_PATH_OPEN | RIGHT_PATH_FILESTAT_GET,
            rights_inheriting: RIGHT_PATH_FILESTAT_GET,
            fdflags: 0,
        };
        let parent_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", stat_inherit).required("not stopped").required("stat_inherit dir");
        assert_eq!(sandbox.open(parent_fd, b"sub", READ_ONLY).required("not stopped"), Err(Errno::NOTCAPABLE));
        let stat_only_child = Open { dirflags: 1, oflags: 0, rights_base: RIGHT_PATH_FILESTAT_GET, rights_inheriting: RIGHT_PATH_FILESTAT_GET, fdflags: 0 };
        let sub_fd = sandbox.open(parent_fd, b"sub", stat_only_child).required("not stopped").required("sub opens with stat right");
        assert_eq!(sandbox.path_stat(sub_fd, b"b.rs", true).required("not stopped").required("b.rs stat").filetype, Filetype::RegularFile);
        assert_eq!(sandbox.open(sub_fd, b"b.rs", read_file).required("not stopped"), Err(Errno::NOTCAPABLE));

        // 4. Positive: full read-only dir rights succeed across nested opens and stats.
        let full_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).required("not stopped").required("full dir");
        let a_fd = sandbox.open(full_fd, b"a.rs", READ_ONLY).required("not stopped").required("a.rs opens");
        assert_eq!(read_all(&mut sandbox, a_fd).as_slice(), b"pub fn a() {}\n");
        assert!(sandbox.refused.is_none());
    }

    /// Codex Round 3 P2 #1 (`fd_fdstat_get` retained rights): `fd_fdstat` returns the exact
    /// retained `rights_base` and `rights_inheriting` on a restricted directory fd, so a guest
    /// following `wasi_rt::open_under` (`max & dir.rights_inheriting`) succeeds on permitted
    /// children while requesting rights beyond `rights_inheriting` fails with `Errno::NOTCAPABLE`.
    #[test]
    fn fd_fdstat_returns_retained_rights_and_matches_libc_open_under_flow() {
        let tree = make_workspace("fdstat_rights");
        let (_pkg, mut sandbox) = member_sandbox(&tree);

        let root_stat = sandbox.fd_fdstat(ROOT_FD).required("not stopped").required("ROOT_FD fdstat");
        assert_eq!(root_stat.filetype, Filetype::Directory);
        assert_eq!((root_stat.rights_base, root_stat.rights_inheriting), (u64::MAX, u64::MAX));

        let restricted_base = RIGHT_PATH_OPEN | RIGHT_PATH_FILESTAT_GET | RIGHT_FD_READDIR;
        let restricted_inheriting = RIGHT_FD_READ | RIGHT_PATH_FILESTAT_GET;
        let dir_fd = sandbox
            .open(
                ROOT_FD,
                b"/workspace/crates/m/parts",
                Open { dirflags: 1, oflags: 0, rights_base: restricted_base, rights_inheriting: restricted_inheriting, fdflags: 0 },
            )
            .required("not stopped")
            .required("restricted dir opens");

        let dir_stat = sandbox.fd_fdstat(dir_fd).required("not stopped").required("dir_fd fdstat");
        assert_eq!(dir_stat.filetype, Filetype::Directory);
        assert_eq!(dir_stat.rights_base, restricted_base);
        assert_eq!(dir_stat.rights_inheriting, restricted_inheriting);

        // Simulate `wasi_rt::open_under` using the advertised `dir_stat.rights_inheriting`: succeeds!
        let advertised = Open {
            dirflags: 1,
            oflags: 0,
            rights_base: RIGHT_FD_READ & dir_stat.rights_inheriting,
            rights_inheriting: dir_stat.rights_inheriting,
            fdflags: 0,
        };
        let a_fd = sandbox.open(dir_fd, b"a.rs", advertised).required("not stopped").required("advertised child open succeeds");
        assert_eq!(read_all(&mut sandbox, a_fd).as_slice(), b"pub fn a() {}\n");

        let file_stat = sandbox.fd_fdstat(a_fd).required("not stopped").required("file fdstat");
        assert_eq!(file_stat.filetype, Filetype::RegularFile);
        assert_eq!(file_stat.rights_base, RIGHT_FD_READ);
        assert_eq!(file_stat.rights_inheriting, restricted_inheriting);

        // Exceeding `dir_stat.rights_inheriting` (asking for `RIGHT_PATH_OPEN`) fails with NOTCAPABLE.
        let excessive = Open { dirflags: 1, oflags: 0, rights_base: RIGHT_PATH_OPEN, rights_inheriting: 0, fdflags: 0 };
        assert_eq!(sandbox.open(dir_fd, b"sub", excessive).required("not stopped"), Err(Errno::NOTCAPABLE));
    }

    /// Codex Round 3 P2 #2 (symlink length in no-follow stats): `path_stat(..., follow=false)`
    /// preserves the symlink's `meta.len()` (target pathname byte length) and records it in
    /// `lstat:` so retargeting the symlink to a different-length target invalidates `answer_now`.
    #[cfg(unix)]
    #[test]
    fn no_follow_stat_preserves_symlink_target_length_and_invalidates_on_retarget() {
        let tree = make_workspace("lstat_len");
        let parts = tree.ws.join("crates/m/parts");
        symlink("sub", parts.join("var_link")).required("short symlink");

        let (pkg, mut sandbox) = member_sandbox(&tree);
        let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).required("not stopped").required("dir");

        let st1 = sandbox.path_stat(dir_fd, b"var_link", false).required("not stopped").required("lstat short");
        assert_eq!(st1.filetype, Filetype::SymbolicLink);
        assert_eq!(st1.size, u64::try_from(b"sub".len()).required("target length"));

        let read = sandbox.reads.iter().find(|r| r.subject == "lstat:crates/m/parts/var_link").required("lstat read").clone();
        assert_eq!(answer_now(&pkg, &read.subject), Ok(read.digest));

        // Retarget to a different-length target (`sub/deep`): `answer_now` must change!
        fs::remove_file(parts.join("var_link")).required("unlink");
        symlink("sub/deep", parts.join("var_link")).required("longer symlink");
        let st2 = sandbox.path_stat(dir_fd, b"var_link", false).required("not stopped").required("lstat long");
        assert_eq!(st2.filetype, Filetype::SymbolicLink);
        assert_eq!(st2.size, u64::try_from(b"sub/deep".len()).required("target length"));
        assert_ne!(answer_now(&pkg, &read.subject), Ok(read.digest), "lstat digest must change when symlink target length changes");
    }

    /// Codex Round 3 P2 #3 (intermediate symlink before `..` & symlink loops): with
    /// `link -> sub/deep` and a decoy `b.rs` in `parts/`, opening `link/../b.rs` relative to
    /// `parts`'s dir-fd resolves `link` first and reads `sub/b.rs` (NOT `parts/b.rs`), records
    /// both `link:` and `file:` reads with `answer_now` parity, rejects `a.rs/..` with `NOTDIR`,
    /// and returns `Errno::LOOP` on symlink cycles (`loop_a -> loop_b`, `loop_b -> loop_a`).
    #[cfg(unix)]
    #[test]
    fn intermediate_symlink_resolves_before_dotdot_and_loops_return_eloop() {
        let tree = make_workspace("intermediate_symlink");
        let parts = tree.ws.join("crates/m/parts");
        fs::write(parts.join("b.rs"), b"WRONG decoy in parts/").required("decoy b.rs");
        symlink("sub/deep", parts.join("link")).required("link -> sub/deep");
        symlink("loop_b", parts.join("loop_a")).required("loop_a -> loop_b");
        symlink("loop_a", parts.join("loop_b")).required("loop_b -> loop_a");

        let (pkg, mut sandbox) = member_sandbox(&tree);
        let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).required("not stopped").required("dir");

        // `link/../b.rs` must resolve through `link` (`sub/deep`), then pop `deep`, reading `sub/b.rs`.
        let b_fd = sandbox.open(dir_fd, b"link/../b.rs", READ_ONLY).required("not stopped").required("link/../b.rs opens");
        assert_eq!(read_all(&mut sandbox, b_fd).as_slice(), b"pub fn b() {}\n");
        assert!(sandbox.reads.iter().any(|r| r.subject == "file:crates/m/parts/sub/b.rs"), "{:?}", sandbox.reads);
        assert!(!sandbox.reads.iter().any(|r| r.subject == "file:crates/m/parts/b.rs"), "must not read decoy");
        let link_read = sandbox.reads.iter().find(|r| r.subject == "link:crates/m/parts/link").required("link read").clone();
        for read in &sandbox.reads {
            assert_eq!(answer_now(&pkg, &read.subject), Ok(read.digest), "parity for {}", read.subject);
        }

        // Traversing `..` through a regular file (`a.rs/..`) fails with ENOTDIR.
        assert_eq!(sandbox.open(dir_fd, b"a.rs/..", READ_ONLY).required("not stopped"), Err(Errno::NOTDIR));

        // Symlink cycles return ELOOP both as intermediate component (`loop_a/x`) and final component (`loop_a`).
        assert_eq!(sandbox.open(dir_fd, b"loop_a/x", READ_ONLY).required("not stopped"), Err(Errno::LOOP));
        assert_eq!(sandbox.open(dir_fd, b"loop_a", READ_ONLY).required("not stopped"), Err(Errno::LOOP));
        assert_eq!(sandbox.path_stat(dir_fd, b"loop_a", true).required("not stopped"), Err(Errno::LOOP));
        assert_eq!(sandbox.path_stat(dir_fd, b"loop_a", false).required("not stopped").required("lstat loop_a").filetype, Filetype::SymbolicLink);

        // Retargeting the intermediate symlink invalidates its recorded `link:` read!
        fs::remove_file(parts.join("link")).required("unlink");
        symlink("sub", parts.join("link")).required("retarget link");
        assert_ne!(answer_now(&pkg, &link_read.subject), Ok(link_read.digest), "retargeting intermediate symlink must invalidate link read");
    }

    #[cfg(unix)]
    #[test]
    fn intermediate_link_preserves_backslashes_in_unix_names() {
        let tree = make_workspace("link_backslash");
        let parts = tree.ws.join("crates/m/parts");
        let folder = parts.join(r"sub\folder");
        fs::create_dir(&folder).required("directory with a backslash");
        fs::write(folder.join("input"), b"one").required("file");
        symlink(r"sub\folder", parts.join("via")).required("link");
        let (pkg, mut sandbox) = member_sandbox(&tree);
        let fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts/via/input", READ_ONLY).required("not stopped").required("file");
        assert_eq!(read_all(&mut sandbox, fd).as_slice(), b"one");
        let read = sandbox.reads.iter().find(|r| r.subject == r"file:crates/m/parts/sub\folder/input").required("resolved file");
        assert_eq!(answer_now(&pkg, &read.subject), Ok(read.digest));
        fs::write(folder.join("input"), b"two").required("edit file");
        assert_ne!(answer_now(&pkg, &read.subject), Ok(read.digest));
    }

    /// Codex Round 4 P2 #1: a missing intermediate component before `..` (`missing/../a.rs`)
    /// returns `Errno::NOENT` instead of silently popping `missing` and opening `a.rs`, and
    /// creating `missing/` invalidates the recorded read.
    #[test]
    fn missing_intermediate_before_dotdot_returns_enoent_and_invalidates_when_created() {
        let tree = make_workspace("missing_dotdot");
        let (pkg, mut sandbox) = member_sandbox(&tree);
        let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).required("not stopped").required("dir");

        assert_eq!(sandbox.open(dir_fd, b"missing/../a.rs", READ_ONLY).required("not stopped"), Err(Errno::NOENT));
        assert_eq!(sandbox.path_stat(dir_fd, b"missing/../a.rs", true).required("not stopped"), Err(Errno::NOENT));
        assert!(
            !sandbox.reads.iter().any(|r| r.subject == "file:crates/m/parts/a.rs"),
            "must not open a.rs through missing/../a.rs"
        );
        let missing_read = sandbox
            .reads
            .iter()
            .find(|r| r.subject == "lstat:crates/m/parts/missing")
            .required("missing intermediate component must be recorded")
            .clone();
        assert_eq!(missing_read.digest, None);
        assert_eq!(answer_now(&pkg, &missing_read.subject), Ok(None));

        // Creating `missing/` makes `missing/../a.rs` valid and must invalidate the cached read.
        fs::create_dir(tree.ws.join("crates/m/parts/missing")).required("create missing dir");
        assert_ne!(answer_now(&pkg, &missing_read.subject), Ok(missing_read.digest));

        let a_fd = sandbox.open(dir_fd, b"missing/../a.rs", READ_ONLY).required("not stopped").required("now opens");
        assert_eq!(read_all(&mut sandbox, a_fd).as_slice(), b"pub fn a() {}\n");
    }

    /// Codex Round 4 P2 #2: a 41-symlink intermediate chain hits the hop limit (`Errno::LOOP`)
    /// AND records the 41st symlink so replacing it with a real directory invalidates `answer_now`.
    #[cfg(unix)]
    #[test]
    fn hop_limit_records_41st_symlink_so_replacing_with_dir_invalidates() {
        let tree = make_workspace("hop_limit_41");
        let parts = tree.ws.join("crates/m/parts");
        // Chain: l0 -> l1 -> ... -> l40 -> sub (41 symlinks total; l40 is the 41st hop).
        for i in 0..40 {
            symlink(format!("l{}", i + 1), parts.join(format!("l{i}"))).required("chain symlink");
        }
        symlink("sub", parts.join("l40")).required("41st symlink");

        let (pkg, mut sandbox) = member_sandbox(&tree);
        let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).required("not stopped").required("dir");

        assert_eq!(sandbox.open(dir_fd, b"l0/b.rs", READ_ONLY).required("not stopped"), Err(Errno::LOOP));

        let last_read = sandbox
            .reads
            .iter()
            .find(|r| r.subject == "lstat:crates/m/parts/l40")
            .required("41st symlink that exhausted hops must be recorded")
            .clone();
        for read in &sandbox.reads {
            assert_eq!(answer_now(&pkg, &read.subject), Ok(read.digest), "parity for {}", read.subject);
        }

        // Replace the 41st symlink with a real directory while leaving the first 40 links untouched:
        // the recorded read for `l40` must now disagree with `answer_now`.
        fs::remove_file(parts.join("l40")).required("unlink l40");
        fs::create_dir(parts.join("l40")).required("create dir l40");
        assert_ne!(answer_now(&pkg, &last_read.subject), Ok(last_read.digest), "replacing 41st link with dir must invalidate");
    }

    /// Codex Round 4 P2 #3: an intermediate absolute in-tree symlink hashes its normalized
    /// tree-relative target so two checkouts at different machine paths produce the exact same
    /// `link:` digest in `sandbox.reads` (and `answer_now` matches).
    #[cfg(unix)]
    #[test]
    fn absolute_in_tree_symlink_hashes_identically_across_checkout_paths() {
        let tree_a = make_workspace("abs_checkout_alpha");
        let tree_b = make_workspace("abs_checkout_beta_longer_machine_path");
        let target_a = fs::canonicalize(&tree_a.ws).required("canon a").join("crates/m/parts/sub/deep");
        let target_b = fs::canonicalize(&tree_b.ws).required("canon b").join("crates/m/parts/sub/deep");
        assert_ne!(target_a, target_b);
        symlink(&target_a, tree_a.ws.join("crates/m/parts/abs_link")).required("abs link a");
        symlink(&target_b, tree_b.ws.join("crates/m/parts/abs_link")).required("abs link b");

        let (pkg_a, mut sb_a) = member_sandbox(&tree_a);
        let (pkg_b, mut sb_b) = member_sandbox(&tree_b);

        let fd_a = sb_a.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).required("not stopped").required("dir a");
        let fd_b = sb_b.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).required("not stopped").required("dir b");

        let b_fd_a = sb_a.open(fd_a, b"abs_link/../b.rs", READ_ONLY).required("not stopped").required("open a");
        let b_fd_b = sb_b.open(fd_b, b"abs_link/../b.rs", READ_ONLY).required("not stopped").required("open b");
        assert_eq!(read_all(&mut sb_a, b_fd_a).as_slice(), b"pub fn b() {}\n");
        assert_eq!(read_all(&mut sb_b, b_fd_b).as_slice(), b"pub fn b() {}\n");

        let link_a = sb_a.reads.iter().find(|r| r.subject == "link:crates/m/parts/abs_link").required("link a");
        let link_b = sb_b.reads.iter().find(|r| r.subject == "link:crates/m/parts/abs_link").required("link b");
        assert_eq!(link_a.digest, link_b.digest, "absolute in-tree symlink digest must be checkout-path independent");
        assert_eq!(answer_now(&pkg_a, &link_a.subject), Ok(link_a.digest));
        assert_eq!(answer_now(&pkg_b, &link_b.subject), Ok(link_b.digest));
    }

    /// Codex Round 5 P2 #1 (`Files::Listed` intermediate validation): traversing `..` through a
    /// regular file (`Cargo.toml/../src/lib.rs`) returns `Errno::NOTDIR` and through a missing
    /// directory (`missing/../src/lib.rs`) returns `Errno::NOENT`, while a real directory
    /// (`src/../Cargo.toml`) succeeds.
    #[test]
    fn listed_tree_rejects_file_and_missing_intermediates_before_dotdot() {
        let (pkg, mut sandbox) = listed_sandbox(&[
            ("Cargo.toml", b"[package]\nname = \"dep\"\n"),
            ("src/lib.rs", b"pub fn lib() {}\n"),
        ]);
        let root_fd = sandbox.open(ROOT_FD, b"/package", READ_ONLY).required("not stopped").required("package root");

        assert_eq!(sandbox.open(root_fd, b"Cargo.toml/../src/lib.rs", READ_ONLY).required("not stopped"), Err(Errno::NOTDIR));
        assert_eq!(sandbox.path_stat(root_fd, b"Cargo.toml/../src/lib.rs", true).required("not stopped"), Err(Errno::NOTDIR));
        assert_eq!(sandbox.open(root_fd, b"missing/../src/lib.rs", READ_ONLY).required("not stopped"), Err(Errno::NOENT));
        assert_eq!(sandbox.path_stat(root_fd, b"missing/../src/lib.rs", true).required("not stopped"), Err(Errno::NOENT));

        // Positive control: `src/../Cargo.toml` goes through real directory `src` and succeeds.
        let m_fd = sandbox.open(root_fd, b"src/../Cargo.toml", READ_ONLY).required("not stopped").required("src/../Cargo.toml opens");
        assert_eq!(read_all(&mut sandbox, m_fd).as_slice(), b"[package]\nname = \"dep\"\n");
        for read in &sandbox.reads {
            assert_eq!(answer_now(&pkg, &read.subject), Ok(read.digest), "parity for {}", read.subject);
        }
    }

    /// Codex Round 5 P2 #2 (dangling absolute targets under symlinked workspace roots): when the
    /// served workspace root is reached through a host symlink `/checkout-alias -> /real-ws`, an
    /// absolute dangling in-tree symlink `dangling_abs -> /checkout-alias/missing` resolves inside
    /// the tree and returns `Errno::NOENT` (NOT an out-of-sandbox refusal), while an absolute
    /// dangling symlink outside the workspace is still refused.
    #[cfg(unix)]
    #[test]
    fn dangling_absolute_link_under_symlinked_workspace_root_returns_enoent() {
        let tree = make_workspace("symlinked_ws_root");
        let alias_root = tree.base.join("checkout-alias");
        symlink(&tree.ws, &alias_root).required("host symlink to ws");
        let parts = tree.ws.join("crates/m/parts");
        symlink(alias_root.join("missing"), parts.join("dangling_in_tree")).required("dangling in-tree abs link");
        symlink(tree.base.join("outside/missing"), parts.join("dangling_outside")).required("dangling out-of-tree abs link");

        let (pkg, mut sandbox) = member_sandbox_at(alias_root);
        let dir_fd = sandbox.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).required("not stopped").required("dir");

        // Intermediate dangling absolute target inside symlinked workspace root -> ENOENT, NOT refused!
        assert_eq!(sandbox.open(dir_fd, b"dangling_in_tree/child.rs", READ_ONLY).required("must not refuse in-tree dangling link"), Err(Errno::NOENT));
        assert!(sandbox.refused.is_none());
        for read in &sandbox.reads {
            assert_eq!(answer_now(&pkg, &read.subject), Ok(read.digest), "parity for {}", read.subject);
        }

        // Security control: dangling absolute target outside the workspace is STILL refused!
        let Err(stop) = sandbox.open(dir_fd, b"dangling_outside/child.rs", READ_ONLY) else {
            panic!("out-of-tree dangling absolute symlink must be refused");
        };
        assert!(stop.0.contains("a link out of /workspace"), "{}", stop.0);
        assert!(matches!(sandbox.refused, Some((ProcLimit::Paths, _))));
    }

    /// Codex Round 5 P2 #3 (virtualized absolute symlink length in `lstat`): two identical
    /// workspaces at different-length host checkout paths with an absolute in-tree symlink
    /// `abs_link -> <root>/crates/m/parts/sub` return the exact same `path_stat(..., false).size`
    /// (`"/workspace/crates/m/parts/sub".len()`) and the exact same `lstat:` digest.
    #[cfg(unix)]
    #[test]
    fn absolute_in_tree_symlink_reports_identical_lstat_size_and_digest_across_checkouts() {
        let tree_a = make_workspace("lstat_a");
        let tree_b = make_workspace("lstat_beta_with_a_much_longer_checkout_directory_name");
        let target_a = fs::canonicalize(&tree_a.ws).required("canon a").join("crates/m/parts/sub");
        let target_b = fs::canonicalize(&tree_b.ws).required("canon b").join("crates/m/parts/sub");
        assert_ne!(target_a.as_os_str().len(), target_b.as_os_str().len());
        symlink(&target_a, tree_a.ws.join("crates/m/parts/abs_link")).required("abs link a");
        symlink(&target_b, tree_b.ws.join("crates/m/parts/abs_link")).required("abs link b");
        symlink(tree_a.base.join("outside/secret.txt"), tree_a.ws.join("crates/m/parts/abs_escape")).required("abs escape");

        let (pkg_a, mut sb_a) = member_sandbox(&tree_a);
        let (pkg_b, mut sb_b) = member_sandbox(&tree_b);
        let fd_a = sb_a.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).required("not stopped").required("dir a");
        let fd_b = sb_b.open(ROOT_FD, b"/workspace/crates/m/parts", READ_ONLY).required("not stopped").required("dir b");

        let st_a = sb_a.path_stat(fd_a, b"abs_link", false).required("not stopped").required("lstat a");
        let st_b = sb_b.path_stat(fd_b, b"abs_link", false).required("not stopped").required("lstat b");
        assert_eq!(st_a.filetype, Filetype::SymbolicLink);
        assert_eq!(st_a.size, u64::try_from(b"/workspace/crates/m/parts/sub".len()).required("target length"));
        assert_eq!(st_a.size, st_b.size, "virtualized symlink size must be identical across checkout paths");

        let read_a = sb_a.reads.iter().find(|r| r.subject == "lstat:crates/m/parts/abs_link").required("lstat a");
        let read_b = sb_b.reads.iter().find(|r| r.subject == "lstat:crates/m/parts/abs_link").required("lstat b");
        assert_eq!(read_a.digest, read_b.digest, "lstat digest must be identical across checkout paths");
        assert_eq!(answer_now(&pkg_a, &read_a.subject), Ok(read_a.digest));
        assert_eq!(answer_now(&pkg_b, &read_b.subject), Ok(read_b.digest));

        // Security control: out-of-tree absolute symlink reports size 0 (never leaks host path length).
        let st_out = sb_a.path_stat(fd_a, b"abs_escape", false).required("not stopped").required("lstat abs_escape");
        assert_eq!(st_out.filetype, Filetype::SymbolicLink);
        assert_eq!(st_out.size, 0, "out-of-tree absolute symlink must not leak host path length");
    }
}
