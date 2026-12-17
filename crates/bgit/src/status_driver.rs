//! Hardware-floor native status driver for `bgit status`.
//!
//! - For standard `.git` repos (normal, linked worktree, bare, and `.bgit`-infected `.git` repos):
//!   drives `blaze_git::StatusMachine` directly over `blaze_core::Native` (`kqueue` + multi-core
//!   `getattrlistbulk` on macOS; `io_uring` + `statx` on Linux) with read-only `Mapping::map_file`
//!   for `.git/index` and `commit-graph`, transparently using `.bgit/graph.bggp` when `.git` has
//!   no commit-graph yet.
//! - For pure `.bgit`-only checkouts (created by `bgit clone` or `bgit init` without `.git/`):
//!   walks the working tree via multi-core `blaze_core::Native` (`Effect::Entries`) and diffs
//!   against `HEAD`'s tree from `BgitDiskStore` (mmap slabs) with full `.gitignore` support.

use std::{
    collections::{BTreeMap, HashMap},
    fs::{self, File},
    io,
    os::unix::fs::{FileExt, MetadataExt},
    path::{Path, PathBuf},
    sync::Arc,
    time::Instant,
};

use blaze_core::{
    DirName, Done, Driver as _, Effect, FileName, Kind as CoreKind, Listing, Mapping, Names,
    STAMP_MOST, Stamp, Tag,
};
use blaze_git::{
    Detail, FileKind, FileStat, FileStatus, Head, Limits, PromptStatus, RepoState, ShortOid,
    StatusCounts, StatusEntry, StatusMachine, StatusOpts, Step, Truncated, UntrackedMode,
    WorktreeKind,
    guarded::{Scratch, Text},
    ignore::IgnoreStack,
    machine::{DirListing, FileData, Got, PathScope, RangeData, ScopedPath, StatEntry, Want},
    objects::TreeIter,
    storage::{ObjectStore, RefStore, RefTarget},
};
use blaze_git_fetch::{Kind as ObjectKind, Oid, oid_of, store::Commit};
use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec as CapVec, planted::NoPlant};
use bstd::{int::Int, safety::{IntNarrowExt, WireSlice}};

use crate::disk::{BgitDiskStore, tree_entry_name, write_file_atomic};
use crate::error::{FsOp, fs_err};

fn read_optional(path: &Path) -> io::Result<Option<Vec<u8>>> {
    match crate::read_bounded(path, Limits::SHIPPED.most_object_bytes) {
        Ok(bytes) => Ok(Some(bytes)),
        Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(err) => Err(fs_err(FsOp::ReadStateFile, path)(err)),
    }
}

enum OptionalPath {
    File(PathBuf),
    Directory(PathBuf),
}

fn invalid_slot() -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, "invalid status batch slot")
}

/// A completed batch can still contain individual failed operations. Native
/// failures carry text, so confirm optional paths are absent via the filesystem.
fn status_batch(
    drv: &mut blaze_core::Native,
    effects: &mut Vec<Effect>,
    optional_path: impl Fn(u64) -> Option<OptionalPath>,
    mut consume: impl FnMut(blaze_core::Completion) -> io::Result<()>,
) -> io::Result<()> {
    let mut error = None;
    blaze_core::run_until_idle(drv, effects, |comp, _| {
        if let Done::Failed(cause) = &comp.done {
            if let Some(target) = optional_path(comp.tag.0) {
                let (path, directory) = match target {
                    OptionalPath::File(path) => (path, false),
                    OptionalPath::Directory(path) => (path, true),
                };
                match fs::symlink_metadata(&path) {
                    Err(e) if e.kind() == io::ErrorKind::NotFound
                        || e.kind() == io::ErrorKind::NotADirectory => return,
                    Err(e) => error = Some(fs_err(FsOp::ReadWorktreeFile, &path)(e)),
                    Ok(meta) if directory && !meta.is_dir() => return,
                    Ok(_) => error = Some(io::Error::other(format!("{}: {cause}", path.display()))),
                }
            } else {
                error = Some(io::Error::other(format!("status I/O: {cause}")));
            }
        } else if let Err(err) = consume(comp) {
            error = Some(err);
        }
    }).map_err(io::Error::from)?;
    match error {
        Some(err) => Err(err),
        None => Ok(()),
    }
}

/// Stateless sparse-directory entry-name cache (`.bgit/dircache.bgdc`).
///
/// Caches ONLY `(dir_path -> (mtime_ns, ctime_ns, ino, sorted_child_names))` for sparse
/// directories (`<= MAX_SPARSE_CHILDREN` entries). On every `bgit status`, each cached directory
/// and its children are stamped in ONE batched `Effect::Stamp` (`fstatat` across all cores, zero
/// `open()`/`getattrlistbulk()`/`close()`). Any directory whose `(mtime_ns, ctime_ns, ino)`
/// changed falls through immediately to `Effect::Entries` (`getattrlistbulk`) and refreshes the
/// record atomically. Completely independent of `.git/index`, `HEAD`, and `.gitignore`.
const DIRCACHE_MAGIC: &[u8; 4] = b"BGDC";
const DIRCACHE_VERSION: u32 = 1;
const MAX_SPARSE_CHILDREN: usize = 4;
const RACY_DIR_WINDOW_NS: u64 = 50_000_000;

struct SparseDirEntry {
    mtime_ns: u64,
    ctime_ns: u64,
    ino: u64,
    children: Vec<String>,
}

struct DirCache {
    path: PathBuf,
    entries: BTreeMap<String, SparseDirEntry>,
    dirty: bool,
}

fn dircache_crc32(data: &[u8]) -> u32 {
    let mut crc = !0u32;
    for &b in data {
        crc ^= u32::from(b);
        for _ in 0..8 {
            let mask = (crc & 1).wrapping_neg();
            crc = (crc >> 1) ^ (0xEDB8_8320 & mask);
        }
    }
    !crc
}

impl DirCache {
    fn load(bgit_dir: &Path) -> io::Result<Self> {
        fn take_name<'a>(wire: &mut WireSlice<'a>) -> Option<&'a str> {
            let len = usize::from(wire.take_u16_le()?);
            let Ok(name) = core::str::from_utf8(wire.take_bytes(len)?) else { return None };
            Some(name)
        }

        let path = bgit_dir.join("dircache.bgdc");
        // A malformed cache is a miss. Publish entries only after the entire body decodes.
        let entries = read_optional(&path)?.as_deref().and_then(|raw| {
            let end = raw.len().checked_sub(4)?;
            let mut file = WireSlice::new(raw);
            let body = file.take_bytes(end)?;
            let mut wire = WireSlice::new(body);
            if wire.take_bytes(4)? != DIRCACHE_MAGIC || wire.take_u32_le()? != DIRCACHE_VERSION
                || dircache_crc32(body) != file.take_u32_le()?
            {
                return None;
            }
            let Ok(count) = usize::try_from(wire.take_u32_le()?) else { return None };
            let Ok(limit) = usize::try_from(Limits::SHIPPED.most_worktree_entries) else { return None };
            wire.checked_reserve_count(count, 27)?;
            if count > limit {
                return None;
            }
            let mut entries = BTreeMap::new();
            for _ in 0..count {
                let dir = take_name(&mut wire)?;
                let mtime_ns = wire.take_u64_le()?;
                let ctime_ns = wire.take_u64_le()?;
                let ino = wire.take_u64_le()?;
                let n_children = usize::from(wire.take_u8()?);
                if !blaze_git::valid_entry_path(dir.as_bytes(), 0o040000)
                    || n_children > MAX_SPARSE_CHILDREN
                {
                    return None;
                }
                let mut children = Vec::with_capacity(wire.checked_reserve_count(n_children, 3)?);
                for _ in 0..n_children {
                    let name = take_name(&mut wire)?;
                    if name.contains('/') || !crate::valid_path(name.as_bytes()) {
                        return None;
                    }
                    children.push(name.to_owned());
                }
                entries.insert(dir.to_owned(), SparseDirEntry { mtime_ns, ctime_ns, ino, children });
            }
            (wire.is_empty() && entries.len() == count).then_some(entries)
        }).unwrap_or_default();
        Ok(Self { path, entries, dirty: false })
    }

    fn flush_if_dirty(&mut self) -> io::Result<()> using alloc: Alloc<'_> {
        if !self.dirty {
            return Ok(());
        }
        let mut out = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
        out.extend_from_slice(DIRCACHE_MAGIC);
        out.extend_from_slice(&DIRCACHE_VERSION.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        let mut written = 0u32;
        for (dir, e) in &self.entries {
            let Ok(dlen) = u16::try_from(dir.len()) else {
                continue;
            };
            if e.children.len() > MAX_SPARSE_CHILDREN {
                continue;
            }
            if e.children.iter().any(|c| u16::try_from(c.len()).is_err()) {
                continue;
            }
            let record_len = 27 + dir.len() + e.children.iter().map(|c| 2 + c.len()).sum::<usize>();
            if (out.len() + record_len + 4).widen_to::<u64>() > Limits::SHIPPED.most_object_bytes {
                break;
            }
            out.extend_from_slice(&dlen.to_le_bytes());
            out.extend_from_slice(dir.as_bytes());
            out.extend_from_slice(&e.mtime_ns.to_le_bytes());
            out.extend_from_slice(&e.ctime_ns.to_le_bytes());
            out.extend_from_slice(&e.ino.to_le_bytes());
            out.push(u8::try_from(e.children.len()).map_err(io::Error::other)?);
            for c in &e.children {
                let len = u16::try_from(c.len()).map_err(io::Error::other)?;
                out.extend_from_slice(&len.to_le_bytes());
                out.extend_from_slice(c.as_bytes());
            }
            written = written.checked_add(1).ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "too many directory cache entries")
            })?;
        }
        out.get_mut(8..12)
            .ok_or_else(|| io::Error::other("missing directory cache header"))?
            .copy_from_slice(&written.to_le_bytes());
        let crc = dircache_crc32(&out);
        out.extend_from_slice(&crc.to_le_bytes());
        write_file_atomic(&self.path, &out)?;
        self.dirty = false;
        Ok(())
    }
}

fn add_status_count(total: &mut u32, batch: usize) {
    *total = total.saturating_add(batch.sat_u32());
}

/// Timing breakdown printed when `bgit status --timing` is requested.
#[derive(Clone, Copy, Default, Debug)]
pub(crate) struct StatusTiming {
    pub total_us: u64,
    pub machine_us: u64,
    pub read_files_us: u64,
    pub read_files_count: u32,
    pub read_with_stat_us: u64,
    pub list_dirs_us: u64,
    pub list_dirs_count: u32,
    pub stat_paths_us: u64,
    pub stat_paths_count: u32,
    pub read_links_us: u64,
    pub read_ranges_us: u64,
    pub rounds: u32,
}

enum DiscoveredRepo {
    Git {
        worktree: Option<PathBuf>,
        git_dir: PathBuf,
        common_dir: PathBuf,
        bgit_dir: Option<PathBuf>,
        kind: WorktreeKind,
    },
    BgitOnly {
        worktree: PathBuf,
    },
}

/// Walk upward from `start` to discover the enclosing `.git`, linked worktree, bare repo, or `.bgit`.
fn discover_repo(start: &Path) -> io::Result<DiscoveredRepo> {
    let mut cur = fs::canonicalize(start)?;
    loop {
        let dot_git = cur.join(".git");
        crate::check_dir(&cur.join(".bgit")).map_err(io::Error::other)?;
        let git_meta = match fs::symlink_metadata(&dot_git) {
            Ok(meta) if meta.is_dir() || meta.is_file() => Some(meta),
            Ok(_) => return Err(io::Error::new(io::ErrorKind::InvalidData, "invalid .git entry")),
            Err(e) if e.kind() == io::ErrorKind::NotFound => None,
            Err(e) => return Err(e),
        };
        if let Some(meta) = git_meta {
            let bgit_dir = {
                let b = cur.join(".bgit");
                b.join("refs.bgref").is_file().then_some(b)
            };
            if meta.is_dir() {
                return Ok(DiscoveredRepo::Git {
                    worktree: Some(cur),
                    git_dir: dot_git.clone(),
                    common_dir: dot_git,
                    bgit_dir,
                    kind: WorktreeKind::Normal,
                });
            }
            if meta.is_file() {
                let raw = crate::read_bounded(&dot_git, 64 << 10)?;
                let target = blaze_git::refs::parse_gitdir_file(&raw).map_err(|e| {
                    io::Error::new(io::ErrorKind::InvalidData, format!("bad .git file: {e}"))
                })?;
                let gd = {
                    let p = Path::new(target);
                    if p.is_absolute() { p.to_path_buf() } else { cur.join(p) }
                };
                let common = {
                    let commondir_file = gd.join("commondir");
                    crate::check_file(&commondir_file).map_err(io::Error::other)?;
                    if commondir_file.try_exists()? {
                        let c = crate::read_bounded_text(&commondir_file, 64 << 10)?;
                        let c = c.trim();
                        let p = Path::new(c);
                        if p.is_absolute() { p.to_path_buf() } else { gd.join(p) }
                    } else {
                        gd.clone()
                    }
                };
                crate::check_dir(&common).map_err(io::Error::other)?;
                return Ok(DiscoveredRepo::Git {
                    worktree: Some(cur),
                    git_dir: gd,
                    common_dir: common,
                    bgit_dir,
                    kind: WorktreeKind::LinkedWorktree,
                });
            }
        }

        // Pure `.bgit` repository (created by `bgit init` or `bgit clone`).
        if cur.join(".bgit").join("refs.bgref").is_file() {
            return Ok(DiscoveredRepo::BgitOnly { worktree: cur });
        }

        // Bare git repository (`HEAD` + `objects/`).
        if cur.join("HEAD").is_file() && cur.join("objects").is_dir() {
            let bgit_dir = {
                let b = cur.join(".bgit");
                b.join("refs.bgref").is_file().then_some(b)
            };
            return Ok(DiscoveredRepo::Git {
                worktree: None,
                git_dir: cur.clone(),
                common_dir: cur,
                bgit_dir,
                kind: WorktreeKind::Bare,
            });
        }

        if !cur.pop() {
            return Err(io::Error::new(
                io::ErrorKind::NotFound,
                format!("not a git or bgit repository: {}", start.display()),
            ));
        }
    }
}

/// Compute repository status at `start` (walking upward to find the repo root).
pub(crate) fn run_status<'a>(
    start: &Path,
    opts: StatusOpts,
    alloc: Alloc<'a>,
) -> io::Result<(PromptStatus<'a>, StatusTiming)> {
    let t_total = Instant::now();
    // O(dirty) fast-path for active lazy VFS mounts (< 1 ms, 0 directory walks!).
    if let Some(vfs_status) = crate::vfs_driver::try_vfs_mount_status(start, opts, alloc)? {
        let mut timing = StatusTiming::default();
        timing.total_us = u64::try_from(t_total.elapsed().as_micros()).unwrap_or(u64::MAX);
        return Ok((vfs_status, timing));
    }
    let repo = discover_repo(start)?;
    let (status, mut timing) = match repo {
        DiscoveredRepo::Git { worktree, git_dir, common_dir, bgit_dir, kind } => {
            run_git_status(worktree, git_dir, common_dir, bgit_dir, kind, opts, alloc)?
        }
        DiscoveredRepo::BgitOnly { worktree } => {
            run_bgit_only_status(&worktree, opts, alloc)?
        }
    };
    timing.total_us = u64::try_from(t_total.elapsed().as_micros()).unwrap_or(u64::MAX);
    Ok((status, timing))
}

fn load_global_exclude() -> io::Result<Option<Vec<u8>>> {
    if let Ok(xdg) = std::env::var("XDG_CONFIG_HOME") {
        if !xdg.is_empty() {
            let p = PathBuf::from(xdg).join("git/ignore");
            return read_optional(&p);
        }
    }
    if let Ok(home) = std::env::var("HOME") {
        if !home.is_empty() {
            let p = PathBuf::from(home).join(".config/git/ignore");
            return read_optional(&p);
        }
    }
    Ok(None)
}

fn default_io_threads() -> usize {
    std::thread::available_parallelism().map_or(8, |n| n.get().clamp(4, 16))
}

fn stamp_to_file_stat(stamp: Stamp, kind: CoreKind) -> FileStat {
    let fk = match kind {
        CoreKind::File => FileKind::File,
        CoreKind::Dir => FileKind::Dir,
        CoreKind::Link => FileKind::Symlink,
        CoreKind::Gone => FileKind::Gone,
        CoreKind::Other | CoreKind::Unknown => FileKind::Other,
    };
    FileStat::from_ns(fk, stamp.size, stamp.mtime_ns, stamp.ctime_ns, stamp.ino, stamp.dev, stamp.mode)
}

fn meta_to_file_stat(meta: &fs::Metadata) -> io::Result<FileStat> {
    let ft = meta.file_type();
    let kind = if ft.is_file() {
        FileKind::File
    } else if ft.is_dir() {
        FileKind::Dir
    } else if ft.is_symlink() {
        FileKind::Symlink
    } else {
        FileKind::Other
    };
    Ok(FileStat {
        kind,
        size: meta.size(),
        mtime_sec: meta.mtime(),
        mtime_nsec: u32::try_from(meta.mtime_nsec()).map_err(io::Error::other)?,
        ctime_sec: meta.ctime(),
        ctime_nsec: u32::try_from(meta.ctime_nsec()).map_err(io::Error::other)?,
        ino: meta.ino(),
        dev: meta.dev(),
        mode: meta.mode(),
    })
}

struct NativeGitDriver {
    worktree: Option<PathBuf>,
    worktree_io: Option<blaze_core::Native>,
    git_dir: PathBuf,
    common_dir: PathBuf,
    bgit_dir: Option<PathBuf>,
    hide_root_bgit: bool,
    dircache: Option<DirCache>,
}

impl NativeGitDriver {
    fn resolve_path(&self, scope: PathScope, rel: &str) -> io::Result<Option<PathBuf>> {
        let base = match scope {
            PathScope::Worktree => match &self.worktree {
                Some(base) => base,
                None => return Ok(None),
            },
            PathScope::GitDir => &self.git_dir,
            PathScope::CommonDir => &self.common_dir,
        };
        if rel.is_empty() {
            return Ok(Some(base.clone()));
        }
        crate::disk::worktree_target(base, rel).map(Some)
    }

    fn exec_read_files<'a>(
        &mut self,
        paths: &[ScopedPath<'a>],
        alloc: Alloc<'a>,
    ) -> io::Result<Got<'a>> {
        let mut out = Scratch::with_capacity_in(paths.len(), alloc);
        for _ in paths {
            out.push_in(None);
        }

        // Batch Worktree reads through `blaze_core::Native` (parallel across cores).
        if let Some(drv) = &mut self.worktree_io {
            let mut effects = Vec::new();
            for (i, sp) in paths.iter().enumerate() {
                if sp.scope == PathScope::Worktree {
                    let root = self.worktree.as_deref().ok_or_else(|| io::Error::other("missing worktree"))?;
                    let full = crate::disk::worktree_target(root, sp.path.as_str())?;
                    match fs::symlink_metadata(&full) {
                        Ok(meta) if !meta.is_file() => {
                            return Err(io::Error::new(io::ErrorKind::InvalidData, "invalid status file"));
                        }
                        Ok(meta) if meta.len() > Limits::SHIPPED.most_object_bytes => {
                            return Err(io::Error::new(io::ErrorKind::InvalidData, "status file too large"));
                        }
                        Ok(_) => {}
                        Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
                        Err(e) => return Err(e),
                    }
                    if let Some(fname) = FileName::new(sp.path.as_str()) {
                        effects.push(Effect::ReadAll { file: fname, tag: Tag(i.widen_to::<u64>()) });
                    }
                }
            }
            if !effects.is_empty() {
                let optional = |slot: u64| {
                    let Ok(slot) = usize::try_from(slot) else { return None };
                    let path = self.worktree.as_ref()?.join(paths.get(slot)?.path.as_str());
                    Some(OptionalPath::File(path))
                };
                status_batch(drv, &mut effects, optional, |comp| {
                    let slot = usize::try_from(comp.tag.0).map_err(io::Error::other)?;
                    if let Done::Read(bytes) = comp.done {
                        *out.get_mut(slot).ok_or_else(invalid_slot)? = Some(Scratch::from_slice_in(&bytes, alloc));
                    }
                    Ok(())
                })?;
            }
        }

        // GitDir / CommonDir reads (~15 small metadata files or loose objects).
        for (i, sp) in paths.iter().enumerate() {
            if sp.scope == PathScope::Worktree {
                continue;
            }
            let Some(full) = self.resolve_path(sp.scope, sp.path.as_str())? else {
                continue;
            };
            if let Some(bytes) = read_optional(&full)? {
                *out.get_mut(i).ok_or_else(invalid_slot)? = Some(Scratch::from_slice_in(&bytes, alloc));
            }
        }

        Ok(Got::Files(out))
    }

    fn exec_read_with_stat<'a>(
        &mut self,
        paths: &[ScopedPath<'a>],
        alloc: Alloc<'a>,
    ) -> io::Result<Got<'a>> {
        let mut out = Scratch::with_capacity_in(paths.len(), alloc);
        for sp in paths.iter() {
            let mut full = self.resolve_path(sp.scope, sp.path.as_str())?;
            // Transparently serve `.bgit/graph.bggp` when `.git/objects/info/commit-graph` does not exist!
            if sp.scope == PathScope::CommonDir
                && sp.path.as_str() == "objects/info/commit-graph"
                && !full.as_ref().is_some_and(|p| p.is_file())
            {
                if let Some(bgit) = &self.bgit_dir {
                    let bg = bgit.join("graph.bggp");
                    if bg.is_file() {
                        full = Some(bg);
                    }
                }
            }
            let Some(path) = full else {
                out.push_in(FileData { bytes: None, stat: None });
                continue;
            };
            let meta = match fs::symlink_metadata(&path) {
                Ok(meta) => meta,
                Err(e) if e.kind() == io::ErrorKind::NotFound => {
                    out.push_in(FileData { bytes: None, stat: None });
                    continue;
                }
                Err(e) => return Err(fs_err(FsOp::ReadStateFile, &path)(e)),
            };
            if !meta.is_file() {
                out.push_in(FileData { bytes: None, stat: Some(meta_to_file_stat(&meta)?) });
                continue;
            }
            if meta.len() > crate::index_io::MAX_INDEX_BYTES.widen_to::<u64>() {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "status metadata too large"));
            }
            let stat = meta_to_file_stat(&meta)?;
            let mapping = if meta.len() == 0 {
                None
            } else {
                Some(Mapping::map_file(&path).map_err(fs_err(FsOp::ReadStateFile, &path))?)
            };
            let raw: &[u8] = match &mapping {
                Some(mapped) => mapped.bytes(),
                None => &[],
            };
            if raw.len().widen_to::<u64>() != meta.len() {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "metadata changed during read"));
            }
            if sp.scope == PathScope::GitDir && sp.path.as_str() == "index" {
                crate::index_io::verify_index(raw, &path)?;
            }
            let bytes = Some(Scratch::from_slice_in(raw, alloc));
            out.push_in(FileData { bytes, stat: Some(stat) });
        }
        Ok(Got::FilesWithStat(out))
    }

    fn exec_list_dirs<'a>(
        &mut self,
        dirs: &[ScopedPath<'a>],
        alloc: Alloc<'a>,
    ) -> io::Result<Got<'a>> {
        let mut out = Scratch::with_capacity_in(dirs.len(), alloc);
        for _ in dirs {
            out.push_in(None);
        }

        for sp in dirs {
            if let Some(full) = self.resolve_path(sp.scope, sp.path.as_str())? {
                crate::check_dir(&full).map_err(io::Error::other)?;
            }
        }

        // Partition worktree dirs into:
        // 1. Cached sparse dirs (<= 4 children in `.bgit/dircache.bgdc`): verify `(dir + children)`
        //    in ONE batched `Effect::Stamp` (`fstatat` across all cores, zero `open`/`getattrlistbulk`/`close`!).
        // 2. Dense or uncached dirs: run `Effect::Entries` (`getattrlistbulk`) in parallel alongside
        //    the `Effect::Stamp` batch!
        if let Some(drv) = &mut self.worktree_io {
            let hide_root_bgit = self.hide_root_bgit;
            let wall_ns = drv.wall_ns();

            struct CachedCheck {
                slot: usize,
                dir_stamp_idx: usize,
                child_start: usize,
                child_count: usize,
            }
            let mut cached_checks = Scratch::new_in(alloc);
            let mut stamp_names = Names::with_capacity(0, 0);
            let mut effects = Vec::new();

            for (i, sp) in dirs.iter().enumerate() {
                if sp.scope != PathScope::Worktree {
                    continue;
                }
                let dir_str = sp.path.as_str();
                if let Some(entry) = self.dircache.as_ref()
                    .filter(|_| !dir_str.is_empty())
                    .and_then(|dc| dc.entries.get(dir_str))
                    .filter(|entry| stamp_names.len() + 1 + entry.children.len() <= STAMP_MOST)
                {
                    let dir_stamp_idx = stamp_names.len();
                    if stamp_names.push_str(dir_str) {
                        let child_start = stamp_names.len();
                        let mut all_pushed = true;
                        let mut scratch = String::with_capacity(dir_str.len() + 32);
                        for cname in &entry.children {
                            scratch.clear();
                            scratch.push_str(dir_str);
                            scratch.push('/');
                            scratch.push_str(cname);
                            if !stamp_names.push_str(&scratch) {
                                all_pushed = false;
                                break;
                            }
                        }
                        if all_pushed {
                            cached_checks.push_in(CachedCheck {
                                slot: i,
                                dir_stamp_idx,
                                child_start,
                                child_count: entry.children.len(),
                            });
                            continue;
                        }
                    }
                }
                let dir_name = if dir_str.is_empty() {
                    DirName::Root
                } else if let Some(fname) = FileName::new(dir_str) {
                    DirName::from(fname)
                } else {
                    continue;
                };
                effects.push(Effect::Entries { dir: dir_name, tag: Tag(i.widen_to::<u64>()) });
            }

            const STAMP_TAG: u64 = u64::MAX;
            if !cached_checks.is_empty() {
                effects.push(Effect::Stamp { files: Arc::new(stamp_names), tag: Tag(STAMP_TAG) });
            }

            let mut stamps_out: Option<Vec<Stamp>> = None;
            let mut new_sparse_candidates = LinearGuard::new(
                CapVec::<(usize, Vec<String>)>::new(),
                move |v| v.drop_with(alloc),
            );
            let record_dircache = self.dircache.is_some();

            // A removed or replaced directory has no tracked children on disk.
            // Root and stamp failures must still abort the batch.
            let optional_dir = |tag: u64| {
                let Ok(slot) = usize::try_from(tag) else { return None };
                let dir = dirs.get(slot)?.path.as_str();
                if dir.is_empty() {
                    return None;
                }
                Some(OptionalPath::Directory(self.worktree.as_ref()?.join(dir)))
            };
            if !effects.is_empty() {
                status_batch(drv, &mut effects, &optional_dir, |comp| {
                    if comp.tag.0 == STAMP_TAG {
                        if let Done::Stamped(stamps) = comp.done {
                            stamps_out = Some(stamps);
                        }
                        return Ok(());
                    }
                    let slot = usize::try_from(comp.tag.0).map_err(io::Error::other)?;
                    if let Done::Entries(listing) = comp.done {
                        let is_root = listing.dir().name().is_none();
                        if record_dircache
                            && !is_root
                            && listing.len() <= MAX_SPARSE_CHILDREN
                        {
                            let mut names = Vec::with_capacity(listing.len());
                            for k in 0..listing.len() {
                                names.push(listing.leaf(k).as_str().to_owned());
                            }
                            with alloc = alloc { new_sparse_candidates.push((slot, names)); }
                        }
                        *out.get_mut(slot).ok_or_else(invalid_slot)? = Some(listing_to_dir_listing(
                            &listing,
                            is_root && hide_root_bgit,
                            alloc,
                        ));
                    }
                    Ok(())
                })?;
            }

            // Verify every cached sparse dir's `(mtime_ns, ctime_ns, ino)`!
            let mut stale_slots = Scratch::new_in(alloc);
            if let Some(stamps) = stamps_out {
                for chk in &cached_checks {
                    let dir_str = dirs.get(chk.slot).ok_or_else(invalid_slot)?.path.as_str();
                    let Some(&dir_st) = stamps.get(chk.dir_stamp_idx) else {
                        stale_slots.push_in(chk.slot);
                        continue;
                    };
                    let entry = self
                        .dircache
                        .as_ref()
                        .and_then(|dc| dc.entries.get(dir_str));
                    let valid = entry.filter(|e| {
                        CoreKind::of(&dir_st) == CoreKind::Dir
                            && dir_st.mtime_ns > 0
                            && dir_st.mtime_ns == e.mtime_ns
                            && dir_st.ctime_ns == e.ctime_ns
                            && dir_st.ino == e.ino
                    });
                    if let Some(e) = valid {
                        let mut dl =
                            DirListing::with_capacity(chk.child_count, chk.child_count * 16, alloc);
                        for (k, cname) in e.children.iter().enumerate() {
                            let cst = *stamps.get(chk.child_start + k).ok_or_else(|| {
                                io::Error::new(io::ErrorKind::InvalidData, "short child stamp batch")
                            })?;
                            let kind = CoreKind::of(&cst);
                            if kind != CoreKind::Gone {
                                dl.push(cname, stamp_to_file_stat(cst, kind));
                            }
                        }
                        *out.get_mut(chk.slot).ok_or_else(invalid_slot)? = Some(dl);
                    } else {
                        stale_slots.push_in(chk.slot);
                    }
                }
            } else {
                for chk in &cached_checks {
                    stale_slots.push_in(chk.slot);
                }
            }

            // Re-list any stale directories with `Effect::Entries` (`getattrlistbulk`) and update cache.
            if !stale_slots.is_empty() {
                let mut retry_effects = Vec::with_capacity(stale_slots.len());
                for &slot in &stale_slots {
                    let dir_str = dirs.get(slot).ok_or_else(invalid_slot)?.path.as_str();
                    if let Some(dc) = self.dircache.as_mut() {
                        if dc.entries.remove(dir_str).is_some() {
                            dc.dirty = true;
                        }
                    }
                    if let Some(fname) = FileName::new(dir_str) {
                        retry_effects
                            .push(Effect::Entries { dir: DirName::from(fname), tag: Tag(slot.widen_to::<u64>()) });
                    }
                }
                if !retry_effects.is_empty() {
                    status_batch(drv, &mut retry_effects, optional_dir, |comp| {
                        let slot = usize::try_from(comp.tag.0).map_err(io::Error::other)?;
                        if let Done::Entries(listing) = comp.done {
                            if record_dircache && listing.len() <= MAX_SPARSE_CHILDREN {
                                let mut names = Vec::with_capacity(listing.len());
                                for k in 0..listing.len() {
                                    names.push(listing.leaf(k).as_str().to_owned());
                                }
                                with alloc = alloc { new_sparse_candidates.push((slot, names)); }
                            }
                            *out.get_mut(slot).ok_or_else(invalid_slot)? = Some(listing_to_dir_listing(&listing, false, alloc));
                        }
                        Ok(())
                    })?;
                }
            }

            // Stamp any newly discovered sparse dirs ONCE so future runs skip `getattrlistbulk`!
            if !new_sparse_candidates.is_empty() && self.dircache.is_some() {
                let mut cand_names = Names::with_capacity(
                    new_sparse_candidates.len().min(STAMP_MOST),
                    new_sparse_candidates.len().min(STAMP_MOST) * 24,
                );
                let mut accepted = 0;
                for i in 0..new_sparse_candidates.len() {
                    let slot = new_sparse_candidates.get(i).ok_or_else(invalid_slot)?.0;
                    if cand_names.push_str(dirs.get(slot).ok_or_else(invalid_slot)?.path.as_str()) {
                        new_sparse_candidates.swap(accepted, i);
                        accepted += 1;
                    }
                }
                new_sparse_candidates.truncate(accepted);
                if accepted != 0 {
                    let mut st_eff =
                        vec![Effect::Stamp { files: Arc::new(cand_names), tag: Tag(0) }];
                    let mut cand_stamps: Option<Vec<Stamp>> = None;
                    status_batch(drv, &mut st_eff, |_| None, |comp| {
                        if let Done::Stamped(s) = comp.done {
                            cand_stamps = Some(s);
                        }
                        Ok(())
                    })?;
                    if let (Some(stamps), Some(dc)) = (cand_stamps, self.dircache.as_mut()) {
                        for ((slot, names), st) in new_sparse_candidates.iter_mut().zip(stamps) {
                            if CoreKind::of(&st) == CoreKind::Dir
                                && st.mtime_ns > 0
                                && st.mtime_ns.saturating_add(RACY_DIR_WINDOW_NS) < wall_ns
                            {
                                dc.entries.insert(
                                    dirs.get(*slot).ok_or_else(invalid_slot)?.path.as_str().to_owned(),
                                    SparseDirEntry {
                                        mtime_ns: st.mtime_ns,
                                        ctime_ns: st.ctime_ns,
                                        ino: st.ino,
                                        children: core::mem::take(names),
                                    },
                                );
                                dc.dirty = true;
                            }
                        }
                    }
                }
            }
        }

        // GitDir / CommonDir directory listings (e.g. `objects/pack`, `refs/tags`).
        for (i, sp) in dirs.iter().enumerate() {
            if sp.scope == PathScope::Worktree {
                continue;
            }
            let Some(full) = self.resolve_path(sp.scope, sp.path.as_str())? else {
                continue;
            };
            let rd = match fs::read_dir(&full) {
                Ok(rd) => rd,
                Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
                Err(e) => return Err(fs_err(FsOp::ReadStateFile, &full)(e)),
            };
            let mut entries = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
            for entry in rd {
                let entry = entry?;
                let Ok(name) = entry.file_name().into_string() else {
                    continue;
                };
                if entries.len() >= usize::try_from(Limits::SHIPPED.most_worktree_entries).map_err(io::Error::other)? {
                    return Err(io::Error::new(io::ErrorKind::InvalidData, "metadata listing too large"));
                }
                let meta = fs::symlink_metadata(entry.path())?;
                with alloc = alloc { entries.push((name, meta_to_file_stat(&meta)?)); }
            }
            entries.sort_unstable_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
            let mut dl = DirListing::with_capacity(entries.len(), entries.len() * 16, alloc);
            for (name, st) in entries.iter() {
                dl.push(name, *st);
            }
            *out.get_mut(i).ok_or_else(invalid_slot)? = Some(dl);
        }

        Ok(Got::Dirs(out))
    }

    fn exec_stat_paths<'a>(
        &mut self,
        paths: &[ScopedPath<'a>],
        alloc: Alloc<'a>,
    ) -> io::Result<Got<'a>> {
        let mut out = Scratch::with_capacity_in(paths.len(), alloc);
        with alloc = alloc { out.resize(paths.len(), StatEntry { stat: FileStat::GONE }); }

        // For Worktree paths, group dense directories (>= 4 paths) into parallel `Effect::Entries`
        // (`getattrlistbulk`) and send sparse paths in parallel chunked `Effect::Stamp` batches!
        if let Some(drv) = &mut self.worktree_io {
            let mut by_dir = BTreeMap::new();
            for (i, sp) in paths.iter().enumerate() {
                if sp.scope != PathScope::Worktree {
                    continue;
                }
                let s = sp.path.as_str();
                let (dir, leaf) = s.rsplit_once('/').unwrap_or(("", s));
                if !crate::valid_stored_path(s.as_bytes()) {
                    return Err(io::Error::new(io::ErrorKind::InvalidData, "invalid index path"));
                }
                if !by_dir.contains_key(dir) {
                    let root = self.worktree.as_deref().ok_or_else(|| io::Error::other("missing worktree"))?;
                    crate::check_dir(&root.join(dir)).map_err(io::Error::other)?;
                }
                let items = by_dir.entry(dir).or_insert_with(|| {
                    LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc))
                });
                with alloc = alloc { items.push((i, leaf)); }
            }

            let mut bulk_dirs = Scratch::new_in(alloc);
            let mut sparse_slots = Scratch::new_in(alloc);
            for (dir, items) in by_dir {
                if items.len() >= 4 {
                    bulk_dirs.push_in((dir, items));
                } else {
                    for &(slot, _) in items.iter() {
                        sparse_slots.push_in(slot);
                    }
                }
            }

            let mut effects = Vec::new();
            for (k, (dir, _)) in bulk_dirs.iter().enumerate() {
                let dir_name = if dir.is_empty() {
                    DirName::Root
                } else if let Some(fname) = FileName::new(dir) {
                    DirName::from(fname)
                } else {
                    continue;
                };
                effects.push(Effect::Entries { dir: dir_name, tag: Tag(k.widen_to::<u64>()) });
            }

            // Encode sparse `Effect::Stamp` batches with tag >= bulk_dirs.len().
            // `blaze_core::fs::stamps` already fans out across all CPU cores internally!
            let stamp_base = bulk_dirs.len();
            let mut stamp_batches = Scratch::new_in(alloc);
            let chunk_size = STAMP_MOST;
            for chunk in sparse_slots.chunks(chunk_size) {
                let mut names = Names::with_capacity(chunk.len(), chunk.len() * 32);
                let mut batch_slots = Scratch::with_capacity_in(chunk.len(), alloc);
                for &slot in chunk {
                    if names.push_str(paths.get(slot).ok_or_else(invalid_slot)?.path.as_str()) {
                        batch_slots.push_in(slot);
                    }
                }
                if !batch_slots.is_empty() {
                    let tag_idx = stamp_base + stamp_batches.len();
                    stamp_batches.push_in(batch_slots);
                    effects.push(Effect::Stamp {
                        files: Arc::new(names),
                        tag: Tag(tag_idx.widen_to::<u64>()),
                    });
                }
            }

            if !effects.is_empty() {
                let optional = |tag: u64| {
                    let Ok(slot) = usize::try_from(tag) else { return None };
                    let (dir, _) = bulk_dirs.get(slot)?;
                    if dir.is_empty() {
                        return None;
                    }
                    Some(OptionalPath::Directory(self.worktree.as_ref()?.join(*dir)))
                };
                status_batch(drv, &mut effects, optional, |comp| {
                    let idx = usize::try_from(comp.tag.0).map_err(io::Error::other)?;
                    if idx < stamp_base {
                        if let Done::Entries(listing) = comp.done {
                            for &(slot, leaf) in bulk_dirs.get(idx).ok_or_else(invalid_slot)?.1.iter() {
                                if let Some(pos) = listing.find(leaf) {
                                    *out.get_mut(slot).ok_or_else(invalid_slot)? = StatEntry {
                                        stat: stamp_to_file_stat(
                                            listing.stamp(pos),
                                            listing.kind(pos),
                                        ),
                                    };
                                }
                            }
                        }
                    } else if let Done::Stamped(stamps) = comp.done {
                        let slots = stamp_batches.get(idx - stamp_base).ok_or_else(invalid_slot)?;
                        for (&slot, &stamp) in slots.iter().zip(stamps.iter()) {
                            let kind = CoreKind::of(&stamp);
                            *out.get_mut(slot).ok_or_else(invalid_slot)? = StatEntry { stat: stamp_to_file_stat(stamp, kind) };
                        }
                    }
                    Ok(())
                })?;
            }
        }

        // Non-worktree paths (rare).
        for (i, sp) in paths.iter().enumerate() {
            if sp.scope == PathScope::Worktree {
                continue;
            }
            if let Some(full) = self.resolve_path(sp.scope, sp.path.as_str())? {
                match fs::symlink_metadata(&full) {
                    Ok(meta) => *out.get_mut(i).ok_or_else(invalid_slot)? = StatEntry { stat: meta_to_file_stat(&meta)? },
                    Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                    Err(e) => return Err(fs_err(FsOp::ReadStateFile, &full)(e)),
                }
            }
        }

        Ok(Got::Stats(out))
    }

    fn exec_read_links<'a>(
        &mut self,
        paths: &[ScopedPath<'a>],
        alloc: Alloc<'a>,
    ) -> io::Result<Got<'a>> {
        let mut out = Scratch::with_capacity_in(paths.len(), alloc);
        for sp in paths.iter() {
            let Some(full) = self.resolve_path(sp.scope, sp.path.as_str())? else {
                out.push_in(None);
                continue;
            };
            match fs::read_link(&full) {
                Ok(target) => {
                    let bytes = target.as_os_str().as_encoded_bytes();
                    out.push_in(Some(Scratch::from_slice_in(bytes, alloc)));
                }
                Err(e) if e.kind() == io::ErrorKind::NotFound => out.push_in(None),
                Err(e) => return Err(fs_err(FsOp::ReadWorktreeFile, &full)(e)),
            }
        }
        Ok(Got::Links(out))
    }

    fn exec_read_ranges<'a>(
        &mut self,
        reads: &[blaze_git::RangeRead<'a>],
        alloc: Alloc<'a>,
    ) -> io::Result<Got<'a>> {
        let mut out = Scratch::with_capacity_in(reads.len(), alloc);
        let mut open_files: HashMap<PathBuf, File> = HashMap::new();
        let mut buf = Scratch::new_in(alloc);
        for rr in reads.iter() {
            let Some(full) = self.resolve_path(rr.scope, rr.path.as_str())? else {
                out.push_in(RangeData { bytes: None });
                continue;
            };
            crate::check_file(&full).map_err(io::Error::other)?;
            let file = match open_files.entry(full.clone()) {
                std::collections::hash_map::Entry::Occupied(e) => e.into_mut(),
                std::collections::hash_map::Entry::Vacant(v) => match File::open(&full) {
                    Ok(f) => v.insert(f),
                    Err(e) if e.kind() == io::ErrorKind::NotFound => {
                        out.push_in(RangeData { bytes: None });
                        continue;
                    }
                    Err(e) => return Err(fs_err(FsOp::ReadStateFile, &full)(e)),
                },
            };
            let len = usize::try_from(rr.len)
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
            // The on-disk range also includes the entry header and zlib framing.
            let file_len = file.metadata()?.len();
            if rr.len > Limits::SHIPPED.most_object_bytes * 2
                || rr.offset.checked_add(rr.len).map_or(true, |end| end > file_len)
            {
                return Err(io::Error::new(io::ErrorKind::InvalidData, format!(
                    "invalid pack range {}+{} in {}", rr.offset, rr.len, full.display()
                )));
            }
            with alloc = alloc { buf.resize(len, 0); }
            let mut n = 0usize;
            while n < buf.len() {
                let off = rr.offset.checked_add(n.widen_to::<u64>()).ok_or_else(|| {
                    io::Error::new(io::ErrorKind::InvalidData, "pack read offset overflow")
                })?;
                let remaining = buf.get_mut(n..).ok_or_else(|| io::Error::other("invalid pack read position"))?;
                match bstd::safety::eintr_retry(
                    64,
                    || file.read_at(remaining, off),
                    |e| e.kind() == io::ErrorKind::Interrupted,
                ) {
                    Ok(0) => return Err(io::Error::new(io::ErrorKind::UnexpectedEof,
                        format!("short pack read at {off} in {}", full.display()))),
                    Ok(read) => n += read,
                    Err(e) => return Err(fs_err(FsOp::ReadStateFile, &full)(e)),
                }
            }
            out.push_in(RangeData { bytes: Some(Scratch::from_slice_in(&buf, alloc)) });
        }
        Ok(Got::Ranges(out))
    }
}

fn listing_to_dir_listing<'a>(
    listing: &Listing,
    skip_bgit: bool,
    alloc: Alloc<'a>,
) -> DirListing<'a> {
    let initial = listing.len().min(STAMP_MOST);
    let mut dl = DirListing::with_capacity(initial, initial * 16, alloc);
    for i in 0..listing.len() {
        let name = listing.leaf(i).as_str();
        if (skip_bgit && name.eq_ignore_ascii_case(".bgit")) || name.eq_ignore_ascii_case(".git") {
            continue;
        }
        dl.push(name, stamp_to_file_stat(listing.stamp(i), listing.kind(i)));
    }
    dl
}

fn add_elapsed(total: &mut u64, start: Instant) {
    let us = u64::try_from(start.elapsed().as_micros()).unwrap_or(u64::MAX);
    *total = total.saturating_add(us);
}

fn run_git_status<'a>(
    worktree: Option<PathBuf>,
    git_dir: PathBuf,
    common_dir: PathBuf,
    bgit_dir: Option<PathBuf>,
    kind: WorktreeKind,
    opts: StatusOpts,
    alloc: Alloc<'a>,
) -> io::Result<(PromptStatus<'a>, StatusTiming)> {
    // O(dirty) fast-path when an in-process FSEvents monitor (`blaze-shell` host) is active!
    if let Some(wt) = worktree.as_deref() {
        if let Some(cached) = crate::fsmonitor::try_cached_status(
            wt,
            &git_dir,
            &common_dir,
            bgit_dir.as_deref(),
            opts,
            alloc,
        )? {
            return Ok((cached, StatusTiming::default()));
        }
    }
    let scan_start_gen = match worktree.as_deref() {
        Some(wt) => crate::fsmonitor::begin_full_scan(wt)?,
        None => None,
    };

    let worktree_io = match &worktree {
        Some(wt) => Some(blaze_core::native(wt, default_io_threads())?),
        None => None,
    };
    let hide_root_bgit = bgit_dir.is_some();
    let dircache = bgit_dir.as_deref().map(DirCache::load).transpose()?;
    let mut driver = NativeGitDriver {
        worktree,
        worktree_io,
        git_dir,
        common_dir,
        bgit_dir,
        hide_root_bgit,
        dircache,
    };

    let mut machine = StatusMachine::new(opts, kind, alloc, NoPlant);
    if let Some(global_ignore) = load_global_exclude()? {
        machine.set_global_exclude(&global_ignore);
    }

    let mut timing = StatusTiming::default();
    loop {
        let m0 = Instant::now();
        let step = machine.poll().map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e.to_string()))?;
        add_elapsed(&mut timing.machine_us, m0);
        match step {
            Step::Done(status) => {
                if let Some(dc) = driver.dircache.as_mut() {
                    with alloc = alloc { dc.flush_if_dirty() }?;
                }
                if let Some(wt) = driver.worktree.as_deref() {
                    crate::fsmonitor::record_status_baseline(
                        wt,
                        &driver.git_dir,
                        &driver.common_dir,
                        driver.bgit_dir.as_deref(),
                        opts,
                        &status,
                        scan_start_gen,
                    )?;
                }
                return Ok((status, timing));
            }
            Step::Need(want) => {
                timing.rounds = timing.rounds.saturating_add(1);
                let io0 = Instant::now();
                let got = match want {
                    Want::ReadFiles(paths) => {
                        add_status_count(&mut timing.read_files_count, paths.len());
                        let r = driver.exec_read_files(&paths, alloc)?;
                        add_elapsed(&mut timing.read_files_us, io0);
                        r
                    }
                    Want::ReadWithStat(paths) => {
                        let r = driver.exec_read_with_stat(&paths, alloc)?;
                        add_elapsed(&mut timing.read_with_stat_us, io0);
                        r
                    }
                    Want::ListDirs(dirs) => {
                        add_status_count(&mut timing.list_dirs_count, dirs.len());
                        let r = driver.exec_list_dirs(&dirs, alloc)?;
                        add_elapsed(&mut timing.list_dirs_us, io0);
                        r
                    }
                    Want::StatPaths(paths) => {
                        add_status_count(&mut timing.stat_paths_count, paths.len());
                        let r = driver.exec_stat_paths(&paths, alloc)?;
                        add_elapsed(&mut timing.stat_paths_us, io0);
                        r
                    }
                    Want::ReadLinks(paths) => {
                        let r = driver.exec_read_links(&paths, alloc)?;
                        add_elapsed(&mut timing.read_links_us, io0);
                        r
                    }
                    Want::ReadRanges(reads) => {
                        let r = driver.exec_read_ranges(&reads, alloc)?;
                        add_elapsed(&mut timing.read_ranges_us, io0);
                        r
                    }
                };
                let f0 = Instant::now();
                machine
                    .feed(got)
                    .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e.to_string()))?;
                add_elapsed(&mut timing.machine_us, f0);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Pure `.bgit`-only repository status (no `.git/index` present)
// ---------------------------------------------------------------------------

struct TrackedTreeBlob {
    path: String,
    mode: u32,
    oid: Oid,
}

fn flatten_bgit_tree<'a>(
    store: &BgitDiskStore<'a>,
    tree_oid: Oid,
    prefix: &str,
    depth: usize,
    limits: Limits,
    remaining: &mut u32,
    alloc: Alloc<'a>,
    out: &mut CapVec<TrackedTreeBlob>,
) -> io::Result<()> {
    if depth > usize::from(limits.most_dir_depth.min(Limits::SHIPPED.most_dir_depth)) {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "tree depth exceeded"));
    }
    let mut raw = Scratch::new_in(alloc);
    let kind = with alloc = alloc { store.read_object_into(&tree_oid, &mut raw) }
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e.to_string()))?;
    if kind != Some(ObjectKind::Tree) {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "expected tree object"));
    }
    let mut iter = TreeIter::new(tree_oid, &raw);
    while let Some(te) = iter
        .next_entry()
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e.to_string()))?
    {
        *remaining = remaining.checked_sub(1).ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidData, "status tree entry limit exceeded")
        })?;
        let name = tree_entry_name(tree_oid, te.name)?;
        let full = if prefix.is_empty() { name.to_string() } else { format!("{prefix}/{name}") };
        if te.is_dir() {
            flatten_bgit_tree(store, te.oid, &full, depth + 1, limits, remaining, alloc, out)?;
        } else {
            with alloc = alloc { out.push(TrackedTreeBlob { path: full, mode: te.mode, oid: te.oid }); }
        }
    }
    Ok(())
}

fn run_bgit_only_status<'a>(
    worktree: &Path,
    opts: StatusOpts,
    alloc: Alloc<'a>,
) -> io::Result<(PromptStatus<'a>, StatusTiming)> {
    let store = BgitDiskStore::open(worktree, alloc)?;
    let (head, head_oid) = match store
        .read_head(alloc)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e.to_string()))?
    {
        Some(RefTarget::Symbolic(sym)) => {
            let branch = sym.as_str().strip_prefix("refs/heads/").unwrap_or(sym.as_str());
            let oid = store
                .resolve_ref("HEAD")
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e.to_string()))?;
            let short = oid.map(|o| ShortOid::from_oid(o, opts.short_oid_len));
            (Head::Branch { name: Text::from_str_in(branch, alloc), oid, short }, oid)
        }
        Some(RefTarget::Direct(oid)) => {
            (Head::Detached { oid, short: ShortOid::from_oid(oid, opts.short_oid_len) }, Some(oid))
        }
        None => (
            Head::Branch {
                name: Text::from_str_in("main", alloc),
                oid: None,
                short: None,
            },
            None,
        ),
    };

    // Flatten HEAD tree from `.bgit` mmap slabs.
    let mut tracked = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    if let Some(oid) = head_oid {
        let mut raw = Scratch::new_in(alloc);
        let kind = with alloc = alloc { store.read_object_into(&oid, &mut raw) }
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e.to_string()))?;
        if kind != Some(ObjectKind::Commit) {
            return Err(io::Error::new(io::ErrorKind::InvalidData, format!("expected HEAD commit {oid}")));
        }
        let commit = Commit::parse(&raw)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{e:?}")))?;
        let mut remaining = opts.limits.most_index_entries;
        flatten_bgit_tree(&store, commit.tree, "", 0, opts.limits, &mut remaining, alloc, &mut tracked)?;
    }
    tracked.sort_unstable_by(|a, b| a.path.as_bytes().cmp(b.path.as_bytes()));
    // Share only the immutable slice with hash workers, never the allocator grant.
    let tracked = tracked.as_slice();

    let mut ignores = IgnoreStack::new(opts.limits, alloc);
    if let Some(global_ignore) = load_global_exclude()? {
        ignores.set_global_exclude(&global_ignore, NoPlant);
    }

    let mut drv = blaze_core::native(worktree, default_io_threads())?;
    let mut timing = StatusTiming::default();

    // BFS walk worktree via parallel `Effect::Entries` (`getattrlistbulk`), loading `.gitignore`s.
    let mut queue = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    let mut wave = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    with alloc = alloc { queue.push((String::new(), None::<usize>, false)); }
    let mut disk_files: HashMap<String, (CoreKind, u32)> = HashMap::new();
    let mut untracked_entries = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    let mut collapse_roots = LinearGuard::new(CapVec::<Option<String>>::new(), move |v| v.drop_with(alloc));
    let mut remaining = usize::try_from(opts.limits.most_worktree_entries).map_err(io::Error::other)?;
    let mut depth = 0usize;

    while !queue.is_empty() {
        if depth > usize::from(opts.limits.most_dir_depth) {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "status directory depth exceeded"));
        }
        depth += 1;
        wave.clear();
        blaze_own::swap_linear(&mut *wave, &mut *queue);
        let mut effects = Vec::with_capacity(wave.len());
        for (k, (dir, _, _)) in wave.iter().enumerate() {
            crate::check_dir(&worktree.join(dir)).map_err(io::Error::other)?;
            let dir_name = if dir.is_empty() {
                DirName::Root
            } else if let Some(fname) = FileName::new(dir) {
                DirName::from(fname)
            } else {
                return Err(io::Error::new(io::ErrorKind::InvalidData, format!("invalid directory {dir}")));
            };
            effects.push(Effect::Entries { dir: dir_name, tag: Tag(k.widen_to::<u64>()) });
        }
        let mut listings = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
        with alloc = alloc { listings.extend_from_iter((0..wave.len()).map(|_| None)); }
        let io0 = Instant::now();
        status_batch(&mut drv, &mut effects, |_| None, |comp| {
            if let Done::Entries(listing) = comp.done {
                let slot = usize::try_from(comp.tag.0).map_err(io::Error::other)?;
                *listings.get_mut(slot).ok_or_else(invalid_slot)? = Some(listing);
            }
            Ok(())
        })?;
        add_status_count(&mut timing.list_dirs_count, wave.len());
        add_elapsed(&mut timing.list_dirs_us, io0);
        timing.rounds = timing.rounds.saturating_add(1);

        for ((dir, collapsed, tracked_only), maybe_listing) in wave.iter().zip(listings.iter_mut()) {
            let (collapsed, tracked_only) = (*collapsed, *tracked_only);
            let Some(listing) = maybe_listing.take() else {
                return Err(io::Error::other(format!("status could not list {}", worktree.join(dir).display())));
            };
            remaining = remaining.checked_sub(listing.len()).ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "status worktree entry limit exceeded")
            })?;
            if let Some(idx) = collapsed {
                if collapse_roots.get(idx).ok_or_else(invalid_slot)?.is_none() {
                    continue;
                }
            }
            if !tracked_only
                && listing.find(".gitignore").is_some_and(|i| listing.kind(i) == CoreKind::File)
            {
                let gi_path =
                    if dir.is_empty() { worktree.join(".gitignore") } else { worktree.join(dir).join(".gitignore") };
                let bytes = crate::read_bounded(&gi_path, Limits::SHIPPED.most_object_bytes).map_err(fs_err(FsOp::ReadWorktreeFile, &gi_path))?;
                ignores.add_folder_gitignore(dir, &bytes, NoPlant);
            }
            for i in 0..listing.len() {
                let leaf = listing.leaf(i).as_str();
                if leaf.eq_ignore_ascii_case(".git") || leaf.eq_ignore_ascii_case(".bgit") {
                    continue;
                }
                crate::disk::validate_worktree_path(leaf)?;
                let child = if dir.is_empty() { leaf.to_string() } else { format!("{dir}/{leaf}") };
                let kind = listing.kind(i);
                if kind == CoreKind::Dir {
                    let ignored = tracked_only || ignores.is_ignored(&child, true);
                    if tracked_has_prefix(tracked, &child) {
                        // Ignore rules never hide tracked descendants.
                        with alloc = alloc { queue.push((child, None, ignored)); }
                        continue;
                    }
                    if ignored {
                        continue;
                    }
                    match opts.untracked {
                        UntrackedMode::Off => {}
                        UntrackedMode::All => with alloc = alloc { queue.push((child, None, false)); },
                        UntrackedMode::Normal => {
                            let root = collapsed.unwrap_or_else(|| {
                                with alloc = alloc { collapse_roots.push(Some(format!("{child}/"))); }
                                collapse_roots.len() - 1
                            });
                            with alloc = alloc { queue.push((child, Some(root), false)); }
                        }
                    }
                } else {
                    let mode = listing.stamp(i).mode;
                    if tracked.binary_search_by(|t| t.path.as_bytes().cmp(child.as_bytes())).is_ok() {
                        disk_files.insert(child, (kind, mode));
                    } else if !tracked_only
                        && opts.untracked != UntrackedMode::Off
                        && !ignores.is_ignored(&child, false)
                    {
                        if let Some(idx) = collapsed {
                            if let Some(root) = collapse_roots.get_mut(idx).ok_or_else(invalid_slot)?.take() {
                                with alloc = alloc { untracked_entries.push(root); }
                            }
                            break;
                        }
                        with alloc = alloc { untracked_entries.push(child); }
                    }
                }
            }
        }
    }

    // Compare tracked files in parallel across cores!
    let mut counts = StatusCounts::default();
    let mut entries = Scratch::new_in(alloc);

    let mut to_hash = Scratch::new_in(alloc);
    for (idx, t) in tracked.iter().enumerate() {
        let Some(&(kind, mode)) = disk_files.get(&t.path) else {
            counts.deleted = counts.deleted.saturating_add(1);
            if opts.detail == Detail::Full {
                entries.push_in(StatusEntry {
                    path: Text::from_str_in(&t.path, alloc),
                    index: FileStatus::Unmodified,
                    worktree: FileStatus::Deleted,
                    unmerged: false,
                });
            }
            continue;
        };
        let is_symlink = (t.mode & 0o170000) == 0o120000;
        let want_kind = if is_symlink { CoreKind::Link } else { CoreKind::File };
        if kind != want_kind {
            counts.typechanged = counts.typechanged.saturating_add(1);
            if opts.detail == Detail::Full {
                entries.push_in(StatusEntry {
                    path: Text::from_str_in(&t.path, alloc),
                    index: FileStatus::Unmodified,
                    worktree: FileStatus::TypeChanged,
                    unmerged: false,
                });
            }
            continue;
        }
        if !is_symlink && ((t.mode & 0o111 != 0) != (mode & 0o111 != 0)) {
            counts.modified = counts.modified.saturating_add(1);
            if opts.detail == Detail::Full {
                entries.push_in(StatusEntry {
                    path: Text::from_str_in(&t.path, alloc),
                    index: FileStatus::Unmodified,
                    worktree: FileStatus::Modified,
                    unmerged: false,
                });
            }
            continue;
        }
        to_hash.push_in((idx, is_symlink));
    }

    let compare = |chunk: &[(usize, bool)]| -> io::Result<Vec<usize>> {
        let mut diffs = Vec::new();
        for &(idx, is_symlink) in chunk {
            let t = tracked.get(idx).ok_or_else(invalid_slot)?;
            let full = crate::disk::worktree_target(worktree, &t.path)?;
            let oid = if is_symlink {
                let link = fs::read_link(&full).map_err(fs_err(FsOp::ReadWorktreeFile, &full))?;
                oid_of(ObjectKind::Blob, link.as_os_str().as_encoded_bytes())
            } else {
                let bytes = crate::read_bounded(&full, Limits::SHIPPED.most_object_bytes).map_err(fs_err(FsOp::ReadWorktreeFile, &full))?;
                oid_of(ObjectKind::Blob, &bytes)
            };
            if oid != t.oid {
                diffs.push(idx);
            }
        }
        Ok(diffs)
    };
    let modified_indices = if to_hash.len() >= 8 {
        let n_threads = default_io_threads().min(to_hash.len());
        let chunk_sz = blaze_core::chunks_for(to_hash.len(), n_threads);
        std::thread::scope(|s| -> io::Result<Vec<usize>> {
            let mut handles = Scratch::new_in(alloc);
            for chunk in to_hash.chunks(chunk_sz) {
                let compare = &compare;
                handles.push_in(std::thread::Builder::new().spawn_scoped(s, move || compare(chunk)));
            }
            crate::join_workers(handles, "status hash worker panicked")
        })?
    } else {
        compare(&to_hash)?
    };

    for idx in modified_indices {
        let t = tracked.get(idx).ok_or_else(invalid_slot)?;
        counts.modified = counts.modified.saturating_add(1);
        if opts.detail == Detail::Full {
            entries.push_in(StatusEntry {
                path: Text::from_str_in(&t.path, alloc),
                index: FileStatus::Unmodified,
                worktree: FileStatus::Modified,
                unmerged: false,
            });
        }
    }

    for path in untracked_entries.iter() {
        counts.untracked = counts.untracked.saturating_add(1);
        if opts.detail == Detail::Full {
            entries.push_in(StatusEntry {
                path: Text::from_str_in(path, alloc),
                index: FileStatus::Untracked,
                worktree: FileStatus::Untracked,
                unmerged: false,
            });
        }
    }

    entries.sort_unstable_by(|a, b| a.path.as_str().cmp(b.path.as_str()));

    Ok((
        PromptStatus {
            head,
            tag: None,
            state: RepoState::Clean,
            upstream: None,
            counts,
            worktree: WorktreeKind::Normal,
            truncated: Truncated { ignore_rules_capped: ignores.rules_capped, ..Truncated::default() },
            changed_samples: Scratch::new_in(alloc),
            entries,
        },
        timing,
    ))
}

fn tracked_has_prefix(tracked: &[TrackedTreeBlob], dir: &str) -> bool {
    let dir_bytes = dir.as_bytes();
    let start = tracked.partition_point(|t| {
        let p = t.path.as_bytes();
        match p.strip_prefix(dir_bytes) {
            Some(rest) => rest.first().map_or(true, |&byte| byte < b'/'),
            None => p < dir_bytes,
        }
    });
    tracked.get(start).is_some_and(|t| {
        t.path.as_bytes().strip_prefix(dir_bytes).is_some_and(|rest| rest.starts_with(b"/"))
    })
}
