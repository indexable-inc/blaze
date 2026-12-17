//! Sans-IO lazy copy-on-write Virtual Filesystem ([`LazyVfs`]) over any [`ObjectStore`].
//!
//! Mounts a Git commit tree in **O(1)** time (zero files written to disk, zero subtrees parsed up
//! front). Directories are hydrated lazily on first `lookup` / `readdir`; file sizes are served
//! via [`ObjectStore::object_size`] (O(log N) with zero Zstd decompression on `.bgit` `BGIX`);
//! file payloads are read lazily on demand; and edits/creates/deletes/renames are held in a
//! copy-on-write overlay that computes exact `status` and writes new Git trees in **O(dirty)**
//! time regardless of repository size.
//!
//! Also provides the `BGOV` v1 binary overlay-status manifest codec so `bgit status <mount>` can
//! read exact dirty status in microseconds without walking the mounted tree.

#![blaze::sans_io]

use blaze_git_fetch::{Kind as ObjectKind, Oid, oid_of};
use blaze_own::Alloc;
use blaze_own::cap::{String as CapString, Vec as CapVec};

use crate::{
    ErrorKind, FileStatus, GitError, GitFile, StatusCounts, StatusEntry, UntrackedMode,
    guarded::{Guarded, Scratch, Text, guard},
    merge::copy_bytes,
    objects::TreeIter,
    storage::{ObjectStore, TreeBuildEntry, encode_tree_into},
};

/// Root directory inode number (POSIX / NFSv3 convention: never 0).
pub const ROOT_INO: u64 = 1;

/// Bounds for [`LazyVfs`] (rule `bounded-progress`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VfsLimits {
    pub most_inodes: usize,
    pub most_file_bytes: usize,
    pub most_dir_depth: u16,
}

impl VfsLimits {
    pub const SHIPPED: VfsLimits = VfsLimits {
        most_inodes: 4 << 20,
        most_file_bytes: 256 << 20,
        most_dir_depth: 128,
    };
}

/// Configuration for [`LazyVfs::new`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VfsOpts {
    pub read_only: bool,
    pub uid: u32,
    pub gid: u32,
    pub base_mtime_sec: u32,
    pub limits: VfsLimits,
}

impl VfsOpts {
    pub const DEFAULT: VfsOpts = VfsOpts {
        read_only: false,
        uid: 501,
        gid: 20,
        base_mtime_sec: 1_700_000_000,
        limits: VfsLimits::SHIPPED,
    };
}

/// POSIX / NFSv3 node kind.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VfsKind {
    File,
    Dir,
    Symlink,
}

/// POSIX / NFSv3 attributes for one inode.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VfsAttr {
    pub ino: u64,
    pub kind: VfsKind,
    /// Full POSIX mode bits (e.g. `0o100644`, `0o100755`, `0o040755`, `0o120777`).
    pub mode: u32,
    pub nlink: u32,
    pub uid: u32,
    pub gid: u32,
    pub size: u64,
    pub mtime_sec: u32,
    pub ctime_sec: u32,
}

/// One entry returned by [`LazyVfs::readdir`].
#[derive(PartialEq, Eq, Debug)]
pub struct VfsDirEntry<'a> {
    pub name: Text<'a>,
    pub ino: u64,
    pub cookie: u64,
    pub attr: VfsAttr,
}

/// Typed VFS error mapped directly to NFSv3 `nfsstat3` status codes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VfsError {
    NoEnt,
    Exist,
    NotDir,
    IsDir,
    NotEmpty,
    ReadOnly,
    Inval,
    NameTooLong,
    NoSpc,
    Io(GitError),
}

impl From<GitError> for VfsError {
    fn from(e: GitError) -> VfsError {
        VfsError::Io(e)
    }
}

/// Live hydration and overlay telemetry counters.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct VfsStats {
    pub trees_hydrated: u64,
    pub blobs_stat_cached: u64,
    pub blobs_read_from_store: u64,
    pub cow_promotions: u64,
    pub total_inodes: u64,
    pub overlay_generation: u64,
}

/// Base Git tree entry recorded when a directory is first hydrated (for O(dirty) status diffing).
struct BaseChild<'a> {
    name: Guarded<'a, CapString>,
    oid: Oid,
    mode: u32,
}

struct DirState<'a> {
    base_tree: Option<Oid>,
    gitlink: Option<Oid>,
    loaded: bool,
    /// Base entries from `base_tree` (populated when `loaded` becomes true).
    base_children: Scratch<'a, BaseChild<'a>>,
    /// Current live entries sorted by `name` bytes: `(name, child_ino)`.
    children: Scratch<'a, (Guarded<'a, CapString>, u64)>,
    /// True if this directory or any descendant has overlay edits/creates/deletes.
    subtree_dirty: bool,
    /// True if this directory itself had children added, removed, or renamed.
    dir_dirty: bool,
}

struct FileState<'a> {
    base_oid: Option<Oid>,
    size_hint: Option<u64>,
    overlay_bytes: Option<Scratch<'a, u8>>,
    mode: u32,
    dirty: bool,
}

struct SymlinkState<'a> {
    base_oid: Option<Oid>,
    overlay_target: Option<Scratch<'a, u8>>,
}

enum NewChild<'b> {
    File { mode: u32, exclusive: bool },
    Dir,
    Symlink(&'b [u8]),
}

enum NodeBody<'a> {
    Dir(DirState<'a>),
    File(FileState<'a>),
    Symlink(SymlinkState<'a>),
}

struct VfsNode<'a> {
    ino: u64,
    parent: u64,
    name_len: usize,
    mtime_sec: u32,
    ctime_sec: u32,
    body: NodeBody<'a>,
}

/// Lazy copy-on-write virtual filesystem over a Git commit tree stored in any [`ObjectStore`].
pub struct LazyVfs<'a> {
    opts: VfsOpts,
    nodes: Scratch<'a, VfsNode<'a>>,
    stats: VfsStats,
    alloc: Alloc<'a>,
}

impl<'a> LazyVfs<'a> {
    /// Mount `root_tree` lazily in **O(1)** (0 objects read, 0 files materialized).
    pub fn new(root_tree: Option<Oid>, opts: VfsOpts, alloc: Alloc<'a>) -> LazyVfs<'a> {
        // Callers may tighten the limits, including the recursion bound.
        let mut opts = opts;
        opts.limits.most_inodes = opts.limits.most_inodes.min(VfsLimits::SHIPPED.most_inodes);
        opts.limits.most_file_bytes = opts.limits.most_file_bytes.min(VfsLimits::SHIPPED.most_file_bytes);
        opts.limits.most_dir_depth = opts.limits.most_dir_depth.min(VfsLimits::SHIPPED.most_dir_depth);
        let nodes = with alloc = alloc {
            let mut nodes = Scratch::with_capacity(64);
            nodes.push(VfsNode {
                ino: ROOT_INO,
                parent: ROOT_INO,
                name_len: 0,
                mtime_sec: opts.base_mtime_sec,
                ctime_sec: opts.base_mtime_sec,
                body: NodeBody::Dir(DirState {
                    base_tree: root_tree,
                    gitlink: None,
                    loaded: root_tree.is_none(),
                    base_children: Scratch::new(),
                    children: Scratch::new(),
                    subtree_dirty: false,
                    dir_dirty: false,
                }),
            });
            nodes
        };
        let stats = VfsStats { total_inodes: 1, ..VfsStats::default() };
        LazyVfs { opts, nodes, stats, alloc }
    }

    #[inline]
    pub fn opts(&self) -> VfsOpts {
        self.opts
    }

    #[inline]
    pub fn stats(&self) -> VfsStats {
        self.stats
    }

    #[inline]
    pub fn overlay_generation(&self) -> u64 {
        self.stats.overlay_generation
    }

    #[inline]
    fn slot(&self, ino: u64) -> Result<usize, VfsError> {
        let Ok(idx) = usize::try_from(ino.checked_sub(1).ok_or(VfsError::NoEnt)?) else {
            return Err(VfsError::NoEnt);
        };
        if self.node(idx)?.ino != ino {
            return Err(VfsError::NoEnt);
        }
        Ok(idx)
    }

    fn node(&self, idx: usize) -> Result<&VfsNode<'a>, VfsError> {
        self.nodes.get(idx).ok_or(VfsError::NoEnt)
    }

    fn directory_position(&self, mut ino: u64) -> Result<(usize, usize), VfsError> {
        // Prefix length includes the slash before a potential child.
        let mut prefix = 0;
        for depth in 0..self.nodes.len() {
            let node = self.node(self.slot(ino)?)?;
            if !matches!(node.body, NodeBody::Dir(_)) {
                return Err(VfsError::NotDir);
            }
            if ino == ROOT_INO {
                return Ok((depth, prefix));
            }
            prefix += node.name_len + 1;
            ino = node.parent;
        }
        Err(VfsError::Inval)
    }

    fn check_child(&self, depth: usize, path_len: usize, directory: bool) -> Result<(), VfsError> {
        if path_len > crate::MAX_PATH_BYTES
            || depth >= crate::MAX_PATH_DEPTH
            || (directory && depth >= usize::from(self.opts.limits.most_dir_depth))
        {
            return Err(VfsError::NameTooLong);
        }
        Ok(())
    }

    fn alloc_node(&mut self, parent: u64, name_len: usize, now_sec: u32, body: NodeBody<'a>) -> Result<u64, VfsError> {
        if self.nodes.len() >= self.opts.limits.most_inodes {
            return Err(VfsError::NoSpc);
        }
        let ino = crate::offset(self.nodes.len()) + 1;
        with alloc = self.alloc {
            self.nodes.push(VfsNode { ino, parent, name_len, mtime_sec: now_sec, ctime_sec: now_sec, body });
        }
        self.stats.total_inodes = ino;
        Ok(ino)
    }

    fn mark_ancestors_dirty(&mut self, mut ino: u64) -> Result<(), VfsError> {
        self.stats.overlay_generation = self.stats.overlay_generation.saturating_add(1);
        for _ in 0..self.nodes.len() {
            // A still-open unlinked file may outlive its parent directory.
            let idx = match self.slot(ino) {
                Ok(idx) => idx,
                Err(VfsError::NoEnt) => break,
                Err(err) => return Err(err),
            };
            let node = self.nodes.get_mut(idx).ok_or(VfsError::NoEnt)?;
            let parent = node.parent;
            if let NodeBody::Dir(d) = &mut node.body {
                if d.subtree_dirty {
                    break;
                }
                d.subtree_dirty = true;
            }
            if parent == ino {
                break;
            }
            ino = parent;
        }
        Ok(())
    }

    fn read_base_children(
        &self,
        oid: Oid,
        capacity: usize,
        store: &impl ObjectStore<'a>,
        alloc: Alloc<'a>,
    ) -> Result<Scratch<'a, BaseChild<'a>>, VfsError> {
        let mut raw = with alloc = alloc { Scratch::new() };
        let Some(kind) = (with alloc = alloc { crate::storage::read_verified(store, &oid, &mut raw) })? else {
            return Err(VfsError::Io(GitError {
                file: GitFile::TreeObject(oid),
                at: 0,
                kind: ErrorKind::ObjectMissing(oid),
            }));
        };
        if kind != ObjectKind::Tree {
            return Err(VfsError::Io(GitError {
                file: GitFile::TreeObject(oid),
                at: 0,
                kind: ErrorKind::WrongObjectKind { want: ObjectKind::Tree, got: kind },
            }));
        }

        let mut base_children = with alloc = alloc { Scratch::new() };

        let mut iter = TreeIter::new(oid, &raw);
        while let Some(te) = iter.next_entry()? {
            let name_str = component_str(te.name)?;
            validate_component(name_str)?;
            if base_children.len() >= capacity {
                return Err(VfsError::NoSpc);
            }
            with alloc = alloc {
                base_children.push(BaseChild {
                    name: guard(CapString::from_str(name_str), alloc),
                    oid: te.oid,
                    mode: te.mode,
                });
            }
        }
        // Publish inodes only after validating every name and the complete inode budget.
        base_children.sort_unstable_by(|a, b| a.name.0.as_bytes().cmp(b.name.0.as_bytes()));
        if base_children.windows(2).any(|w| matches!(w, [a, b] if a.name == b.name)) {
            return Err(VfsError::Inval);
        }
        Ok(base_children)
    }

    /// Lazily hydrate directory `dir_ino` from `store` on first access.
    fn ensure_dir_loaded(
        &mut self,
        dir_ino: u64,
        store: &impl ObjectStore<'a>,
    ) -> Result<(), VfsError> {
        let idx = self.slot(dir_ino)?;
        let oid = match &self.node(idx)?.body {
            NodeBody::Dir(d) if d.loaded => return Ok(()),
            NodeBody::Dir(d) => d.base_tree.ok_or(VfsError::Inval)?,
            NodeBody::File(_) | NodeBody::Symlink(_) => return Err(VfsError::NotDir),
        };
        let alloc = self.alloc;
        let capacity = self.opts.limits.most_inodes.saturating_sub(self.nodes.len());
        let base_children = self.read_base_children(oid, capacity, store, alloc)?;
        let (depth, prefix) = self.directory_position(dir_ino)?;
        for te in &base_children {
            self.check_child(depth, prefix + te.name.0.len(), te.mode == 0o040000)?;
        }
        let mut live_children = with alloc = alloc { Scratch::new() };
        let base_mtime = self.opts.base_mtime_sec;
        for te in &base_children {
            let name_str = te.name.0.as_str();
            let body = if te.mode == 0o040000 {
                NodeBody::Dir(DirState {
                    base_tree: Some(te.oid),
                    gitlink: None,
                    loaded: false,
                    base_children: with alloc = alloc { Scratch::new() },
                    children: with alloc = alloc { Scratch::new() },
                    subtree_dirty: false,
                    dir_dirty: false,
                })
            } else if (te.mode & 0o170000) == 0o120000 {
                NodeBody::Symlink(SymlinkState {
                    base_oid: Some(te.oid),
                    overlay_target: None,
                })
            } else if (te.mode & 0o170000) == 0o160000 {
                // Gitlink / submodule: expose as empty directory placeholder (matches git checkout).
                NodeBody::Dir(DirState {
                    base_tree: None,
                    gitlink: Some(te.oid),
                    loaded: true,
                    base_children: with alloc = alloc { Scratch::new() },
                    children: with alloc = alloc { Scratch::new() },
                    subtree_dirty: false,
                    dir_dirty: false,
                })
            } else {
                let mode = if te.mode & 0o111 != 0 { 0o100755 } else { 0o100644 };
                NodeBody::File(FileState {
                    base_oid: Some(te.oid),
                    size_hint: None,
                    overlay_bytes: None,
                    mode,
                    dirty: false,
                })
            };
            let child_ino = self.alloc_node(dir_ino, name_str.len(), base_mtime, body)?;
            with alloc = alloc {
                live_children.push((guard(CapString::from_str(name_str), alloc), child_ino));
            }
        }

        if let NodeBody::Dir(ref mut d) = self.nodes.get_mut(idx).ok_or(VfsError::NoEnt)?.body {
            d.base_children = base_children;
            d.children = live_children;
            d.loaded = true;
        }
        self.stats.trees_hydrated = self.stats.trees_hydrated.saturating_add(1);
        Ok(())
    }

    /// Return POSIX attributes for `ino`, using O(log N) zero-decompression `object_size` for
    /// unhydrated base blobs!
    pub fn getattr(
        &mut self,
        ino: u64,
        store: &impl ObjectStore<'a>,
    ) -> Result<VfsAttr, VfsError> {
        let idx = self.slot(ino)?;
        // Resolve lazy blob/symlink size if not cached yet.
        let need_size_oid = match &self.node(idx)?.body {
            NodeBody::File(f) if f.overlay_bytes.is_none() && f.size_hint.is_none() => f.base_oid,
            NodeBody::Symlink(s) if s.overlay_target.is_none() => s.base_oid,
            NodeBody::File(_) | NodeBody::Symlink(_) | NodeBody::Dir(_) => None,
        };
        let resolved_size = if let Some(oid) = need_size_oid {
            let sz = store.object_size(&oid, self.alloc)?.ok_or(VfsError::NoEnt)?;
            self.stats.blobs_stat_cached = self.stats.blobs_stat_cached.saturating_add(1);
            Some(sz)
        } else {
            None
        };
        if let (Some(sz), NodeBody::File(f)) = (resolved_size, &mut self.nodes.get_mut(idx).ok_or(VfsError::NoEnt)?.body) {
            f.size_hint = Some(sz);
        }

        let node = self.node(idx)?;
        let (kind, mode, nlink, size) = match &node.body {
            NodeBody::Dir(d) => {
                let n = if d.loaded {
                    let Ok(children) = u32::try_from(d.children.len()) else { return Err(VfsError::NoSpc) };
                    children.checked_add(2).ok_or(VfsError::NoSpc)?
                } else {
                    2
                };
                (VfsKind::Dir, 0o040755, n, 4096)
            }
            NodeBody::File(f) => {
                let sz = if let Some(ref b) = f.overlay_bytes {
                    crate::offset(b.len())
                } else {
                    f.size_hint.unwrap_or(0)
                };
                (VfsKind::File, f.mode, 1, sz)
            }
            NodeBody::Symlink(s) => {
                let sz = if let Some(ref t) = s.overlay_target {
                    crate::offset(t.len())
                } else {
                    resolved_size.unwrap_or(0)
                };
                (VfsKind::Symlink, 0o120777, 1, sz)
            }
        };
        Ok(VfsAttr {
            ino: node.ino,
            kind,
            mode,
            nlink,
            uid: self.opts.uid,
            gid: self.opts.gid,
            size,
            mtime_sec: node.mtime_sec,
            ctime_sec: node.ctime_sec,
        })
    }

    /// Look up a single component, including `.` and `..` (root is its own parent).
    pub fn lookup(
        &mut self,
        dir_ino: u64,
        name: &str,
        store: &impl ObjectStore<'a>,
    ) -> Result<(u64, VfsAttr), VfsError> {
        if name == "." || name == ".." {
            let node = self.node(self.slot(dir_ino)?)?;
            if !matches!(node.body, NodeBody::Dir(_)) {
                return Err(VfsError::NotDir);
            }
            let ino = if name == "." { dir_ino } else { node.parent };
            return Ok((ino, self.getattr(ino, store)?));
        }
        validate_component(name)?;
        self.ensure_dir_loaded(dir_ino, store)?;
        let idx = self.slot(dir_ino)?;
        let child_ino = match &self.node(idx)?.body {
            NodeBody::Dir(d) => d
                .children
                .binary_search_by(|(n, _)| n.0.as_bytes().cmp(name.as_bytes()))
                .ok()
                .and_then(|pos| d.children.get(pos).map(|child| child.1)),
            NodeBody::File(_) | NodeBody::Symlink(_) => return Err(VfsError::NotDir),
        };
        let Some(ino) = child_ino else {
            return Err(VfsError::NoEnt);
        };
        let attr = self.getattr(ino, store)?;
        Ok((ino, attr))
    }

    /// Read directory entries starting strictly after `after_cookie` (`0` starts at `.`).
    /// Returns `(entries, eof)`, at most 65,536 entries per page.
    pub fn readdir(
        &mut self,
        dir_ino: u64,
        after_cookie: u64,
        max_entries: usize,
        store: &impl ObjectStore<'a>,
    ) -> Result<(Scratch<'a, VfsDirEntry<'a>>, bool), VfsError> {
        self.ensure_dir_loaded(dir_ino, store)?;
        let idx = self.slot(dir_ino)?;
        let parent_ino = self.node(idx)?.parent;

        let NodeBody::Dir(dir) = &self.node(idx)?.body else {
            return Err(VfsError::NotDir);
        };
        let total = 2 + dir.children.len();
        let start = usize::try_from(after_cookie).unwrap_or(total).min(total);
        let end = start.saturating_add(max_entries.clamp(1, 65_536)).min(total);

        with alloc = self.alloc {
            let mut out = Scratch::with_capacity(end - start);
            for pos in start..end {
                // Own only the requested names before borrowing the VFS mutably for getattr.
                let (name, ino) = if pos == 0 {
                    (Text::new("."), dir_ino)
                } else if pos == 1 {
                    (Text::new(".."), parent_ino)
                } else {
                    let NodeBody::Dir(dir) = &self.node(idx)?.body else {
                        return Err(VfsError::NotDir);
                    };
                    let (name, ino) = dir.children.get(pos - 2).ok_or(VfsError::Inval)?;
                    (Text::new(name.0.as_str()), *ino)
                };
                let attr = self.getattr(ino, store)?;
                out.push(VfsDirEntry { name, ino, cookie: crate::offset(pos + 1), attr });
            }
            Ok((out, end == total))
        }
    }

    fn read_base_blob(
        &mut self,
        oid: Oid,
        limit: usize,
        store: &impl ObjectStore<'a>,
    ) -> Result<Scratch<'a, u8>, VfsError> {
        let size = store.object_size(&oid, self.alloc)?.ok_or(VfsError::NoEnt)?;
        if size > crate::offset(limit.min(self.opts.limits.most_file_bytes)) {
            return Err(VfsError::NoSpc);
        }
        let mut bytes = Scratch::new_in(self.alloc);
        let kind = (with alloc = self.alloc { crate::storage::read_verified(store, &oid, &mut bytes) })?
            .ok_or(VfsError::NoEnt)?;
        if kind != ObjectKind::Blob || crate::offset(bytes.len()) != size {
            return Err(VfsError::Inval);
        }
        self.stats.blobs_read_from_store = self.stats.blobs_read_from_store.saturating_add(1);
        Ok(bytes)
    }

    /// Read up to `count` bytes starting at `offset` from regular file `ino`. Returns `eof`.
    pub fn read(
        &mut self,
        ino: u64,
        offset: u64,
        count: usize,
        store: &impl ObjectStore<'a>,
        out: &mut CapVec<u8>,
    ) -> Result<bool, VfsError> using alloc: Alloc<'_> {
        out.clear();
        let idx = self.slot(ino)?;
        let base_oid = match &self.node(idx)?.body {
            NodeBody::File(f) => {
                if let Some(ref bytes) = f.overlay_bytes {
                    let start = usize::try_from(offset).unwrap_or(bytes.len()).min(bytes.len());
                    let end = start.saturating_add(count).min(bytes.len());
                    out.extend_from_slice(bytes.get(start..end).ok_or(VfsError::Inval)?);
                    return Ok(end >= bytes.len());
                }
                f.base_oid
            }
            NodeBody::Dir(_) => return Err(VfsError::IsDir),
            NodeBody::Symlink(_) => return Err(VfsError::Inval),
        };

        let Some(oid) = base_oid else {
            return Ok(true);
        };
        let whole = self.read_base_blob(oid, self.opts.limits.most_file_bytes, store)?;
        if let NodeBody::File(ref mut f) = self.nodes.get_mut(idx).ok_or(VfsError::NoEnt)?.body {
            f.size_hint = Some(crate::offset(whole.len()));
        }
        let start = usize::try_from(offset).unwrap_or(whole.len()).min(whole.len());
        let end = start.saturating_add(count).min(whole.len());
        out.extend_from_slice(whole.get(start..end).ok_or(VfsError::Inval)?);
        Ok(end >= whole.len())
    }

    /// Read symlink target bytes of `ino`.
    pub fn readlink(
        &mut self,
        ino: u64,
        store: &impl ObjectStore<'a>,
        out: &mut CapVec<u8>,
    ) -> Result<(), VfsError> using alloc: Alloc<'_> {
        out.clear();
        let idx = self.slot(ino)?;
        let NodeBody::Symlink(link) = &self.node(idx)?.body else {
            return Err(VfsError::Inval);
        };
        // Renaming the link or an ancestor can change the allowed depth.
        let depth = self.directory_position(self.node(idx)?.parent)?.0;
        if let Some(ref target) = link.overlay_target {
            if !crate::valid_symlink_target(target, depth) {
                return Err(VfsError::Inval);
            }
            out.extend_from_slice(target);
            return Ok(());
        }
        let oid = link.base_oid.ok_or(VfsError::Inval)?;
        let target = self.read_base_blob(oid, crate::MAX_PATH_BYTES, store)?;
        if !crate::valid_symlink_target(&target, depth) {
            return Err(VfsError::Inval);
        }
        out.extend_from_slice(&target);
        Ok(())
    }

    fn ensure_file_cow(&mut self, idx: usize, skip_read: bool, store: &impl ObjectStore<'a>) -> Result<(), VfsError> {
        let base_oid = match &self.node(idx)?.body {
            NodeBody::File(f) => {
                if f.overlay_bytes.is_some() {
                    return Ok(());
                }
                f.base_oid
            }
            NodeBody::Dir(_) => return Err(VfsError::IsDir),
            NodeBody::Symlink(_) => return Err(VfsError::Inval),
        };
        let buf = match base_oid {
            Some(oid) if !skip_read => self.read_base_blob(oid, self.opts.limits.most_file_bytes, store)?,
            Some(_) | None => Scratch::new_in(self.alloc),
        };
        if let NodeBody::File(ref mut f) = self.nodes.get_mut(idx).ok_or(VfsError::NoEnt)?.body {
            f.size_hint = Some(crate::offset(buf.len()));
            f.overlay_bytes = Some(buf);
        }
        self.stats.cow_promotions = self.stats.cow_promotions.saturating_add(1);
        Ok(())
    }

    /// Copy-on-write write to regular file `ino` at `offset`.
    pub fn write(
        &mut self,
        ino: u64,
        offset: u64,
        data: &[u8],
        now_sec: u32,
        store: &impl ObjectStore<'a>,
    ) -> Result<VfsAttr, VfsError> {
        if self.opts.read_only {
            return Err(VfsError::ReadOnly);
        }
        let idx = self.slot(ino)?;
        if data.is_empty() {
            return match &self.node(idx)?.body {
                NodeBody::File(_) => self.getattr(ino, store),
                NodeBody::Dir(_) => Err(VfsError::IsDir),
                NodeBody::Symlink(_) => Err(VfsError::Inval),
            };
        }
        let Ok(start) = usize::try_from(offset) else { return Err(VfsError::NoSpc) };
        let end = start.checked_add(data.len()).ok_or(VfsError::NoSpc)?;
        if end > self.opts.limits.most_file_bytes.min(usize::MAX >> 1) {
            return Err(VfsError::NoSpc);
        }
        self.ensure_file_cow(idx, false, store)?;
        let node = self.nodes.get_mut(idx).ok_or(VfsError::NoEnt)?;
        if let NodeBody::File(ref mut f) = node.body {
            let buf = f.overlay_bytes.as_mut().ok_or(VfsError::Inval)?;
            if end > buf.len() {
                with alloc = self.alloc { buf.resize(end, 0); }
            }
            buf.as_mut_slice().get_mut(start..end).ok_or(VfsError::NoSpc)?.copy_from_slice(data);
            f.size_hint = Some(crate::offset(buf.len()));
            f.dirty = true;
        }
        node.mtime_sec = now_sec;
        node.ctime_sec = now_sec;
        let parent = node.parent;
        self.mark_ancestors_dirty(parent)?;
        self.getattr(ino, store)
    }

    /// Update mode, size (truncate), or mtime on `ino`.
    pub fn setattr(
        &mut self,
        ino: u64,
        mode: Option<u32>,
        size: Option<u64>,
        mtime_sec: Option<u32>,
        now_sec: u32,
        store: &impl ObjectStore<'a>,
    ) -> Result<VfsAttr, VfsError> {
        if self.opts.read_only {
            return Err(VfsError::ReadOnly);
        }
        let idx = self.slot(ino)?;
        let mut changed_content = false;

        if let Some(new_sz) = size {
            let Ok(new_len) = usize::try_from(new_sz) else { return Err(VfsError::NoSpc) };
            if new_len > self.opts.limits.most_file_bytes.min(usize::MAX >> 1) {
                return Err(VfsError::NoSpc);
            }
            // Instant O_TRUNC when truncating to 0: no need to inflate the base blob!
            self.ensure_file_cow(idx, new_len == 0, store)?;
            if let NodeBody::File(ref mut f) = self.nodes.get_mut(idx).ok_or(VfsError::NoEnt)?.body {
                let buf = f.overlay_bytes.as_mut().ok_or(VfsError::Inval)?;
                with alloc = self.alloc { buf.resize(new_len, 0); }
                f.size_hint = Some(new_sz);
                f.dirty = true;
                changed_content = true;
            }
        }

        let node = self.nodes.get_mut(idx).ok_or(VfsError::NoEnt)?;
        if let (Some(m), NodeBody::File(f)) = (mode, &mut node.body) {
            let norm = if m & 0o111 != 0 { 0o100755 } else { 0o100644 };
            if f.mode != norm {
                f.mode = norm;
                f.dirty = true;
                changed_content = true;
            }
        }

        if let Some(mt) = mtime_sec {
            node.mtime_sec = mt;
        } else if changed_content {
            node.mtime_sec = now_sec;
        }
        node.ctime_sec = now_sec;
        if changed_content {
            let parent = node.parent;
            self.mark_ancestors_dirty(parent)?;
        }
        self.getattr(ino, store)
    }

    /// Create (or optionally replace) a regular file inside `dir_ino`.
    pub fn create(
        &mut self,
        dir_ino: u64,
        name: &str,
        mode: u32,
        exclusive: bool,
        now_sec: u32,
        store: &impl ObjectStore<'a>,
    ) -> Result<(u64, VfsAttr), VfsError> {
        self.create_child(dir_ino, name, NewChild::File { mode, exclusive }, now_sec, store)
    }

    /// Create a new subdirectory inside `dir_ino`.
    pub fn mkdir(
        &mut self,
        dir_ino: u64,
        name: &str,
        now_sec: u32,
        store: &impl ObjectStore<'a>,
    ) -> Result<(u64, VfsAttr), VfsError> {
        self.create_child(dir_ino, name, NewChild::Dir, now_sec, store)
    }

    /// Create a symbolic link inside `dir_ino`.
    pub fn symlink(
        &mut self,
        dir_ino: u64,
        name: &str,
        target: &[u8],
        now_sec: u32,
        store: &impl ObjectStore<'a>,
    ) -> Result<(u64, VfsAttr), VfsError> {
        if target.len() > self.opts.limits.most_file_bytes
            || !crate::valid_symlink_target(target, self.directory_position(dir_ino)?.0)
        {
            return Err(VfsError::Inval);
        }
        self.create_child(dir_ino, name, NewChild::Symlink(target), now_sec, store)
    }

    fn create_child(
        &mut self,
        dir_ino: u64,
        name: &str,
        child: NewChild<'_>,
        now_sec: u32,
        store: &impl ObjectStore<'a>,
    ) -> Result<(u64, VfsAttr), VfsError> {
        if self.opts.read_only {
            return Err(VfsError::ReadOnly);
        }
        validate_component(name)?;
        if !crate::git_name_allows_kind(name.as_bytes(), matches!(&child, NewChild::File { .. })) {
            return Err(VfsError::Inval);
        }
        self.ensure_dir_loaded(dir_ino, store)?;
        let dir_idx = self.slot(dir_ino)?;
        let NodeBody::Dir(dir) = &self.node(dir_idx)?.body else {
            return Err(VfsError::NotDir);
        };
        if dir.gitlink.is_some() {
            return Err(VfsError::ReadOnly);
        }
        let pos = match dir.children.binary_search_by(|(n, _)| n.0.as_bytes().cmp(name.as_bytes())) {
            Ok(pos) => {
                // Only UNCHECKED create can truncate an existing file in place.
                let NewChild::File { mode, exclusive: false } = child else {
                    return Err(VfsError::Exist);
                };
                let ino = dir.children.get(pos).ok_or(VfsError::Inval)?.1;
                let attr = self.setattr(ino, Some(mode), Some(0), None, now_sec, store)?;
                return Ok((ino, attr));
            }
            Err(pos) => pos,
        };
        let (depth, prefix) = self.directory_position(dir_ino)?;
        self.check_child(depth, prefix + name.len(), matches!(&child, NewChild::Dir))?;
        let body = match child {
            NewChild::File { mode, .. } => NodeBody::File(FileState {
                base_oid: None,
                size_hint: Some(0),
                overlay_bytes: Some(with alloc = self.alloc { Scratch::new() }),
                mode: if mode & 0o111 != 0 { 0o100755 } else { 0o100644 },
                dirty: true,
            }),
            NewChild::Dir => NodeBody::Dir(DirState {
                base_tree: None,
                gitlink: None,
                loaded: true,
                base_children: with alloc = self.alloc { Scratch::new() },
                children: with alloc = self.alloc { Scratch::new() },
                subtree_dirty: true,
                dir_dirty: true,
            }),
            NewChild::Symlink(target) => NodeBody::Symlink(SymlinkState {
                base_oid: None,
                overlay_target: Some(with alloc = self.alloc { copy_bytes(target) }),
            }),
        };
        let child_ino = self.alloc_node(dir_ino, name.len(), now_sec, body)?;
        if let NodeBody::Dir(ref mut d) = self.nodes.get_mut(dir_idx).ok_or(VfsError::NoEnt)?.body {
            with alloc = self.alloc { d.children.insert_shift(pos, (guard(CapString::from_str(name), self.alloc), child_ino)); }
            d.dir_dirty = true;
        }
        let dir = self.nodes.get_mut(dir_idx).ok_or(VfsError::NoEnt)?;
        dir.mtime_sec = now_sec;
        dir.ctime_sec = now_sec;
        self.mark_ancestors_dirty(dir_ino)?;
        let attr = self.getattr(child_ino, store)?;
        Ok((child_ino, attr))
    }

    /// Remove a file or symlink from `dir_ino`.
    pub fn remove(
        &mut self,
        dir_ino: u64,
        name: &str,
        now_sec: u32,
        store: &impl ObjectStore<'a>,
    ) -> Result<(), VfsError> {
        self.remove_child(dir_ino, name, false, now_sec, store)
    }

    /// Remove an empty directory from `dir_ino`.
    pub fn rmdir(
        &mut self,
        dir_ino: u64,
        name: &str,
        now_sec: u32,
        store: &impl ObjectStore<'a>,
    ) -> Result<(), VfsError> {
        self.remove_child(dir_ino, name, true, now_sec, store)
    }

    fn remove_child(
        &mut self,
        dir_ino: u64,
        name: &str,
        directory: bool,
        now_sec: u32,
        store: &impl ObjectStore<'a>,
    ) -> Result<(), VfsError> {
        if self.opts.read_only {
            return Err(VfsError::ReadOnly);
        }
        validate_component(name)?;
        self.ensure_dir_loaded(dir_ino, store)?;
        let dir_idx = self.slot(dir_ino)?;

        let (pos, child_ino) = match &self.node(dir_idx)?.body {
            NodeBody::Dir(d) => match d
                .children
                .binary_search_by(|(n, _)| n.0.as_bytes().cmp(name.as_bytes()))
            {
                Ok(pos) => (pos, d.children.get(pos).ok_or(VfsError::Inval)?.1),
                Err(_) => return Err(VfsError::NoEnt),
            },
            NodeBody::File(_) | NodeBody::Symlink(_) => return Err(VfsError::NotDir),
        };

        if directory {
            self.ensure_dir_loaded(child_ino, store)?;
        }
        let child_idx = self.slot(child_ino)?;
        match &self.node(child_idx)?.body {
            NodeBody::Dir(_) if !directory => return Err(VfsError::IsDir),
            NodeBody::Dir(d) if !d.children.is_empty() => return Err(VfsError::NotEmpty),
            NodeBody::Dir(_) => {}
            NodeBody::File(_) | NodeBody::Symlink(_) if directory => return Err(VfsError::NotDir),
            NodeBody::File(_) | NodeBody::Symlink(_) => {}
        }

        if let NodeBody::Dir(ref mut d) = self.nodes.get_mut(dir_idx).ok_or(VfsError::NoEnt)?.body {
            d.children.remove_shift(pos);
            d.dir_dirty = true;
        }
        // Slots are never reused. Tombstone empty directories so stale NFS
        // handles cannot acquire children after removal.
        if directory {
            self.nodes.get_mut(child_idx).ok_or(VfsError::NoEnt)?.ino = 0;
        }
        let dir = self.nodes.get_mut(dir_idx).ok_or(VfsError::NoEnt)?;
        dir.mtime_sec = now_sec;
        dir.ctime_sec = now_sec;
        self.mark_ancestors_dirty(dir_ino)?;
        Ok(())
    }

    // Moving a subtree can invalidate previously safe relative links and path lengths.
    // Validate the new placement before removing either directory entry.
    fn check_move(
        &mut self,
        ino: u64,
        depth: usize,
        path_len: usize,
        store: &impl ObjectStore<'a>,
    ) -> Result<(), VfsError> {
        let idx = self.slot(ino)?;
        let directory = matches!(&self.node(idx)?.body, NodeBody::Dir(d) if d.gitlink.is_none());
        self.check_child(depth, path_len, directory)?;
        if directory {
            self.ensure_dir_loaded(ino, store)?;
            let NodeBody::Dir(d) = &self.node(idx)?.body else { return Err(VfsError::NotDir) };
            for pos in 0..d.children.len() {
                let NodeBody::Dir(dir) = &self.node(idx)?.body else { return Err(VfsError::NotDir) };
                let (name, child) = dir.children.get(pos).ok_or(VfsError::Inval)?;
                let (child, len) = (*child, path_len + 1 + name.0.len());
                self.check_move(child, depth + 1, len, store)?;
            }
        } else if matches!(&self.node(idx)?.body, NodeBody::Symlink(_)) {
            let mut target = Scratch::new_in(self.alloc);
            (with alloc = self.alloc { self.readlink(ino, store, &mut target) })?;
            if !crate::valid_symlink_target(&target, depth) {
                return Err(VfsError::Inval);
            }
        }
        Ok(())
    }

    /// Rename `from_dir/from_name` to `to_dir/to_name` (supports atomic overwrite of target file).
    pub fn rename(
        &mut self,
        from_dir: u64,
        from_name: &str,
        to_dir: u64,
        to_name: &str,
        now_sec: u32,
        store: &impl ObjectStore<'a>,
    ) -> Result<(), VfsError> {
        if self.opts.read_only {
            return Err(VfsError::ReadOnly);
        }
        validate_component(from_name)?;
        validate_component(to_name)?;
        self.ensure_dir_loaded(from_dir, store)?;
        self.ensure_dir_loaded(to_dir, store)?;

        let from_idx = self.slot(from_dir)?;
        let (src_pos, src_ino) = match &self.node(from_idx)?.body {
            NodeBody::Dir(d) => match d
                .children
                .binary_search_by(|(n, _)| n.0.as_bytes().cmp(from_name.as_bytes()))
            {
                Ok(pos) => (pos, d.children.get(pos).ok_or(VfsError::Inval)?.1),
                Err(_) => return Err(VfsError::NoEnt),
            },
            NodeBody::File(_) | NodeBody::Symlink(_) => return Err(VfsError::NotDir),
        };

        let src_body = &self.node(self.slot(src_ino)?)?.body;
        if !crate::git_name_allows_kind(to_name.as_bytes(), matches!(src_body, NodeBody::File(_))) {
            return Err(VfsError::Inval);
        }
        let src_is_dir = matches!(src_body, NodeBody::Dir(_));

        if from_dir == to_dir && from_name == to_name {
            return Ok(());
        }
        // A move into a descendant would unlink the whole subtree from the root.
        if src_is_dir {
            let mut ancestor = to_dir;
            while ancestor != ROOT_INO {
                if ancestor == src_ino {
                    return Err(VfsError::Inval);
                }
                ancestor = self.node(self.slot(ancestor)?)?.parent;
            }
        }

        let (old_depth, old_prefix) = self.directory_position(from_dir)?;
        let (depth, prefix) = self.directory_position(to_dir)?;
        if !src_is_dir || depth != old_depth || prefix + to_name.len() > old_prefix + from_name.len() {
            self.check_move(src_ino, depth, prefix + to_name.len(), store)?;
        }

        // Check destination overwrite rules.
        let to_idx = self.slot(to_dir)?;
        let dst_existing = match &self.node(to_idx)?.body {
            NodeBody::Dir(d) if d.gitlink.is_some() => return Err(VfsError::ReadOnly),
            NodeBody::Dir(d) => d
                .children
                .binary_search_by(|(n, _)| n.0.as_bytes().cmp(to_name.as_bytes()))
                .ok()
                .map(|pos| d.children.get(pos).map(|child| child.1).ok_or(VfsError::Inval))
                .transpose()?,
            NodeBody::File(_) | NodeBody::Symlink(_) => return Err(VfsError::NotDir),
        };

        if let Some(dst_ino) = dst_existing {
            let dst_idx = self.slot(dst_ino)?;
            let dst_is_dir = matches!(self.node(dst_idx)?.body, NodeBody::Dir(_));
            if src_is_dir && !dst_is_dir {
                return Err(VfsError::NotDir);
            }
            if !src_is_dir && dst_is_dir {
                return Err(VfsError::IsDir);
            }
            if dst_is_dir {
                self.ensure_dir_loaded(dst_ino, store)?;
                if matches!(&self.node(dst_idx)?.body, NodeBody::Dir(d) if !d.children.is_empty()) {
                    return Err(VfsError::NotEmpty);
                }
                self.nodes.get_mut(dst_idx).ok_or(VfsError::NoEnt)?.ino = 0;
            }
        }

        // Remove from source directory.
        if let NodeBody::Dir(ref mut d) = self.nodes.get_mut(from_idx).ok_or(VfsError::NoEnt)?.body {
            d.children.remove_shift(src_pos);
            d.dir_dirty = true;
        }

        // Insert or overwrite in destination directory.
        if let NodeBody::Dir(ref mut d) = self.nodes.get_mut(to_idx).ok_or(VfsError::NoEnt)?.body {
            match d
                .children
                .binary_search_by(|(n, _)| n.0.as_bytes().cmp(to_name.as_bytes()))
            {
                Ok(pos) => d.children.get_mut(pos).ok_or(VfsError::Inval)?.1 = src_ino,
                Err(pos) => {
                    with alloc = self.alloc { d.children.insert_shift(pos, (guard(CapString::from_str(to_name), self.alloc), src_ino)); }
                }
            }
            d.dir_dirty = true;
        }

        let src_node_idx = self.slot(src_ino)?;
        let src = self.nodes.get_mut(src_node_idx).ok_or(VfsError::NoEnt)?;
        src.parent = to_dir;
        src.name_len = to_name.len();
        src.ctime_sec = now_sec;
        // Moving an unhydrated directory preserves its original tree object.
        self.nodes.get_mut(from_idx).ok_or(VfsError::NoEnt)?.mtime_sec = now_sec;
        self.nodes.get_mut(to_idx).ok_or(VfsError::NoEnt)?.mtime_sec = now_sec;
        self.mark_ancestors_dirty(from_dir)?;
        self.mark_ancestors_dirty(to_dir)?;
        Ok(())
    }

    // -----------------------------------------------------------------------
    // O(dirty) Status Computation (never touches clean subtrees!)
    // -----------------------------------------------------------------------

    /// Compute exact working-tree status in **O(dirty)** time — never descends into clean or
    /// unhydrated subtrees!
    pub fn dirty_status(
        &self,
        untracked: UntrackedMode,
        store: &impl ObjectStore<'a>,
        alloc: Alloc<'a>,
    ) -> Result<(StatusCounts, Scratch<'a, StatusEntry<'a>>), VfsError> {
        let mut counts = StatusCounts::default();
        let mut entries = Scratch::new_in(alloc);
        let mut remaining = MAX_OVERLAY_BYTES - BGOV_FIXED_BYTES - crate::MAX_PATH_BYTES;
        self.collect_dir_status(
            ROOT_INO, None, "", 0, untracked, store, alloc, &mut counts, &mut |entry: StatusEntry<'a>| {
                if !valid_overlay_path(entry.path.as_str(), entry.worktree) {
                    return Err(VfsError::Inval);
                }
                if entries.len() >= VfsLimits::SHIPPED.most_inodes {
                    return Err(VfsError::NoSpc);
                }
                remaining = remaining.checked_sub(7 + entry.path.len()).ok_or(VfsError::NoSpc)?;
                entries.push_in(entry);
                Ok(())
            },
        )?;
        entries.sort_unstable_by(|a, b| a.path.as_str().cmp(b.path.as_str()));
        Ok((counts, entries))
    }

    fn collect_dir_status(
        &self,
        dir_ino: u64,
        original: Option<Oid>,
        prefix: &str,
        depth: u16,
        untracked: UntrackedMode,
        store: &impl ObjectStore<'a>,
        alloc: Alloc<'a>,
        counts: &mut StatusCounts,
        emit: &mut impl FnMut(StatusEntry<'a>) -> Result<(), VfsError>,
    ) -> Result<(), VfsError> {
        if depth > self.opts.limits.most_dir_depth {
            return Err(VfsError::NameTooLong);
        }
        let idx = self.slot(dir_ino)?;
        let NodeBody::Dir(d) = &self.node(idx)?.body else {
            return Ok(());
        };
        // A directory moved over a tracked path carries its own hydration
        // base. Compare against the original tree at this path instead.
        let replacement = original.filter(|oid| Some(*oid) != d.base_tree);
        if replacement.is_none() && !d.subtree_dirty {
            return Ok(());
        }
        if !d.loaded {
            // Hydrate just this level without mutating the mounted inode table.
            let mut live = LazyVfs::new(d.base_tree, self.opts, alloc);
            live.ensure_dir_loaded(ROOT_INO, store)?;
            return live.collect_dir_status(
                ROOT_INO, original, prefix, depth, untracked, store, alloc, counts, emit,
            );
        }
        let previous;
        let base = if let Some(oid) = replacement {
            previous = self.read_base_children(oid, self.opts.limits.most_inodes, store, alloc)?;
            &previous
        } else {
            &d.base_children
        };

        // Two-pointer merge walk over sorted `base_children` and sorted `children`!
        let mut bi = 0usize;
        let mut li = 0usize;
        while bi < base.len() || li < d.children.len() {
            let cmp = match (base.get(bi), d.children.get(li)) {
                (Some(b), Some((ln, _))) => b.name.0.as_bytes().cmp(ln.0.as_bytes()),
                (Some(_), None) => core::cmp::Ordering::Less,
                (None, Some(_)) => core::cmp::Ordering::Greater,
                (None, None) => break,
            };
            match cmp {
                core::cmp::Ordering::Less => {
                    // Present in base tree, deleted in overlay!
                    let b = base.get(bi).ok_or(VfsError::Inval)?;
                    let path = (with alloc = alloc { join_path(prefix, b.name.0.as_str()) })?;
                    if b.mode == 0o040000 {
                        self.collect_base_tree(
                            b.oid,
                            (FileStatus::Unmodified, FileStatus::Deleted),
                            path.0.as_str(),
                            depth.checked_add(1).ok_or(VfsError::NameTooLong)?,
                            store,
                            alloc,
                            &mut counts.deleted,
                            emit,
                        )?;
                    } else {
                        counts.deleted = counts.deleted.saturating_add(1);
                        emit(StatusEntry {
                            path: Text::from_guard(path),
                            index: FileStatus::Unmodified,
                            worktree: FileStatus::Deleted,
                            unmerged: false,
                        })?;
                    }
                    bi += 1;
                }
                core::cmp::Ordering::Greater => {
                    // Newly added in overlay (untracked)!
                    let (lname, child_ino) = d.children.get(li).ok_or(VfsError::Inval)?;
                    let child_ino = *child_ino;
                    if untracked != UntrackedMode::Off {
                        let path = (with alloc = alloc { join_path(prefix, lname.0.as_str()) })?;
                        let c_idx = self.slot(child_ino)?;
                        match &self.node(c_idx)?.body {
                            NodeBody::Dir(cd) if cd.gitlink.is_none() => {
                                if untracked == UntrackedMode::Normal {
                                    if self.dir_has_any_file(child_ino, depth.checked_add(1).ok_or(VfsError::NameTooLong)?, store)? {
                                        let mut path = path;
                                        with alloc = alloc { path.0.push('/'); }
                                        counts.untracked = counts.untracked.saturating_add(1);
                                        emit(StatusEntry {
                                            path: Text::from_guard(path),
                                            index: FileStatus::Untracked,
                                            worktree: FileStatus::Untracked,
                                            unmerged: false,
                                        })?;
                                    }
                                } else {
                                    self.collect_all_untracked(
                                        child_ino,
                                        path.0.as_str(),
                                        depth.checked_add(1).ok_or(VfsError::NameTooLong)?,
                                        store,
                                        alloc,
                                        counts,
                                        emit,
                                    )?;
                                }
                            }
                            NodeBody::Dir(_) | NodeBody::File(_) | NodeBody::Symlink(_) => {
                                counts.untracked = counts.untracked.saturating_add(1);
                                emit(StatusEntry {
                                    path: Text::from_guard(path),
                                    index: FileStatus::Untracked,
                                    worktree: FileStatus::Untracked,
                                    unmerged: false,
                                })?;
                            }
                        }
                    }
                    li += 1;
                }
                core::cmp::Ordering::Equal => {
                    let b = base.get(bi).ok_or(VfsError::Inval)?;
                    let child_ino = d.children.get(li).ok_or(VfsError::Inval)?.1;
                    let path = (with alloc = alloc { join_path(prefix, b.name.0.as_str()) })?;
                    let c_idx = self.slot(child_ino)?;
                    let base_is_dir = b.mode == 0o040000;
                    let base_is_symlink = (b.mode & 0o170000) == 0o120000;
                    match &self.node(c_idx)?.body {
                        NodeBody::Dir(cd) if cd.gitlink.is_some() && b.mode == 0o160000 => {
                            if cd.gitlink != Some(b.oid) {
                                counts.modified = counts.modified.saturating_add(1);
                                emit(StatusEntry {
                                    path: Text::from_guard(path),
                                    index: FileStatus::Unmodified,
                                    worktree: FileStatus::Modified,
                                    unmerged: false,
                                })?;
                            }
                        }
                        NodeBody::Dir(cd) if base_is_dir && cd.gitlink.is_none() => {
                            if cd.subtree_dirty || cd.base_tree != Some(b.oid) {
                                self.collect_dir_status(
                                    child_ino,
                                    Some(b.oid),
                                    path.0.as_str(),
                                    depth.checked_add(1).ok_or(VfsError::NameTooLong)?,
                                    untracked,
                                    store,
                                    alloc,
                                    counts,
                                    emit,
                                )?;
                            }
                        }
                        NodeBody::File(f) if b.mode & 0o170000 == 0o100000 => {
                            let base_norm = if b.mode & 0o111 != 0 { 0o100755 } else { 0o100644 };
                            let modified = if f.mode != base_norm {
                                true
                            } else if let Some(ref bytes) = f.overlay_bytes {
                                oid_of(ObjectKind::Blob, bytes) != b.oid
                            } else {
                                f.base_oid != Some(b.oid)
                            };
                            if modified {
                                counts.modified = counts.modified.saturating_add(1);
                                emit(StatusEntry {
                                    path: Text::from_guard(path),
                                    index: FileStatus::Unmodified,
                                    worktree: FileStatus::Modified,
                                    unmerged: false,
                                })?;
                            }
                        }
                        NodeBody::Symlink(s) if base_is_symlink => {
                            let modified = if let Some(ref tgt) = s.overlay_target {
                                oid_of(ObjectKind::Blob, tgt) != b.oid
                            } else {
                                s.base_oid != Some(b.oid)
                            };
                            if modified {
                                counts.modified = counts.modified.saturating_add(1);
                                emit(StatusEntry {
                                    path: Text::from_guard(path),
                                    index: FileStatus::Unmodified,
                                    worktree: FileStatus::Modified,
                                    unmerged: false,
                                })?;
                            }
                        }
                        NodeBody::Dir(_) | NodeBody::File(_) | NodeBody::Symlink(_) => {
                            // Kind changed (e.g. file <-> symlink or file <-> dir).
                            counts.typechanged = counts.typechanged.saturating_add(1);
                            emit(StatusEntry {
                                path: Text::from_guard(path),
                                index: FileStatus::Unmodified,
                                worktree: FileStatus::TypeChanged,
                                unmerged: false,
                            })?;
                        }
                    }
                    bi += 1;
                    li += 1;
                }
            }
        }
        Ok(())
    }

    fn collect_base_tree(
        &self,
        tree_oid: Oid,
        status: (FileStatus, FileStatus),
        prefix: &str,
        depth: u16,
        store: &impl ObjectStore<'a>,
        alloc: Alloc<'a>,
        count: &mut u32,
        emit: &mut impl FnMut(StatusEntry<'a>) -> Result<(), VfsError>,
    ) -> Result<(), VfsError> {
        if depth > self.opts.limits.most_dir_depth {
            return Err(VfsError::NameTooLong);
        }
        let mut raw = with alloc = alloc { Scratch::new() };
        let kind = (with alloc = alloc { crate::storage::read_verified(store, &tree_oid, &mut raw) })?
            .ok_or(VfsError::NoEnt)?;
        if kind != ObjectKind::Tree {
            return Err(VfsError::Inval);
        }
        let mut iter = TreeIter::new(tree_oid, &raw);
        while let Some(te) = iter.next_entry()? {
            let name = component_str(te.name)?;
            validate_component(name)?;
            let path = (with alloc = alloc { join_path(prefix, name) })?;
            if te.is_dir() {
                self.collect_base_tree(
                    te.oid,
                    status,
                    path.0.as_str(),
                    depth.checked_add(1).ok_or(VfsError::NameTooLong)?,
                    store,
                    alloc,
                    count,
                    emit,
                )?;
            } else {
                *count = (*count).saturating_add(1);
                emit(StatusEntry {
                    path: Text::from_guard(path),
                    index: status.0,
                    worktree: status.1,
                    unmerged: false,
                })?;
            }
        }
        Ok(())
    }

    fn dir_has_any_file(
        &self,
        dir_ino: u64,
        depth: u16,
        store: &impl ObjectStore<'a>,
    ) -> Result<bool, VfsError> {
        if depth > self.opts.limits.most_dir_depth {
            return Err(VfsError::NameTooLong);
        }
        let idx = self.slot(dir_ino)?;
        let NodeBody::Dir(d) = &self.node(idx)?.body else {
            return Ok(true);
        };
        if !d.loaded {
            // An unhydrated base tree (e.g. a renamed base directory) is non-empty in Git.
            return Ok(d.base_tree.is_some());
        }
        for (_, child_ino) in d.children.iter() {
            let c_idx = self.slot(*child_ino)?;
            match &self.node(c_idx)?.body {
                NodeBody::Dir(cd) if cd.gitlink.is_none() => {
                    if self.dir_has_any_file(*child_ino, depth.checked_add(1).ok_or(VfsError::NameTooLong)?, store)? {
                        return Ok(true);
                    }
                }
                NodeBody::Dir(_) | NodeBody::File(_) | NodeBody::Symlink(_) => return Ok(true),
            }
        }
        Ok(false)
    }

    fn collect_all_untracked(
        &self,
        dir_ino: u64,
        prefix: &str,
        depth: u16,
        store: &impl ObjectStore<'a>,
        alloc: Alloc<'a>,
        counts: &mut StatusCounts,
        emit: &mut impl FnMut(StatusEntry<'a>) -> Result<(), VfsError>,
    ) -> Result<(), VfsError> {
        if depth > self.opts.limits.most_dir_depth {
            return Err(VfsError::NameTooLong);
        }
        let idx = self.slot(dir_ino)?;
        let NodeBody::Dir(d) = &self.node(idx)?.body else {
            return Ok(());
        };
        if !d.loaded {
            if let Some(tree_oid) = d.base_tree {
                self.collect_base_tree(
                    tree_oid,
                    (FileStatus::Untracked, FileStatus::Untracked),
                    prefix,
                    depth,
                    store,
                    alloc,
                    &mut counts.untracked,
                    emit,
                )?;
            }
            return Ok(());
        }
        for (name, child_ino) in d.children.iter() {
            let path = (with alloc = alloc { join_path(prefix, name.0.as_str()) })?;
            let c_idx = self.slot(*child_ino)?;
            match &self.node(c_idx)?.body {
                NodeBody::Dir(cd) if cd.gitlink.is_none() => {
                    self.collect_all_untracked(
                        *child_ino,
                        path.0.as_str(),
                        depth.checked_add(1).ok_or(VfsError::NameTooLong)?,
                        store,
                        alloc,
                        counts,
                        emit,
                    )?;
                }
                NodeBody::Dir(_) | NodeBody::File(_) | NodeBody::Symlink(_) => {
                    counts.untracked = counts.untracked.saturating_add(1);
                    emit(StatusEntry {
                        path: Text::from_guard(path),
                        index: FileStatus::Untracked,
                        worktree: FileStatus::Untracked,
                        unmerged: false,
                    })?;
                }
            }
        }
        Ok(())
    }

    // -----------------------------------------------------------------------
    // O(dirty) Git Tree Materialization (writes ONLY changed blobs & trees!)
    // -----------------------------------------------------------------------

    /// Materialize the current VFS state into a Git tree object in `store` in **O(dirty)** time
    /// (clean/unhydrated subtrees reuse their existing `base_tree` OID with 0 reads/writes!).
    pub fn write_tree(&self, store: &mut impl ObjectStore<'a>) -> Result<Oid, VfsError> {
        self.write_dir_tree(ROOT_INO, 0, store)
    }

    fn write_dir_tree(
        &self,
        dir_ino: u64,
        depth: u16,
        store: &mut impl ObjectStore<'a>,
    ) -> Result<Oid, VfsError> {
        if depth > self.opts.limits.most_dir_depth {
            return Err(VfsError::NameTooLong);
        }
        let idx = self.slot(dir_ino)?;
        let NodeBody::Dir(d) = &self.node(idx)?.body else {
            return Err(VfsError::NotDir);
        };
        if let Some(oid) = d.base_tree.filter(|_| !d.subtree_dirty) {
            return Ok(oid);
        }
        let mut inputs = with alloc = self.alloc { Scratch::with_capacity(d.children.len()) };
        for (name, child_ino) in d.children.iter() {
            let c_idx = self.slot(*child_ino)?;
            let (mode, oid) = match &self.node(c_idx)?.body {
                NodeBody::Dir(cd) if cd.gitlink.is_some() => {
                    (0o160000, cd.gitlink.ok_or(VfsError::Inval)?)
                }
                NodeBody::Dir(cd) => {
                    // Git omits empty directories from tree objects.
                    if cd.loaded && cd.children.is_empty() {
                        continue;
                    }
                    let sub_oid = self.write_dir_tree(*child_ino, depth.checked_add(1).ok_or(VfsError::NameTooLong)?, store)?;
                    // Skip empty subtrees created after child deletion.
                    if sub_oid == oid_of(ObjectKind::Tree, &[]) {
                        continue;
                    }
                    (0o040000, sub_oid)
                }
                NodeBody::File(f) => {
                    let oid = if let Some(ref bytes) = f.overlay_bytes {
                        store.write_object(ObjectKind::Blob, bytes)?
                    } else if let Some(oid) = f.base_oid {
                        oid
                    } else {
                        store.write_object(ObjectKind::Blob, &[])?
                    };
                    (f.mode, oid)
                }
                NodeBody::Symlink(s) => {
                    let oid = if let Some(ref tgt) = s.overlay_target {
                        store.write_object(ObjectKind::Blob, tgt)?
                    } else if let Some(oid) = s.base_oid {
                        oid
                    } else {
                        store.write_object(ObjectKind::Blob, &[])?
                    };
                    (0o120000, oid)
                }
            };
            with alloc = self.alloc {
                inputs.push(TreeBuildEntry { mode, name: name.0.as_bytes(), oid });
            }
        }
        with alloc = self.alloc {
            let mut body = Scratch::new();
            encode_tree_into(&inputs, &mut body)?;
            Ok(store.write_object(ObjectKind::Tree, &body)?)
        }
    }
}

pub(crate) fn component_str(name: &[u8]) -> Result<&str, VfsError> {
    let Ok(text) = core::str::from_utf8(name) else { return Err(VfsError::Inval) };
    Ok(text)
}

fn validate_component(name: &str) -> Result<(), VfsError> {
    if !crate::valid_worktree_component(name.as_bytes()) {
        return Err(VfsError::Inval);
    }
    if name.len() > 255 {
        return Err(VfsError::NameTooLong);
    }
    Ok(())
}

fn join_path<'a>(prefix: &str, name: &str) -> Result<Guarded<'a, CapString>, VfsError> using alloc: Alloc<'a> {
    if prefix.len() + usize::from(!prefix.is_empty()) + name.len() > crate::MAX_PATH_BYTES {
        return Err(VfsError::NameTooLong);
    }
    if prefix.is_empty() {
        return Ok(guard(CapString::from_str(name), alloc));
    }
    let mut s = guard(CapString::with_capacity(prefix.len() + 1 + name.len()), alloc);
    s.0.push_str(prefix);
    s.0.push('/');
    s.0.push_str(name);
    Ok(s)
}

// ---------------------------------------------------------------------------
// `BGOV` v1 Overlay Status Manifest (O(dirty) status file shared with `bgit status`)
// ---------------------------------------------------------------------------

const BGOV_MAGIC: &[u8; 4] = b"BGOV";
const BGOV_VERSION: u32 = 1;
const BGOV_FIXED_BYTES: usize = 4 + 4 + 8 + 21 + 5 + 20 + 4;
const MAX_OVERLAY_BYTES: usize = 256 << 20;

/// Decoded `BGOV` v1 VFS overlay status manifest.
#[derive(PartialEq, Eq, Debug)]
pub struct OverlayStatusManifest<'a> {
    pub generation: u64,
    pub branch: Option<Text<'a>>,
    pub head_oid: Option<Oid>,
    pub counts: StatusCounts,
    pub entries: Scratch<'a, StatusEntry<'a>>,
}

fn valid_overlay_path(path: &str, worktree: FileStatus) -> bool {
    if worktree == FileStatus::Untracked {
        if let Some(dir) = path.strip_suffix('/') {
            return crate::valid_entry_path(dir.as_bytes(), 0o040000);
        }
    }
    crate::valid_worktree_path(path.as_bytes())
}

/// Encode a `BGOV` v1 overlay status manifest protected by a trailing CRC-32 checksum.
///
/// Leaves `out` empty for invalid paths or refs, or when the manifest exceeds its limits.
pub fn encode_overlay_status(
    generation: u64,
    branch: Option<&str>,
    head_oid: Option<Oid>,
    counts: StatusCounts,
    entries: &[StatusEntry<'_>],
    out: &mut CapVec<u8>,
) using alloc: Alloc<'_> {
    out.clear();
    if entries.len() > VfsLimits::SHIPPED.most_inodes
        || branch.is_some_and(|b| b.len() > crate::MAX_PATH_BYTES || !crate::refs::ref_name_safe(b))
    {
        return;
    }
    let Ok(count) = u32::try_from(entries.len()) else { return };
    let Ok(branch_len) = u32::try_from(branch.map_or(0, str::len)) else { return };
    out.extend_from_slice(BGOV_MAGIC);
    out.extend_from_slice(&BGOV_VERSION.to_le_bytes());
    out.extend_from_slice(&generation.to_le_bytes());

    match head_oid {
        Some(oid) => {
            out.push(1);
            out.extend_from_slice(&oid.0);
        }
        None => {
            out.push(0);
            out.extend_from_slice(&[0u8; 20]);
        }
    }

    match branch {
        Some(b) => {
            out.push(1);
            out.extend_from_slice(&branch_len.to_le_bytes());
            out.extend_from_slice(b.as_bytes());
        }
        None => {
            out.push(0);
            out.extend_from_slice(&0u32.to_le_bytes());
        }
    }

    out.extend_from_slice(&counts.modified.to_le_bytes());
    out.extend_from_slice(&counts.deleted.to_le_bytes());
    out.extend_from_slice(&counts.typechanged.to_le_bytes());
    out.extend_from_slice(&counts.untracked.to_le_bytes());
    out.extend_from_slice(&count.to_le_bytes());

    for e in entries {
        if !valid_overlay_path(e.path.as_str(), e.worktree) || out.len() + 11 + e.path.len() > MAX_OVERLAY_BYTES {
            out.clear();
            return;
        }
        out.push(encode_file_status(e.index));
        out.push(encode_file_status(e.worktree));
        out.push(u8::from(e.unmerged));
        let Ok(len) = u32::try_from(e.path.len()) else {
            out.clear();
            return;
        };
        out.extend_from_slice(&len.to_le_bytes());
        out.extend_from_slice(e.path.as_bytes());
    }

    let crc = blaze_deflate::crc32(out);
    out.extend_from_slice(&crc.to_le_bytes());
}

/// Decode and CRC-verify a `BGOV` v1 overlay status manifest.
pub fn decode_overlay_status<'a>(
    bytes: &[u8],
    alloc: Alloc<'a>,
) -> Result<OverlayStatusManifest<'a>, GitError> {
    let mal = |at: usize| GitError { file: GitFile::Slab, at: crate::offset(at), kind: ErrorKind::Malformed };
    if bytes.len() > MAX_OVERLAY_BYTES || bytes.len() < BGOV_FIXED_BYTES {
        return Err(mal(0));
    }
    if !bytes.starts_with(BGOV_MAGIC) {
        return Err(mal(0));
    }
    let ver = crate::storage::fields::u32_le(bytes, 4);
    if ver != BGOV_VERSION {
        return Err(GitError {
            file: GitFile::Slab,
            at: 4,
            kind: ErrorKind::UnsupportedVersion(ver),
        });
    }
    let body_end = bytes.len() - 4;
    let stored_crc = crate::storage::fields::u32_le(bytes, body_end);
    if blaze_deflate::crc32(bytes.get(..body_end).ok_or_else(|| mal(0))?) != stored_crc {
        return Err(GitError {
            file: GitFile::Slab,
            at: crate::offset(body_end),
            kind: ErrorKind::ChecksumMismatch,
        });
    }

    let mut at = 8usize;
    let generation = crate::storage::fields::u64_le(bytes, at);
    at += 8;

    let has_oid = match bytes.get(at) {
        Some(0) => false,
        Some(1) => true,
        Some(_) | None => return Err(mal(at)),
    };
    at += 1;
    let oid_raw: [u8; 20] = bytes.get(at..).and_then(crate::read_array).ok_or_else(|| mal(at))?;
    at += 20;
    if !has_oid && oid_raw != [0; 20] { return Err(mal(at - 20)); }
    let head_oid = has_oid.then_some(Oid(oid_raw));

    let has_branch = match bytes.get(at) {
        Some(0) => false,
        Some(1) => true,
        Some(_) | None => return Err(mal(at)),
    };
    at += 1;
    let branch_len = crate::index32(crate::storage::fields::u32_le(bytes, at));
    at += 4;
    if branch_len > crate::MAX_PATH_BYTES || branch_len > body_end - at || (!has_branch && branch_len != 0) {
        return Err(mal(at));
    }
    let branch = if has_branch {
        let s = core::str::from_utf8(bytes.get(at..at + branch_len).ok_or_else(|| mal(at))?)
            .map_err(|error| mal(at + error.valid_up_to()))?;
        if !crate::refs::ref_name_safe(s) {
            return Err(mal(at));
        }
        Some(Text::from_str_in(s, alloc))
    } else {
        None
    };
    at += branch_len;

    if body_end - at < 20 {
        return Err(mal(at));
    }
    let mut counts = StatusCounts::default();
    counts.modified = crate::storage::fields::u32_le(bytes, at);
    counts.deleted = crate::storage::fields::u32_le(bytes, at + 4);
    counts.typechanged = crate::storage::fields::u32_le(bytes, at + 8);
    counts.untracked = crate::storage::fields::u32_le(bytes, at + 12);
    let entry_count = crate::index32(crate::storage::fields::u32_le(bytes, at + 16));
    at += 20;

    if entry_count > VfsLimits::SHIPPED.most_inodes || entry_count > (body_end - at) / 8 {
        return Err(mal(at));
    }
    let mut entries = Scratch::with_capacity_in(entry_count.min(1 << 20), alloc);
    for _ in 0..entry_count {
        let Some([index, worktree, flag, _, _, _, _, ..]) = bytes.get(at..body_end) else {
            return Err(mal(at));
        };
        let index = decode_file_status(*index).ok_or_else(|| mal(at))?;
        let worktree = decode_file_status(*worktree).ok_or_else(|| mal(at + 1))?;
        if *flag > 1 { return Err(mal(at + 2)); }
        let unmerged = *flag != 0;
        let plen = crate::index32(crate::storage::fields::u32_le(bytes, at + 3));
        at += 7;
        if plen > body_end - at {
            return Err(mal(at));
        }
        let p = core::str::from_utf8(bytes.get(at..at + plen).ok_or_else(|| mal(at))?)
            .map_err(|error| mal(at + error.valid_up_to()))?;
        if !valid_overlay_path(p, worktree) {
            return Err(mal(at));
        }
        at += plen;
        entries.push_in(StatusEntry { path: Text::from_str_in(p, alloc), index, worktree, unmerged });
    }

    if at != body_end { return Err(mal(at)); }
    Ok(OverlayStatusManifest { generation, branch, head_oid, counts, entries })
}

fn encode_file_status(s: FileStatus) -> u8 {
    match s {
        FileStatus::Unmodified => 0,
        FileStatus::Added => 1,
        FileStatus::Modified => 2,
        FileStatus::Deleted => 3,
        FileStatus::TypeChanged => 4,
        FileStatus::Untracked => 5,
        FileStatus::Unmerged => 6,
    }
}

fn decode_file_status(v: u8) -> Option<FileStatus> {
    match v {
        0 => Some(FileStatus::Unmodified),
        1 => Some(FileStatus::Added),
        2 => Some(FileStatus::Modified),
        3 => Some(FileStatus::Deleted),
        4 => Some(FileStatus::TypeChanged),
        5 => Some(FileStatus::Untracked),
        6 => Some(FileStatus::Unmerged),
        _ => None,
    }
}
