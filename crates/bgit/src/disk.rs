//! Native disk driver for `.bgit` (`BGOB` slabs, `BGIX` fanout index, `BGRF` single-file binary
//! reftable, `CGPH` commit-graph) using **read-only `mmap`** (`blaze_core::Mapping::map_file`)
//! and **multi-core parallel Zstd / PACK v2 encoding** across Apple Silicon cores.

use std::{
    alloc::Global,
    fs,
    io::{self, Write as _},
    path::{Path, PathBuf},
    thread,
};

use blaze_core::Mapping;
use blaze_git::guarded::{Scratch, Text};
use blaze_git::{
    ErrorKind, GitError, GitFile,
    commit_graph::CommitGraph,
    infect::{InfectBuilder, InfectStats},
    merkle::{B3Id, DualId, DualObjectStore, encode_b3_tree},
    objects::TreeIter,
    pack_write::{
        DualUnpackStats, PackWriteOpts, WrittenPackEntry, assemble_pack_from_chunks,
        encode_pack_chunk, export_pack_from_dual_store, unpack_pack_into_dual_store,
        write_pack_from_store_planted, write_pack_index_v2,
    },
    refs::parse_gitdir_file,
    slab::{
        BorrowedRefTarget, RefTableView, SlabCompression, SlabIndex, SlabIndexEntry, SlabPayload,
        SlabReader, SlabWriter, VerifiedIndex, build_commit_graph_from_store, decode_reftable,
        encode_reftable, encode_slab_index, encode_slab_record_with_oid, write_slab_header,
    },
    storage::{
        MemStore, ObjectStore, RefEntry, RefStore, RefTarget, RefUpdate, RefUpdateStatus,
    },
    wal::{
        DualIndex, SlabV2Reader, VerifiedDualIndex, WAL_COMPACT_MAX_BYTES,
        WAL_COMPACT_MAX_RECORDS, WAL_HEADER_LEN, WalEntry, WalReader, WorkspaceSuperblock,
        append_wal_record, compact_wal_to_slab_v2, write_wal_header,
    },
};
use blaze_hash::{BuildKeyHasher, Map, MapOpts};
use blaze_git_fetch::{Kind as ObjectKind, Oid, PackLimits, store as git_store};
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, Erased, Vec as OwnVec};

use crate::error::{BgitError, FsOp, GitOp, fs_err, git_err, remove_file_if_present};

/// Atomic temp-file + fsync + rename helper so disk writes never leave torn `.bgit` files.
pub(crate) fn write_file_atomic(path: &Path, bytes: &[u8]) -> io::Result<()> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).map_err(fs_err(FsOp::CreateDir, parent))?;
    }
    let tmp = path.with_extension("tmp.bgit");
    let mut committed = false;
    defer {
        if !committed {
            _ = remove_file_if_present(&tmp, FsOp::RemoveFile);
        }
    }
    {
        let mut f = fs::File::create(&tmp).map_err(fs_err(FsOp::WriteTemp, &tmp))?;
        f.write_all(bytes).map_err(fs_err(FsOp::WriteTemp, &tmp))?;
        f.sync_all().map_err(fs_err(FsOp::SyncTemp, &tmp))?;
    }
    fs::rename(&tmp, path).map_err(fs_err(FsOp::RenameIntoPlace, path))?;
    committed = true;
    Ok(())
}

/// Resolves the `.git` directory of a normal repo, linked worktree, or bare repository.
pub(crate) fn locate_git_dir(repo_root: &Path) -> io::Result<PathBuf> {
    let dot_git = repo_root.join(".git");
    if dot_git.is_dir() {
        return Ok(dot_git);
    }
    if dot_git.is_file() {
        let raw = fs::read(&dot_git)?;
        let target = parse_gitdir_file(&raw)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{e}")))?;
        let p = Path::new(target);
        return Ok(if p.is_absolute() { p.to_path_buf() } else { repo_root.join(p) });
    }
    if repo_root.join("HEAD").is_file() && repo_root.join("objects").is_dir() {
        return Ok(repo_root.to_path_buf());
    }
    Err(io::Error::new(
        io::ErrorKind::NotFound,
        format!("no .git or bare git repository found at {}", repo_root.display()),
    ))
}

/// Returns the `.bgit` storage directory path for `repo_root` (works for both worktree and bare).
pub(crate) fn bgit_dir_for(repo_root: &Path) -> PathBuf {
    if repo_root.file_name().is_some_and(|n| n == ".bgit")
        || repo_root.join("VERSION").is_file()
    {
        repo_root.to_path_buf()
    } else {
        repo_root.join(".bgit")
    }
}

/// Maps a non-empty file read-only via `blaze_core::Mapping::map_file` (zero heap copy, page-cache
/// backed, shared across processes without charging `phys_footprint`).
fn map_readonly(path: &Path) -> io::Result<Mapping> {
    let meta = fs::metadata(path)?;
    if meta.len() == 0 {
        return Ok(Mapping::copy(&[]));
    }
    Mapping::map_file(path)
}

/// Lock-free, thread-safe read-only view over mapped `.bgit` slabs + `BGIX` index, used by worker
/// threads during parallel PACK v2 encoding (`write_pack_parallel`).
struct MappedSlabView<'m> {
    slabs: &'m [(u16, Mapping)],
    index: Option<(&'m Mapping, VerifiedIndex)>,
}

impl<'m> MappedSlabView<'m> {
    #[inline]
    fn idx(&self) -> Option<SlabIndex<'m>> {
        let (m, proof) = self.index?;
        SlabIndex::from_verified(m.bytes(), proof).ok()
    }

    #[inline]
    fn slab_bytes(&self, slab_id: u16) -> Option<&'m [u8]> {
        self.slabs.iter().find(|(id, _)| *id == slab_id).map(|(_, m)| m.bytes())
    }
}

impl<'a> ObjectStore<'a> for MappedSlabView<'_> {
    fn has_object(&self, oid: &Oid) -> bool {
        self.idx().is_some_and(|i| i.lookup(oid).is_some())
    }

    fn read_object_into(&self, oid: &Oid, out: &mut CapVec<u8>) -> Result<Option<ObjectKind>, GitError>
        using alloc: Alloc<'a>
    {
        out.clear();
        let Some(idx) = self.idx() else {
            return Ok(None);
        };
        let Some(loc) = idx.lookup(oid) else {
            return Ok(None);
        };
        let Some(slab_b) = self.slab_bytes(loc.slab_id) else {
            return Err(GitError { file: GitFile::Slab, at: loc.offset, kind: ErrorKind::Missing });
        };
        let reader = SlabReader::parse(slab_b)?;
        let (_, kind) = reader.read_into(loc.offset, 512 << 20, alloc, out)?;
        Ok(Some(kind))
    }

    fn object_size(&self, oid: &Oid, _alloc: Alloc<'a>) -> Result<Option<u64>, GitError> {
        Ok(self.idx().and_then(|idx| idx.lookup(oid)).map(|loc| u64::from(loc.raw_len)))
    }

    fn write_object(&mut self, _kind: ObjectKind, _body: &[u8]) -> Result<Oid, GitError> {
        Err(GitError { file: GitFile::Slab, at: 0, kind: ErrorKind::UnexpectedReply })
    }

    fn list_oids_into(&self, out: &mut CapVec<Oid>) -> Result<(), GitError> using alloc: Alloc<'a> {
        if let Some(idx) = self.idx() {
            for i in 0..idx.len() {
                let raw = idx.oid_at(i);
                out.push(Oid(raw.try_into().expect("20 bytes")));
            }
        }
        Ok(())
    }
}

/// Native on-disk `.bgit` repository store implementing [`ObjectStore`] and [`RefStore`].
///
/// Immutable slabs (`objects/slab-NNNN.bgob`), index (`objects/index.bgix`), and commit-graph
/// (`graph.bggp`) are mapped **read-only** via `blaze_core::Mapping::map_file`:
/// - `open` is strictly **O(1)** page faults even on multi-gigabyte monorepos (touches only the
///   16-byte slab headers and 1,040-byte `BGIX` fanout header).
/// - Untouched objects are never paged into memory; accessed pages live in the OS page cache
///   (shared across processes, zero `phys_footprint` overhead).
/// - Newly written objects stage in `overlay` and flush atomically via temp + fsync + rename.
pub(crate) struct BgitDiskStore<'a> {
    pub(crate) bgit_dir: PathBuf,
    alloc: Alloc<'a>,
    slabs: Vec<(u16, Mapping)>,
    index: Option<(Mapping, VerifiedIndex)>,
    graph: Option<Mapping>,
    /// Read-only `mmap` of `refs.bgref` (`BGRF` v1/v2) for zero-copy O(log R) ref lookups.
    reftable: Option<Mapping>,
    /// True once refs have been copied into `overlay` (happens lazily on first ref mutation).
    refs_materialized: bool,
    overlay: MemStore<'a>,
    dirty_objects: bool,
    dirty_refs: bool,
    compression: SlabCompression,
}

impl<'a> BgitDiskStore<'a> {
    /// Initializes a brand-new empty `.bgit` repository at `repo_root`.
    pub(crate) fn init(repo_root: &Path, alloc: Alloc<'a>) -> io::Result<BgitDiskStore<'a>> {
        let bgit_dir = bgit_dir_for(repo_root);
        fs::create_dir_all(bgit_dir.join("objects"))?;
        write_file_atomic(&bgit_dir.join("VERSION"), b"BGIT0001\n")?;

        let mut overlay = MemStore::new(alloc);
        overlay
            .write_head(&RefTarget::Symbolic(Text::from_str_in("refs/heads/main", alloc)))
            .map_err(|e| io::Error::other(format!("{e}")))?;

        let mut store = BgitDiskStore {
            bgit_dir,
            alloc,
            slabs: Vec::new(),
            index: None,
            graph: None,
            reftable: None,
            refs_materialized: true,
            overlay,
            dirty_objects: true,
            dirty_refs: true,
            compression: SlabCompression::AutoZstd,
        };
        store.flush()?;
        Ok(store)
    }

    /// Opens an existing `.bgit` repository on disk with O(1) read-only `mmap` (zero ref decoding!).
    pub(crate) fn open(repo_root: &Path, alloc: Alloc<'a>) -> io::Result<BgitDiskStore<'a>> {
        let bgit_dir = bgit_dir_for(repo_root);
        let ver_path = bgit_dir.join("VERSION");
        if !ver_path.is_file() {
            return Err(io::Error::new(
                io::ErrorKind::NotFound,
                format!("no .bgit store at {} (run `bgit infect` first)", bgit_dir.display()),
            ));
        }

        let mut slabs: Vec<(u16, Mapping)> = Vec::new();
        let obj_dir = bgit_dir.join("objects");
        if obj_dir.is_dir() {
            let mut slab_files: Vec<(u16, PathBuf)> = Vec::new();
            for entry in fs::read_dir(&obj_dir)? {
                let entry = entry?;
                let name = entry.file_name();
                let name_str = name.to_string_lossy();
                if let Some(stem) = name_str.strip_prefix("slab-").and_then(|s| s.strip_suffix(".bgob"))
                    && let Ok(id) = stem.parse::<u16>()
                {
                    slab_files.push((id, entry.path()));
                }
            }
            slab_files.sort_by_key(|(id, _)| *id);
            for (id, path) in slab_files {
                let mapped = map_readonly(&path)?;
                let _ = SlabReader::parse(mapped.bytes())
                    .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{e}")))?;
                slabs.push((id, mapped));
            }
        }

        let idx_path = obj_dir.join("index.bgix");
        let index = if idx_path.is_file() {
            let mapped = map_readonly(&idx_path)?;
            // O(1) header + fanout check: touches only 1,040 bytes (1 page)!
            let proof = SlabIndex::parse_header_fast(mapped.bytes(), 4_000_000)
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{e}")))?
                .proof();
            Some((mapped, proof))
        } else {
            None
        };

        let cg_path = bgit_dir.join("graph.bggp");
        let graph = if cg_path.is_file() {
            let mapped = map_readonly(&cg_path)?;
            if mapped.bytes().is_empty() { None } else { Some(mapped) }
        } else {
            None
        };

        let rt_path = bgit_dir.join("refs.bgref");
        let reftable = if rt_path.is_file() {
            let mapped_rt = map_readonly(&rt_path)?;
            // O(1) header + offset-table bounds check; zero ref decoding!
            let _ = RefTableView::parse_fast(mapped_rt.bytes(), 1_000_000)
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{e}")))?;
            Some(mapped_rt)
        } else {
            None
        };

        let overlay = MemStore::new(alloc);
        Ok(BgitDiskStore {
            bgit_dir,
            alloc,
            slabs,
            index,
            graph,
            reftable,
            refs_materialized: false,
            overlay,
            dirty_objects: false,
            dirty_refs: false,
            compression: SlabCompression::AutoZstd,
        })
    }

    #[inline]
    fn reftable_view(&self) -> Option<RefTableView<'_>> {
        let mapped = self.reftable.as_ref()?;
        RefTableView::parse_fast(mapped.bytes(), 1_000_000).ok()
    }

    /// Lazily materializes all refs from the mmap'd `refs.bgref` into `overlay` on first mutation.
    fn ensure_refs_materialized(&mut self) -> Result<(), GitError> {
        if self.refs_materialized {
            return Ok(());
        }
        if let Some(mapped) = self.reftable.as_ref() {
            let view = RefTableView::parse_fast(mapped.bytes(), 1_000_000)?;
            if let Some(h) = view.head()? {
                let target = match h {
                    BorrowedRefTarget::Direct(o) => RefTarget::Direct(o),
                    BorrowedRefTarget::Symbolic(s) => {
                        RefTarget::Symbolic(Text::from_str_in(s, self.alloc))
                    }
                };
                self.overlay.write_head(&target)?;
            }
            view.list_prefix("", self.alloc, |r| self.overlay.set_ref(r.name.as_str(), r.target))?;
        }
        self.refs_materialized = true;
        Ok(())
    }

    #[inline]
    fn verified_index(&self) -> Option<SlabIndex<'_>> {
        let (mapped, proof) = self.index.as_ref()?;
        SlabIndex::from_verified(mapped.bytes(), *proof).ok()
    }

    /// Appends OIDs of all objects written into the in-memory overlay since the last `flush()`.
    pub(crate) fn overlay_oids(&self, out: &mut CapVec<Oid>) -> Result<(), GitError> using alloc: Alloc<'a> {
        self.overlay.list_oids_into(out)
    }

    /// Verifies the full CRC-32 checksum of `index.bgix` and every record across all slabs.
    pub(crate) fn verify_full(&self) -> io::Result<u32> {
        if let Some(mapped_rt) = self.reftable.as_ref() {
            let _ = decode_reftable(mapped_rt.bytes(), 1_000_000, self.alloc)
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("refs.bgref: {e}")))?;
        }
        if let Some((mapped, _)) = self.index.as_ref() {
            let _ = SlabIndex::parse(mapped.bytes(), 4_000_000)
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("index.bgix: {e}")))?;
        }
        let mut checked = 0u32;
        let mut scratch = Scratch::new_in(self.alloc);
        for (id, mapped) in &self.slabs {
            let reader = SlabReader::parse(mapped.bytes())
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("slab-{id:04}: {e}")))?;
            let mut entries = Scratch::new_in(self.alloc);
            reader
                .scan_headers(*id, &mut entries)
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("slab-{id:04}: {e}")))?;
            for e in entries.iter() {
                let rec = reader
                    .read_at(e.offset, 512 << 20, self.alloc, &mut scratch)
                    .map_err(|err| io::Error::new(io::ErrorKind::InvalidData, format!("slab-{id:04} @{}: {err}", e.offset)))?;
                let bytes: &[u8] = match rec.payload {
                    SlabPayload::Borrowed(s) => s,
                    SlabPayload::InOut => &scratch,
                };
                if Oid::of(rec.kind, bytes) != rec.oid {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("SHA-1 mismatch for {} in slab-{id:04}", rec.oid),
                    ));
                }
                checked += 1;
            }
        }
        Ok(checked)
    }

    /// Borrows the mapped `CGPH` commit-graph if present (zero-copy over mmap).
    pub(crate) fn commit_graph(&self) -> Option<CommitGraph<'_, 'a>> {
        let mapped = self.graph.as_ref()?;
        CommitGraph::from_layers(&[mapped.bytes()], self.alloc).ok()
    }

    /// Clones the read-only `Mapping` handle to `graph.bggp` in O(1) (Arc refcount bump, zero copy).
    pub(crate) fn graph_mapping(&self) -> Option<Mapping> {
        self.graph.clone()
    }

    /// Number of indexed objects across slabs plus overlay.
    pub(crate) fn object_count(&self) -> usize {
        let slab_n = self.verified_index().map_or(0, |i| i.len() as usize);
        slab_n + self.overlay.object_count()
    }

    fn find_slab_bytes(&self, slab_id: u16) -> Option<&[u8]> {
        self.slabs.iter().find(|(id, _)| *id == slab_id).map(|(_, m)| m.bytes())
    }

    /// Encodes `oids` into a valid Git PACK v2 stream using all available CPU cores when
    /// `oids.len() >= 64` and objects live in read-only mapped slabs (lock-free concurrent reads!).
    pub(crate) fn write_pack_parallel(
        &self,
        oids: &[Oid],
        opts: PackWriteOpts,
        out: &mut OwnVec<u8, Alloc<'_>>,
    ) -> Result<Scratch<'a, WrittenPackEntry>, GitError> {
        let workers = thread::available_parallelism().map_or(1, |n| n.get()).min(16);
        if oids.len() < 64 || workers <= 1 || self.overlay.object_count() > 0 {
            return write_pack_from_store_planted(self, oids, opts, self.alloc, out, blaze_own::planted::NoPlant);
        }

        let chunk_size = oids.len().div_ceil(workers);
        let slices: Vec<&[Oid]> = oids.chunks(chunk_size).collect();
        let slabs = &self.slabs;
        let index = self.index.as_ref().map(|(m, p)| (m, *p));

        let mut results: Vec<Result<(Vec<u8>, Vec<WrittenPackEntry>), GitError>> =
            Vec::with_capacity(slices.len());

        thread::scope(|s| {
            let mut handles = Vec::with_capacity(slices.len());
            for slice in slices {
                handles.push(s.spawn(move || {
                    let erased = Erased::new(Global);
                    let w_alloc = erased.handle();
                    let view = MappedSlabView { slabs, index };
                    let chunk = encode_pack_chunk(&view, slice, opts, w_alloc)?;
                    Ok((chunk.bytes.as_slice().to_vec(), chunk.entries.as_slice().to_vec()))
                }));
            }
            for h in handles {
                results.push(h.join().expect("pack worker thread"));
            }
        });

        let mut owned_chunks: Vec<(Vec<u8>, Vec<WrittenPackEntry>)> =
            Vec::with_capacity(results.len());
        for res in results {
            owned_chunks.push(res?);
        }
        let borrowed: Vec<(&[u8], &[WrittenPackEntry])> = owned_chunks
            .iter()
            .map(|(b, e)| (b.as_slice(), e.as_slice()))
            .collect();

        assemble_pack_from_chunks(&borrowed, opts.most_objects, self.alloc, out)
    }

    /// Flushes any staged objects, ref updates, and rebuilt index/commit-graph atomically to disk.
    pub(crate) fn flush(&mut self) -> io::Result<()> {
        if self.dirty_objects {
            let mut new_oids = Scratch::new_in(self.alloc);
            with alloc = self.alloc { self.overlay.list_oids_into(&mut new_oids) }
                .map_err(|e| io::Error::other(format!("{e}")))?;

            let mut new_entries = Scratch::new_in(self.alloc);
            let mut new_commits = Scratch::new_in(self.alloc);
            if !new_oids.is_empty() {
                let next_id = self.slabs.last().map_or(0, |(id, _)| id.saturating_add(1));
                let mut writer = SlabWriter::new(next_id, self.compression, self.alloc);
                let mut buf = Scratch::new_in(self.alloc);
                for oid in &new_oids {
                    if let Some(kind) = (with alloc = self.alloc { self.overlay.read_object_into(oid, &mut buf) })
                        .map_err(|e| io::Error::other(format!("{e}")))?
                    {
                        if kind == ObjectKind::Commit
                            && let Ok(parsed) = git_store::Commit::parse(&buf)
                        {
                            let mut parents = Scratch::new_in(self.alloc);
                            for p in parsed.parents() {
                                parents.push_in(p);
                            }
                            new_commits.push_in(blaze_git::slab::GraphCommitInput {
                                oid: *oid,
                                tree: parsed.tree,
                                commit_time: u64::try_from(parsed.committed).unwrap_or(0),
                                parents,
                            });
                        }
                        writer
                            .append_with_oid(*oid, kind, &buf)
                            .map_err(|e| io::Error::other(format!("{e}")))?;
                    }
                }
                let (slab_bytes, entries) = writer.into_parts();
                new_entries = entries;
                let slab_path = self
                    .bgit_dir
                    .join("objects")
                    .join(format!("slab-{next_id:04}.bgob"));
                write_file_atomic(&slab_path, &slab_bytes)?;
                let mapped = map_readonly(&slab_path)?;
                self.slabs.push((next_id, mapped));
            }

            // Incremental BGIX index merge: reuse existing verified index entries in O(N_index)
            // instead of re-scanning gigabytes of historical slabs from disk!
            let mut all_entries = Scratch::new_in(self.alloc);
            if let Some((idx_mapped, proof)) = self.index.as_ref()
                && let Ok(old_idx) = SlabIndex::from_verified(idx_mapped.bytes(), *proof)
            {
                let old_len = old_idx.len();
                with alloc = self.alloc { all_entries.reserve(old_len as usize + new_entries.len()); }
                for i in 0..old_len {
                    let oid_bytes = old_idx.oid_at(i);
                    let mut raw = [0u8; 20];
                    raw.copy_from_slice(oid_bytes);
                    let loc = old_idx.loc_at(i);
                    all_entries.push_in(SlabIndexEntry {
                        oid: Oid(raw),
                        slab_id: loc.slab_id,
                        offset: loc.offset,
                        raw_len: loc.raw_len,
                    });
                }
                with alloc = self.alloc { all_entries.extend_from_slice(&new_entries); }
            } else {
                for (id, mapped) in &self.slabs {
                    let reader = SlabReader::parse(mapped.bytes())
                        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{e}")))?;
                    reader
                        .scan_headers(*id, &mut all_entries)
                        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{e}")))?;
                }
            }
            let mut idx_out = Scratch::new_in(self.alloc);
            encode_slab_index(&all_entries, &mut idx_out)
                .map_err(|e| io::Error::other(format!("{e}")))?;
            let idx_path = self.bgit_dir.join("objects").join("index.bgix");
            write_file_atomic(&idx_path, &idx_out)?;
            let idx_mapped = map_readonly(&idx_path)?;
            let proof = SlabIndex::parse_header_fast(idx_mapped.bytes(), 4_000_000)
                .map_err(|e| io::Error::other(format!("{e}")))?
                .proof();
            self.index = Some((idx_mapped, proof));

            // Incremental CGPH commit-graph update: reuse existing mmap'd `graph.bggp` in ~3 ms
            // (zero historical object decompression!) and skip completely if no new commits arrived!
            if !new_commits.is_empty() || self.graph.is_none() {
                let mut cg_out = Scratch::new_in(self.alloc);
                let built_incremental = if let Some(cg_mapped) = self.graph.as_ref()
                    && let Ok(layer) = blaze_git::commit_graph::CommitGraphLayer::parse(cg_mapped.bytes(), 0)
                {
                    let old_n = layer.len();
                    let mut all_commits =
                        Scratch::with_capacity_in(old_n as usize + new_commits.len(), self.alloc);
                    for i in 0..old_n {
                        let oid = layer.oid_at_local(i);
                        let gc = layer.commit_at_local(i);
                        let mut parents = Scratch::new_in(self.alloc);
                        layer.visit_parents(&gc, |p| {
                            if p < old_n {
                                parents.push_in(layer.oid_at_local(p));
                            }
                        });
                        all_commits.push_in(blaze_git::slab::GraphCommitInput {
                            oid,
                            tree: gc.tree,
                            commit_time: gc.commit_time,
                            parents,
                        });
                    }
                    new_commits.reverse();
                    while let Some(commit) = new_commits.pop() {
                        all_commits.push_in(commit);
                    }
                    let _ = blaze_git::slab::encode_commit_graph(&all_commits, &mut cg_out)
                        .map_err(|e| io::Error::other(format!("{e}")))?;
                    true
                } else {
                    false
                };
                if !built_incremental {
                    let _ = build_commit_graph_from_store(self, &mut cg_out)
                        .map_err(|e| io::Error::other(format!("{e}")))?;
                }
                let cg_path = self.bgit_dir.join("graph.bggp");
                write_file_atomic(&cg_path, &cg_out)?;
                self.graph = if cg_out.is_empty() { None } else { Some(map_readonly(&cg_path)?) };
            }

            // Clear overlay objects now persisted in slabs (preserve refs in overlay!).
            let head = self
                .overlay
                .read_head(self.alloc)
                .map_err(|e| io::Error::other(format!("{e}")))?;
            let mut refs = Scratch::new_in(self.alloc);
            with alloc = self.alloc { self.overlay.list_refs_into("", &mut refs) }
                .map_err(|e| io::Error::other(format!("{e}")))?;
            let mut fresh = MemStore::new(self.alloc);
            if let Some(h) = head {
                fresh
                    .write_head(&h)
                    .map_err(|e| io::Error::other(format!("{e}")))?;
            }
            while let Some(r) = refs.pop() {
                fresh
                    .set_ref(r.name.as_str(), r.target)
                    .map_err(|e| io::Error::other(format!("{e}")))?;
            }
            self.overlay = fresh;
            self.dirty_objects = false;
        }

        if self.dirty_refs {
            self.ensure_refs_materialized().map_err(git_err(GitOp::MaterializeRefs))?;
            let head = self
                .overlay
                .read_head(self.alloc)
                .map_err(|e| io::Error::other(format!("{e}")))?;
            let mut refs = Scratch::new_in(self.alloc);
            with alloc = self.alloc { self.overlay.list_refs_into("", &mut refs) }
                .map_err(|e| io::Error::other(format!("{e}")))?;
            let mut rt_out = Scratch::new_in(self.alloc);
            encode_reftable(head.as_ref(), &refs, &mut rt_out)
                .map_err(|e| io::Error::other(format!("{e}")))?;
            let rt_path = self.bgit_dir.join("refs.bgref");
            write_file_atomic(&rt_path, &rt_out)?;
            self.reftable = Some(map_readonly(&rt_path)?);
            self.dirty_refs = false;
        }
        Ok(())
    }

    /// Resolves a Git revision expression:
    /// - 40-hex OID or unambiguous short hex prefix (`>= 4` hex chars)
    /// - `"HEAD"` or `"@"`
    /// - full refname, `refs/heads/<r>`, `refs/tags/<r>`, `refs/remotes/origin/<r>`, `refs/remotes/<r>`
    /// - suffix chain: `~`, `~N`, `^`, `^N` (`^0` peels to commit, `^1`..`^N` selects Nth parent),
    ///   `^{commit}`, `^{tree}`, `^{}` (peel annotated tags)
    pub(crate) fn resolve_rev(&self, rev: &str) -> Result<Option<Oid>, GitError> {
        let rev = rev.trim();
        if rev.is_empty() {
            return Ok(None);
        }
        // Split base revision from trailing `~` / `^` suffix chain.
        let split_at = rev.find(['~', '^']).unwrap_or(rev.len());
        let (base_raw, suffix) = rev.split_at(split_at);
        let base_str = if base_raw == "@" { "HEAD" } else { base_raw };
        let Some(mut oid) = self.resolve_base_rev(base_str)? else {
            return Ok(None);
        };
        if suffix.is_empty() {
            return Ok(Some(oid));
        }

        let mut rest = suffix;
        let mut buf = Scratch::new_in(self.alloc);
        while !rest.is_empty() {
            if let Some(after) = rest.strip_prefix('~') {
                let digits_len = after.bytes().take_while(|b| b.is_ascii_digit()).count();
                let count: usize = if digits_len == 0 {
                    1
                } else {
                    after[..digits_len].parse().unwrap_or(usize::MAX)
                };
                rest = &after[digits_len..];
                if let Some(peeled) = blaze_git::storage::peel_tag(self, oid, 8, self.alloc)? {
                    oid = peeled;
                }
                for _ in 0..count {
                    let kind = (with alloc = self.alloc { self.read_object_into(&oid, &mut buf) })?;
                    if kind != Some(ObjectKind::Commit) {
                        return Ok(None);
                    }
                    let Ok(commit) = git_store::Commit::parse(&buf) else {
                        return Ok(None);
                    };
                    let Some(parent) = commit.parents().next() else {
                        return Ok(None);
                    };
                    oid = parent;
                }
            } else if let Some(after) = rest.strip_prefix("^{") {
                let Some(end) = after.find('}') else {
                    return Ok(None);
                };
                let target_kind = &after[..end];
                rest = &after[end + 1..];
                if let Some(peeled) = blaze_git::storage::peel_tag(self, oid, 8, self.alloc)? {
                    oid = peeled;
                }
                match target_kind {
                    "" | "commit" => {
                        let kind = (with alloc = self.alloc { self.read_object_into(&oid, &mut buf) })?;
                        if kind != Some(ObjectKind::Commit) {
                            return Ok(None);
                        }
                    }
                    "tree" => {
                        let kind = (with alloc = self.alloc { self.read_object_into(&oid, &mut buf) })?;
                        match kind {
                            Some(ObjectKind::Tree) => {}
                            Some(ObjectKind::Commit) => {
                                let Ok(commit) = git_store::Commit::parse(&buf) else {
                                    return Ok(None);
                                };
                                oid = commit.tree;
                            }
                            Some(ObjectKind::Blob | ObjectKind::Tag) | None => return Ok(None),
                        }
                    }
                    _ => return Ok(None),
                }
            } else if let Some(after) = rest.strip_prefix('^') {
                let digits_len = after.bytes().take_while(|b| b.is_ascii_digit()).count();
                let parent_idx: usize = if digits_len == 0 {
                    1
                } else {
                    after[..digits_len].parse().unwrap_or(usize::MAX)
                };
                rest = &after[digits_len..];
                if let Some(peeled) = blaze_git::storage::peel_tag(self, oid, 8, self.alloc)? {
                    oid = peeled;
                }
                let kind = (with alloc = self.alloc { self.read_object_into(&oid, &mut buf) })?;
                if kind != Some(ObjectKind::Commit) {
                    return Ok(None);
                }
                if parent_idx != 0 {
                    let Ok(commit) = git_store::Commit::parse(&buf) else {
                        return Ok(None);
                    };
                    let Some(parent) = commit.parents().nth(parent_idx - 1) else {
                        return Ok(None);
                    };
                    oid = parent;
                }
            } else {
                return Ok(None);
            }
        }
        Ok(Some(oid))
    }

    fn resolve_base_rev(&self, rev: &str) -> Result<Option<Oid>, GitError> {
        if let Some(oid) = Oid::parse_hex(rev.as_bytes()) {
            return Ok(Some(oid));
        }
        if let Some(oid) = self.resolve_ref(rev)? {
            return Ok(Some(oid));
        }
        let branch = format!("refs/heads/{rev}");
        if let Some(oid) = self.resolve_ref(&branch)? {
            return Ok(Some(oid));
        }
        let tag = format!("refs/tags/{rev}");
        if let Some(oid) = self.resolve_ref(&tag)? {
            return Ok(Some(oid));
        }
        let remote = format!("refs/remotes/origin/{rev}");
        if let Some(oid) = self.resolve_ref(&remote)? {
            return Ok(Some(oid));
        }
        let remote_full = format!("refs/remotes/{rev}");
        if let Some(oid) = self.resolve_ref(&remote_full)? {
            return Ok(Some(oid));
        }
        // Short hex OID prefix (`>= 4` ASCII hex chars, unambiguous match across store).
        if rev.len() >= 4
            && rev.len() < 40
            && rev.bytes().all(|b| b.is_ascii_hexdigit())
        {
            let lower = rev.to_ascii_lowercase();
            let mut all = Scratch::new_in(self.alloc);
            with alloc = self.alloc { self.list_oids_into(&mut all) }?;
            let mut found: Option<Oid> = None;
            for &oid in &all {
                let hex = oid.hex();
                let hex_str = core::str::from_utf8(&hex).expect("ascii hex");
                if hex_str.starts_with(&lower) {
                    if found.is_some() {
                        // Ambiguous prefix.
                        return Ok(None);
                    }
                    found = Some(oid);
                }
            }
            return Ok(found);
        }
        Ok(None)
    }

    /// Peels `rev` (including annotated tags) to a commit OID, returning `None` if not a commit.
    pub(crate) fn resolve_commit(&self, rev: &str) -> Result<Option<Oid>, GitError> {
        let Some(oid) = self.resolve_rev(rev)? else {
            return Ok(None);
        };
        let oid = blaze_git::storage::peel_tag(self, oid, 8, self.alloc)?.unwrap_or(oid);
        let mut buf = Scratch::new_in(self.alloc);
        let kind = (with alloc = self.alloc { self.read_object_into(&oid, &mut buf) })?;
        if kind == Some(ObjectKind::Commit) {
            Ok(Some(oid))
        } else {
            Ok(None)
        }
    }
}

/// Resolves the common `.git` directory for a normal repo or linked worktree. `Ok(None)` means
/// there is no `.git` at `repo_root` (a bare or `.bgit`-only repository); a `.git` file or
/// `commondir` that cannot be read or parsed is an error, never "no `.git`".
pub(crate) fn resolve_common_git_dir(repo_root: &Path) -> io::Result<Option<PathBuf>> {
    let dot_git = repo_root.join(".git");
    if dot_git.is_dir() {
        return Ok(Some(dot_git));
    }
    if dot_git.is_file() {
        let raw = fs::read(&dot_git).map_err(fs_err(FsOp::ReadGitdirFile, &dot_git))?;
        let target = parse_gitdir_file(&raw).map_err(|source| {
            io::Error::from(BgitError::Fs {
                op: FsOp::ReadGitdirFile,
                path: dot_git.clone(),
                source: io::Error::new(io::ErrorKind::InvalidData, format!("{source}")),
            })
        })?;
        let gd = {
            let p = Path::new(target);
            if p.is_absolute() { p.to_path_buf() } else { repo_root.join(p) }
        };
        let common = gd.join("commondir");
        if common.is_file() {
            let c = fs::read_to_string(&common).map_err(fs_err(FsOp::ReadCommondirFile, &common))?;
            let c = c.trim();
            let p = Path::new(c);
            return Ok(Some(if p.is_absolute() { p.to_path_buf() } else { gd.join(p) }));
        }
        return Ok(Some(gd));
    }
    Ok(None)
}

/// Mirror newly written overlay objects into `.git/objects` as loose zlib objects so plain `git`
/// commands immediately see objects written by `bgit`. A repository with no `.git` (or a `.git`
/// without `objects/`) has nothing to mirror into; every other failure is an error naming the
/// object and path, since `git` would otherwise miss an object bgit reported as written.
pub(crate) fn mirror_overlay_objects_to_git<'a>(
    store: &BgitDiskStore<'a>,
    repo_root: &Path,
    alloc: Alloc<'a>,
) -> io::Result<()> {
    let Some(git_dir) = resolve_common_git_dir(repo_root)? else {
        return Ok(());
    };
    let obj_root = git_dir.join("objects");
    if !obj_root.is_dir() {
        return Ok(());
    }
    let mut oids = Scratch::new_in(alloc);
    with alloc = alloc { store.overlay_oids(&mut oids) }.map_err(git_err(GitOp::ListOverlayObjects))?;
    let mut body = Scratch::new_in(alloc);
    let mut loose = OwnVec::new_in(alloc);
    for &oid in &oids {
        let hex = oid.hex();
        let hex_str = core::str::from_utf8(&hex).expect("ascii hex");
        let dir = obj_root.join(&hex_str[..2]);
        let dst = dir.join(&hex_str[2..]);
        if dst.is_file() {
            continue;
        }
        let kind = with alloc = alloc { store.read_object_into(&oid, &mut body) }
            .map_err(git_err(GitOp::ReadObject(oid)))?
            .ok_or_else(|| io::Error::from(BgitError::OverlayObjectMissing { oid }))?;
        blaze_git::pack_write::encode_loose_object(kind, &body, alloc, &mut loose)
            .map_err(git_err(GitOp::EncodeLooseObject(oid)))?;
        fs::create_dir_all(&dir).map_err(fs_err(FsOp::CreateDir, &dir))?;
        let tmp = dir.join(format!("tmp_bgit_{}", &hex_str[2..]));
        let mut committed = false;
        defer {
            if !committed {
                _ = remove_file_if_present(&tmp, FsOp::RemoveFile);
            }
        }
        fs::write(&tmp, loose.as_slice()).map_err(fs_err(FsOp::WriteLooseObject, &tmp))?;
        fs::rename(&tmp, &dst).map_err(fs_err(FsOp::RenameLooseObject, &dst))?;
        committed = true;
    }
    Ok(())
}

/// Mirror a branch/tag ref update into `.git/<ref>` when `.git` exists so `git` and `bgit` stay in
/// sync. A name outside `refs/` (or with `..`) is not a file under `.git` and is not mirrored.
pub(crate) fn mirror_ref_to_git(repo_root: &Path, full_ref: &str, oid: Oid) -> io::Result<()> {
    let Some(git_dir) = resolve_common_git_dir(repo_root)? else {
        return Ok(());
    };
    if !full_ref.starts_with("refs/") || full_ref.contains("..") {
        return Ok(());
    }
    let ref_path = git_dir.join(full_ref);
    write_file_atomic(&ref_path, format!("{oid}\n").as_bytes())
        .map_err(|e| ref_write_error(FsOp::WriteRef, &ref_path, e))
}

/// Names the ref file in a failed [`write_file_atomic`] (whose own error names the temp file).
fn ref_write_error(op: FsOp, ref_path: &Path, e: io::Error) -> io::Error {
    BgitError::Fs { op, path: ref_path.to_path_buf(), source: e }.into()
}

/// Remove a loose/packed ref in `.git` when deleted through `bgit` so `git` sees the deletion.
/// An absent loose ref or `packed-refs` is the normal case; every other failure is an error.
pub(crate) fn delete_ref_in_git(repo_root: &Path, full_ref: &str) -> io::Result<()> {
    let Some(git_dir) = resolve_common_git_dir(repo_root)? else {
        return Ok(());
    };
    if !full_ref.starts_with("refs/") || full_ref.contains("..") {
        return Ok(());
    }
    let ref_path = git_dir.join(full_ref);
    remove_file_if_present(&ref_path, FsOp::RemoveRef)?;
    // Also strip from `.git/packed-refs` if present.
    let packed = git_dir.join("packed-refs");
    let raw = match fs::read_to_string(&packed) {
        Ok(raw) => Some(raw),
        Err(e) if e.kind() == io::ErrorKind::NotFound => None,
        Err(e) => return Err(fs_err(FsOp::ReadPackedRefs, &packed)(e)),
    };
    if let Some(raw) = raw {
        let mut changed = false;
        let mut out = String::with_capacity(raw.len());
        let mut skip_peel = false;
        for line in raw.lines() {
            if skip_peel {
                if line.starts_with('^') {
                    continue;
                }
                skip_peel = false;
            }
            if let Some((_, name)) = line.split_once(' ')
                && name == full_ref
            {
                changed = true;
                skip_peel = true;
                continue;
            }
            out.push_str(line);
            out.push('\n');
        }
        if changed {
            write_file_atomic(&packed, out.as_bytes())
                .map_err(|e| ref_write_error(FsOp::WritePackedRefs, &packed, e))?;
        }
    }
    Ok(())
}

/// Mirror a `HEAD` update into `.git/HEAD` (worktree-local git dir) when `.git` exists.
pub(crate) fn mirror_head_to_git(repo_root: &Path, target: &RefTarget<'_>) -> io::Result<()> {
    let git_dir = match locate_git_dir(repo_root) {
        Ok(git_dir) => git_dir,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(e),
    };
    let line = match target {
        RefTarget::Symbolic(sym) => format!("ref: {}\n", sym.as_str()),
        RefTarget::Direct(oid) => format!("{oid}\n"),
    };
    let head = git_dir.join("HEAD");
    write_file_atomic(&head, line.as_bytes()).map_err(|e| ref_write_error(FsOp::WriteHead, &head, e))
}

// Both disk stores append IDs from two sources. Keep the caller's prefix intact,
// even if it contains duplicates or ends with the first ID we append.
fn sort_appended_ids<T: Copy + Ord>(out: &mut CapVec<T>, start: usize) {
    out[start..].sort_unstable();
    let mut kept = start;
    for read in start..out.len() {
        let id = out[read];
        if kept == start || id != out[kept - 1] {
            out[kept] = id;
            kept += 1;
        }
    }
    out.truncate(kept);
}

impl<'a> ObjectStore<'a> for BgitDiskStore<'a> {
    fn has_object(&self, oid: &Oid) -> bool {
        if self.overlay.has_object(oid) {
            return true;
        }
        self.verified_index().is_some_and(|idx| idx.lookup(oid).is_some())
    }

    fn read_object_into(&self, oid: &Oid, out: &mut CapVec<u8>) -> Result<Option<ObjectKind>, GitError>
        using alloc: Alloc<'a>
    {
        out.clear();
        if self.overlay.has_object(oid) {
            return self.overlay.read_object_into(oid, out);
        }
        let Some(idx) = self.verified_index() else {
            return Ok(None);
        };
        let Some(loc) = idx.lookup(oid) else {
            return Ok(None);
        };
        let Some(slab_b) = self.find_slab_bytes(loc.slab_id) else {
            return Err(GitError { file: GitFile::Slab, at: loc.offset, kind: ErrorKind::Missing });
        };
        let reader = SlabReader::parse(slab_b)?;
        let (_, kind) = reader.read_into(loc.offset, 512 << 20, alloc, out)?;
        Ok(Some(kind))
    }

    fn object_size(&self, oid: &Oid, alloc: Alloc<'a>) -> Result<Option<u64>, GitError> {
        if self.overlay.has_object(oid) {
            return self.overlay.object_size(oid, alloc);
        }
        Ok(self.verified_index().and_then(|idx| idx.lookup(oid)).map(|loc| u64::from(loc.raw_len)))
    }

    fn write_object(&mut self, kind: ObjectKind, body: &[u8]) -> Result<Oid, GitError> {
        let oid = Oid::of(kind, body);
        if self.has_object(&oid) {
            return Ok(oid);
        }
        self.dirty_objects = true;
        self.overlay.write_object(kind, body)
    }

    fn list_oids_into(&self, out: &mut CapVec<Oid>) -> Result<(), GitError> using alloc: Alloc<'a> {
        let start = out.len();
        if let Some(idx) = self.verified_index() {
            for i in 0..idx.len() {
                let raw = idx.oid_at(i);
                out.push(Oid(raw.try_into().expect("20 bytes")));
            }
        }
        self.overlay.list_oids_into(out)?;
        sort_appended_ids(out, start);
        Ok(())
    }
}

impl<'a> RefStore<'a> for BgitDiskStore<'a> {
    fn read_head(&self, alloc: Alloc<'a>) -> Result<Option<RefTarget<'a>>, GitError> {
        if !self.refs_materialized {
            let Some(view) = self.reftable_view() else {
                return Ok(None);
            };
            return Ok(view.head()?.map(|t| match t {
                BorrowedRefTarget::Direct(o) => RefTarget::Direct(o),
                BorrowedRefTarget::Symbolic(s) => RefTarget::Symbolic(Text::from_str_in(s, alloc)),
            }));
        }
        self.overlay.read_head(alloc)
    }

    fn write_head(&mut self, target: &RefTarget<'_>) -> Result<(), GitError> {
        self.ensure_refs_materialized()?;
        self.dirty_refs = true;
        self.overlay.write_head(target)
    }

    fn read_ref(&self, name: &str, alloc: Alloc<'a>) -> Result<Option<RefTarget<'a>>, GitError> {
        if !self.refs_materialized {
            let Some(view) = self.reftable_view() else {
                return Ok(None);
            };
            return Ok(view.get(name)?.map(|e| match e.target {
                BorrowedRefTarget::Direct(o) => RefTarget::Direct(o),
                BorrowedRefTarget::Symbolic(s) => RefTarget::Symbolic(Text::from_str_in(s, alloc)),
            }));
        }
        self.overlay.read_ref(name, alloc)
    }

    fn resolve_ref(&self, name: &str) -> Result<Option<Oid>, GitError> {
        if !self.refs_materialized {
            let Some(view) = self.reftable_view() else {
                return Ok(None);
            };
            return view.resolve(name);
        }
        self.overlay.resolve_ref(name)
    }

    fn list_refs_into(
        &self,
        prefix: &str,
        out: &mut CapVec<RefEntry<'a>>,
    ) -> Result<(), GitError> using alloc: Alloc<'a> {
        if !self.refs_materialized {
            out.clear();
            if let Some(view) = self.reftable_view() {
                view.list_prefix(prefix, alloc, |entry| {
                    with alloc = alloc { out.push(entry) }
                    Ok(())
                })?;
            }
        } else {
            self.overlay.list_refs_into(prefix, out)?;
        }
        for entry in out.iter_mut() {
            // Only tag refs can point to annotated tag objects; avoid decompressing thousands of
            // branch commits during `bgit branch` on large monorepos!
            if entry.peeled.is_none()
                && entry.name.as_str().starts_with("refs/tags/")
                && let Some(oid) = match &entry.target {
                    RefTarget::Direct(o) => Some(*o),
                    RefTarget::Symbolic(_) => self.resolve_ref(entry.name.as_str())?,
                }
            {
                entry.peeled = blaze_git::storage::peel_tag(self, oid, 8, alloc)?;
            }
        }
        Ok(())
    }

    fn apply_ref_updates(
        &mut self,
        updates: &[RefUpdate<'_>],
        atomic: bool,
        alloc: Alloc<'a>,
    ) -> Result<Scratch<'a, RefUpdateStatus>, GitError> {
        self.ensure_refs_materialized()?;
        let res = self.overlay.apply_ref_updates(updates, atomic, alloc)?;
        if res.iter().any(|s| *s == RefUpdateStatus::Ok) {
            self.dirty_refs = true;
        }
        Ok(res)
    }
}

/// Applies `updates` (non-atomically) and requires every one to land: a refused update (an
/// invalid name, a compare-and-swap mismatch) is an error naming the ref, never a ref silently
/// left at its old value while the command reports success.
pub(crate) fn apply_ref_updates_all<'a>(
    store: &mut BgitDiskStore<'a>,
    updates: &[RefUpdate<'_>],
    alloc: Alloc<'a>,
) -> io::Result<()> {
    let statuses = store
        .apply_ref_updates(updates, false, alloc)
        .map_err(|e| io::Error::other(format!("{e}")))?;
    for (u, status) in updates.iter().zip(statuses.iter()) {
        if *status != RefUpdateStatus::Ok {
            return Err(BgitError::RefUpdateRefused {
                name: u.name.as_str().to_owned(),
                status: *status,
            }
            .into());
        }
    }
    Ok(())
}

/// Converts an existing `.git` repository at `repo_root` into a native `.bgit` store on disk,
/// inflating loose objects and Zstd-compressing `BGOB` slab records **in parallel across all
/// available CPU cores** with byte-for-byte deterministic output!
pub(crate) fn infect_repo_on_disk<'a>(
    repo_root: &Path,
    compression: SlabCompression,
    alloc: Alloc<'a>,
) -> io::Result<InfectStats> {
    let git_dir = locate_git_dir(repo_root)?;
    // No `.git` at `repo_root` means a bare repository: its git dir is its common dir.
    let common_dir = resolve_common_git_dir(repo_root)?.unwrap_or_else(|| git_dir.clone());
    let workers = thread::available_parallelism().map_or(1, |n| n.get()).min(16);

    // Local disk `.git` repositories (e.g. monorepos with dozens of packfiles) can exceed the 2 GiB
    // untrusted network fetch cap; use an explicit monorepo-sized ingest budget here.
    let local_pack_limits = PackLimits {
        most_objects: 16_000_000,
        most_object: 1 << 30,
        most_total: 64 << 30,
        most_depth: 4096,
        most_cache: 128 << 20,
    };
    let mut builder = InfectBuilder::new(local_pack_limits, alloc);
    let mut loose_count = 0u32;
    let mut packfiles_in = 0u32;
    let mut packed_objects_in = 0u32;

    // 1. Collect packfiles and unpack via `InfectBuilder` (objects live in `common_dir` for linked worktrees).
    let pack_dir = common_dir.join("objects").join("pack");
    if pack_dir.is_dir() {
        let mut packs: Vec<PathBuf> = Vec::new();
        for entry in fs::read_dir(&pack_dir)? {
            let entry = entry?;
            let p = entry.path();
            if p.extension().is_some_and(|e| e == "pack") {
                packs.push(p);
            }
        }
        packs.sort();
        for pack_path in packs {
            let mapped = map_readonly(&pack_path)?;
            let n = builder
                .feed_packfile(mapped.bytes())
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{}: {e}", pack_path.display())))?;
            packfiles_in += 1;
            packed_objects_in += n;
        }
    }

    // 2. Collect loose object paths and inflate + SHA-1 verify them IN PARALLEL across cores!
    let mut loose_paths: Vec<(Oid, PathBuf)> = Vec::new();
    let objects_dir = common_dir.join("objects");
    if objects_dir.is_dir() {
        for fan in fs::read_dir(&objects_dir)? {
            let fan = fan?;
            let fan_name = fan.file_name();
            let fan_str = fan_name.to_string_lossy();
            if fan_str.len() != 2 || !fan_str.bytes().all(|b| b.is_ascii_hexdigit()) {
                continue;
            }
            if !fan.file_type()?.is_dir() {
                continue;
            }
            for obj in fs::read_dir(fan.path())? {
                let obj = obj?;
                let rest = obj.file_name();
                let rest_str = rest.to_string_lossy();
                if rest_str.len() != 38 {
                    continue;
                }
                let full_hex = format!("{fan_str}{rest_str}");
                if let Some(oid) = Oid::parse_hex(full_hex.as_bytes()) {
                    loose_paths.push((oid, obj.path()));
                }
            }
        }
    }

    // Inflate loose objects in parallel!
    let mut extra_objects: Vec<(Oid, ObjectKind, Vec<u8>)> = Vec::new();
    if !loose_paths.is_empty() {
        loose_count = loose_paths.len() as u32;
        let chunk_sz = loose_paths.len().div_ceil(workers);
        let chunks: Vec<&[(Oid, PathBuf)]> = loose_paths.chunks(chunk_sz).collect();
        let mut results: Vec<io::Result<Vec<(Oid, ObjectKind, Vec<u8>)>>> =
            Vec::with_capacity(chunks.len());

        thread::scope(|s| {
            let mut handles = Vec::with_capacity(chunks.len());
            for chunk in chunks {
                handles.push(s.spawn(move || -> io::Result<Vec<(Oid, ObjectKind, Vec<u8>)>> {
                    let erased = Erased::new(Global);
                    let w_alloc = erased.handle();
                    let mut whole = OwnVec::new_in(w_alloc);
                    let mut out = Vec::with_capacity(chunk.len());
                    for (oid, path) in chunk {
                        let compressed = fs::read(path)?;
                        let (kind, body_start) = git_store::loose(
                            &compressed,
                            oid,
                            PackLimits::SHIPPED.most_object,
                            w_alloc,
                            &mut whole,
                        )
                        .map_err(|(at, why)| {
                            io::Error::from(BgitError::LooseParse { oid: *oid, at, why })
                        })?;
                        out.push((*oid, kind, whole[body_start..].to_vec()));
                    }
                    Ok(out)
                }));
            }
            for h in handles {
                results.push(h.join().expect("loose inflate worker"));
            }
        });

        for res in results {
            extra_objects.extend(res?);
        }
    }

    // 3. Ingest HEAD (worktree-local `git_dir`), packed-refs, and loose refs (`common_dir`).
    let head_path = git_dir.join("HEAD");
    if head_path.is_file() {
        let head_bytes = fs::read(&head_path)?;
        builder
            .feed_head(&head_bytes)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("HEAD: {e}")))?;
    }
    let packed_refs_path = common_dir.join("packed-refs");
    if packed_refs_path.is_file() {
        let pr_bytes = fs::read(&packed_refs_path)?;
        builder
            .feed_packed_refs(&pr_bytes)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("packed-refs: {e}")))?;
    }
    let refs_dir = common_dir.join("refs");
    if refs_dir.is_dir() {
        walk_loose_refs(&refs_dir, "refs", &mut builder)?;
    }
    if git_dir != common_dir {
        let wt_refs_dir = git_dir.join("refs");
        if wt_refs_dir.is_dir() {
            walk_loose_refs(&wt_refs_dir, "refs", &mut builder)?;
        }
    }

    // Merge packed objects (in builder.store()) and parallel-inflated loose objects into one
    // deterministically sorted unique object table, AND populate a MemStore for commit-graph +
    // tag peeling.
    let mut packed_oids = Scratch::new_in(alloc);
    with alloc = alloc { builder.store().list_oids_into(&mut packed_oids) }
        .map_err(|e| io::Error::other(format!("{e}")))?;
    let mut obj_buf = Scratch::new_in(alloc);
    let mut all_objects: Vec<(Oid, ObjectKind, Vec<u8>)> =
        Vec::with_capacity(packed_oids.len() + extra_objects.len());
    for oid in &packed_oids {
        if let Some(kind) = (with alloc = alloc { builder.store().read_object_into(oid, &mut obj_buf) })
            .map_err(|e| io::Error::other(format!("{e}")))?
        {
            all_objects.push((*oid, kind, obj_buf.as_slice().to_vec()));
        }
    }
    all_objects.extend(extra_objects);
    all_objects.sort_by(|a, b| a.0.cmp(&b.0));
    all_objects.dedup_by(|a, b| a.0 == b.0);

    // 4. Parallel Zstd compression + BGOB record encoding across all cores (byte-for-byte
    // deterministic because chunks are concatenated in sorted OID order!).
    let mut slab_bytes = Scratch::new_in(alloc);
    write_slab_header(&mut slab_bytes);
    let mut index_entries = Scratch::with_capacity_in(all_objects.len(), alloc);
    let mut raw_object_bytes = 0u64;
    let mut stored_slab_bytes = 0u64;

    if !all_objects.is_empty() {
        let chunk_sz = all_objects.len().div_ceil(workers);
        let chunks: Vec<&[(Oid, ObjectKind, Vec<u8>)]> = all_objects.chunks(chunk_sz).collect();

        struct ChunkOut {
            bytes: Vec<u8>,
            entries: Vec<(Oid, u64, u32)>,
            raw_sum: u64,
            stored_sum: u64,
        }

        let mut chunk_results: Vec<Result<ChunkOut, GitError>> = Vec::with_capacity(chunks.len());
        thread::scope(|s| {
            let mut handles = Vec::with_capacity(chunks.len());
            for chunk in chunks {
                handles.push(s.spawn(move || -> Result<ChunkOut, GitError> {
                    let erased = Erased::new(Global);
                    let w_alloc = erased.handle();
                    let mut buf = Scratch::new_in(w_alloc);
                    let mut entries = Vec::with_capacity(chunk.len());
                    let mut raw_sum = 0u64;
                    let mut stored_sum = 0u64;
                    for (oid, kind, body) in chunk {
                        let rel_off = buf.len() as u64;
                        let rec = encode_slab_record_with_oid(
                            *oid,
                            *kind,
                            body,
                            compression,
                            &mut buf,
                        )?;
                        raw_sum = raw_sum.saturating_add(u64::from(rec.raw_len));
                        stored_sum = stored_sum.saturating_add(u64::from(rec.stored_len));
                        entries.push((*oid, rel_off, rec.raw_len));
                    }
                    Ok(ChunkOut { bytes: buf.as_slice().to_vec(), entries, raw_sum, stored_sum })
                }));
            }
            for h in handles {
                chunk_results.push(h.join().expect("zstd slab worker"));
            }
        });

        for res in chunk_results {
            let c = res.map_err(|e| io::Error::other(format!("slab encode: {e}")))?;
            let base_off = slab_bytes.len() as u64;
            with alloc = alloc { slab_bytes.extend_from_slice(&c.bytes); }
            raw_object_bytes = raw_object_bytes.saturating_add(c.raw_sum);
            stored_slab_bytes = stored_slab_bytes.saturating_add(c.stored_sum);
            for (oid, rel_off, raw_len) in c.entries {
                index_entries.push_in(SlabIndexEntry {
                    oid,
                    slab_id: 0,
                    offset: base_off + rel_off,
                    raw_len,
                });
            }
        }
    }

    let mut index_bytes = Scratch::new_in(alloc);
    let unique_objects_out = encode_slab_index(&index_entries, &mut index_bytes)
        .map_err(|e| io::Error::other(format!("{e}")))?;

    // Build CGPH commit-graph directly from commits in `all_objects` (no extra store copy!).
    let mut cg_commits = Scratch::new_in(alloc);
    for (oid, kind, body) in &all_objects {
        if *kind != ObjectKind::Commit {
            continue;
        }
        let parsed = git_store::Commit::parse(body)
            .map_err(|(at, why)| BgitError::CommitParse { oid: *oid, at, why })?;
        let mut parents = Scratch::new_in(alloc);
        for p in parsed.parents() {
            parents.push_in(p);
        }
        cg_commits.push_in(blaze_git::slab::GraphCommitInput {
            oid: *oid,
            tree: parsed.tree,
            commit_time: u64::try_from(parsed.committed).unwrap_or(0),
            parents,
        });
    }
    let mut commit_graph_bytes = Scratch::new_in(alloc);
    let commits_in_graph =
        blaze_git::slab::encode_commit_graph(&cg_commits, &mut commit_graph_bytes)
            .map_err(|e| io::Error::other(format!("{e}")))?;

    // Write slab + index + graph first, then open read-only view to peel any annotated tags into BGRF!
    let bgit_dir = repo_root.join(".bgit");
    fs::create_dir_all(bgit_dir.join("objects"))?;
    write_file_atomic(&bgit_dir.join("VERSION"), b"BGIT0001\n")?;
    let slab_path = bgit_dir.join("objects").join("slab-0000.bgob");
    let idx_path = bgit_dir.join("objects").join("index.bgix");
    write_file_atomic(&slab_path, &slab_bytes)?;
    write_file_atomic(&idx_path, &index_bytes)?;
    write_file_atomic(&bgit_dir.join("graph.bggp"), &commit_graph_bytes)?;

    let mapped_slab = map_readonly(&slab_path)?;
    let mapped_idx = map_readonly(&idx_path)?;
    let idx_proof = SlabIndex::parse_header_fast(mapped_idx.bytes(), 4_000_000)
        .map_err(|e| io::Error::other(format!("{e}")))?
        .proof();
    let slabs_slice = [(0u16, mapped_slab)];
    let view = MappedSlabView { slabs: &slabs_slice, index: Some((&mapped_idx, idx_proof)) };

    let head = builder
        .store()
        .read_head(alloc)
        .map_err(|e| io::Error::other(format!("{e}")))?;
    let mut refs = Scratch::new_in(alloc);
    with alloc = alloc { builder.store().list_refs_into("", &mut refs) }
        .map_err(|e| io::Error::other(format!("{e}")))?;
    for r in refs.iter_mut() {
        if r.peeled.is_none()
            && r.name.as_str().starts_with("refs/tags/")
            && let Some(oid) = match &r.target {
                RefTarget::Direct(o) => Some(*o),
                RefTarget::Symbolic(_) => builder.store().resolve_ref(r.name.as_str()).ok().flatten(),
            }
        {
            r.peeled = blaze_git::storage::peel_tag(&view, oid, 8, alloc).ok().flatten();
        }
    }
    let refs_out = refs.len() as u32;
    let mut reftable_bytes = Scratch::new_in(alloc);
    encode_reftable(head.as_ref(), &refs, &mut reftable_bytes)
        .map_err(|e| io::Error::other(format!("{e}")))?;
    write_file_atomic(&bgit_dir.join("refs.bgref"), &reftable_bytes)?;

    // Ensure `.bgit/` is excluded in `.git/info/exclude` (local-only, never touches `.gitignore`)
    // so `git status` and shell prompts stay clean after infecting a `.git` repository.
    ensure_bgit_excluded_in_git(&git_dir)?;
    // Install lightweight `.git/hooks/reference-transaction` hook so plain `git merge`/`git pull`
    // automatically updates tracking worktrees and deletes merged worktrees (no-op if no worktrees).
    crate::worktree_driver::install_git_worktree_hooks(repo_root)?;

    Ok(InfectStats {
        loose_objects_in: loose_count,
        packfiles_in,
        packed_objects_in,
        unique_objects_out,
        commits_in_graph,
        refs_out,
        raw_object_bytes,
        stored_slab_bytes,
    })
}

/// Fast O(delta) incremental refresh of an existing `.bgit` store from `.git` when `.git` refs or
/// objects have advanced (e.g. after running plain `git commit`, `git fetch`, or `git branch`).
///
/// Unlike [`infect_repo_on_disk`], this skips all historical packfiles and loose-object fanout
/// directories older than `.bgit/refs.bgref` (with a 2s mtime safety window), appends only newly
/// created objects as a tiny delta slab, and rewrites `.bgit/refs.bgref` in `BGRF` v2 format in
/// milliseconds even on 11+ GiB monorepos!
pub(crate) fn refresh_bgit_incremental_on_disk<'a>(
    repo_root: &Path,
    alloc: Alloc<'a>,
) -> io::Result<()> {
    let git_dir = locate_git_dir(repo_root)?;
    // No `.git` at `repo_root` means a bare repository: its git dir is its common dir.
    let common_dir = resolve_common_git_dir(repo_root)?.unwrap_or_else(|| git_dir.clone());
    let bgit_dir = repo_root.join(".bgit");
    let bgref_path = bgit_dir.join("refs.bgref");
    let cutoff = fs::metadata(&bgref_path)
        .and_then(|m| m.modified())
        .ok()
        .and_then(|t| t.checked_sub(std::time::Duration::from_secs(2)));

    let mut store = BgitDiskStore::open(repo_root, alloc)?;
    let mut added_objects = false;

    // 1. Ingest only newly written packfiles (`mtime >= cutoff`).
    let pack_dir = common_dir.join("objects").join("pack");
    if pack_dir.is_dir() {
        let local_pack_limits = PackLimits {
            most_objects: 16_000_000,
            most_object: 1 << 30,
            most_total: 64 << 30,
            most_depth: 4096,
            most_cache: 128 << 20,
        };
        for entry in fs::read_dir(&pack_dir)? {
            let entry = entry?;
            let p = entry.path();
            if p.extension().is_none_or(|e| e != "pack") {
                continue;
            }
            if let Some(cut) = cutoff
                && let Ok(mt) = entry.metadata().and_then(|m| m.modified())
                && mt < cut
            {
                continue;
            }
            let mapped = map_readonly(&p)?;
            let mut tmp = InfectBuilder::new(local_pack_limits, alloc);
            tmp.feed_packfile(mapped.bytes())
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{}: {e}", p.display())))?;
            let mut oids = Scratch::new_in(alloc);
            with alloc = alloc { tmp.store().list_oids_into(&mut oids) }
                .map_err(|e| io::Error::other(format!("{e}")))?;
            let mut buf = Scratch::new_in(alloc);
            for oid in &oids {
                if store.has_object(oid) {
                    continue;
                }
                if let Some(kind) = (with alloc = alloc { tmp.store().read_object_into(oid, &mut buf) })
                    .map_err(|e| io::Error::other(format!("{e}")))?
                {
                    let _ = store
                        .write_object(kind, &buf)
                        .map_err(|e| io::Error::other(format!("{e}")))?;
                    added_objects = true;
                }
            }
        }
    }

    // 2. Content-addressed exact delta over loose objects: `readdir` all 256 fanout dirs and
    //    only inflate objects missing from `index.bgix` (`!store.has_object(&oid)`). Never relies
    //    on parent-dir mtimes (which `git` does not bump when freshening an existing loose object!).
    let objects_dir = common_dir.join("objects");
    if objects_dir.is_dir() {
        let mut whole = OwnVec::new_in(alloc);
        for fan in fs::read_dir(&objects_dir)? {
            let fan = fan?;
            let fan_name = fan.file_name();
            let fan_str = fan_name.to_string_lossy();
            if fan_str.len() != 2 || !fan_str.bytes().all(|b| b.is_ascii_hexdigit()) {
                continue;
            }
            if !fan.file_type().is_ok_and(|t| t.is_dir()) {
                continue;
            }
            for obj in fs::read_dir(fan.path())? {
                let obj = obj?;
                let rest = obj.file_name();
                let rest_str = rest.to_string_lossy();
                if rest_str.len() != 38 {
                    continue;
                }
                let full_hex = format!("{fan_str}{rest_str}");
                let Some(oid) = Oid::parse_hex(full_hex.as_bytes()) else {
                    continue;
                };
                if store.has_object(&oid) {
                    continue;
                }
                let compressed = fs::read(obj.path())?;
                whole.clear();
                let (kind, body_start) = git_store::loose(
                    &compressed,
                    &oid,
                    PackLimits::SHIPPED.most_object,
                    alloc,
                    &mut whole,
                )
                .map_err(|(at, why)| io::Error::from(BgitError::LooseParse { oid, at, why }))?;
                let _ = store
                    .write_object(kind, &whole[body_start..])
                    .map_err(|e| io::Error::other(format!("{e}")))?;
                added_objects = true;
            }
        }
    }

    if added_objects {
        store.flush()?;
    }

    // 3. Re-read HEAD, packed-refs, and loose refs -> write fresh `BGRF` v2 `refs.bgref`!
    let mut ref_builder = InfectBuilder::new(PackLimits::SHIPPED, alloc);
    let head_path = git_dir.join("HEAD");
    if head_path.is_file() {
        let head_bytes = fs::read(&head_path)?;
        ref_builder
            .feed_head(&head_bytes)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("HEAD: {e}")))?;
    }
    let packed_refs_path = common_dir.join("packed-refs");
    if packed_refs_path.is_file() {
        let pr_bytes = fs::read(&packed_refs_path)?;
        ref_builder
            .feed_packed_refs(&pr_bytes)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("packed-refs: {e}")))?;
    }
    let refs_dir = common_dir.join("refs");
    if refs_dir.is_dir() {
        walk_loose_refs(&refs_dir, "refs", &mut ref_builder)?;
    }
    if git_dir != common_dir {
        let wt_refs_dir = git_dir.join("refs");
        if wt_refs_dir.is_dir() {
            walk_loose_refs(&wt_refs_dir, "refs", &mut ref_builder)?;
        }
    }

    let head = ref_builder
        .store()
        .read_head(alloc)
        .map_err(|e| io::Error::other(format!("{e}")))?;
    let mut refs = Scratch::new_in(alloc);
    with alloc = alloc { ref_builder.store().list_refs_into("", &mut refs) }
        .map_err(|e| io::Error::other(format!("{e}")))?;
    for r in refs.iter_mut() {
        if r.peeled.is_none()
            && r.name.as_str().starts_with("refs/tags/")
            && let Some(oid) = match &r.target {
                RefTarget::Direct(o) => Some(*o),
                RefTarget::Symbolic(_) => {
                    ref_builder.store().resolve_ref(r.name.as_str()).ok().flatten()
                }
            }
        {
            r.peeled = blaze_git::storage::peel_tag(&store, oid, 8, alloc).ok().flatten();
        }
    }

    let mut reftable_bytes = Scratch::new_in(alloc);
    encode_reftable(head.as_ref(), &refs, &mut reftable_bytes)
        .map_err(|e| io::Error::other(format!("{e}")))?;
    write_file_atomic(&bgref_path, &reftable_bytes)?;
    Ok(())
}

fn ensure_bgit_excluded_in_git(git_dir: &Path) -> io::Result<()> {
    let info_dir = git_dir.join("info");
    let exclude_path = info_dir.join("exclude");
    let existing = fs::read_to_string(&exclude_path).unwrap_or_default();
    let already = existing
        .lines()
        .map(str::trim)
        .any(|l| l == ".bgit" || l == ".bgit/" || l == "/.bgit" || l == "/.bgit/");
    if already {
        return Ok(());
    }
    fs::create_dir_all(&info_dir)?;
    let mut updated = existing;
    if !updated.is_empty() && !updated.ends_with('\n') {
        updated.push('\n');
    }
    updated.push_str(".bgit/\n");
    write_file_atomic(&exclude_path, updated.as_bytes())
}

fn walk_loose_refs<'a>(dir: &Path, prefix: &str, builder: &mut InfectBuilder<'a>) -> io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let name = entry.file_name();
        let name_str = name.to_string_lossy();
        let full_ref = format!("{prefix}/{name_str}");
        let ft = entry.file_type()?;
        if ft.is_dir() {
            walk_loose_refs(&entry.path(), &full_ref, builder)?;
        } else if ft.is_file() {
            let bytes = fs::read(entry.path())?;
            builder
                .feed_loose_ref(&full_ref, &bytes)
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{full_ref}: {e}")))?;
        }
    }
    Ok(())
}

/// Exports a `.bgit` store cleanly back into a standard Git directory (`pack` + `idx` + `HEAD` +
/// `packed-refs` + `commit-graph`), encoding the PACK v2 stream **in parallel across all cores**!
pub(crate) fn disinfect_repo_on_disk<'a>(
    repo_root: &Path,
    out_git_dir: &Path,
    alloc: Alloc<'a>,
) -> io::Result<()> {
    let store = BgitDiskStore::open(repo_root, alloc)?;
    let mut oids = Scratch::new_in(alloc);
    with alloc = alloc { store.list_oids_into(&mut oids) }
        .map_err(|e| io::Error::other(format!("{e}")))?;

    let mut pack_bytes = OwnVec::new_in(alloc);
    let written = store
        .write_pack_parallel(&oids, PackWriteOpts::FAST, &mut pack_bytes)
        .map_err(|e| io::Error::other(format!("parallel pack: {e}")))?;
    let mut idx_bytes = Scratch::new_in(alloc);
    write_pack_index_v2(&pack_bytes, &written, &mut idx_bytes)
        .map_err(|e| io::Error::other(format!("pack idx: {e}")))?;

    let mut head_bytes = String::new();
    match store.read_head(alloc).map_err(|e| io::Error::other(format!("{e}")))? {
        Some(RefTarget::Symbolic(sym)) => {
            head_bytes.push_str("ref: ");
            head_bytes.push_str(sym.as_str());
            head_bytes.push('\n');
        }
        Some(RefTarget::Direct(oid)) => {
            let hex = oid.hex();
            head_bytes.push_str(core::str::from_utf8(&hex).expect("ascii"));
            head_bytes.push('\n');
        }
        None => head_bytes.push_str("ref: refs/heads/main\n"),
    }

    let mut refs = Scratch::new_in(alloc);
    with alloc = alloc { store.list_refs_into("", &mut refs) }
        .map_err(|e| io::Error::other(format!("{e}")))?;
    let mut packed_refs_bytes = String::from("# pack-refs with: peeled fully-peeled sorted \n");
    for r in &refs {
        let oid = match &r.target {
            RefTarget::Direct(o) => Some(*o),
            RefTarget::Symbolic(_) => store.resolve_ref(r.name.as_str()).ok().flatten(),
        };
        if let Some(oid) = oid {
            let hex = oid.hex();
            packed_refs_bytes.push_str(core::str::from_utf8(&hex).expect("ascii"));
            packed_refs_bytes.push(' ');
            packed_refs_bytes.push_str(r.name.as_str());
            packed_refs_bytes.push('\n');
            if let Some(peeled) = r.peeled {
                let phex = peeled.hex();
                packed_refs_bytes.push('^');
                packed_refs_bytes.push_str(core::str::from_utf8(&phex).expect("ascii"));
                packed_refs_bytes.push('\n');
            }
        }
    }

    fs::create_dir_all(out_git_dir.join("objects").join("pack"))?;
    fs::create_dir_all(out_git_dir.join("objects").join("info"))?;
    fs::create_dir_all(out_git_dir.join("refs").join("heads"))?;
    fs::create_dir_all(out_git_dir.join("refs").join("tags"))?;

    let pack_sha = Oid(pack_bytes[pack_bytes.len() - 20..].try_into().expect("20B"));
    let pack_hex = pack_sha.hex();
    let hex_str = core::str::from_utf8(&pack_hex).expect("ascii");

    write_file_atomic(
        &out_git_dir.join("objects").join("pack").join(format!("pack-{hex_str}.pack")),
        &pack_bytes,
    )?;
    write_file_atomic(
        &out_git_dir.join("objects").join("pack").join(format!("pack-{hex_str}.idx")),
        &idx_bytes,
    )?;
    write_file_atomic(&out_git_dir.join("HEAD"), head_bytes.as_bytes())?;
    write_file_atomic(&out_git_dir.join("packed-refs"), packed_refs_bytes.as_bytes())?;
    if let Some(cg) = store.graph.as_ref()
        && !cg.bytes().is_empty()
    {
        write_file_atomic(&out_git_dir.join("objects").join("info").join("commit-graph"), cg.bytes())?;
    }
    let config = b"[core]\n\trepositoryformatversion = 0\n\tfilemode = true\n\tbare = true\n";
    write_file_atomic(&out_git_dir.join("config"), config)?;
    Ok(())
}

/// All checkout and diff paths must agree on which tree names can be represented.
pub(crate) fn tree_entry_name(tree: Oid, bytes: &[u8]) -> io::Result<&str> {
    let name = core::str::from_utf8(bytes).map_err(|source| {
        BgitError::NonUtf8TreeEntry { tree, name: bytes.to_vec() }.with_utf8_source(source)
    })?;
    if matches!(name, "" | "." | ".." | ".git" | ".bgit") || name.contains('/') {
        return Err(BgitError::UnsafeTreeEntry { tree, name: name.to_owned() }.into());
    }
    Ok(name)
}

/// Checks out `tree_oid` from `store` into `worktree_dir`.
pub(crate) fn materialize_tree<'a, S: ObjectStore<'a> + ?Sized>(
    store: &S,
    tree_oid: Oid,
    worktree_dir: &Path,
    alloc: Alloc<'a>,
) -> io::Result<u32> {
    let mut stack: Vec<(Oid, PathBuf)> = vec![(tree_oid, worktree_dir.to_path_buf())];
    let mut tree_buf = Scratch::new_in(alloc);
    let mut blob_buf = Scratch::new_in(alloc);
    let mut files_written = 0u32;

    while let Some((oid, dir)) = stack.pop() {
        fs::create_dir_all(&dir)?;
        let kind = with alloc = alloc { store.read_object_into(&oid, &mut tree_buf) }
            .map_err(|e| io::Error::other(format!("{e}")))?;
        if kind != Some(ObjectKind::Tree) {
            return Err(io::Error::new(io::ErrorKind::InvalidData, format!("{oid} is not a tree")));
        }
        let mut iter = TreeIter::new(oid, tree_buf.as_slice());
        while let Some(e) = iter
            .next_entry()
            .map_err(|err| io::Error::new(io::ErrorKind::InvalidData, format!("{err}")))?
        {
            let name = tree_entry_name(oid, e.name)?;
            let target = dir.join(name);
            if e.is_dir() {
                stack.push((e.oid, target));
            } else if (e.mode & 0o170000) == 0o100000 {
                let bkind = with alloc = alloc { store.read_object_into(&e.oid, &mut blob_buf) }
                    .map_err(|err| io::Error::other(format!("{err}")))?;
                if bkind != Some(ObjectKind::Blob) {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("{} not blob", e.oid),
                    ));
                }
                fs::write(&target, blob_buf.as_slice())?;
                #[cfg(unix)]
                if e.mode & 0o111 != 0 {
                    use std::os::unix::fs::PermissionsExt as _;
                    fs::set_permissions(&target, fs::Permissions::from_mode(0o755))?;
                }
                files_written += 1;
            }
        }
    }
    Ok(files_written)
}

/// Ensures `repo_root` has an initialized `.bgit` store: opens `.bgit` if present (O(1) mmap),
/// otherwise automatically infects `.git` in-place across all cores!
pub(crate) fn open_or_infect<'a>(repo_root: &Path, alloc: Alloc<'a>) -> io::Result<BgitDiskStore<'a>> {
    if bgit_dir_for(repo_root).join("VERSION").is_file() {
        return BgitDiskStore::open(repo_root, alloc);
    }
    if locate_git_dir(repo_root).is_ok() {
        let _ = infect_repo_on_disk(repo_root, SlabCompression::AutoZstd, alloc)?;
        return BgitDiskStore::open(repo_root, alloc);
    }
    Err(io::Error::new(
        io::ErrorKind::NotFound,
        format!("no .bgit or .git repository at {}", repo_root.display()),
    ))
}

// ---------------------------------------------------------------------------
// Virtual-First `BGIT0002` Dual-Hash VFS Store (`BGOB` v2 + `BGIX` v2 + `BGWL` v1 + `BGWS` v1)
// ---------------------------------------------------------------------------

/// Resolves the Virtual-First `.bgit` database directory containing `vfs.bgws`, walking upward
/// from `start` if needed (recognizes both standalone `<repo>.bgit/` and co-located `<dir>/.bgit/`).
pub(crate) fn locate_vfs_bgit_dir(start: &Path) -> Option<PathBuf> {
    let mut cur = fs::canonicalize(start).ok().unwrap_or_else(|| start.to_path_buf());
    for _ in 0..64 {
        if cur.join("vfs.bgws").is_file() {
            return Some(cur);
        }
        let nested = cur.join(".bgit");
        if nested.join("vfs.bgws").is_file() {
            return Some(nested);
        }
        if !cur.pop() {
            break;
        }
    }
    None
}

/// Persistent Virtual-First `.bgit` (`BGIT0002`) dual-hash CAS + atomic `BGWS` v1 workspace store.
///
/// - Reads zero-copy from read-only mmap'd `BGOB` v2 slabs + `BGIX` v2 dual-key index and the
///   committed `BGWL` v1 WAL prefix (`..wal_valid_len`).
/// - Appends new objects in O(1) directly to `objects/wal.bgwl` (zero `index.bgix` rewrite per
///   edit), syncs WAL before atomically flipping `vfs.bgws`, and auto-compacts when WAL exceeds
///   16 MiB or 4,096 records.
pub(crate) struct BgitVfsDiskStore<'a> {
    pub(crate) bgit_dir: PathBuf,
    alloc: Alloc<'a>,
    slabs: Vec<(u16, Mapping)>,
    index: Option<(Mapping, VerifiedDualIndex)>,
    wal_buf: Scratch<'a, u8>,
    wal_by_b3: Map<B3Id, WalEntry, BuildKeyHasher, Alloc<'a>>,
    wal_by_sha1: Map<Oid, B3Id, BuildKeyHasher, Alloc<'a>>,
    wal_record_count: u32,
    wal_dirty: bool,
    pub(crate) superblock: WorkspaceSuperblock<'a>,
    refs_store: MemStore<'a>,
    refs_dirty: bool,
    compression: SlabCompression,
}

impl<'a> BgitVfsDiskStore<'a> {
    /// Initializes a brand-new Virtual-First `BGIT0002` VFS database at `target` (either a
    /// standalone `<name>.bgit` directory or `<target>/.bgit`).
    pub(crate) fn init(target: &Path, alloc: Alloc<'a>) -> io::Result<BgitVfsDiskStore<'a>> {
        let bgit_dir = if target
            .file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|n| n == ".bgit" || n.ends_with(".bgit"))
        {
            target.to_path_buf()
        } else {
            target.join(".bgit")
        };
        fs::create_dir_all(bgit_dir.join("objects"))?;
        fs::create_dir_all(bgit_dir.join("workspaces"))?;
        write_file_atomic(&bgit_dir.join("VERSION"), b"BGIT0002\n")?;

        let mut wal_buf = Scratch::new_in(alloc);
        write_wal_header(0, &mut wal_buf);

        let mut refs_store = MemStore::new(alloc);
        refs_store
            .write_head(&RefTarget::Symbolic(Text::from_str_in("refs/heads/main", alloc)))
            .map_err(|e| io::Error::other(format!("{e}")))?;

        let superblock = WorkspaceSuperblock::empty("refs/heads/main", WAL_HEADER_LEN as u64, alloc);
        let mut store = BgitVfsDiskStore {
            bgit_dir,
            alloc,
            slabs: Vec::new(),
            index: None,
            wal_buf,
            wal_by_b3: Map::new(MapOpts {
                hasher: BuildKeyHasher::default(),
                alloc,
                capacity: Some(64),
            }),
            wal_by_sha1: Map::new(MapOpts {
                hasher: BuildKeyHasher::default(),
                alloc,
                capacity: Some(64),
            }),
            wal_record_count: 0,
            wal_dirty: true,
            superblock,
            refs_store,
            refs_dirty: true,
            compression: SlabCompression::AutoZstd,
        };

        // Seed canonical empty B3Tree into WAL so empty roots always resolve.
        let mut empty_tree_bytes = Scratch::new_in(alloc);
        let empty_id = with alloc = alloc { encode_b3_tree(&[], &mut empty_tree_bytes) }
            .map_err(|e| io::Error::other(format!("{e}")))?;
        store
            .write_raw_dual(empty_id, ObjectKind::Tree, &empty_tree_bytes)
            .map_err(|e| io::Error::other(format!("{e}")))?;
        store.sync_and_commit_superblock()?;
        Ok(store)
    }

    /// Opens an existing Virtual-First `BGIT0002` VFS database, verifying `vfs.bgws` CRC-32 and
    /// recovering the exact committed `wal.bgwl[..wal_valid_len]` prefix (ignoring any torn tail!).
    pub(crate) fn open(start: &Path, alloc: Alloc<'a>) -> io::Result<BgitVfsDiskStore<'a>> {
        let bgit_dir = locate_vfs_bgit_dir(start).ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::NotFound,
                format!(
                    "no Virtual-First .bgit VFS database found at {} (run `bgit vfs init` or `bgit vfs import`)",
                    start.display()
                ),
            )
        })?;

        let ws_path = bgit_dir.join("vfs.bgws");
        let ws_bytes = fs::read(&ws_path).map_err(fs_err(FsOp::ReadStateFile, &ws_path))?;
        let superblock = WorkspaceSuperblock::decode(&ws_bytes, alloc).map_err(|e| {
            io::Error::new(io::ErrorKind::InvalidData, format!("vfs.bgws corrupt: {e}"))
        })?;

        let obj_dir = bgit_dir.join("objects");
        let mut slabs: Vec<(u16, Mapping)> = Vec::new();
        if obj_dir.is_dir() {
            let mut slab_files: Vec<(u16, PathBuf)> = Vec::new();
            for entry in fs::read_dir(&obj_dir)? {
                let entry = entry?;
                let name = entry.file_name();
                let name_str = name.to_string_lossy();
                if let Some(stem) = name_str.strip_prefix("slab-").and_then(|s| s.strip_suffix(".bgob"))
                    && let Ok(id) = stem.parse::<u16>()
                {
                    slab_files.push((id, entry.path()));
                }
            }
            slab_files.sort_by_key(|(id, _)| *id);
            for (id, path) in slab_files {
                let mapped = map_readonly(&path)?;
                let _ = SlabV2Reader::parse(mapped.bytes())
                    .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{}: {e}", path.display())))?;
                slabs.push((id, mapped));
            }
        }

        let idx_path = obj_dir.join("index.bgix");
        let index = if idx_path.is_file() {
            let mapped = map_readonly(&idx_path)?;
            let proof = DualIndex::parse_header_fast(mapped.bytes(), 4_000_000)
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("index.bgix: {e}")))?
                .proof();
            Some((mapped, proof))
        } else {
            None
        };

        let wal_path = obj_dir.join("wal.bgwl");
        let raw_wal = fs::read(&wal_path).map_err(fs_err(FsOp::ReadStateFile, &wal_path))?;
        let wal_reader = WalReader::parse(&raw_wal, superblock.wal_valid_len).map_err(|e| {
            io::Error::new(io::ErrorKind::InvalidData, format!("wal.bgwl recovery failed: {e}"))
        })?;
        let mut wal_entries = Scratch::new_in(alloc);
        wal_reader.scan_records(&mut wal_entries).map_err(|e| {
            io::Error::new(io::ErrorKind::InvalidData, format!("wal.bgwl CRC/record error: {e}"))
        })?;

        let wal_buf = Scratch::from_slice_in(wal_reader.committed_bytes(), alloc);
        let mut wal_by_b3 = Map::new(MapOpts {
            hasher: BuildKeyHasher::default(),
            alloc,
            capacity: Some(wal_entries.len().max(16)),
        });
        let mut wal_by_sha1 = Map::new(MapOpts {
            hasher: BuildKeyHasher::default(),
            alloc,
            capacity: Some(wal_entries.len().max(16)),
        });
        let wal_record_count = wal_entries.len() as u32;
        for &e in wal_entries.iter() {
            wal_by_b3.insert(e.id.b3, e);
            wal_by_sha1.insert(e.id.sha1, e.id.b3);
        }

        let mut refs_store = MemStore::new(alloc);
        let rt_path = bgit_dir.join("refs.bgref");
        if rt_path.is_file() {
            let rt_bytes = fs::read(&rt_path)?;
            let mut decoded = decode_reftable(&rt_bytes, 1_000_000, alloc)
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("refs.bgref: {e}")))?;
            if let Some(h) = decoded.head {
                refs_store
                    .write_head(&h)
                    .map_err(|e| io::Error::other(format!("{e}")))?;
            }
            decoded.refs.reverse();
            while let Some(r) = decoded.refs.pop() {
                refs_store
                    .set_ref(r.name.as_str(), r.target)
                    .map_err(|e| io::Error::other(format!("{e}")))?;
            }
        }

        Ok(BgitVfsDiskStore {
            bgit_dir,
            alloc,
            slabs,
            index,
            wal_buf,
            wal_by_b3,
            wal_by_sha1,
            wal_record_count,
            wal_dirty: raw_wal.len() as u64 != superblock.wal_valid_len,
            superblock,
            refs_store,
            refs_dirty: false,
            compression: SlabCompression::AutoZstd,
        })
    }

    #[inline]
    fn verified_dual_index(&self) -> Option<DualIndex<'_>> {
        let (m, proof) = self.index.as_ref()?;
        DualIndex::from_verified(m.bytes(), *proof).ok()
    }

    fn find_v2_slab_bytes(&self, slab_id: u16) -> Option<&[u8]> {
        self.slabs.iter().find(|(id, _)| *id == slab_id).map(|(_, m)| m.bytes())
    }

    /// Strict crash-safe durability protocol:
    /// 1. Write & `sync_all` `objects/wal.bgwl` BEFORE flipping `vfs.bgws`.
    /// 2. Atomically persist `vfs.bgws` (`temp + sync_all + rename`).
    /// 3. Atomically persist `refs.bgref` if refs changed.
    /// 4. Auto-compact WAL into `BGOB` v2 + `BGIX` v2 if WAL exceeds its bounded cap.
    pub(crate) fn sync_and_commit_superblock(&mut self) -> io::Result<()> {
        if self.wal_dirty {
            let wal_path = self.bgit_dir.join("objects").join("wal.bgwl");
            let mut f = fs::OpenOptions::new()
                .create(true)
                .write(true)
                .truncate(true)
                .open(&wal_path)
                .map_err(fs_err(FsOp::WriteStateFile, &wal_path))?;
            f.write_all(self.wal_buf.as_slice())
                .map_err(fs_err(FsOp::WriteStateFile, &wal_path))?;
            f.sync_all().map_err(fs_err(FsOp::SyncTemp, &wal_path))?;
            self.wal_dirty = false;
        }

        self.superblock.generation = self.superblock.generation.saturating_add(1);
        self.superblock.wal_valid_len = self.wal_buf.len() as u64;
        let mut ws_enc = Scratch::new_in(self.alloc);
        self.superblock
            .encode(&mut ws_enc)
            .map_err(|e| io::Error::other(format!("{e}")))?;
        write_file_atomic(&self.bgit_dir.join("vfs.bgws"), ws_enc.as_slice())?;

        if self.refs_dirty {
            let head = self
                .refs_store
                .read_head(self.alloc)
                .map_err(|e| io::Error::other(format!("{e}")))?;
            let mut refs = Scratch::new_in(self.alloc);
            with alloc = self.alloc { self.refs_store.list_refs_into("", &mut refs) }
                .map_err(|e| io::Error::other(format!("{e}")))?;
            let mut rt_out = Scratch::new_in(self.alloc);
            encode_reftable(head.as_ref(), &refs, &mut rt_out)
                .map_err(|e| io::Error::other(format!("{e}")))?;
            write_file_atomic(&self.bgit_dir.join("refs.bgref"), rt_out.as_slice())?;
            self.refs_dirty = false;
        }

        if self.wal_buf.len() as u64 >= WAL_COMPACT_MAX_BYTES
            || self.wal_record_count >= WAL_COMPACT_MAX_RECORDS
        {
            let _ = self.compact()?;
        }
        Ok(())
    }

    /// Compacts committed `objects/wal.bgwl` records into a new immutable `BGOB` v2 slab +
    /// merged `BGIX` v2 dual-key index + fresh empty `wal.bgwl`, updating `vfs.bgws` atomically.
    pub(crate) fn compact(&mut self) -> io::Result<(u32, u32)> {
        if self.wal_record_count == 0 && !self.wal_dirty {
            let total = self.verified_dual_index().map_or(0, |i| i.len());
            return Ok((0, total));
        }
        let next_slab_id = self.slabs.last().map_or(0, |(id, _)| id.saturating_add(1));
        let existing_idx = self.verified_dual_index();
        let wal_reader = WalReader::parse(self.wal_buf.as_slice(), self.wal_buf.len() as u64)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{e}")))?;
        let compacted = compact_wal_to_slab_v2(existing_idx, wal_reader, next_slab_id, self.alloc)
            .map_err(|e| io::Error::other(format!("{e}")))?;

        let obj_dir = self.bgit_dir.join("objects");
        if compacted.objects_compacted > 0 {
            let slab_path = obj_dir.join(format!("slab-{next_slab_id:04}.bgob"));
            write_file_atomic(&slab_path, compacted.slab_bytes.as_slice())?;
            let mapped_slab = map_readonly(&slab_path)?;
            self.slabs.push((next_slab_id, mapped_slab));
        }

        let idx_path = obj_dir.join("index.bgix");
        write_file_atomic(&idx_path, compacted.index_bytes.as_slice())?;
        let mapped_idx = map_readonly(&idx_path)?;
        let proof = DualIndex::parse_header_fast(mapped_idx.bytes(), 4_000_000)
            .map_err(|e| io::Error::other(format!("{e}")))?
            .proof();
        self.index = Some((mapped_idx, proof));

        write_file_atomic(&obj_dir.join("wal.bgwl"), compacted.fresh_wal_bytes.as_slice())?;
        self.wal_buf = compacted.fresh_wal_bytes;
        self.wal_by_b3.clear();
        self.wal_by_sha1.clear();
        self.wal_record_count = 0;
        self.wal_dirty = false;

        self.superblock.wal_valid_len = WAL_HEADER_LEN as u64;
        self.superblock.generation = self.superblock.generation.saturating_add(1);
        let mut ws_enc = Scratch::new_in(self.alloc);
        self.superblock
            .encode(&mut ws_enc)
            .map_err(|e| io::Error::other(format!("{e}")))?;
        write_file_atomic(&self.bgit_dir.join("vfs.bgws"), ws_enc.as_slice())?;

        Ok((compacted.objects_compacted, compacted.total_indexed))
    }

    /// Updates a direct ref (e.g. `refs/heads/main`) and optionally `HEAD` in the VFS reftable.
    pub(crate) fn set_branch_ref(&mut self, full_ref: &str, commit_sha1: Oid, set_head: bool) -> io::Result<()> {
        self.refs_store
            .set_ref(full_ref, RefTarget::Direct(commit_sha1))
            .map_err(|e| io::Error::other(format!("{e}")))?;
        if set_head {
            self.refs_store
                .write_head(&RefTarget::Symbolic(Text::from_str_in(full_ref, self.alloc)))
                .map_err(|e| io::Error::other(format!("{e}")))?;
        }
        self.refs_dirty = true;
        Ok(())
    }

    pub(crate) fn resolve_ref_sha1(&self, name: &str) -> io::Result<Option<Oid>> {
        self.refs_store
            .resolve_ref(name)
            .map_err(|e| io::Error::other(format!("{e}")))
    }

    pub(crate) fn tx_superblock_path(&self) -> PathBuf {
        self.bgit_dir.join("workspaces").join("tx.bgws")
    }

    pub(crate) fn read_tx_superblock(&self) -> io::Result<Option<WorkspaceSuperblock<'a>>> {
        let p = self.tx_superblock_path();
        if !p.is_file() {
            return Ok(None);
        }
        let bytes = fs::read(&p).map_err(fs_err(FsOp::ReadStateFile, &p))?;
        let ws = WorkspaceSuperblock::decode(&bytes, self.alloc).map_err(|e| {
            io::Error::new(io::ErrorKind::InvalidData, format!("tx.bgws corrupt: {e}"))
        })?;
        Ok(Some(ws))
    }

    /// Syncs WAL first and atomically writes `workspaces/tx.bgws` (leaving main `vfs.bgws` untouched!).
    pub(crate) fn save_tx_superblock(&mut self, tx_ws: &mut WorkspaceSuperblock<'a>) -> io::Result<()> {
        if self.wal_dirty {
            let wal_path = self.bgit_dir.join("objects").join("wal.bgwl");
            let mut f = fs::OpenOptions::new()
                .create(true)
                .write(true)
                .truncate(true)
                .open(&wal_path)
                .map_err(fs_err(FsOp::WriteStateFile, &wal_path))?;
            f.write_all(self.wal_buf.as_slice())
                .map_err(fs_err(FsOp::WriteStateFile, &wal_path))?;
            f.sync_all().map_err(fs_err(FsOp::SyncTemp, &wal_path))?;
            self.wal_dirty = false;
        }
        // Keep main superblock's wal_valid_len in sync so WAL objects written by the tx remain durable.
        self.superblock.wal_valid_len = self.wal_buf.len() as u64;
        let mut main_enc = Scratch::new_in(self.alloc);
        self.superblock
            .encode(&mut main_enc)
            .map_err(|e| io::Error::other(format!("{e}")))?;
        write_file_atomic(&self.bgit_dir.join("vfs.bgws"), main_enc.as_slice())?;

        tx_ws.wal_valid_len = self.wal_buf.len() as u64;
        let mut tx_enc = Scratch::new_in(self.alloc);
        tx_ws
            .encode(&mut tx_enc)
            .map_err(|e| io::Error::other(format!("{e}")))?;
        write_file_atomic(&self.tx_superblock_path(), tx_enc.as_slice())?;
        Ok(())
    }

    pub(crate) fn clear_tx_superblock(&self) -> io::Result<()> {
        remove_file_if_present(&self.tx_superblock_path(), FsOp::RemoveFile)
    }

    /// 2-pass streaming Git PACK v2/v3 ingest directly into this dual-hash VFS store.
    pub(crate) fn import_pack_bytes(&mut self, pack: &[u8]) -> io::Result<DualUnpackStats> {
        let local_limits = PackLimits {
            most_objects: 16_000_000,
            most_object: 1 << 30,
            most_total: 64 << 30,
            most_depth: 4096,
            most_cache: 128 << 20,
        };
        unpack_pack_into_dual_store(pack, self, local_limits, self.alloc)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{e}")))
    }

    /// Zero-rehash Git PACK v2 export directly from this dual-hash VFS store.
    pub(crate) fn export_pack_bytes(&self, oids: &[Oid]) -> io::Result<Vec<u8>> {
        let mut out = OwnVec::new_in(self.alloc);
        let _ = export_pack_from_dual_store(self, oids, PackWriteOpts::FAST, self.alloc, &mut out)
            .map_err(|e| io::Error::other(format!("{e}")))?;
        Ok(out.as_slice().to_vec())
    }
}

impl<'a> DualObjectStore<'a> for BgitVfsDiskStore<'a> {
    fn has_b3(&self, id: &B3Id) -> bool {
        self.wal_by_b3.contains_key(id)
            || self.verified_dual_index().is_some_and(|idx| idx.lookup_b3(id).is_some())
    }

    fn has_sha1(&self, oid: &Oid) -> bool {
        self.wal_by_sha1.contains_key(oid)
            || self.verified_dual_index().is_some_and(|idx| idx.lookup_sha1(oid).is_some())
    }

    fn b3_to_sha1(&self, id: &B3Id) -> Option<Oid> {
        if let Some(e) = self.wal_by_b3.get(id) {
            return Some(e.id.sha1);
        }
        self.verified_dual_index()
            .and_then(|idx| idx.lookup_b3(id))
            .map(|r| r.id.sha1)
    }

    fn sha1_to_b3(&self, oid: &Oid) -> Option<B3Id> {
        if let Some(&b3) = self.wal_by_sha1.get(oid) {
            return Some(b3);
        }
        self.verified_dual_index()
            .and_then(|idx| idx.lookup_sha1(oid))
            .map(|r| r.id.b3)
    }

    fn read_b3_cap<'s>(
        &'s self,
        id: &B3Id,
        out: &mut CapVec<u8>,
    ) -> Result<Option<(ObjectKind, SlabPayload<'s>)>, GitError> using alloc: Alloc<'a> {
        if let Some(e) = self.wal_by_b3.get(id) {
            let wal = WalReader::parse(self.wal_buf.as_slice(), self.wal_buf.len() as u64)?;
            let rec = wal.read_at(e.offset, 512 << 20, alloc, out)?;
            return Ok(Some((rec.kind, rec.payload)));
        }
        if let Some(row) = self.verified_dual_index().and_then(|idx| idx.lookup_b3(id)) {
            let Some(slab_bytes) = self.find_v2_slab_bytes(row.slab_id) else {
                return Err(GitError {
                    file: GitFile::Slab,
                    at: row.offset,
                    kind: ErrorKind::Missing,
                });
            };
            let reader = SlabV2Reader::parse(slab_bytes)?;
            let rec = reader.read_at(row.offset, 512 << 20, alloc, out)?;
            return Ok(Some((rec.kind, rec.payload)));
        }
        Ok(None)
    }

    fn blob_len_b3(&self, id: &B3Id) -> Option<u64> {
        if let Some(e) = self.wal_by_b3.get(id) {
            return Some(u64::from(e.raw_len));
        }
        self.verified_dual_index()
            .and_then(|idx| idx.lookup_b3(id))
            .map(|r| u64::from(r.raw_len))
    }

    fn write_raw_dual(
        &mut self,
        id: DualId,
        kind: ObjectKind,
        canonical_body: &[u8],
    ) -> Result<(), GitError> {
        if self.has_b3(&id.b3) {
            return Ok(());
        }
        let rec = append_wal_record(
            id,
            kind,
            canonical_body,
            self.compression,
            &mut self.wal_buf,
        )?;
        let entry = WalEntry {
            id,
            kind,
            offset: rec.offset,
            raw_len: rec.raw_len,
            record_len: rec.padded_len,
        };
        self.wal_by_b3.insert(id.b3, entry);
        self.wal_by_sha1.insert(id.sha1, id.b3);
        self.wal_record_count = self.wal_record_count.saturating_add(1);
        self.wal_dirty = true;
        Ok(())
    }

    fn list_dual_ids(&self, out: &mut CapVec<DualId>) -> Result<(), GitError> using alloc: Alloc<'a> {
        let start = out.len();
        if let Some(idx) = self.verified_dual_index() {
            for i in 0..idx.len() {
                out.push(idx.row(i).id);
            }
        }
        for e in self.wal_by_b3.values() {
            out.push(e.id);
        }
        sort_appended_ids(out, start);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{Oid, delete_ref_in_git, fs, mirror_ref_to_git, tree_entry_name};
    use crate::error::{BgitError, FsOp, bgit_error};

    #[test]
    fn listing_objects_preserves_the_callers_prefix_across_flushes() {
        use super::{BgitDiskStore, Erased, Global, ObjectKind, ObjectStore, Scratch};

        let root = std::env::temp_dir().join(format!("bgit-list-objects-{}", std::process::id()));
        fs::create_dir(&root).unwrap();
        defer { fs::remove_dir_all(&root).unwrap(); }
        let erased = Erased::new(Global);
        let alloc = erased.handle();
        let mut store = BgitDiskStore::init(&root, alloc).unwrap();
        let a = store.write_object(ObjectKind::Blob, b"a").unwrap();
        store.flush().unwrap();
        let b = store.write_object(ObjectKind::Blob, b"b").unwrap();
        let mut ids = Scratch::from_slice_in(&[a, b, b], alloc);
        with alloc = alloc { store.list_oids_into(&mut ids) }.unwrap();
        assert_eq!(ids.as_slice(), &[a, b, b, a.min(b), a.max(b)]);
    }

    #[test]
    fn tree_names_keep_the_tree_and_the_invalid_bytes() {
        let oid = Oid([1; 20]);
        assert_eq!(tree_entry_name(oid, b".gitignore").unwrap(), ".gitignore");
        let err = tree_entry_name(oid, b"a\xff").unwrap_err();
        assert!(matches!(
            bgit_error(&err),
            Some(BgitError::NonUtf8TreeEntry { tree, name })
                if *tree == oid && name.as_slice() == b"a\xff"
        ));
        for invalid in ["", ".", "..", ".git", ".bgit", "a/b"] {
            let err = tree_entry_name(oid, invalid.as_bytes()).unwrap_err();
            assert!(matches!(
                bgit_error(&err),
                Some(BgitError::UnsafeTreeEntry { tree, name })
                    if *tree == oid && name.as_str() == invalid
            ));
        }
    }

    /// Class: a write into `.git` that fails surfaces as a typed error naming the ref file.
    /// Plant: `.git/refs/heads` is a file, so `refs/heads/main` can be neither written nor removed.
    /// Removing the `?`/`map_err` in `mirror_ref_to_git` (back to `let _ =`) makes the first
    /// assertion fail; matching `Err(_)` instead of `NotFound` in `remove_file_if_present` makes
    /// the last one fail.
    #[test]
    fn failed_git_ref_writes_are_typed_errors() {
        let root = std::env::temp_dir().join(format!("bgit-mirror-ref-{}", std::process::id()));
        if root.exists() {
            fs::remove_dir_all(&root).unwrap();
        }
        defer {
            if root.exists() {
                _ = fs::remove_dir_all(&root);
            }
        }
        fs::create_dir_all(root.join(".git/refs")).unwrap();
        fs::write(root.join(".git/refs/heads"), b"planted").unwrap();
        let ref_path = root.join(".git/refs/heads/main");

        let err = mirror_ref_to_git(&root, "refs/heads/main", Oid([7; 20])).unwrap_err();
        match bgit_error(&err) {
            Some(BgitError::Fs { op: FsOp::WriteRef, path, .. }) => assert_eq!(path, &ref_path),
            other => panic!("expected Fs {{ WriteRef }} for {}, got {other:?}", ref_path.display()),
        }

        let err = delete_ref_in_git(&root, "refs/heads/main").unwrap_err();
        match bgit_error(&err) {
            Some(BgitError::Fs { op: FsOp::RemoveRef, path, .. }) => assert_eq!(path, &ref_path),
            other => panic!("expected Fs {{ RemoveRef }} for {}, got {other:?}", ref_path.display()),
        }

        // An absent ref (and absent packed-refs) is the normal case for a delete, not an error.
        delete_ref_in_git(&root, "refs/tags/never-existed").unwrap();
    }
}
