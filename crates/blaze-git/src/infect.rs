//! Sans-IO `infect` and `disinfect` conversion engine between legacy `.git/` repositories and
//! our native `.bgit/` format (`BGOB` + `BGIX` + `BGRF` + `CGPH`).
//!
//! - [`InfectBuilder`] ingests loose `.git/objects/ab/cdef...`, `.git/objects/pack/*.pack`,
//!   `.git/HEAD`, `.git/packed-refs`, and loose `.git/refs/**` from any driver, deduplicates and
//!   verifies every SHA-1 OID, and emits the complete `.bgit` image (`BGOB` slab + `BGIX` binary
//!   fanout index + `BGRF` single-file binary reftable with pre-peeled tags + `CGPH` v1 binary
//!   commit-graph).
//! - [`disinfect_from_store`] exports any [`RepoStore`] back into standard Git files (`pack.pack`,
//!   `pack.idx`, `HEAD`, `packed-refs`) with zero loss.

#![blaze::sans_io]

use blaze_git_fetch::{Oid, PackLimits, store as git_store};
use blaze_own::cap::String;
use blaze_own::{Alloc, Vec as OutputVec};

use crate::{
    ErrorKind, GitError, GitFile,
    guarded::{Scratch, Text, guard},
    pack_write::{MAX_PACK, PackWriteOpts, unpack_pack_into_store, write_pack_from_store_planted, write_pack_index_v2},
    refs::{HeadFile, packed_record, parse_head, parse_loose_ref, valid_ref_name},
    slab::{
        SlabCompression, SlabWriter, build_commit_graph_from_store, encode_reftable,
        encode_slab_index,
    },
    storage::{MemStore, ObjectStore, RefStore, RefTarget, RepoStore},
};

/// Summary metrics emitted by [`InfectBuilder::finish`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct InfectStats {
    pub loose_objects_in: u32,
    pub packfiles_in: u32,
    pub packed_objects_in: u32,
    pub unique_objects_out: u32,
    pub commits_in_graph: u32,
    pub refs_out: u32,
    pub raw_object_bytes: u64,
    pub stored_slab_bytes: u64,
}

/// Complete native `.bgit` repository image emitted by [`InfectBuilder::finish`].
pub struct InfectedImage<'a> {
    pub slab_bytes: Scratch<'a, u8>,
    pub index_bytes: Scratch<'a, u8>,
    pub reftable_bytes: Scratch<'a, u8>,
    pub commit_graph_bytes: Scratch<'a, u8>,
    pub stats: InfectStats,
}

/// Sans-IO builder that turns an existing legacy `.git` repository into a native `.bgit` image.
pub struct InfectBuilder<'a> {
    alloc: Alloc<'a>,
    store: MemStore<'a>,
    limits: PackLimits,
    stats: InfectStats,
}

impl<'a> InfectBuilder<'a> {
    pub fn new(limits: PackLimits, alloc: Alloc<'a>) -> InfectBuilder<'a> {
        InfectBuilder { alloc, store: MemStore::new(alloc), limits, stats: InfectStats::default() }
    }

    /// Ingests one loose `.git/objects/<aa>/<bb...>` file, verifying its zlib stream and SHA-1 OID.
    pub fn feed_loose_object(&mut self, oid: Oid, compressed_bytes: &[u8]) -> Result<(), GitError> {
        let mut whole = OutputVec::new_in(self.alloc);
        let most = self.limits.most_object.min(MAX_PACK.most_object);
        let (kind, body_start) =
            git_store::loose(compressed_bytes, &oid, most, self.alloc, &mut whole)
                .map_err(|(at, why)| GitError {
                    file: GitFile::LooseObject(oid),
                    at,
                    kind: ErrorKind::ObjectStore(why),
                })?;
        let body = whole.as_slice().get(body_start..).ok_or(GitError {
            file: GitFile::LooseObject(oid), at: body_start as u64, kind: ErrorKind::Malformed,
        })?;
        self.store.write_object(kind, body)?;
        self.stats.loose_objects_in = self.stats.loose_objects_in.saturating_add(1);
        Ok(())
    }

    /// Ingests an entire `.git/objects/pack/*.pack` file (including OFS/REF deltas), verifying
    /// pack checksum and every unpacked object's SHA-1.
    pub fn feed_packfile(&mut self, pack_bytes: &[u8]) -> Result<u32, GitError> {
        let unpack = unpack_pack_into_store(pack_bytes, &mut self.store, self.limits, self.alloc)?;
        self.stats.packfiles_in = self.stats.packfiles_in.saturating_add(1);
        self.stats.packed_objects_in = self.stats.packed_objects_in.saturating_add(unpack.objects_unpacked);
        Ok(unpack.objects_unpacked)
    }

    /// Ingests `.git/HEAD` bytes.
    pub fn feed_head(&mut self, head_bytes: &[u8]) -> Result<(), GitError> {
        match parse_head(head_bytes)? {
            HeadFile::Symbolic(sym) => {
                self.store.write_head(&RefTarget::Symbolic(Text::from_str_in(sym, self.alloc)))
            }
            HeadFile::Detached(oid) => self.store.write_head(&RefTarget::Direct(oid)),
        }
    }

    /// Ingests `.git/packed-refs` bytes (should be fed BEFORE loose refs so loose refs override
    /// stale entries in `packed-refs`, matching Git's exact ref precedence!).
    pub fn feed_packed_refs(&mut self, packed_refs: &[u8]) -> Result<(), GitError> {
        // Validate the whole file before changing the staged store. The store peels
        // tags from their objects, so a cached peeled OID is only framing here.
        let malformed = |at| GitError { file: GitFile::PackedRefs, at, kind: ErrorKind::Malformed };
        let mut records = Scratch::new_in(self.alloc);
        let most = usize::try_from(crate::Limits::SHIPPED.most_index_entries).unwrap_or(usize::MAX);
        let mut can_peel = false;
        let mut offset = 0usize;
        for raw in packed_refs.split(|&b| b == b'\n') {
            let line = raw.strip_suffix(b"\r").unwrap_or(raw);
            let at = offset as u64;
            offset += raw.len() + 1;
            if line.is_empty() || line.starts_with(b"#") {
                can_peel = false;
            } else if let Some(peeled) = line.strip_prefix(b"^") {
                if !can_peel || peeled.len() != 40 || Oid::parse_hex(peeled).is_none() {
                    return Err(malformed(at));
                }
                can_peel = false;
            } else {
                let (oid, name) = packed_record(line).ok_or_else(|| malformed(at))?;
                if records.len() >= most {
                    return Err(GitError { file: GitFile::PackedRefs, at, kind: ErrorKind::BudgetExceeded });
                }
                records.push_in((name, oid, at));
                can_peel = true;
            }
        }
        records.sort_unstable_by(|a, b| a.0.cmp(b.0));
        for (previous, current) in records.iter().zip(records.iter().skip(1)) {
            if previous.0 == current.0 {
                return Err(malformed(current.2));
            }
        }
        for &(name, oid, _) in records.iter() {
            self.store.set_ref(name, RefTarget::Direct(oid))?;
        }
        Ok(())
    }

    /// Ingests one loose ref file (e.g. `refs/heads/main`), overriding any earlier `packed-refs`
    /// entry of the same name.
    pub fn feed_loose_ref(&mut self, ref_name: &str, bytes: &[u8]) -> Result<(), GitError> {
        if !valid_ref_name(ref_name.as_bytes()) {
            return Err(GitError { file: GitFile::Ref, at: 0, kind: ErrorKind::Malformed });
        }
        let target = match parse_loose_ref(bytes)? {
            HeadFile::Symbolic(sym) => RefTarget::Symbolic(Text::from_str_in(sym, self.alloc)),
            HeadFile::Detached(oid) => RefTarget::Direct(oid),
        };
        self.store.set_ref(ref_name, target)
    }

    /// Directly accesses the staged store (e.g. for verifying imported state before writing).
    pub fn store(&self) -> &MemStore<'a> {
        &self.store
    }

    /// Compiles all ingested objects and refs into the native `.bgit` image (`BGOB` + `BGIX` +
    /// `BGRF` + `CGPH`).
    pub fn finish(self, compression: SlabCompression) -> Result<InfectedImage<'a>, GitError> {
        let mut img = build_bgit_image_from_store(&self.store, compression, self.alloc)?;
        img.stats.loose_objects_in = self.stats.loose_objects_in;
        img.stats.packfiles_in = self.stats.packfiles_in;
        img.stats.packed_objects_in = self.stats.packed_objects_in;
        Ok(img)
    }
}

/// Builds a complete native `.bgit` image (`BGOB` + `BGIX` + `BGRF` + `CGPH`) directly from any
/// [`RepoStore`].
pub fn build_bgit_image_from_store<'a, S: RepoStore<'a> + ?Sized>(
    store: &S,
    compression: SlabCompression,
    alloc: Alloc<'a>,
) -> Result<InfectedImage<'a>, GitError> {
    with alloc = alloc {
        build_bgit_image(store, compression)
    }
}

fn build_bgit_image<'a, S: RepoStore<'a> + ?Sized>(
    store: &S,
    compression: SlabCompression,
) -> Result<InfectedImage<'a>, GitError> using alloc: Alloc<'a> {
    let mut oids = Scratch::new();
    store.list_oids_into(&mut oids)?;
    oids.sort_unstable();

    let mut slab = SlabWriter::new(0, compression, alloc);
    let mut obj_buf = Scratch::new();
    for oid in oids.iter() {
        let kind = store.read_object_into(oid, &mut obj_buf)?.ok_or(GitError {
            file: GitFile::Infect,
            at: 0,
            kind: ErrorKind::ObjectMissing(*oid),
        })?;
        slab.append_with_oid(*oid, kind, obj_buf.as_slice())?;
    }

    let raw_object_bytes = slab.raw_bytes_total();
    let stored_slab_bytes = slab.stored_bytes_total();
    let (slab_bytes, entries) = slab.into_parts();

    let mut index_bytes = Scratch::new();
    let unique_objects_out = encode_slab_index(&entries, &mut index_bytes)?;

    let head = store.read_head(alloc)?;
    let mut refs = Scratch::new();
    store.list_refs_into("", &mut refs)?;
    let refs_out = u32::try_from(refs.len()).map_err(|_| GitError {
        file: GitFile::RefTable, at: 0, kind: ErrorKind::BudgetExceeded,
    })?;
    let mut reftable_bytes = Scratch::new();
    encode_reftable(head.as_ref(), refs.as_slice(), &mut reftable_bytes)?;

    let mut commit_graph_bytes = Scratch::new();
    let commits_in_graph = build_commit_graph_from_store(store, &mut commit_graph_bytes)?;

    Ok(InfectedImage {
        slab_bytes,
        index_bytes,
        reftable_bytes,
        commit_graph_bytes,
        stats: InfectStats {
            loose_objects_in: 0,
            packfiles_in: 0,
            packed_objects_in: 0,
            unique_objects_out,
            commits_in_graph,
            refs_out,
            raw_object_bytes,
            stored_slab_bytes,
        },
    })
}

/// Standard `.git/` files emitted by [`disinfect_from_store`].
pub struct DisinfectedGit<'a> {
    pub pack_bytes: Scratch<'a, u8>,
    pub idx_bytes: Scratch<'a, u8>,
    pub head_bytes: Text<'a>,
    pub packed_refs_bytes: Text<'a>,
    pub commit_graph_bytes: Scratch<'a, u8>,
}

/// Exports any [`RepoStore`] (such as `.bgit`) cleanly back into standard `.git` files (`PACK` v2,
/// `.idx` v2, `HEAD`, `packed-refs`, and `commit-graph`).
pub fn disinfect_from_store<'a, S: RepoStore<'a> + ?Sized>(
    store: &S,
    pack_opts: PackWriteOpts,
    alloc: Alloc<'a>,
) -> Result<DisinfectedGit<'a>, GitError> {
    with alloc = alloc {
        export_git_files(store, pack_opts)
    }
}

fn export_git_files<'a, S: RepoStore<'a> + ?Sized>(
    store: &S,
    pack_opts: PackWriteOpts,
) -> Result<DisinfectedGit<'a>, GitError> using alloc: Alloc<'a> {
    let mut oids = Scratch::new();
    store.list_oids_into(&mut oids)?;
    oids.sort_unstable();

    let mut pack_bytes = OutputVec::new_in(alloc);
    let written = write_pack_from_store_planted(
        store, oids.as_slice(), pack_opts, alloc, &mut pack_bytes, blaze_own::planted::NoPlant,
    )?;
    let mut idx_bytes = Scratch::new();
    write_pack_index_v2(&pack_bytes, &written, &mut idx_bytes)?;

    let mut head = guard(String::new(), alloc);
    match store.read_head(alloc)? {
        Some(RefTarget::Symbolic(sym)) => {
            if !valid_ref_name(sym.as_bytes()) {
                return Err(GitError { file: GitFile::Head, at: 0, kind: ErrorKind::Malformed });
            }
            head.0.push_str("ref: ");
            head.0.push_str(sym.as_str());
            head.0.push('\n');
        }
        Some(RefTarget::Direct(oid)) => {
            head.0.push_str(crate::ShortOid::from_oid(oid, 40).as_str());
            head.0.push('\n');
        }
        None => {
            head.0.push_str("ref: refs/heads/main\n");
        }
    }

    let mut refs = Scratch::new();
    store.list_refs_into("", &mut refs)?;
    let mut packed = guard(String::new(), alloc);
    packed.0.push_str("# pack-refs with: peeled fully-peeled sorted \n");
    for r in refs.iter() {
        if !valid_ref_name(r.name.as_bytes()) {
            return Err(GitError { file: GitFile::PackedRefs, at: 0, kind: ErrorKind::Malformed });
        }
        let oid = match &r.target {
            RefTarget::Direct(o) => Some(*o),
            RefTarget::Symbolic(sym) => {
                if !valid_ref_name(sym.as_bytes()) {
                    return Err(GitError { file: GitFile::Ref, at: 0, kind: ErrorKind::Malformed });
                }
                store.resolve_ref(r.name.as_str())?
            }
        };
        if let Some(oid) = oid {
            packed.0.push_str(crate::ShortOid::from_oid(oid, 40).as_str());
            packed.0.push(' ');
            packed.0.push_str(r.name.as_str());
            packed.0.push('\n');
            if let Some(peeled) = r.peeled {
                packed.0.push('^');
                packed.0.push_str(crate::ShortOid::from_oid(peeled, 40).as_str());
                packed.0.push('\n');
            }
        } else {
            return Err(GitError { file: GitFile::Ref, at: 0, kind: ErrorKind::Missing });
        }
    }

    let mut commit_graph_bytes = Scratch::new();
    build_commit_graph_from_store(store, &mut commit_graph_bytes)?;

    Ok(DisinfectedGit {
        pack_bytes: Scratch::from_slice_in(&pack_bytes, alloc),
        idx_bytes,
        head_bytes: Text::from_guard(head),
        packed_refs_bytes: Text::from_guard(packed),
        commit_graph_bytes,
    })
}
