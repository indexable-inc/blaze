//! Pluggable sans-IO Git storage traits ([`ObjectStore`], [`RefStore`], [`RepoStore`]), canonical
//! Git object encoders/parsers, and an allocator-explicit in-memory [`MemStore`].
//!
//! Every engine component (3-way ORT merge, PACK v2 writer/reader, wire protocol v2/v1 server &
//! client, `infect`/`disinfect`) talks ONLY to [`ObjectStore`] and [`RefStore`], so the engine can
//! run over `.bgit` mmap slabs, legacy `.git`, in-memory `MemStore`, `Sim`, or any custom backend.

#![blaze::sans_io]

use core::{
    borrow::Borrow,
    cmp::Ordering,
    hash::{Hash, Hasher},
};

use blaze_git_fetch::{Kind as ObjectKind, Oid, oid_of};
use blaze_hash::{BuildKeyHasher, cap::Map};
use blaze_memchr::memchr;
use blaze_own::{
    AString, AVec, Alloc, String, Vec,
    cap::{String as CapString, Vec as CapVec},
};

use crate::{
    ErrorKind, GitError, GitFile,
    guarded::{Guarded, Scratch, guard},
    refs::ref_name_safe,
};

/// The 20-byte all-zero OID used in Git wire protocols to represent absence (create / delete).
pub const ZERO_OID: Oid = Oid([0u8; 20]);

pub(crate) fn kind_to_u8(kind: ObjectKind) -> u8 {
    match kind {
        ObjectKind::Commit => 1,
        ObjectKind::Tree => 2,
        ObjectKind::Blob => 3,
        ObjectKind::Tag => 4,
    }
}

pub(crate) fn kind_from_u8(v: u8) -> Option<ObjectKind> {
    match v {
        1 => Some(ObjectKind::Commit),
        2 => Some(ObjectKind::Tree),
        3 => Some(ObjectKind::Blob),
        4 => Some(ObjectKind::Tag),
        _ => None,
    }
}

#[inline]
pub(crate) const fn u16_le(b: &[u8], at: usize) -> u16 {
    u16::from_le_bytes([b[at], b[at + 1]])
}

#[inline]
pub(crate) const fn u32_le(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes([b[at], b[at + 1], b[at + 2], b[at + 3]])
}

#[inline]
pub(crate) const fn u64_le(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes([
        b[at],
        b[at + 1],
        b[at + 2],
        b[at + 3],
        b[at + 4],
        b[at + 5],
        b[at + 6],
        b[at + 7],
    ])
}

/// Target of a Git reference (`HEAD` or `refs/...`).
#[derive(PartialEq, Eq, Debug)]
pub enum RefTarget<'a> {
    Direct(Oid),
    Symbolic(AString<'a>),
}

impl<'a> RefTarget<'a> {
    pub fn clone_in<'b>(&self, alloc: Alloc<'b>) -> RefTarget<'b> {
        match self {
            RefTarget::Direct(oid) => RefTarget::Direct(*oid),
            RefTarget::Symbolic(s) => RefTarget::Symbolic(String::from_str_in(s.as_str(), alloc)),
        }
    }
}

/// One advertised or listed reference entry.
#[derive(PartialEq, Eq, Debug)]
pub struct RefEntry<'a> {
    pub name: AString<'a>,
    pub target: RefTarget<'a>,
    /// For annotated tags (or symbolic refs pointing to them), the peeled non-tag target OID.
    pub peeled: Option<Oid>,
}

/// A compare-and-swap reference update request.
#[derive(PartialEq, Eq, Debug)]
pub struct RefUpdate<'a> {
    pub name: AString<'a>,
    /// Expected current OID:
    /// - `None`: unconditional update (force / local reset)
    /// - `Some(ZERO_OID)`: ref must not exist yet (create)
    /// - `Some(oid)`: ref must currently resolve to `oid`
    pub old: Option<Oid>,
    /// Desired new OID (`ZERO_OID` deletes the ref).
    pub new: Oid,
}

/// Result of one [`RefUpdate`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RefUpdateStatus {
    Ok,
    CasMismatch { expected: Oid, actual: Option<Oid> },
    InvalidName,
    RejectedAtomic,
}

/// Pluggable sans-IO Git object store (commits, trees, blobs, tags keyed by SHA-1 [`Oid`]).
pub trait ObjectStore<'a> {
    /// Returns whether `oid` exists in this store.
    fn has_object(&self, oid: &Oid) -> bool;

    /// Reads object `oid` into `out` (cleared first). Returns `Ok(None)` if absent.
    fn read_object(&self, oid: &Oid, out: &mut AVec<'a, u8>) -> Result<Option<ObjectKind>, GitError>;

    /// Reads an object into a capability-threaded buffer, adapting legacy stores at the boundary.
    fn read_object_into(&self, oid: &Oid, out: &mut CapVec<u8>) -> Result<Option<ObjectKind>, GitError>
        using alloc: Alloc<'a>
    {
        let mut bytes = Vec::new_in(alloc);
        out.clear();
        let kind = self.read_object(oid, &mut bytes)?;
        out.extend_from_slice(&bytes);
        Ok(kind)
    }

    /// Returns the raw (uncompressed) byte length of `oid` without necessarily reading or
    /// decompressing its payload. Stores like `.bgit` `BGIX` answer in O(log N) with zero
    /// decompression. The default derives the size from [`Self::read_object`].
    fn object_size(&self, oid: &Oid, alloc: Alloc<'a>) -> Result<Option<u64>, GitError> {
        let mut bytes = Vec::new_in(alloc);
        Ok(self.read_object(oid, &mut bytes)?.map(|_| bytes.len() as u64))
    }

    /// Stores `(kind, body)` and returns its exact SHA-1 [`Oid`]. Idempotent if already present.
    fn write_object(&mut self, kind: ObjectKind, body: &[u8]) -> Result<Oid, GitError>;

    /// Appends all object OIDs currently stored into `out`.
    fn list_oids(&self, out: &mut AVec<'a, Oid>) -> Result<(), GitError>;

    fn list_oids_into(&self, out: &mut CapVec<Oid>) -> Result<(), GitError> using alloc: Alloc<'a> {
        let mut oids = Vec::new_in(alloc);
        self.list_oids(&mut oids)?;
        out.extend_from_slice(&oids);
        Ok(())
    }
}

/// Pluggable sans-IO Git reference store (`HEAD` + `refs/*` with atomic CAS transactions).
pub trait RefStore<'a> {
    fn read_head(&self, alloc: Alloc<'a>) -> Result<Option<RefTarget<'a>>, GitError>;
    fn write_head(&mut self, target: &RefTarget<'_>) -> Result<(), GitError>;
    fn read_ref(&self, name: &str, alloc: Alloc<'a>) -> Result<Option<RefTarget<'a>>, GitError>;
    fn resolve_ref(&self, name: &str) -> Result<Option<Oid>, GitError>;
    fn list_refs(
        &self,
        prefix: &str,
        alloc: Alloc<'a>,
        out: &mut AVec<'a, RefEntry<'a>>,
    ) -> Result<(), GitError>;
    fn list_refs_into(&self, prefix: &str, out: &mut CapVec<RefEntry<'a>>) -> Result<(), GitError>
        using alloc: Alloc<'a>
    {
        let mut refs = Vec::new_in(alloc);
        out.clear();
        self.list_refs(prefix, alloc, &mut refs)?;
        for entry in refs {
            out.push(entry);
        }
        Ok(())
    }
    fn apply_ref_updates(
        &mut self,
        updates: &[RefUpdate<'_>],
        atomic: bool,
        alloc: Alloc<'a>,
    ) -> Result<AVec<'a, RefUpdateStatus>, GitError>;
}

/// A full repository store combining objects and refs.
pub trait RepoStore<'a>: ObjectStore<'a> + RefStore<'a> {}
impl<'a, T: ObjectStore<'a> + RefStore<'a>> RepoStore<'a> for T {}

/// Compare two names in Git's canonical tree ordering (directories sort as if suffixed by `'/'`).
#[inline]
pub fn git_tree_name_cmp(a: &[u8], a_is_dir: bool, b: &[u8], b_is_dir: bool) -> Ordering {
    let n = a.len().min(b.len());
    match a[..n].cmp(&b[..n]) {
        Ordering::Equal => {
            let ca = a.get(n).copied().or_else(|| a_is_dir.then_some(b'/'));
            let cb = b.get(n).copied().or_else(|| b_is_dir.then_some(b'/'));
            ca.cmp(&cb)
        }
        ord => ord,
    }
}

/// One borrowed entry for encoding a Git tree object.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TreeBuildEntry<'b> {
    pub mode: u32,
    pub name: &'b [u8],
    pub oid: Oid,
}

/// Encodes `entries` in Git's canonical tree order (`<octal-mode> <name>\0<20-byte-oid>`) into
/// `out` (cleared first). Sorts a temporary index slice in `alloc` so the caller need not pre-sort.
pub fn encode_tree<'a>(
    entries: &[TreeBuildEntry<'_>],
    alloc: Alloc<'a>,
    out: &mut AVec<'a, u8>,
) -> Result<(), GitError> {
    out.clear();
    with alloc = alloc {
        write_tree(entries, |bytes| out.extend_from_slice(bytes));
    }
    Ok(())
}

pub fn encode_tree_into(entries: &[TreeBuildEntry<'_>], out: &mut CapVec<u8>) -> Result<(), GitError>
    using alloc: Alloc<'_>
{
    out.clear();
    write_tree(entries, |bytes| {
        with alloc = alloc {
            out.extend_from_slice(bytes);
        }
    });
    Ok(())
}

fn write_tree(entries: &[TreeBuildEntry<'_>], mut write: impl FnMut(&[u8])) using alloc: Alloc<'_> {
    let mut order = Scratch::with_capacity(entries.len());
    for i in 0..entries.len() {
        order.push(i);
    }
    order.sort_unstable_by(|&a, &b| {
        let ea = entries[a];
        let eb = entries[b];
        git_tree_name_cmp(ea.name, ea.mode == 0o040000, eb.name, eb.mode == 0o040000)
            .then_with(|| a.cmp(&b))
    });
    for &idx in order.iter() {
        let e = entries[idx];
        // Git omits leading zeros on tree entry modes (`40000`, `100644`, `100755`, `120000`, `160000`).
        let mut octal = [0u8; 11];
        let mut pos = octal.len();
        let mut m = e.mode;
        if m == 0 {
            pos -= 1;
            octal[pos] = b'0';
        } else {
            while m != 0 {
                pos -= 1;
                octal[pos] = b'0' + (m & 7) as u8;
                m >>= 3;
            }
        }
        write(&octal[pos..]);
        write(b" ");
        write(e.name);
        write(b"\0");
        write(&e.oid.0);
    }
}

/// Author or committer identity line (`Name <email> <timestamp> <tz>`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Signature<'b> {
    pub name: &'b str,
    pub email: &'b str,
    pub timestamp: i64,
    /// Timezone string such as `"+0000"` or `"-0800"`.
    pub tz: &'b str,
}

/// Encodes a canonical Git commit object body into `out` (cleared first).
pub fn encode_commit<'a>(
    tree: Oid,
    parents: &[Oid],
    author: Signature<'_>,
    committer: Signature<'_>,
    message: &str,
    out: &mut AVec<'a, u8>,
) {
    out.clear();
    write_commit(tree, parents, author, committer, message, |bytes| out.extend_from_slice(bytes));
}

pub fn encode_commit_into(
    tree: Oid,
    parents: &[Oid],
    author: Signature<'_>,
    committer: Signature<'_>,
    message: &str,
    out: &mut CapVec<u8>,
) using alloc: Alloc<'_> {
    out.clear();
    write_commit(tree, parents, author, committer, message, |bytes| {
        with alloc = alloc {
            out.extend_from_slice(bytes);
        }
    });
}

fn write_commit(
    tree: Oid,
    parents: &[Oid],
    author: Signature<'_>,
    committer: Signature<'_>,
    message: &str,
    mut write: impl FnMut(&[u8]),
) {
    write(b"tree ");
    write(&tree.hex());
    write(b"\n");
    for p in parents {
        write(b"parent ");
        write(&p.hex());
        write(b"\n");
    }
    write_sig_line(b"author ", author, &mut write);
    write_sig_line(b"committer ", committer, &mut write);
    write(b"\n");
    write(message.as_bytes());
}

fn write_sig_line(prefix: &[u8], sig: Signature<'_>, write: &mut impl FnMut(&[u8])) {
    write(prefix);
    write(sig.name.as_bytes());
    write(b" <");
    write(sig.email.as_bytes());
    write(b"> ");
    write_i64_decimal(sig.timestamp, write);
    write(b" ");
    write(sig.tz.as_bytes());
    write(b"\n");
}

fn write_i64_decimal(val: i64, write: &mut impl FnMut(&[u8])) {
    let mut digits = [0u8; 20];
    let mut at = digits.len();
    let mut mag = val.unsigned_abs();
    if val < 0 {
        write(b"-");
    }
    loop {
        at -= 1;
        digits[at] = b'0' + (mag % 10) as u8;
        mag /= 10;
        if mag == 0 {
            break;
        }
    }
    write(&digits[at..]);
}

/// Parsed fields of a Git annotated tag object.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TagObject<'b> {
    pub object: Oid,
    pub target_kind: ObjectKind,
    pub name: &'b [u8],
}

/// Parses an annotated Git tag object header (`object <hex>\ntype <kind>\ntag <name>\n`).
pub fn parse_tag(oid: Oid, body: &[u8]) -> Result<TagObject<'_>, GitError> {
    let bad = |at: usize| GitError { file: GitFile::TagObject(oid), at: at as u64, kind: ErrorKind::Malformed };
    let mut pos = 0usize;
    let mut object = None;
    let mut target_kind = None;
    let mut name: Option<&[u8]> = None;
    while pos < body.len() {
        let nl = memchr(b'\n', &body[pos..]).map_or(body.len(), |i| pos + i);
        let line = &body[pos..nl];
        if line.is_empty() {
            break;
        }
        if let Some(rest) = line.strip_prefix(b"object ") {
            object = Some(Oid::parse_hex(rest).ok_or_else(|| bad(pos))?);
        } else if let Some(rest) = line.strip_prefix(b"type ") {
            target_kind = Some(match rest {
                b"commit" => ObjectKind::Commit,
                b"tree" => ObjectKind::Tree,
                b"blob" => ObjectKind::Blob,
                b"tag" => ObjectKind::Tag,
                _ => return Err(bad(pos)),
            });
        } else if let Some(rest) = line.strip_prefix(b"tag ") {
            name = Some(rest);
        }
        pos = nl + 1;
    }
    Ok(TagObject {
        object: object.ok_or_else(|| bad(0))?,
        target_kind: target_kind.ok_or_else(|| bad(0))?,
        name: name.ok_or_else(|| bad(0))?,
    })
}

/// Peels an OID through up to `max_depth` annotated tags to its underlying non-tag object OID.
/// Returns `Ok(None)` if `oid` is not an annotated tag.
pub fn peel_tag<'a, S: ObjectStore<'a> + ?Sized>(
    store: &S,
    oid: Oid,
    max_depth: u8,
    alloc: Alloc<'a>,
) -> Result<Option<Oid>, GitError> {
    with alloc = alloc {
        let mut buf = Scratch::new();
        let mut cur = oid;
        let mut peeled = false;
        for _ in 0..max_depth {
            let Some(kind) = store.read_object_into(&cur, &mut buf)? else {
                return Ok(if peeled { Some(cur) } else { None });
            };
            if kind != ObjectKind::Tag {
                return Ok(if peeled { Some(cur) } else { None });
            }
            let tag = parse_tag(cur, &buf)?;
            cur = tag.object;
            peeled = true;
        }
        Err(GitError { file: GitFile::TagObject(cur), at: 0, kind: ErrorKind::RefCycle })
    }
}

struct StoredObject<'a> {
    kind: ObjectKind,
    body: Guarded<'a, CapVec<u8>>,
}

struct RefName<'a>(Guarded<'a, CapString>);

impl<'a> RefName<'a> {
    fn new(name: &str) -> Self using alloc: Alloc<'a> {
        Self(guard(CapString::from_str(name), alloc))
    }

    fn as_str(&self) -> &str {
        self.0.0.as_str()
    }
}

impl Borrow<str> for RefName<'_> {
    fn borrow(&self) -> &str {
        self.as_str()
    }
}

impl PartialEq for RefName<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.as_str() == other.as_str()
    }
}

impl Eq for RefName<'_> {}

impl Hash for RefName<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_str().hash(state);
    }
}

enum StoredRef<'a> {
    Direct(Oid),
    Symbolic(RefName<'a>),
}

impl<'a> StoredRef<'a> {
    fn new(target: &RefTarget<'_>) -> Self using alloc: Alloc<'a> {
        match target {
            RefTarget::Direct(oid) => Self::Direct(*oid),
            RefTarget::Symbolic(name) => Self::Symbolic(RefName::new(name.as_str())),
        }
    }

    fn clone_out<'b>(&self, alloc: Alloc<'b>) -> RefTarget<'b> {
        match self {
            Self::Direct(oid) => RefTarget::Direct(*oid),
            Self::Symbolic(name) => RefTarget::Symbolic(String::from_str_in(name.as_str(), alloc)),
        }
    }
}

/// Pure sans-IO in-memory [`RepoStore`] in the caller's [`Alloc`].
///
/// Ideal for deterministic simulations, tests, ephemeral server/client mirrors, and staging
/// conversions before flushing to disk.
pub struct MemStore<'a> {
    objects: Guarded<'a, Map<Oid, StoredObject<'a>, BuildKeyHasher>>,
    head: Option<StoredRef<'a>>,
    refs: Guarded<'a, Map<RefName<'a>, StoredRef<'a>>>,
}

impl<'a> MemStore<'a> {
    pub fn new(alloc: Alloc<'a>) -> MemStore<'a> {
        MemStore {
            objects: guard(Map::with_hasher(BuildKeyHasher::default()), alloc),
            head: None,
            refs: guard(Map::new(), alloc),
        }
    }

    pub fn object_count(&self) -> usize {
        self.objects.0.len()
    }

    pub fn ref_count(&self) -> usize {
        self.refs.0.len()
    }

    /// Sets a ref directly (symbolic or direct).
    pub fn set_ref(&mut self, name: &str, target: RefTarget<'a>) -> Result<(), GitError> {
        if !ref_name_safe(name) {
            return Err(GitError { file: GitFile::Ref, at: 0, kind: ErrorKind::Malformed });
        }
        with alloc = self.refs.1 {
            self.refs.0.insert(RefName::new(name), StoredRef::new(&target));
        }
        Ok(())
    }

    /// Resolves a ref name (including `"HEAD"`) following up to 16 symbolic hops.
    fn resolve_internal(&self, start: &str) -> Result<Option<Oid>, GitError> {
        let mut current = start;
        for _ in 0..16 {
            let target = if current == "HEAD" {
                self.head.as_ref()
            } else {
                self.refs.0.get(current)
            };
            match target {
                None => return Ok(None),
                Some(StoredRef::Direct(oid)) => return Ok(Some(*oid)),
                Some(StoredRef::Symbolic(next)) => current = next.as_str(),
            }
        }
        Err(GitError { file: GitFile::Ref, at: 0, kind: ErrorKind::RefCycle })
    }

    fn visit_refs(
        &self,
        prefix: &str,
        alloc: Alloc<'a>,
        mut visit: impl FnMut(RefEntry<'a>),
    ) -> Result<(), GitError> {
        for (name, target) in self.refs.0.iter() {
            let name = name.as_str();
            if !name.starts_with(prefix) {
                continue;
            }
            let oid = match target {
                StoredRef::Direct(oid) => Some(*oid),
                StoredRef::Symbolic(_) => self.resolve_internal(name)?,
            };
            let peeled = if let Some(oid) = oid {
                peel_tag(self, oid, 8, alloc)?
            } else {
                None
            };
            visit(RefEntry {
                name: String::from_str_in(name, alloc),
                target: target.clone_out(alloc),
                peeled,
            });
        }
        Ok(())
    }
}

impl<'a> ObjectStore<'a> for MemStore<'a> {
    fn has_object(&self, oid: &Oid) -> bool {
        self.objects.0.contains_key(oid)
    }

    fn read_object(&self, oid: &Oid, out: &mut AVec<'a, u8>) -> Result<Option<ObjectKind>, GitError> {
        out.clear();
        let Some(obj) = self.objects.0.get(oid) else {
            return Ok(None);
        };
        out.extend_from_slice(&obj.body.0);
        Ok(Some(obj.kind))
    }

    fn read_object_into(&self, oid: &Oid, out: &mut CapVec<u8>) -> Result<Option<ObjectKind>, GitError>
        using alloc: Alloc<'a>
    {
        out.clear();
        let Some(obj) = self.objects.0.get(oid) else {
            return Ok(None);
        };
        out.extend_from_slice(&obj.body.0);
        Ok(Some(obj.kind))
    }

    fn object_size(&self, oid: &Oid, _alloc: Alloc<'a>) -> Result<Option<u64>, GitError> {
        Ok(self.objects.0.get(oid).map(|object| object.body.0.len() as u64))
    }

    fn write_object(&mut self, kind: ObjectKind, body: &[u8]) -> Result<Oid, GitError> {
        let oid = oid_of(kind, body);
        if self.objects.0.contains_key(&oid) {
            return Ok(oid);
        }
        with alloc = self.objects.1 {
            let body = guard(CapVec::from_slice(body), alloc);
            self.objects.0.insert(oid, StoredObject { kind, body });
        }
        Ok(oid)
    }

    fn list_oids(&self, out: &mut AVec<'a, Oid>) -> Result<(), GitError> {
        for oid in self.objects.0.keys() {
            out.push(*oid);
        }
        out.sort_unstable();
        Ok(())
    }

    fn list_oids_into(&self, out: &mut CapVec<Oid>) -> Result<(), GitError> using alloc: Alloc<'a> {
        for oid in self.objects.0.keys() {
            out.push(*oid);
        }
        out.sort_unstable();
        Ok(())
    }
}

impl<'a> RefStore<'a> for MemStore<'a> {
    fn read_head(&self, alloc: Alloc<'a>) -> Result<Option<RefTarget<'a>>, GitError> {
        Ok(self.head.as_ref().map(|h| h.clone_out(alloc)))
    }

    fn write_head(&mut self, target: &RefTarget<'_>) -> Result<(), GitError> {
        with alloc = self.refs.1 {
            self.head = Some(StoredRef::new(target));
        }
        Ok(())
    }

    fn read_ref(&self, name: &str, alloc: Alloc<'a>) -> Result<Option<RefTarget<'a>>, GitError> {
        if name == "HEAD" {
            return self.read_head(alloc);
        }
        Ok(self.refs.0.get(name).map(|r| r.clone_out(alloc)))
    }

    fn resolve_ref(&self, name: &str) -> Result<Option<Oid>, GitError> {
        self.resolve_internal(name)
    }

    fn list_refs(
        &self,
        prefix: &str,
        alloc: Alloc<'a>,
        out: &mut AVec<'a, RefEntry<'a>>,
    ) -> Result<(), GitError> {
        out.clear();
        self.visit_refs(prefix, alloc, |entry| out.push(entry))?;
        out.sort_unstable_by(|a, b| a.name.as_str().cmp(b.name.as_str()));
        Ok(())
    }

    fn list_refs_into(&self, prefix: &str, out: &mut CapVec<RefEntry<'a>>) -> Result<(), GitError>
        using alloc: Alloc<'a>
    {
        out.clear();
        self.visit_refs(prefix, alloc, |entry| {
            with alloc = alloc {
                out.push(entry);
            }
        })?;
        out.sort_unstable_by(|a, b| a.name.as_str().cmp(b.name.as_str()));
        Ok(())
    }

    fn apply_ref_updates(
        &mut self,
        updates: &[RefUpdate<'_>],
        atomic: bool,
        alloc: Alloc<'a>,
    ) -> Result<AVec<'a, RefUpdateStatus>, GitError> {
        with alloc = alloc {
            let mut out = Vec::with_capacity_in(updates.len(), alloc);
            let statuses = self.update_refs(updates, atomic)?;
            out.extend_from_slice(&statuses);
            Ok(out)
        }
    }
}

impl<'a> MemStore<'a> {
    fn update_refs(
        &mut self,
        updates: &[RefUpdate<'_>],
        atomic: bool,
    ) -> Result<Scratch<'a, RefUpdateStatus>, GitError> using alloc: Alloc<'a> {
        let mut statuses = Scratch::with_capacity(updates.len());
        let mut all_ok = true;
        for u in updates {
            if !ref_name_safe(u.name.as_str()) {
                statuses.push(RefUpdateStatus::InvalidName);
                all_ok = false;
                continue;
            }
            let actual = self.resolve_internal(u.name.as_str())?;
            if let Some(expected) = u.old {
                let matches = if expected == ZERO_OID {
                    actual.is_none()
                } else {
                    actual == Some(expected)
                };
                if !matches {
                    statuses.push(RefUpdateStatus::CasMismatch { expected, actual });
                    all_ok = false;
                    continue;
                }
            }
            statuses.push(RefUpdateStatus::Ok);
        }
        if atomic && !all_ok {
            for s in statuses.iter_mut() {
                if *s == RefUpdateStatus::Ok {
                    *s = RefUpdateStatus::RejectedAtomic;
                }
            }
            return Ok(statuses);
        }
        for (u, st) in updates.iter().zip(statuses.iter()) {
            if *st != RefUpdateStatus::Ok {
                continue;
            }
            if u.new == ZERO_OID {
                self.refs.0.remove(u.name.as_str());
            } else {
                with alloc = self.refs.1 {
                    self.refs.0.insert(RefName::new(u.name.as_str()), StoredRef::Direct(u.new));
                }
            }
        }
        Ok(statuses)
    }
}
