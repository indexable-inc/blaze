//! Pluggable sans-IO Git storage traits ([`ObjectStore`], [`RefStore`], [`RepoStore`]), canonical
//! Git object encoders/parsers, and an allocator-explicit in-memory [`MemStore`].
//!
//! Every engine component (3-way ORT merge, PACK v2 writer/reader, wire protocol v2/v1 server &
//! client, `infect`/`disinfect`) talks ONLY to [`ObjectStore`] and [`RefStore`], so the engine can
//! run over `.bgit` mmap slabs, legacy `.git`, in-memory `MemStore`, `Sim`, or any custom backend.

#![blaze::sans_io]

use core::{alloc::Allocator, cmp::Ordering};

use blaze_git_fetch::{Kind as ObjectKind, Oid, oid_of};
use blaze_hash::{BuildKeyHasher, cap::Map};
use blaze_memchr::memchr;
use blaze_own::{Alloc, Vec as OutputVec, cap::Vec as CapVec};

use crate::{
    ErrorKind, GitError, GitFile,
    guarded::{Guarded, Scratch, Text, guard},
    refs::{ref_name_safe, valid_ref_name},
    slab::BorrowedRefTarget,
};

/// The 20-byte all-zero OID used in Git wire protocols to represent absence (create / delete).
pub const ZERO_OID: Oid = Oid([0u8; 20]);

/// Count symbolic edges, leaving a terminal lookup after the last permitted hop.
pub(crate) fn resolve_symbolic<'s>(
    start: &str,
    file: GitFile,
    lookup: impl Fn(&str) -> Result<Option<BorrowedRefTarget<'s>>, GitError>,
) -> Result<Option<Oid>, GitError> {
    const MAX_HOPS: usize = 16;
    // Callers probe short branch names before trying the full refs/... form.
    if !ref_name_safe(start) {
        return Err(GitError { file, at: 0, kind: ErrorKind::Malformed });
    }
    let mut seen = [start; MAX_HOPS + 1];
    let mut current = start;
    let mut slots = 1usize;
    loop {
        match lookup(current)? {
            None => return Ok(None),
            Some(BorrowedRefTarget::Direct(oid)) => return Ok(Some(oid)),
            Some(BorrowedRefTarget::Symbolic(next)) => {
                if !valid_ref_name(next.as_bytes()) {
                    return Err(GitError { file, at: 0, kind: ErrorKind::Malformed });
                }
                if seen.contains(&next) {
                    return Err(GitError { file, at: 0, kind: ErrorKind::RefCycle });
                }
                let Some(slot) = seen.get_mut(slots) else {
                    let most = crate::narrow(MAX_HOPS, GitError { file, at: 0, kind: ErrorKind::BudgetExceeded })?;
                    return Err(GitError { file, at: 0, kind: ErrorKind::DepthExceeded { most } });
                };
                *slot = next;
                slots += 1;
                current = next;
            }
        }
    }
}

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

// Stage-0 cannot use slice::get in const functions. Callers validate field
// extents before decoding. A short field yields zero without a partial read.
#[inline]
const fn field_tail(mut bytes: &[u8], mut skip: usize) -> &[u8] {
    if skip > bytes.len() {
        return &[];
    }
    while skip != 0 {
        let [_, tail @ ..] = bytes else { return &[] };
        bytes = tail;
        skip -= 1;
    }
    bytes
}

#[inline]
pub(crate) const fn u16_le(b: &[u8], at: usize) -> u16 {
    let &[a, b, ..] = field_tail(b, at) else { return 0 };
    u16::from_le_bytes([a, b])
}

#[inline]
pub(crate) const fn u32_le(b: &[u8], at: usize) -> u32 {
    let &[a, b, c, d, ..] = field_tail(b, at) else { return 0 };
    u32::from_le_bytes([a, b, c, d])
}

#[inline]
pub(crate) const fn u64_le(b: &[u8], at: usize) -> u64 {
    let &[a, b, c, d, e, f, g, h, ..] = field_tail(b, at) else { return 0 };
    u64::from_le_bytes([a, b, c, d, e, f, g, h])
}

/// Seek directly to runtime offsets so decoding a table stays linear even
/// when the compiler doesn't optimize the const reader's prefix walk.
pub(crate) mod fields {
    #[inline]
    pub(crate) fn u16_le(b: &[u8], at: usize) -> u16 {
        b.get(at..).map_or(0, |tail| super::u16_le(tail, 0))
    }

    #[inline]
    pub(crate) fn u32_le(b: &[u8], at: usize) -> u32 {
        b.get(at..).map_or(0, |tail| super::u32_le(tail, 0))
    }

    #[inline]
    pub(crate) fn u64_le(b: &[u8], at: usize) -> u64 {
        b.get(at..).map_or(0, |tail| super::u64_le(tail, 0))
    }
}

/// Target of a Git reference (`HEAD` or `refs/...`).
#[derive(PartialEq, Eq, Debug)]
pub enum RefTarget<'a> {
    Direct(Oid),
    Symbolic(Text<'a>),
}

impl<'a> RefTarget<'a> {
    pub(crate) fn valid(&self) -> bool {
        match self {
            RefTarget::Direct(oid) => *oid != ZERO_OID,
            RefTarget::Symbolic(name) => valid_ref_name(name.as_bytes()),
        }
    }

    pub fn clone_in<'b>(&self, alloc: Alloc<'b>) -> RefTarget<'b> {
        match self {
            RefTarget::Direct(oid) => RefTarget::Direct(*oid),
            RefTarget::Symbolic(s) => RefTarget::Symbolic(Text::from_str_in(s.as_str(), alloc)),
        }
    }
}

/// One advertised or listed reference entry.
#[derive(PartialEq, Eq, Debug)]
pub struct RefEntry<'a> {
    pub name: Text<'a>,
    pub target: RefTarget<'a>,
    /// For annotated tags (or symbolic refs pointing to them), the peeled non-tag target OID.
    pub peeled: Option<Oid>,
}

/// A compare-and-swap reference update request.
#[derive(PartialEq, Eq, Debug)]
pub struct RefUpdate<'a> {
    pub name: Text<'a>,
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
    fn read_object_into(&self, oid: &Oid, out: &mut CapVec<u8>) -> Result<Option<ObjectKind>, GitError>
        using alloc: Alloc<'a>;

    /// Returns the raw (uncompressed) byte length of `oid` without necessarily reading or
    /// decompressing its payload. Stores like `.bgit` `BGIX` answer in O(log N) with zero
    /// decompression. The default derives the size from [`Self::read_object_into`].
    fn object_size(&self, oid: &Oid, alloc: Alloc<'a>) -> Result<Option<u64>, GitError> {
        with alloc = alloc {
            let mut bytes = Scratch::new();
            Ok(read_verified(self, oid, &mut bytes)?.map(|_| crate::offset(bytes.len())))
        }
    }

    /// Stores `(kind, body)` and returns its exact SHA-1 [`Oid`]. Idempotent if already present.
    fn write_object(&mut self, kind: ObjectKind, body: &[u8]) -> Result<Oid, GitError>;

    /// Appends all object OIDs currently stored into `out`.
    fn list_oids_into(&self, out: &mut CapVec<Oid>) -> Result<(), GitError> using alloc: Alloc<'a>;
}

/// Validate the identity of every object supplied by a pluggable store before use.
pub(crate) fn read_verified<'a, S: ObjectStore<'a> + ?Sized>(
    store: &S,
    oid: &Oid,
    out: &mut CapVec<u8>,
) -> Result<Option<ObjectKind>, GitError> using alloc: Alloc<'a> {
    out.clear();
    match store.read_object_into(oid, out) {
        Ok(Some(kind)) if oid_of(kind, out) == *oid => Ok(Some(kind)),
        Ok(Some(_)) => {
            out.clear();
            Err(GitError { file: GitFile::LooseObject(*oid), at: 0, kind: ErrorKind::ChecksumMismatch })
        }
        Ok(None) => {
            out.clear();
            Ok(None)
        }
        Err(error) => {
            out.clear();
            Err(error)
        }
    }
}

/// Pluggable sans-IO Git reference store (`HEAD` + `refs/*` with atomic CAS transactions).
pub trait RefStore<'a> {
    fn read_head(&self, alloc: Alloc<'a>) -> Result<Option<RefTarget<'a>>, GitError>;
    fn write_head(&mut self, target: &RefTarget<'_>) -> Result<(), GitError>;
    fn read_ref(&self, name: &str, alloc: Alloc<'a>) -> Result<Option<RefTarget<'a>>, GitError>;
    fn resolve_ref(&self, name: &str) -> Result<Option<Oid>, GitError>;
    /// Replace the output with the matching references in name order.
    fn list_refs_into(&self, prefix: &str, out: &mut CapVec<RefEntry<'a>>) -> Result<(), GitError>
        using alloc: Alloc<'a>;
    fn apply_ref_updates(
        &mut self,
        updates: &[RefUpdate<'_>],
        atomic: bool,
        alloc: Alloc<'a>,
    ) -> Result<Scratch<'a, RefUpdateStatus>, GitError>;
}

/// A full repository store combining objects and refs.
pub trait RepoStore<'a>: ObjectStore<'a> + RefStore<'a> {}
impl<'a, T: ObjectStore<'a> + RefStore<'a>> RepoStore<'a> for T {}

/// Compare two names in Git's canonical tree ordering (directories sort as if suffixed by `'/'`).
#[inline]
pub fn git_tree_name_cmp(a: &[u8], a_is_dir: bool, b: &[u8], b_is_dir: bool) -> Ordering {
    let n = a.len().min(b.len());
    match a.get(..n).cmp(&b.get(..n)) {
        Ordering::Equal => {
            let ca = a.get(n).copied().or_else(|| a_is_dir.then_some(b'/'));
            let cb = b.get(n).copied().or_else(|| b_is_dir.then_some(b'/'));
            ca.cmp(&cb)
        }
        Ordering::Less => Ordering::Less,
        Ordering::Greater => Ordering::Greater,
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
    out: &mut OutputVec<u8, impl Allocator>,
) -> Result<(), GitError> {
    out.clear();
    with alloc = alloc {
        write_tree(entries, |bytes| out.try_extend_from_slice(bytes)
            .map_err(|why| GitError::allocation(GitFile::Worktree, out.len(), why)))?;
    }
    Ok(())
}

pub fn encode_tree_into(entries: &[TreeBuildEntry<'_>], out: &mut CapVec<u8>) -> Result<(), GitError>
    using alloc: Alloc<'_>
{
    out.clear();
    write_tree(entries, |bytes| {
        with alloc = alloc { out.try_extend_from_slice(bytes) }
            .map_err(|why| GitError::allocation(GitFile::Worktree, out.len(), why))
    })
}

fn write_tree(entries: &[TreeBuildEntry<'_>], mut write: impl FnMut(&[u8]) -> Result<(), GitError>) -> Result<(), GitError>
    using alloc: Alloc<'_>
{
    if entries.len() > crate::index32(crate::Limits::SHIPPED.most_worktree_entries) {
        return Err(GitError { file: GitFile::Worktree, at: 0, kind: ErrorKind::BudgetExceeded });
    }
    let mut order = Scratch::new();
    order.try_reserve(entries.len()).map_err(|why| GitError::allocation(GitFile::Worktree, 0, why))?;
    let mut remaining = crate::slab::MAX_OBJECT_BYTES;
    let bad = |i: usize| GitError {
        file: GitFile::Worktree, at: crate::offset(i), kind: ErrorKind::Malformed,
    };
    for (i, entry) in entries.iter().enumerate() {
        if !crate::valid_git_entry(entry.name, entry.mode) || entry.oid == ZERO_OID
            || !matches!(entry.mode, 0o040000 | 0o100644 | 0o100755 | 0o120000 | 0o160000)
        {
            return Err(bad(i));
        }
        // Six mode digits (five for directories), space, name, NUL, raw OID.
        let overhead = if entry.mode == 0o040000 { 27 } else { 28 };
        remaining = remaining.checked_sub(entry.name.len() + overhead).ok_or(GitError {
            file: GitFile::Worktree, at: crate::offset(i), kind: ErrorKind::BudgetExceeded,
        })?;
        order.push((i, entry));
    }
    // A file and a directory of the same name need not be adjacent in Git tree order.
    order.sort_unstable_by(|a, b| a.1.name.cmp(b.1.name));
    for pair in order.windows(2) {
        if let [a, b] = pair {
            if a.1.name == b.1.name {
                return Err(bad(b.0));
            }
        }
    }
    order.sort_unstable_by(|&(_, ea), &(_, eb)| {
        git_tree_name_cmp(ea.name, ea.mode == 0o040000, eb.name, eb.mode == 0o040000)
    });
    for &(idx, e) in order.iter() {
        write(match e.mode {
            0o040000 => b"40000",
            0o100644 => b"100644",
            0o100755 => b"100755",
            0o120000 => b"120000",
            0o160000 => b"160000",
            _ => return Err(bad(idx)),
        })?;
        write(b" ")?;
        write(e.name)?;
        write(b"\0")?;
        write(&e.oid.0)?;
    }
    Ok(())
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
pub fn encode_commit(
    tree: Oid,
    parents: &[Oid],
    author: Signature<'_>,
    committer: Signature<'_>,
    message: &str,
    out: &mut OutputVec<u8, impl Allocator>,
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
    let mut mag = val.unsigned_abs();
    if val < 0 {
        write(b"-");
    }
    for slot in digits.iter_mut().rev() {
        let [digit, ..] = (mag % 10).to_le_bytes();
        *slot = b'0' + digit;
        mag /= 10;
        if mag == 0 {
            break;
        }
    }
    let mut decimal = digits.as_slice();
    while let [0, rest @ ..] = decimal {
        decimal = rest;
    }
    write(decimal);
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
    if oid_of(ObjectKind::Tag, body) != oid {
        return Err(GitError { file: GitFile::TagObject(oid), at: 0, kind: ErrorKind::ChecksumMismatch });
    }
    parse_tag_body(oid, body)
}

pub(crate) fn parse_tag_body(oid: Oid, body: &[u8]) -> Result<TagObject<'_>, GitError> {
    let bad = |at: usize| GitError { file: GitFile::TagObject(oid), at: crate::offset(at), kind: ErrorKind::Malformed };
    let mut pos = 0usize;
    let mut object = None;
    let mut target_kind = None;
    let mut name: Option<&[u8]> = None;
    while pos < body.len() {
        let tail = body.get(pos..).ok_or_else(|| bad(pos))?;
        let nl = memchr(b'\n', tail).map_or(body.len(), |i| pos + i);
        let line = body.get(pos..nl).ok_or_else(|| bad(pos))?;
        if line.is_empty() {
            break;
        }
        if let Some(rest) = line.strip_prefix(b"object ") {
            if pos != 0 || rest.len() != 40 {
                return Err(bad(pos));
            }
            let target = Oid::parse_hex(rest).ok_or_else(|| bad(pos))?;
            if target == ZERO_OID {
                return Err(bad(pos));
            }
            object = Some(target);
        } else if let Some(rest) = line.strip_prefix(b"type ") {
            if object.is_none() || target_kind.is_some() {
                return Err(bad(pos));
            }
            target_kind = Some(match rest {
                b"commit" => ObjectKind::Commit,
                b"tree" => ObjectKind::Tree,
                b"blob" => ObjectKind::Blob,
                b"tag" => ObjectKind::Tag,
                _ => return Err(bad(pos)),
            });
        } else if let Some(rest) = line.strip_prefix(b"tag ") {
            // The tag header stores a suffix. Only a standalone ref named "@" is invalid.
            if target_kind.is_none() || name.is_some()
                || (rest != b"@" && !core::str::from_utf8(rest).is_ok_and(ref_name_safe))
            {
                return Err(bad(pos));
            }
            name = Some(rest);
        } else if name.is_none() {
            return Err(bad(pos));
        }
        pos = nl + 1;
    }
    if body.get(pos) != Some(&b'\n') {
        return Err(bad(pos));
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
        let mut expected = None;
        for depth in 0..=max_depth {
            let Some(kind) = read_verified(store, &cur, &mut buf)? else {
                if expected.is_some() {
                    return Err(GitError {
                        file: GitFile::TagObject(oid), at: 0, kind: ErrorKind::ObjectMissing(cur),
                    });
                }
                return Ok(None);
            };
            if let Some(want) = expected {
                if kind != want {
                    return Err(GitError {
                        file: GitFile::TagObject(oid), at: 0,
                        kind: ErrorKind::WrongObjectKind { want, got: kind },
                    });
                }
            }
            if kind != ObjectKind::Tag {
                return Ok(expected.map(|_| cur));
            }
            if depth == max_depth {
                break;
            }
            let tag = parse_tag_body(cur, &buf)?;
            cur = tag.object;
            expected = Some(tag.target_kind);
        }
        Err(GitError {
            file: GitFile::TagObject(cur), at: 0,
            kind: ErrorKind::DepthExceeded { most: u16::from(max_depth) },
        })
    }
}

struct StoredObject<'a> {
    kind: ObjectKind,
    body: Guarded<'a, CapVec<u8>>,
}

/// Pure sans-IO in-memory [`RepoStore`] in the caller's [`Alloc`].
///
/// Ideal for deterministic simulations, tests, ephemeral server/client mirrors, and staging
/// conversions before flushing to disk.
pub struct MemStore<'a> {
    objects: Guarded<'a, Map<Oid, StoredObject<'a>, BuildKeyHasher>>,
    head: Option<RefTarget<'a>>,
    refs: Guarded<'a, Map<Text<'a>, RefTarget<'a>>>,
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
        if !valid_ref_name(name.as_bytes()) || !target.valid() {
            return Err(GitError { file: GitFile::Ref, at: 0, kind: ErrorKind::Malformed });
        }
        with alloc = self.refs.1 {
            self.refs.0.insert(Text::new(name), target);
        }
        Ok(())
    }

    /// Resolves a ref name (including `"HEAD"`) following up to 16 symbolic hops.
    fn resolve_internal(&self, start: &str) -> Result<Option<Oid>, GitError> {
        resolve_symbolic(start, GitFile::Ref, |current| {
            let target = if current == "HEAD" {
                self.head.as_ref()
            } else {
                self.refs.0.get(current)
            };
            Ok(target.map(|target| match target {
                RefTarget::Direct(oid) => BorrowedRefTarget::Direct(*oid),
                RefTarget::Symbolic(next) => BorrowedRefTarget::Symbolic(next.as_str()),
            }))
        })
    }
}

impl<'a> ObjectStore<'a> for MemStore<'a> {
    fn has_object(&self, oid: &Oid) -> bool {
        self.objects.0.contains_key(oid)
    }

    fn read_object_into(&self, oid: &Oid, out: &mut CapVec<u8>) -> Result<Option<ObjectKind>, GitError>
        using alloc: Alloc<'a>
    {
        out.clear();
        let Some(obj) = self.objects.0.get(oid) else {
            return Ok(None);
        };
        out.try_extend_from_slice(&obj.body.0)
            .map_err(|why| GitError::allocation(GitFile::LooseObject(*oid), 0, why))?;
        Ok(Some(obj.kind))
    }

    fn object_size(&self, oid: &Oid, _alloc: Alloc<'a>) -> Result<Option<u64>, GitError> {
        Ok(self.objects.0.get(oid).map(|object| crate::offset(object.body.0.len())))
    }

    fn write_object(&mut self, kind: ObjectKind, body: &[u8]) -> Result<Oid, GitError> {
        if crate::offset(body.len()) > crate::pack_write::MAX_PACK.most_object {
            return Err(GitError { file: GitFile::LooseObject(ZERO_OID), at: 0, kind: ErrorKind::BudgetExceeded });
        }
        let oid = oid_of(kind, body);
        if let Some(existing) = self.objects.0.get(&oid) {
            if existing.kind != kind || existing.body.0.as_slice() != body {
                return Err(GitError {
                    file: GitFile::LooseObject(oid), at: 0, kind: ErrorKind::ChecksumMismatch,
                });
            }
            return Ok(oid);
        }
        with alloc = self.objects.1 {
            let bytes = CapVec::try_from_slice(body)
                .map_err(|why| GitError::allocation(GitFile::LooseObject(oid), 0, why))?;
            let body = guard(bytes, alloc);
            self.objects.0.try_insert(oid, StoredObject { kind, body })
                .map_err(|err| GitError::allocation(GitFile::LooseObject(oid), 0, err.why))?;
        }
        Ok(oid)
    }

    fn list_oids_into(&self, out: &mut CapVec<Oid>) -> Result<(), GitError> using alloc: Alloc<'a> {
        let start = out.len();
        out.try_reserve(self.objects.0.len())
            .map_err(|why| GitError::allocation(GitFile::SlabIndex, start, why))?;
        for oid in self.objects.0.keys() {
            out.push(*oid);
        }
        out.get_mut(start..).ok_or(GitError {
            file: GitFile::SlabIndex, at: crate::offset(start), kind: ErrorKind::Malformed,
        })?.sort_unstable();
        Ok(())
    }
}

impl<'a> RefStore<'a> for MemStore<'a> {
    fn read_head(&self, alloc: Alloc<'a>) -> Result<Option<RefTarget<'a>>, GitError> {
        Ok(self.head.as_ref().map(|h| h.clone_in(alloc)))
    }

    fn write_head(&mut self, target: &RefTarget<'_>) -> Result<(), GitError> {
        if !target.valid() {
            return Err(GitError { file: GitFile::Head, at: 0, kind: ErrorKind::Malformed });
        }
        self.head = Some(target.clone_in(self.refs.1));
        Ok(())
    }

    fn read_ref(&self, name: &str, alloc: Alloc<'a>) -> Result<Option<RefTarget<'a>>, GitError> {
        if name == "HEAD" {
            return self.read_head(alloc);
        }
        if !ref_name_safe(name) {
            return Err(GitError { file: GitFile::Ref, at: 0, kind: ErrorKind::Malformed });
        }
        Ok(self.refs.0.get(name).map(|r| r.clone_in(alloc)))
    }

    fn resolve_ref(&self, name: &str) -> Result<Option<Oid>, GitError> {
        self.resolve_internal(name)
    }

    fn list_refs_into(&self, prefix: &str, out: &mut CapVec<RefEntry<'a>>) -> Result<(), GitError>
        using alloc: Alloc<'a>
    {
        out.clear();
        for (name, target) in self.refs.0.iter() {
            if name.as_str().starts_with(prefix) {
                out.push(RefEntry {
                    name: Text::from_str_in(name.as_str(), alloc),
                    target: target.clone_in(alloc),
                    peeled: None,
                });
            }
        }
        out.sort_unstable_by(|a, b| a.name.as_str().cmp(b.name.as_str()));
        for entry in out.iter_mut() {
            let oid = match &entry.target {
                RefTarget::Direct(oid) => Some(*oid),
                RefTarget::Symbolic(_) => self.resolve_internal(entry.name.as_str())?,
            };
            if let Some(oid) = oid {
                entry.peeled = peel_tag(self, oid, 8, alloc)?;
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
        with alloc = alloc { self.update_refs(updates, atomic) }
    }
}

impl<'a> MemStore<'a> {
    fn update_refs(
        &mut self,
        updates: &[RefUpdate<'_>],
        atomic: bool,
    ) -> Result<Scratch<'a, RefUpdateStatus>, GitError> using alloc: Alloc<'a> {
        if updates.len() > crate::index32(crate::Limits::SHIPPED.most_index_entries) {
            return Err(GitError { file: GitFile::Ref, at: 0, kind: ErrorKind::BudgetExceeded });
        }
        let mut statuses = Scratch::with_capacity(updates.len());
        let mut all_ok = true;
        let mut seen = guard(Map::new(), alloc);
        for u in updates {
            if !valid_ref_name(u.name.as_bytes()) || seen.0.insert(u.name.as_str(), ()).is_some() {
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
                    self.refs.0.insert(Text::new(u.name.as_str()), RefTarget::Direct(u.new));
                }
            }
        }
        Ok(statuses)
    }
}
