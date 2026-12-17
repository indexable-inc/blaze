//! A verified archive into a record ([`crate::pack`]): pure functions, bytes in and bytes
//! out, each held to [`Limits`] before it writes a byte past them, each writing every file's
//! bytes once, straight into the record.
//!
//! - [`crate_record`]: a `.crate` whose SHA-256 is compared to the lock's before decoding.
//!   It is inflated a piece at a time (blaze-deflate's gzip, bounded in output and ratio) and
//!   each piece read as tar (blaze-tar: checksums, no absolute path or `..`, no device, links
//!   only inside, sizes bounded) into the record, so no whole tar is ever held. Every entry
//!   must lie under `name-version/`, which is stripped. A hard link is refused; a symbolic link
//!   is kept when its target stays inside the folder.
//! - [`git_record`]: the answer to a git `fetch` of one commit: the pack taken out of its
//!   side band and indexed in place (each object's id computed from its bytes, the trailer's
//!   SHA-1 checked, sizes and the base cache bounded), the tree of the pinned commit walked, so
//!   every file is bound to the commit id the lock names, and each blob read straight into its
//!   place in a record sized exactly before a byte is written. Submodule gitlinks (`0o160000`)
//!   are recorded as [`Mode::Submodule`] entries carrying their 20-byte pinned commit id so they
//!   are covered by the tree digest and any read beneath them fails closed.

#![blaze::sans_io]

use blaze_deflate::{GzipDecoder, Limits as Inflate};
use blaze_git_fetch::{
    CacheStats, Found, Index, Kind as GitKind, Mode as GitMode, Oid, PackError, PackLimits, PackWhy, PktWhy, TreeError,
    TreeLimits, TreeWhy,
    store::{ObjectDb, ObjectSource, StoreWhy},
};
use blaze_own::cap::{String as CapString, Vec as CapVec};
use blaze_own::{Alloc, AllocFailure, DropWith, Int as _, LinearGuard, Vec};
use blaze_tar::{Event, Kind as TarKind, Links, Reader};
use blaze_text::{Put, PutDisplay as _, Show, Writes as _};

use crate::pack::{self, Builder, Mode, PackRefused, Sink};
use crate::{Plant, planted};

/// Compressed bytes of a `.crate` inflated at once: the piece they make is held only until the
/// tar reader has taken it (at most this times the ratio limit; about four times this in
/// practice).
pub const PIECE: usize = 16 << 10;

/// Every bound of an unpacking (rule 18).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Limits {
    /// The record's files (count, bytes, path length).
    pub pack: pack::Limits,
    /// Bytes of a crate's inflated tar.
    pub most_inflated: u64,
    /// Inflated bytes per compressed byte: past it, a bomb.
    pub most_ratio: u64,
    pub git_pack: PackLimits,
    pub git_tree: TreeLimits,
}

impl Limits {
    /// For real crates and repositories: a crate at most 512 MiB of files (crates.io refuses
    /// uploads past 10 MiB compressed unless raised), 200,000 files, 4 KiB paths; a git tree at
    /// most 2 GiB of objects, read through a base cache of at most 32 MiB.
    pub const REAL: Limits = Limits {
        pack: pack::Limits { most_files: 200_000, most_bytes: 2 << 30, most_path: 4096 },
        most_inflated: 512 << 20,
        most_ratio: 1032,
        git_pack: PackLimits {
            most_objects: 2_000_000,
            most_object: 512 << 20,
            most_total: 2 << 30,
            most_depth: 4096,
            most_cache: 32 << 20,
        },
        git_tree: TreeLimits { most_files: 200_000, most_path: 4096, most_depth: 128 },
    };

    // Callers may tighten the shipped budgets, including when estimating a reservation.
    fn bounded(mut self) -> Self {
        let max = Self::REAL;
        self.most_inflated = self.most_inflated.min(max.most_inflated);
        self.most_ratio = self.most_ratio.min(max.most_ratio);
        self.pack.most_files = self.pack.most_files.min(max.pack.most_files);
        self.pack.most_path = self.pack.most_path.min(max.pack.most_path);
        self.pack.most_bytes = self.pack.most_bytes.min(max.pack.most_bytes);
        self.git_tree.most_files = self.git_tree.most_files.min(self.pack.most_files);
        self.git_tree.most_path = self.git_tree.most_path.min(self.pack.most_path);
        self.git_tree.most_depth = self.git_tree.most_depth.min(max.git_tree.most_depth);
        self.git_pack.most_objects = self.git_pack.most_objects.min(max.git_pack.most_objects);
        self.git_pack.most_object = self.git_pack.most_object.min(max.git_pack.most_object);
        self.git_pack.most_total = self.git_pack.most_total.min(max.git_pack.most_total);
        self.git_pack.most_depth = self.git_pack.most_depth.min(max.git_pack.most_depth);
        self.git_pack.most_cache = self.git_pack.most_cache.min(max.git_pack.most_cache);
        self
    }
}

pub use blaze_pack::Cut;

/// Why an archive made no record.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum UnpackError {
    Gzip(blaze_deflate::Error),
    /// Bytes after the gzip member: a `.crate` is exactly one.
    AfterGzip { extra: u64 },
    Tar(blaze_tar::Error),
    /// An entry that is not under the crate's `name-version/` folder.
    Outside { path: Cut },
    HardLink { path: Cut },
    Pack(PackRefused),
    GitAnswer(PktWhy),
    GitPack(PackError),
    GitStore(StoreWhy),
    GitTree(TreeError),
    /// The pack holds no commit of the pinned id.
    NoCommit,
    Alloc(AllocFailure),
}

fn is_pack_alloc(why: &PackWhy) -> bool {
    match why {
        PackWhy::Alloc(_) => true,
        PackWhy::Inflate(e) => matches!(e.why, blaze_deflate::Why::Alloc(_)),
        PackWhy::Short
        | PackWhy::Magic
        | PackWhy::Version { .. }
        | PackWhy::Checksum
        | PackWhy::ObjectsOver { .. }
        | PackWhy::Header
        | PackWhy::Type { .. }
        | PackWhy::ObjectOver { .. }
        | PackWhy::TotalOver { .. }
        | PackWhy::Size { .. }
        | PackWhy::BaseOffset { .. }
        | PackWhy::Delta(_)
        | PackWhy::MissingBase { .. }
        | PackWhy::DepthOver { .. }
        | PackWhy::Trailing { .. }
        | PackWhy::Id { .. } => false,
    }
}

impl UnpackError {
    /// Whether this refusal was caused by heap allocation exhaustion rather than malformed or
    /// missing archive/repository data.
    pub fn is_alloc(&self) -> bool {
        match self {
            UnpackError::Alloc(_)
            | UnpackError::Pack(PackRefused::Alloc(_))
            | UnpackError::GitAnswer(PktWhy::Alloc(_)) => true,
            UnpackError::Gzip(e) => matches!(e.why, blaze_deflate::Why::Alloc(_)),
            UnpackError::Tar(e) => matches!(e.why, blaze_tar::Why::Alloc(_)),
            UnpackError::GitPack(e) => is_pack_alloc(&e.why),
            UnpackError::GitStore(StoreWhy::Entry(why)) => is_pack_alloc(why),
            UnpackError::GitStore(StoreWhy::Loose(e)) => matches!(e.why, blaze_deflate::Why::Alloc(_)),
            UnpackError::GitTree(e) => match &e.why {
                TreeWhy::Alloc(_) => true,
                TreeWhy::Read(why) => is_pack_alloc(why),
                TreeWhy::Missing { .. }
                | TreeWhy::NotKind { .. }
                | TreeWhy::Commit
                | TreeWhy::Entry
                | TreeWhy::Name
                | TreeWhy::Mode { .. }
                | TreeWhy::PathOver { .. }
                | TreeWhy::FilesOver { .. }
                | TreeWhy::DepthOver { .. } => false,
            },
            UnpackError::AfterGzip { .. }
            | UnpackError::Outside { .. }
            | UnpackError::HardLink { .. }
            | UnpackError::Pack(_)
            | UnpackError::GitAnswer(_)
            | UnpackError::GitStore(_)
            | UnpackError::NoCommit => false,
        }
    }
}

impl Show for UnpackError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            UnpackError::Gzip(e) => out.str("gzip: ").put_display(e),
            UnpackError::AfterGzip { extra } => out.int(*extra).str(" bytes after the gzip member"),
            UnpackError::Tar(e) => out.str("tar: ").put_display(e),
            UnpackError::Outside { path } => out.str("the entry ").show(path).str(" is outside the crate's folder"),
            UnpackError::HardLink { path } => out.str("the entry ").show(path).str(" is a hard link, which a crate does not hold"),
            UnpackError::Pack(why) => out.str("the record: ").show(why),
            UnpackError::GitAnswer(why) => out.str("git's answer: ").str(pkt_why(why)),
            UnpackError::GitPack(e) => out.str("git's pack: ").put_display(e),
            UnpackError::GitStore(why) => out.str("git's object store: ").str(store_why(why)),
            UnpackError::GitTree(e) => out.str("git's tree: ").put_display(e),
            UnpackError::NoCommit => out.str("the pack holds no commit of the pinned id"),
            UnpackError::Alloc(e) => out.put_display(e),
        };
    }
}

fn store_why(why: &StoreWhy) -> &'static str {
    match why {
        StoreWhy::IdxShort => "a pack index cut short",
        StoreWhy::IdxMagic => "a pack index with no signature",
        StoreWhy::IdxVersion { .. } => "a pack index not of version 2",
        StoreWhy::IdxFanout { .. } => "a pack index fan-out out of order",
        StoreWhy::IdxOver { .. } => "a pack index with more objects than allowed",
        StoreWhy::IdxOffset { .. } => "a pack index offset past its pack",
        StoreWhy::Entry(_) => "a malformed or oversized pack entry",
        StoreWhy::LooseHeader => "a loose object with a malformed header",
        StoreWhy::Loose(_) => "a loose object that failed to inflate",
        StoreWhy::Id { .. } => "an object whose bytes do not hash to its id",
    }
}

/// What is wrong with a pkt-line stream, in words.
pub(crate) fn pkt_why(why: &PktWhy) -> &'static str {
    match why {
        PktWhy::Length => "a line's length is not four hex digits, or runs past the answer",
        PktWhy::Truncated => "it ended inside a line or before its flush",
        PktWhy::Remote => "the server sent an error on side band 3",
        PktWhy::Band { .. } => "a side-band line on no band 1, 2 or 3",
        PktWhy::Unexpected => "a line not the protocol's at that point",
        PktWhy::Alloc(_) => "no memory for its lines",
    }
}

/// What a record holds, and for a git commit how its pack's base cache did.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Made {
    pub files: u32,
    pub bytes: u64,
    pub cache: Option<CacheStats>,
}

/// The room a `.crate`'s record takes, known before a byte is inflated.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CrateRoom {
    /// The tar's size as the gzip trailer states it, held to the inflate's bounds: a hint, by
    /// which a task chooses a `Put` or a reservation.
    pub stated: u64,
    /// The record's largest possible length, which a reservation is made at: the header, then
    /// at most the inflated bound of data, and of rows and paths (each file's row and path come
    /// from its tar header of 512 bytes or more, or from long-name blocks at least as long),
    /// then the footer. A reservation's unwritten room is a hole, cut off when it is finished.
    pub most: u64,
}

fn gzip_stated_size(archive: &[u8]) -> u64 {
    match archive {
        &[.., a, b, c, d] => u64::from(u32::from_le_bytes([a, b, c, d])),
        _ => 0,
    }
}

/// The room of the record of `archive`, under `limits`.
pub fn crate_room(archive: &[u8], limits: &Limits) -> CrateRoom {
    let limits = &limits.bounded();
    let stated = gzip_stated_size(archive);
    let inflated = limits.most_inflated.min(archive.len().widen_to::<u64>().saturating_mul(limits.most_ratio));
    let most = inflated.saturating_mul(2).saturating_add((pack::HEADER + pack::FOOTER).widen_to());
    CrateRoom { stated: stated.min(inflated), most }
}

/// The largest record of a git commit under `limits`, which a reservation is made at: its
/// size is known only once the pack is indexed and the tree listed.
pub fn git_room(limits: &Limits) -> u64 {
    let limits = &limits.bounded();
    let per_file = u64::try_from(pack::ROW)
        .unwrap_or(u64::MAX)
        .saturating_add(u64::from(limits.pack.most_path));
    u64::try_from(pack::HEADER)
        .unwrap_or(u64::MAX)
        .saturating_add(u64::try_from(pack::FOOTER).unwrap_or(u64::MAX))
        .saturating_add(limits.pack.most_bytes)
        .saturating_add(u64::from(limits.pack.most_files).saturating_mul(per_file))
}

/// The record of a `.crate` of `name` at `version` checked against the pinned `sha256`.
pub fn crate_record<'a>(
    name: &str,
    version: &str,
    sha256: [u8; 32],
    archive: &[u8],
    limits: &Limits,
    alloc: Alloc<'a>,
) -> Result<(Vec<u8, Alloc<'a>>, Made), UnpackError> {
    crate_record_in(name, version, sha256, archive, limits, Vec::new_in(alloc), alloc)
}

/// [`crate_record`], written into `out`: a reservation's bytes ([`pack::Fixed`]) or the heap.
pub fn crate_record_in<'a, S: Sink>(
    name: &str,
    version: &str,
    sha256: [u8; 32],
    archive: &[u8],
    limits: &Limits,
    out: S,
    alloc: Alloc<'a>,
) -> Result<(S, Made), UnpackError> {
    // The public unpack error carries a static reason. Fetch callers needing the
    // observed digest call verify directly before entering verified_record_in.
    let Ok(verified) = VerifiedCrate::verify(archive, sha256) else {
        return Err(UnpackError::Pack(PackRefused::Form { why: "crate archive SHA-256 mismatch" }));
    };
    verified_record_in(name, version, verified, limits, out, alloc)
}

/// The pin and the immutable bytes checked against it travel together until decoding.
pub(crate) struct VerifiedCrate<'b> {
    archive: &'b [u8],
    sha256: [u8; 32],
}

impl<'b> VerifiedCrate<'b> {
    pub(crate) fn verify(archive: &'b [u8], sha256: [u8; 32]) -> Result<Self, [u8; 32]> {
        let got = blaze_sha256::digest(archive);
        if got != sha256 && !planted(Plant::StoreBeforeChecksum)
            && !crate::fetch::local_planted(crate::fetch::LocalPlant::AdoptBeforeChecksum)
        {
            return Err(got);
        }
        Ok(Self { archive, sha256 })
    }

    pub(crate) fn bytes(&self) -> &'b [u8] {
        self.archive
    }
}

pub(crate) fn verified_record_in<'a, S: Sink>(
    name: &str,
    version: &str,
    verified: VerifiedCrate<'_>,
    limits: &Limits,
    out: S,
    alloc: Alloc<'a>,
) -> Result<(S, Made), UnpackError> {
    let VerifiedCrate { archive, sha256 } = verified;
    let limits = &limits.bounded();
    let planted_size = planted(Plant::SizeFromWire);
    let inflate = Inflate { most_out: limits.most_inflated, most_ratio: limits.most_ratio, most_header: 4096 };
    let most_entry = if planted_size { u64::MAX } else { limits.pack.most_bytes };
    let tar_limits = tar_limits(limits.pack, most_entry, most_entry);
    // The tar's size as the gzip trailer states it (ISIZE, mod 2^32), untrusted: only a hint
    // for the record's room, held before anything is reserved to the inflate's own bounds (the
    // limit, and the ratio times the archive's length), so a lie costs no more than a true
    // archive at those bounds could. A trailer that disagrees with the length inflated is
    // refused by the gzip reader (`Why::Size`) before the record is finished, so nothing is
    // stored; a short lie only costs a regrowth.
    let room = if planted_size {
        gzip_stated_size(archive)
    } else {
        crate_room(archive, limits).stated
    };
    let builder =
        Builder::with_sink_planted(pack::Kind::Crate, sha256, limits.pack, room, out, alloc, planted_size)
            .map_err(UnpackError::Pack)?;
    let reader = Reader::new_in(tar_limits, alloc);
    // The folder every entry is under: `name-version/`.
    let capacity = [name.len(), version.len()].into_iter().try_fold(1usize, |len, additional| {
        len.checked_add(additional).ok_or(UnpackError::Alloc(AllocFailure::CapacityOverflow {
            what: "crate folder", len, additional,
        }))
    })?;
    if capacity > usize::from(limits.pack.most_path) || name.contains('/') || version.contains('/') {
        return Err(UnpackError::Outside { path: Cut::of(name.as_bytes()) });
    }
    let mut top = LinearGuard::new(
        with alloc = alloc { CapString::try_with_capacity(capacity) }.map_err(UnpackError::Alloc)?,
        move |s: CapString| s.drop_with(alloc),
    );
    with alloc = alloc {
        top.try_push_str(name).map_err(UnpackError::Alloc)?;
        top.try_push('-').map_err(UnpackError::Alloc)?;
        top.try_push_str(version).map_err(UnpackError::Alloc)?;
    }
    let mut into = TarInto::new(reader, builder, Some(top.as_str()));
    gzip_member(archive, inflate, alloc, |piece| into.take(piece), |why| why)?;
    into.finish()
}

const MAX_META: u32 = 64 << 10;

pub(crate) fn tar_limits(pack: pack::Limits, most_entry: u64, most_total: u64) -> blaze_tar::Limits {
    blaze_tar::Limits {
        most_path: u32::from(pack.most_path),
        most_meta: MAX_META,
        most_entry,
        most_total,
        most_entries: pack.most_files.saturating_mul(2).saturating_add(64),
        links: Links::Inside,
    }
}

/// Consume exactly one gzip member. Even after the tar ends, verify the member's trailer.
pub(crate) fn gzip_member<E>(
    archive: &[u8],
    inflate: Inflate,
    alloc: Alloc<'_>,
    mut take: impl FnMut(&[u8]) -> Result<(), E>,
    error: impl Fn(UnpackError) -> E,
) -> Result<(), E> {
    let mut gzip = GzipDecoder::new_in(inflate, alloc);
    let mut piece = Vec::new_in(alloc);
    let mut remaining = archive;
    let bad_length = || error(UnpackError::Pack(PackRefused::Form { why: "gzip input length out of bounds" }));
    loop {
        piece.clear();
        let input = remaining.get(..PIECE).unwrap_or(remaining);
        let fed = gzip.feed(input, &mut piece).map_err(|e| error(UnpackError::Gzip(e)))?;
        if fed.consumed > input.len() {
            return Err(bad_length());
        }
        remaining = remaining.get(fed.consumed..).ok_or_else(bad_length)?;
        take(&piece)?;
        if fed.done || input.is_empty() {
            break;
        }
    }
    gzip.finish().map_err(|e| error(UnpackError::Gzip(e)))?;
    let extra = archive.len().widen_to::<u64>().checked_sub(gzip.stream_len()).ok_or_else(bad_length)?;
    if extra != 0 {
        return Err(error(UnpackError::AfterGzip { extra }));
    }
    Ok(())
}

/// The tar of a crate or native input, read into a builder piece by piece.
pub(crate) struct TarInto<'a, 't, S: Sink> {
    reader: Reader<Alloc<'a>>,
    builder: Builder<'a, S>,
    top: Option<&'t str>,
    keeping: bool,
    ended: bool,
}

impl<'a, 't, S: Sink> TarInto<'a, 't, S> {
    pub(crate) fn new(reader: Reader<Alloc<'a>>, builder: Builder<'a, S>, top: Option<&'t str>) -> Self {
        Self { reader, builder, top, keeping: false, ended: false }
    }

    pub(crate) fn finish(self) -> Result<(S, Made), UnpackError> {
        self.reader.finish().map_err(UnpackError::Tar)?;
        finish_record(self.builder, None)
    }

    pub(crate) fn take(&mut self, mut bytes: &[u8]) -> Result<(), UnpackError> {
        while !self.ended && !bytes.is_empty() {
            let step = self.reader.step(bytes).map_err(UnpackError::Tar)?;
            bytes = bytes.get(step.consumed..).ok_or(UnpackError::Pack(PackRefused::Form {
                why: "tar reader consumed beyond input",
            }))?;
            match step.event {
                None => break,
                Some(Event::End) => self.ended = true,
                Some(Event::Data { bytes: data, .. }) => {
                    if self.keeping {
                        self.builder.append(data).map_err(UnpackError::Pack)?;
                    }
                }
                Some(Event::Entry(entry)) => self.keeping = place(&mut self.builder, &entry, self.top)?,
            }
        }
        Ok(())
    }
}

fn finish_record<S: Sink>(builder: Builder<'_, S>, cache: Option<CacheStats>) -> Result<(S, Made), UnpackError> {
    let (files, bytes) = builder.counts();
    let record = builder.finish().map_err(UnpackError::Pack)?;
    Ok((record, Made { files, bytes, cache }))
}

/// One streaming event emitted by [`stream_tar_gz_strip_first`] after stripping the leading
/// top-level archive folder.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TarGzEvent<'a> {
    /// A directory relative to the stripped root.
    Dir { path: &'a str },
    /// Start of a regular file relative to the stripped root.
    FileStart { path: &'a str, mode: u32, size: u64 },
    /// A chunk of bytes belonging to the most recent [`TarGzEvent::FileStart`].
    FileData { bytes: &'a [u8] },
    /// End of the current regular file's byte stream.
    FileEnd,
    /// A symbolic link relative to the stripped root whose target stays inside the stripped tree.
    Symlink { path: &'a str, target: &'a str },
}

/// Failure returned by [`stream_tar_gz_strip_first`]: either archive/security validation failed
/// ([`TarGzError::Unpack`]) or the caller's sink returned an error ([`TarGzError::Callback`]).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum TarGzError<E> {
    Unpack(UnpackError),
    Callback(E),
}

fn check_target(path: &str, bytes: &[u8]) -> Result<(), UnpackError> {
    let outside = || UnpackError::Outside { path: Cut::of(path.as_bytes()) };
    let target = core::str::from_utf8(bytes).map_err(|cause| UnpackError::Pack(PackRefused::PathEncoding(cause)))?;
    // The tar reader and pack builder resolve leading parents against the link's
    // directory. Apply filename restrictions only to named target components.
    if target.is_empty() || target.starts_with('/')
        || target.split('/').any(|part| !matches!(part, "" | "." | "..") && crate::tree::bad_path(part).is_some())
    {
        return Err(outside());
    }
    Ok(())
}

fn pax_number(bytes: &[u8], why: &'static str) -> Result<u64, UnpackError> {
    let invalid = UnpackError::Pack(PackRefused::Form { why });
    let digits = bytes.strip_prefix(b"+").unwrap_or(bytes);
    if digits.is_empty() {
        return Err(invalid);
    }
    digits.iter().try_fold(0u64, |value, &byte| {
        let digit = byte.checked_sub(b'0').filter(|&n| n < 10)?;
        value.checked_mul(10)?.checked_add(u64::from(digit))
    }).ok_or(invalid)
}

/// The tar reader removes trailing slashes before reporting entries. Follow only the
/// framing of bytes it has already checked to retain the effective name's final slash.
/// File payloads and padding are skipped, even across gzip output boundaries.
struct TarNameSuffix<'a> {
    header: [u8; 512],
    have: usize,
    skip: u64,
    meta: &'a mut CapVec<u8>,
    remaining: usize,
    long_slash: Option<bool>,
    pax_size: Option<u64>,
    slash: bool,
}

impl TarNameSuffix<'_> {
    fn take(&mut self, mut bytes: &[u8]) -> Result<(), UnpackError> using alloc: Alloc<'_> {
        let bad_frame = || UnpackError::Pack(PackRefused::Form { why: "tar framing offset out of bounds" });
        while !bytes.is_empty() {
            if self.remaining != 0 {
                let n = self.remaining.min(bytes.len());
                let part = bytes.get(..n).ok_or_else(bad_frame)?;
                self.meta.try_extend_from_slice(part).map_err(UnpackError::Alloc)?;
                self.remaining -= n;
                bytes = bytes.get(n..).ok_or_else(bad_frame)?;
                if self.remaining == 0 {
                    if self.header.get(156) == Some(&b'L') {
                        self.long_slash = Some(Self::ends_in_slash(self.meta.as_slice()));
                    } else {
                        let mut data = self.meta.as_slice();
                        while !data.is_empty() {
                            let bad = || UnpackError::Outside { path: Cut::of(data) };
                            let space = data.iter().position(|&b| b == b' ').ok_or_else(bad)?;
                            let len = pax_number(data.get(..space).ok_or_else(bad)?, "invalid PAX record length")?;
                            let len = usize::try_from(len).map_err(|cause| UnpackError::Pack(
                                PackRefused::Integer { field: "PAX record length", cause },
                            ))?;
                            let record = data.get(space + 1..len.saturating_sub(1)).ok_or_else(bad)?;
                            if let Some(path) = record.strip_prefix(b"path=") {
                                self.long_slash = Some(path.ends_with(b"/"));
                            } else if let Some(size) = record.strip_prefix(b"size=") {
                                self.pax_size = Some(pax_number(size, "invalid PAX size")?);
                            }
                            data = data.get(len..).ok_or_else(bad)?;
                        }
                    }
                }
            } else if self.skip != 0 {
                let n = usize::try_from(self.skip).unwrap_or(usize::MAX).min(bytes.len());
                self.skip -= n.widen_to::<u64>();
                bytes = bytes.get(n..).ok_or_else(bad_frame)?;
            } else {
                let dest = self.header.get_mut(self.have..).ok_or_else(bad_frame)?;
                let n = dest.len().min(bytes.len());
                let part = bytes.get(..n).ok_or_else(bad_frame)?;
                dest.get_mut(..n).ok_or_else(bad_frame)?.copy_from_slice(part);
                self.have += n;
                bytes = bytes.get(n..).ok_or_else(bad_frame)?;
                if self.have == self.header.len() {
                    self.have = 0;
                    let h = &self.header;
                    let name = h.get(..100).ok_or_else(bad_frame)?;
                    let kind = *h.get(156).ok_or_else(bad_frame)?;
                    let field = h.get(124..136).ok_or_else(bad_frame)?;
                    let (&first, rest) = field.split_first().ok_or_else(bad_frame)?;
                    // The reader checked the size field (octal or positive base-256).
                    let mut size = if first & 128 != 0 {
                        rest.iter().fold(0u64, |v, &b| (v << 8) | u64::from(b))
                    } else {
                        field.iter().filter(|b| b.is_ascii_digit())
                            .fold(0u64, |v, &b| (v << 3) | u64::from(b - b'0'))
                    };
                    if !matches!(kind, b'L' | b'K' | b'x' | b'g') {
                        self.slash = self.long_slash.take().unwrap_or_else(|| {
                            Self::ends_in_slash(name)
                                || (name.first() == Some(&0) && h.get(257..263) == Some(b"ustar\0".as_slice())
                                    && h.get(345).is_some_and(|&byte| byte != 0))
                        });
                        size = self.pax_size.take().unwrap_or(size);
                    }
                    self.skip = (512 - size % 512) % 512;
                    if matches!(kind, b'L' | b'x') {
                        if size > u64::from(MAX_META) {
                            return Err(UnpackError::Outside { path: Cut::of(name) });
                        }
                        self.meta.clear();
                        self.remaining = usize::try_from(size).map_err(|cause| UnpackError::Pack(
                            PackRefused::Integer { field: "tar metadata length", cause },
                        ))?;
                        if self.remaining == 0 && kind == b'L' {
                            self.long_slash = Some(false);
                        }
                    } else {
                        self.skip = self.skip.saturating_add(size);
                    }
                }
            }
        }
        Ok(())
    }

    fn ends_in_slash(name: &[u8]) -> bool {
        let end = name.iter().position(|&b| b == 0).unwrap_or(name.len());
        name.get(..end).is_some_and(|path| path.ends_with(b"/"))
    }
}

/// Streams a single-member `.tar.gz` archive (such as a GitHub codeload commit tarball), stripping
/// its shared top-level directory component (`<repo>-<sha>/`), enforcing [`Limits`], and rejecting
/// path traversal (`..`, absolute paths, inconsistent top-level folders, hard links, and symlinks
/// escaping the stripped root).
pub fn stream_tar_gz_strip_first<'a, E, F>(
    archive: &[u8],
    limits: &Limits,
    alloc: Alloc<'a>,
    on_event: &mut F,
) -> Result<Made, TarGzError<E>>
where
    F: FnMut(TarGzEvent<'_>) -> Result<(), E>,
{
    let limits = &limits.bounded();
    let inflate = Inflate { most_out: limits.most_inflated, most_ratio: limits.most_ratio, most_header: 4096 };
    let tar_limits = tar_limits(limits.pack, limits.pack.most_bytes, limits.pack.most_bytes);
    let mut reader = Reader::new_in(tar_limits, alloc);
    let mut top_folder = LinearGuard::new(CapVec::new(), move |v: CapVec<u8>| v.drop_with(alloc));
    let mut meta = LinearGuard::new(CapVec::new(), move |v: CapVec<u8>| v.drop_with(alloc));
    let mut suffix = TarNameSuffix {
        header: [0; 512], have: 0, skip: 0, meta: &mut *meta, remaining: 0,
        long_slash: None, pax_size: None, slash: false,
    };
    // The tar reader checks exact duplicates. Also reject aliases before the callback
    // can materialize them on a case- or normalization-insensitive volume.
    let mut spellings = LinearGuard::new(CapVec::new(), move |v: CapVec<u8>| v.drop_with(alloc));
    let mut components: blaze_own::BTreeMap<_, (usize, core::ops::Range<usize>), _> =
        blaze_own::BTreeMap::new_in(alloc);
    let mut path_bytes = 0usize;
    let mut in_file = false;
    let mut ended = false;
    let mut files = 0u32;
    let mut total_bytes = 0u64;

    gzip_member(archive, inflate, alloc, |piece| {
        let mut remaining = piece;
        while !ended && !remaining.is_empty() {
            let step = reader.step(remaining).map_err(|e| TarGzError::Unpack(UnpackError::Tar(e)))?;
            let bad_length = || TarGzError::Unpack(UnpackError::Pack(PackRefused::Form {
                why: "tar reader consumed beyond input",
            }));
            let consumed = remaining.get(..step.consumed).ok_or_else(bad_length)?;
            remaining = remaining.get(step.consumed..).ok_or_else(bad_length)?;
            with alloc = alloc { suffix.take(consumed) }.map_err(TarGzError::Unpack)?;
            match step.event {
                None => break,
                Some(Event::End) => {
                    if in_file {
                        on_event(TarGzEvent::FileEnd).map_err(TarGzError::Callback)?;
                        in_file = false;
                    }
                    ended = true;
                }
                Some(Event::Data { bytes, .. }) => {
                    if in_file && !bytes.is_empty() {
                        on_event(TarGzEvent::FileData { bytes }).map_err(TarGzError::Callback)?;
                    }
                }
                Some(Event::Entry(entry)) => {
                    if in_file {
                        on_event(TarGzEvent::FileEnd).map_err(TarGzError::Callback)?;
                        in_file = false;
                    }
                    let outside = || TarGzError::Unpack(UnpackError::Outside { path: Cut::of(entry.path.as_bytes()) });
                    if suffix.slash && matches!(entry.kind, TarKind::File | TarKind::Symlink { .. }) {
                        return Err(outside());
                    }
                    if crate::tree::bad_path(entry.path).is_some() {
                        return Err(outside());
                    }
                    let (first, rest) = match entry.path.split_once('/') {
                        Some((head, tail)) => (head, tail),
                        None => (entry.path, ""),
                    };
                    if first.is_empty() || first == "." || first == ".." {
                        return Err(outside());
                    }
                    // The first component was checked nonempty above.
                    if top_folder.is_empty() {
                        with alloc = alloc { top_folder.try_extend_from_slice(first.as_bytes()) }
                            .map_err(|e| TarGzError::Unpack(UnpackError::Alloc(e)))?;
                    } else if top_folder.as_slice() != first.as_bytes() {
                        return Err(outside());
                    }
                    let rel = match entry.kind {
                        TarKind::Dir => rest.strip_suffix('/').unwrap_or(rest),
                        TarKind::File | TarKind::Symlink { .. } | TarKind::HardLink { .. } => rest,
                    };
                    path_bytes = path_bytes.saturating_add(rel.len());
                    if path_bytes > crate::tree::MAX_PATH_BYTES {
                        return Err(outside());
                    }
                    let mut parent = 0usize;
                    for part in rel.split('/').filter(|part| !part.is_empty()) {
                        let folded = blaze_pack::tree::fold_in(part, alloc)
                            .map_err(|e| TarGzError::Unpack(UnpackError::Alloc(e)))?;
                        let key = (parent, folded.into_bytes());
                        if let Some((id, spelling)) = components.get(&key) {
                            if spellings.as_slice().get(spelling.clone()) != Some(part.as_bytes()) {
                                return Err(outside());
                            }
                            parent = *id;
                        } else {
                            if components.len() >= crate::tree::MAX_COMPONENTS {
                                return Err(outside());
                            }
                            parent = components.len() + 1;
                            let start = spellings.len();
                            with alloc = alloc { spellings.try_extend_from_slice(part.as_bytes()) }
                                .map_err(|e| TarGzError::Unpack(UnpackError::Alloc(e)))?;
                            components.try_insert(key, (parent, start..spellings.len()))
                                .map_err(|e| TarGzError::Unpack(UnpackError::Alloc(e.why)))?;
                        }
                    }
                    let mut count_file = || {
                        files = files.checked_add(1).filter(|&n| n <= limits.pack.most_files)
                            .ok_or(TarGzError::Unpack(UnpackError::Pack(PackRefused::FilesOver {
                                most: limits.pack.most_files,
                            })))?;
                        Ok::<(), TarGzError<E>>(())
                    };
                    match entry.kind {
                        TarKind::Dir => {
                            if !rel.is_empty() {
                                on_event(TarGzEvent::Dir { path: rel }).map_err(TarGzError::Callback)?;
                            }
                        }
                        TarKind::File => {
                            if rel.is_empty() {
                                return Err(outside());
                            }
                            count_file()?;
                            total_bytes = total_bytes
                                .checked_add(entry.size)
                                .filter(|&n| n <= limits.pack.most_bytes)
                                .ok_or(TarGzError::Unpack(UnpackError::Pack(PackRefused::BytesOver {
                                    most: limits.pack.most_bytes,
                                })))?;
                            on_event(TarGzEvent::FileStart { path: rel, mode: entry.mode, size: entry.size })
                                .map_err(TarGzError::Callback)?;
                            in_file = true;
                        }
                        TarKind::Symlink { target, resolved } => {
                            check_target(rel, target.as_bytes()).map_err(TarGzError::Unpack)?;
                            let stays = resolved == first
                                || resolved.strip_prefix(first).is_some_and(|r| r.starts_with('/'));
                            if !stays || rel.is_empty() {
                                return Err(outside());
                            }
                            count_file()?;
                            on_event(TarGzEvent::Symlink { path: rel, target }).map_err(TarGzError::Callback)?;
                        }
                        TarKind::HardLink { .. } => {
                            return Err(TarGzError::Unpack(UnpackError::HardLink {
                                path: Cut::of(entry.path.as_bytes()),
                            }));
                        }
                    }
                }
            }
        }
        Ok(())
    }, TarGzError::Unpack)?;
    reader.finish().map_err(|e| TarGzError::Unpack(UnpackError::Tar(e)))?;
    if in_file {
        on_event(TarGzEvent::FileEnd).map_err(TarGzError::Callback)?;
    }
    Ok(Made { files, bytes: total_bytes, cache: None })
}

/// One tar entry into `builder`, the one rule of every archive a record is made from (a
/// `.crate`, a native input's tar): with `folder`, every entry must lie under it and it is
/// stripped; without, the entries' own paths are kept (blaze-tar has already refused absolute
/// paths, `..` and links leaving the archive). A file is begun (its bytes follow, so `true`
/// is returned: keep the data events), a symbolic link kept when its target stays inside, a
/// folder passed over, and a hard link refused.
pub(crate) fn place<S: Sink>(builder: &mut Builder<'_, S>, entry: &blaze_tar::Entry<'_>, folder: Option<&str>) -> Result<bool, UnpackError> {
    let outside = || UnpackError::Outside { path: Cut::of(entry.path.as_bytes()) };
    if !entry.path.is_empty() && crate::tree::bad_path(entry.path).is_some() {
        return Err(outside());
    }
    let inside = match folder {
        None => Some(entry.path),
        Some(folder) if entry.path == folder => Some(""),
        Some(folder) => entry.path.strip_prefix(folder).and_then(|rest| rest.strip_prefix('/')),
    };
    let path = match inside {
        Some(path) => path,
        None if planted(Plant::EntryOutside) => entry.path,
        None => return Err(outside()),
    };
    match entry.kind {
        TarKind::Dir => Ok(false),
        TarKind::File => {
            if path.is_empty() {
                return Err(outside());
            }
            let mode = if entry.mode & 0o111 != 0 { Mode::Exec } else { Mode::File };
            builder.begin(path, mode, entry.size).map_err(UnpackError::Pack)?;
            Ok(true)
        }
        TarKind::Symlink { target, resolved } => {
            let stays = match folder {
                None => true,
                Some(folder) => resolved == folder || resolved.strip_prefix(folder).is_some_and(|r| r.starts_with('/')),
            };
            if !stays || path.is_empty() {
                return Err(outside());
            }
            check_target(path, target.as_bytes())?;
            builder.file(path, Mode::Link, target.as_bytes()).map_err(UnpackError::Pack)?;
            Ok(false)
        }
        TarKind::HardLink { .. } => Err(UnpackError::HardLink { path: Cut::of(entry.path.as_bytes()) }),
    }
}

#[derive(Clone, Copy)]
enum ListedPayload {
    Blob(Found),
    Submodule(Oid),
}

/// One file (or gitlink submodule) of a git commit, listed before the record is sized.
#[derive(Clone, Copy)]
struct Listed<T> {
    path_at: u32,
    path_len: u16,
    mode: Mode,
    payload: T,
}

impl<T> Listed<T> {
    fn new(offset: usize, path: &str, mode: Mode, payload: T) -> Result<Self, UnpackError> {
        if crate::tree::bad_path(path).is_some() {
            return Err(UnpackError::Outside { path: Cut::of(path.as_bytes()) });
        }
        if offset.saturating_add(path.len()) > crate::tree::MAX_PATH_BYTES {
            return Err(UnpackError::Pack(PackRefused::Form { why: "git path table too large" }));
        }
        let (Ok(path_at), Ok(path_len)) = (u32::try_from(offset), u16::try_from(path.len())) else {
            return Err(UnpackError::Pack(PackRefused::Form { why: "path table offset or length overflow" }));
        };
        Ok(Self { path_at, path_len, mode, payload })
    }

    fn path<'n>(&self, names: &'n [u8]) -> Result<&'n str, UnpackError> {
        let Ok(at) = usize::try_from(self.path_at) else {
            return Err(UnpackError::Pack(PackRefused::Form { why: "path offset overflow" }));
        };
        let end = at.saturating_add(usize::from(self.path_len));
        let Some(bytes) = names.get(at..end) else {
            return Err(UnpackError::Pack(PackRefused::Form { why: "path slice out of bounds" }));
        };
        core::str::from_utf8(bytes).map_err(|cause| UnpackError::Pack(PackRefused::PathEncoding(cause)))
    }
}

#[cfg(all(test, target_pointer_width = "64"))]
#[test]
fn git_listing_rejects_offsets_that_would_alias_earlier_paths() {
    let offset = usize::try_from(u32::MAX).expect("64-bit offset") + 1;
    assert!(matches!(
        Listed::new(offset, "src/lib.rs", Mode::File, ()),
        Err(UnpackError::Pack(PackRefused::Form { .. }))
    ));
}

/// The record of `commit` read on demand from a bare git repository's object database (loose
/// objects and all indexed packfiles, reading only objects reachable from `commit`).
pub fn git_db_record<'a, D: ObjectSource<Alloc<'a>>>(
    commit: Oid,
    packs: &[(&[u8], u64)],
    source: &mut D,
    limits: &Limits,
    alloc: Alloc<'a>,
) -> Result<(Vec<u8, Alloc<'a>>, Made), UnpackError> {
    git_db_record_in(commit, packs, source, limits, Vec::new_in(alloc), alloc)
}

/// [`git_db_record`], written into `out`: a reservation's bytes ([`pack::Fixed`]) or the heap.
/// Produces bytes identical to [`git_record_in`] for the same commit (rule 25).
pub fn git_db_record_in<'a, D: ObjectSource<Alloc<'a>>, S: Sink>(
    commit: Oid,
    packs: &[(&[u8], u64)],
    source: &mut D,
    limits: &Limits,
    out: S,
    alloc: Alloc<'a>,
) -> Result<(S, Made), UnpackError> {
    let limits = &limits.bounded();
    let mut db = ObjectDb::new(packs, limits.git_pack, alloc).map_err(|(_, why)| UnpackError::GitStore(why))?;
    let mut listed = LinearGuard::new(CapVec::new(), move |v: CapVec<Listed<Oid>>| v.drop_with(alloc));
    let mut names = LinearGuard::new(CapVec::new(), move |v: CapVec<u8>| v.drop_with(alloc));
    let mut no_commit = false;
    let mut store_err: Option<StoreWhy> = None;
    let mut alloc_err: Option<AllocFailure> = None;
    let mut path_error = None;

    let walked = blaze_git_fetch::walk_with(
        commit,
        limits.git_tree,
        alloc,
        |oid, want, path, buf| match db.read_object(&oid, source, buf) {
            Ok(Some(kind)) if kind == want => Ok(()),
            Ok(Some(_)) if want == GitKind::Commit && path.is_empty() => {
                no_commit = true;
                Err(blaze_git_fetch::TreeError::new_for_store(path, blaze_git_fetch::TreeWhy::NotKind { oid, want }))
            }
            Ok(None) if want == GitKind::Commit && path.is_empty() => {
                no_commit = true;
                Err(blaze_git_fetch::TreeError::new_for_store(path, blaze_git_fetch::TreeWhy::Missing { oid }))
            }
            Ok(Some(_)) => Err(blaze_git_fetch::TreeError::new_for_store(path, blaze_git_fetch::TreeWhy::NotKind { oid, want })),
            Ok(None) => Err(blaze_git_fetch::TreeError::new_for_store(path, blaze_git_fetch::TreeWhy::Missing { oid })),
            Err((_, why)) => {
                store_err = Some(why);
                Err(blaze_git_fetch::TreeError::new_for_store(path, blaze_git_fetch::TreeWhy::Missing { oid }))
            }
        },
        |path, git_mode, oid| {
            let mode = match git_mode {
                GitMode::File => Mode::File,
                GitMode::Exec => Mode::Exec,
                GitMode::Symlink => Mode::Link,
                GitMode::Submodule => Mode::Submodule,
            };
            let row = match Listed::new(names.len(), path, mode, oid) {
                Ok(row) => row,
                Err(err) => {
                    path_error = Some(err);
                    return Err(blaze_git_fetch::TreeError::new_for_store(
                        path.as_bytes(),
                        blaze_git_fetch::TreeWhy::PathOver { most: u16::MAX },
                    ));
                }
            };
            let appended = with alloc = alloc { names.try_extend_from_slice(path.as_bytes()) };
            if let Err(why) = appended {
                alloc_err = Some(why);
                return Err(blaze_git_fetch::TreeError::new_for_store(
                    path.as_bytes(),
                    blaze_git_fetch::TreeWhy::Alloc(why),
                ));
            }
            let pushed = with alloc = alloc { listed.try_push(row) };
            if let Err(refused) = pushed {
                alloc_err = Some(refused.why);
                return Err(blaze_git_fetch::TreeError::new_for_store(
                    path.as_bytes(),
                    blaze_git_fetch::TreeWhy::Alloc(refused.why),
                ));
            }
            Ok(())
        },
    );
    if let Some(why) = alloc_err {
        return Err(UnpackError::Alloc(why));
    }
    if let Some(err) = path_error {
        return Err(err);
    }
    if no_commit {
        return Err(UnpackError::NoCommit);
    }
    if let Some(why) = store_err {
        return Err(UnpackError::GitStore(why));
    }
    walked.map_err(UnpackError::GitTree)?;

    let mut source_id = [0u8; 32];
    for (dst, byte) in source_id.iter_mut().zip(commit.0.iter()) {
        *dst = *byte;
    }
    let mut builder =
        Builder::with_sink(pack::Kind::Git, source_id, limits.pack, 0, out, alloc).map_err(UnpackError::Pack)?;
    let mut blob = Vec::new_in(alloc);
    for row in listed.iter() {
        let path = row.path(names.as_slice())?;
        if row.mode == Mode::Submodule {
            builder.file(path, Mode::Submodule, &row.payload.0).map_err(UnpackError::Pack)?;
            continue;
        }
        match db.read_object(&row.payload, source, &mut blob) {
            Ok(Some(GitKind::Blob)) => {}
            Ok(Some(_)) => {
                return Err(UnpackError::GitTree(blaze_git_fetch::TreeError::new_for_store(
                    path.as_bytes(),
                    blaze_git_fetch::TreeWhy::NotKind { oid: row.payload, want: GitKind::Blob },
                )));
            }
            Ok(None) => {
                return Err(UnpackError::GitTree(blaze_git_fetch::TreeError::new_for_store(
                    path.as_bytes(),
                    blaze_git_fetch::TreeWhy::Missing { oid: row.payload },
                )));
            }
            Err((_, why)) => return Err(UnpackError::GitStore(why)),
        }
        if row.mode == Mode::Link {
            check_target(path, &blob)?;
        }
        builder.file(path, row.mode, &blob).map_err(UnpackError::Pack)?;
    }
    drop(blob);
    drop(listed);
    drop(names);
    finish_record(builder, None)
}

/// The record of `commit` from `pack`, raw git packfile bytes (either stripped from an HTTPS
/// `fetch` side band or read from a local bare repository such as cargo's `git/db`).
pub fn git_pack_record<'a>(
    commit: Oid,
    pack: &[u8],
    limits: &Limits,
    alloc: Alloc<'a>,
) -> Result<(Vec<u8, Alloc<'a>>, Made), UnpackError> {
    git_pack_record_in(commit, pack, limits, Vec::new_in(alloc), alloc)
}

/// [`git_pack_record`], written into `out`: a reservation's bytes ([`pack::Fixed`]) or the heap.
pub fn git_pack_record_in<'a, S: Sink>(
    commit: Oid,
    pack: &[u8],
    limits: &Limits,
    out: S,
    alloc: Alloc<'a>,
) -> Result<(S, Made), UnpackError> {
    let limits = &limits.bounded();
    let mut index = Index::new_in(pack, limits.git_pack, alloc).map_err(UnpackError::GitPack)?;
    // The commit is the lock's id, found only if an object of the pack hashes to it.
    let root = if planted(Plant::CommitFromServer) {
        index.objects().find(|object| object.kind == GitKind::Commit).map(|object| object.oid)
    } else {
        Some(commit)
    };
    let root = match root.and_then(|root| index.find(&root)) {
        Some(found) if found.kind == GitKind::Commit => found.oid,
        Some(_) | None => return Err(UnpackError::NoCommit),
    };
    // Every file listed first, so the record is sized exactly before a byte is written.
    let mut listed = LinearGuard::new(CapVec::new(), move |v: CapVec<Listed<ListedPayload>>| v.drop_with(alloc));
    let mut names = LinearGuard::new(CapVec::new(), move |v: CapVec<u8>| v.drop_with(alloc));
    let mut total = 0u64;
    let mut failed: Option<UnpackError> = None;
    blaze_git_fetch::files(&mut index, root, limits.git_tree, alloc, |file| {
        if failed.is_some() {
            return;
        }
        let (mode, payload, size) = match (file.mode, file.object) {
            (GitMode::File, Some(object)) => (Mode::File, ListedPayload::Blob(object), object.size),
            (GitMode::Exec, Some(object)) => (Mode::Exec, ListedPayload::Blob(object), object.size),
            (GitMode::Symlink, Some(object)) => (Mode::Link, ListedPayload::Blob(object), object.size),
            (GitMode::Submodule, None) => {
                if planted(Plant::DropSubmodule) {
                    return;
                }
                (Mode::Submodule, ListedPayload::Submodule(file.oid), 20)
            }
            // Unreachable from `blaze_git_fetch::files`, which only emits `None` for `Submodule`.
            (GitMode::File | GitMode::Exec | GitMode::Symlink, None)
            | (GitMode::Submodule, Some(_)) => {
                failed = Some(UnpackError::Pack(PackRefused::Form { why: "git mode and payload disagree" }));
                return;
            }
        };
        let row = match Listed::new(names.len(), file.path, mode, payload) {
            Ok(row) => row,
            Err(err) => {
                failed = Some(err);
                return;
            }
        };
        total = total.saturating_add(size);
        if total > limits.pack.most_bytes {
            failed = Some(UnpackError::Pack(PackRefused::BytesOver { most: limits.pack.most_bytes }));
            return;
        }
        with alloc = alloc {
            if let Err(why) = names.try_extend_from_slice(file.path.as_bytes()) {
                failed = Some(UnpackError::Alloc(why));
            } else if let Err(refused) = listed.try_push(row) {
                failed = Some(UnpackError::Alloc(refused.why));
            }
        }
    })
    .map_err(UnpackError::GitTree)?;
    if let Some(err) = failed {
        return Err(err);
    }
    let mut source = [0u8; 32];
    for (dst, byte) in source.iter_mut().zip(commit.0.iter()) {
        *dst = *byte;
    }
    let mut builder =
        Builder::with_sink(pack::Kind::Git, source, limits.pack, total, out, alloc).map_err(UnpackError::Pack)?;
    for row in listed.iter() {
        let path = row.path(names.as_slice())?;
        match row.payload {
            ListedPayload::Blob(object) => {
                let slot = builder.slot(path, row.mode, object.size).map_err(UnpackError::Pack)?;
                index.read(object, slot).map_err(UnpackError::GitPack)?;
                if row.mode == Mode::Link {
                    check_target(path, slot)?;
                }
            }
            ListedPayload::Submodule(oid) => {
                builder.file(path, Mode::Submodule, &oid.0).map_err(UnpackError::Pack)?;
            }
        }
    }
    let cache = index.stats();
    drop(index);
    drop(listed);
    drop(names);
    finish_record(builder, Some(cache))
}

/// The record of `commit` from `answer`, the body of git's `fetch` answer for it.
pub fn git_record<'a>(
    commit: Oid,
    answer: &[u8],
    most_pack: u64,
    limits: &Limits,
    alloc: Alloc<'a>,
) -> Result<(Vec<u8, Alloc<'a>>, Made), UnpackError> {
    git_record_in(commit, answer, most_pack, limits, Vec::new_in(alloc), alloc)
}

/// [`git_record`], written into `out`: a reservation's bytes ([`pack::Fixed`]) or the heap.
pub fn git_record_in<'a, S: Sink>(
    commit: Oid,
    answer: &[u8],
    most_pack: u64,
    limits: &Limits,
    out: S,
    alloc: Alloc<'a>,
) -> Result<(S, Made), UnpackError> {
    let mut bytes = Vec::new_in(alloc);
    blaze_git_fetch::fetched_pack(answer, most_pack.min(crate::fetch::Limits::REAL.git_most), &mut bytes).map_err(UnpackError::GitAnswer)?;
    let made = git_pack_record_in(commit, &bytes, limits, out, alloc);
    drop(bytes);
    made
}
