//! A verified archive into a record ([`crate::pack`]): pure functions, bytes in and bytes
//! out, each held to [`Limits`] before it writes a byte past them, each writing every file's
//! bytes once, straight into the record.
//!
//! - [`crate_record`]: a `.crate` whose SHA-256 the caller has already compared to the lock's.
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
use blaze_own::{Alloc, AllocFailure, Vec};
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
}

/// A name cut to 96 bytes, for an error.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Cut {
    bytes: [u8; 96],
    len: u8,
}

impl Cut {
    pub fn of(raw: &[u8]) -> Cut {
        let len = raw.len().min(96);
        let mut bytes = [0; 96];
        bytes[..len].copy_from_slice(&raw[..len]);
        Cut { bytes, len: len as u8 }
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes[..usize::from(self.len)]
    }
}

impl Show for Cut {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.byte(b'`');
        for chunk in self.bytes().utf8_chunks() {
            out.str(chunk.valid());
            if !chunk.invalid().is_empty() {
                out.str("\u{fffd}");
            }
        }
        out.byte(b'`');
    }
}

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
        _ => false,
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
                _ => false,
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

/// The room of the record of `archive`, under `limits`.
pub fn crate_room(archive: &[u8], limits: &Limits) -> CrateRoom {
    let stated = match archive.len().checked_sub(4) {
        Some(at) => u64::from(u32::from_le_bytes(archive[at..].try_into().expect("4 bytes"))),
        None => 0,
    };
    let inflated = limits.most_inflated.min((archive.len() as u64).saturating_mul(limits.most_ratio));
    let most = (pack::HEADER + pack::FOOTER) as u64 + inflated.saturating_mul(2);
    CrateRoom { stated: stated.min(inflated), most }
}

/// The largest record of a git commit under `limits`, which a reservation is made at: its
/// size is known only once the pack is indexed and the tree listed.
pub fn git_room(limits: &Limits) -> u64 {
    let per_file = u64::try_from(pack::ROW)
        .unwrap_or(u64::MAX)
        .saturating_add(u64::from(limits.pack.most_path));
    u64::try_from(pack::HEADER)
        .unwrap_or(u64::MAX)
        .saturating_add(u64::try_from(pack::FOOTER).unwrap_or(u64::MAX))
        .saturating_add(limits.pack.most_bytes)
        .saturating_add(u64::from(limits.pack.most_files).saturating_mul(per_file))
}

/// The record of a `.crate` of `name` at `version` whose SHA-256, `sha256`, the caller checked.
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
    let planted_size = planted(Plant::SizeFromWire);
    let inflate = Inflate { most_out: limits.most_inflated, most_ratio: limits.most_ratio, most_header: 4096 };
    let most_entry = if planted_size { u64::MAX } else { limits.pack.most_bytes };
    let tar_limits = blaze_tar::Limits {
        most_path: u32::from(limits.pack.most_path),
        most_meta: 64 << 10,
        most_entry,
        most_total: most_entry,
        most_entries: limits.pack.most_files.saturating_mul(2).saturating_add(64),
        links: Links::Inside,
    };
    // The tar's size as the gzip trailer states it (ISIZE, mod 2^32), untrusted: only a hint
    // for the record's room, held before anything is reserved to the inflate's own bounds (the
    // limit, and the ratio times the archive's length), so a lie costs no more than a true
    // archive at those bounds could. A trailer that disagrees with the length inflated is
    // refused by the gzip reader (`Why::Size`) before the record is finished, so nothing is
    // stored; a short lie only costs a regrowth.
    let room = if planted_size {
        match archive.len().checked_sub(4) {
            Some(at) => u64::from(u32::from_le_bytes(archive[at..].try_into().expect("4 bytes"))),
            None => 0,
        }
    } else {
        crate_room(archive, limits).stated
    };
    let mut builder =
        Builder::with_sink(pack::Kind::Crate, sha256, limits.pack, room, out, alloc).map_err(UnpackError::Pack)?;
    let mut reader = Reader::new_in(tar_limits, alloc);
    // The folder every entry is under: `name-version/`.
    let mut top: Vec<u8, Alloc<'a>> = Vec::new_in(alloc);
    top.try_reserve(name.len() + version.len() + 2).map_err(UnpackError::Alloc)?;
    top.extend_from_slice(name.as_bytes());
    top.push(b'-');
    top.extend_from_slice(version.as_bytes());
    let folder = core::str::from_utf8(&top).expect("two `str`s and a `-`");
    let mut gzip = GzipDecoder::new_in(inflate, alloc);
    let mut piece: Vec<u8, Alloc<'a>> = Vec::new_in(alloc);
    let mut fed_at = 0usize;
    // Whether the current entry's bytes are kept (a file) or passed over; whether the tar ended.
    let mut keeping = false;
    let mut ended = false;
    loop {
        piece.clear();
        let input = &archive[fed_at..(fed_at + PIECE).min(archive.len())];
        let fed = gzip.feed(input, &mut piece).map_err(UnpackError::Gzip)?;
        fed_at += fed.consumed;
        let mut at = 0;
        while !ended && at < piece.len() {
            let step = reader.step(&piece[at..]).map_err(UnpackError::Tar)?;
            at += step.consumed;
            match step.event {
                // All of the piece taken: the next one is needed.
                None => break,
                Some(Event::End) => ended = true,
                Some(Event::Data { bytes, .. }) => {
                    if keeping {
                        builder.append(bytes).map_err(UnpackError::Pack)?;
                    }
                }
                Some(Event::Entry(entry)) => keeping = place(&mut builder, &entry, Some(folder))?,
            }
        }
        // The member ended, or the archive did (then `finish` says it was cut short).
        if fed.done || input.is_empty() {
            break;
        }
    }
    gzip.finish().map_err(UnpackError::Gzip)?;
    // One member, all of the archive: bytes after it are refused.
    let extra = archive.len() as u64 - gzip.stream_len();
    if extra != 0 {
        return Err(UnpackError::AfterGzip { extra });
    }
    drop(piece);
    reader.finish().map_err(UnpackError::Tar)?;
    let (files, bytes) = builder.counts();
    let record = builder.finish().map_err(UnpackError::Pack)?;
    Ok((record, Made { files, bytes, cache: None }))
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

/// Validates that a stripped relative path contains no leading/trailing slash, NUL, empty
/// segment, `.`, or `..` component, and fits within `most_path`.
fn check_stripped_rel(rel: &str, most_path: u16) -> bool {
    if rel.len() > usize::from(most_path) || rel.starts_with('/') || rel.ends_with('/') || rel.as_bytes().contains(&0) {
        return false;
    }
    for comp in rel.split('/') {
        if comp.is_empty() || comp == "." || comp == ".." {
            return false;
        }
    }
    true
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
    let inflate = Inflate { most_out: limits.most_inflated, most_ratio: limits.most_ratio, most_header: 4096 };
    let tar_limits = blaze_tar::Limits {
        most_path: u32::from(limits.pack.most_path),
        most_meta: 64 << 10,
        most_entry: limits.pack.most_bytes,
        most_total: limits.pack.most_bytes,
        most_entries: limits.pack.most_files.saturating_mul(2).saturating_add(64),
        links: Links::Inside,
    };
    let mut reader = Reader::new_in(tar_limits, alloc);
    let mut gzip = GzipDecoder::new_in(inflate, alloc);
    let mut piece: Vec<u8, Alloc<'a>> = Vec::new_in(alloc);
    let mut top_folder: Option<Vec<u8, Alloc<'a>>> = None;
    let mut fed_at = 0usize;
    let mut in_file = false;
    let mut ended = false;
    let mut files = 0u32;
    let mut total_bytes = 0u64;

    loop {
        piece.clear();
        let input = &archive[fed_at..(fed_at + PIECE).min(archive.len())];
        let fed = gzip.feed(input, &mut piece).map_err(|e| TarGzError::Unpack(UnpackError::Gzip(e)))?;
        fed_at += fed.consumed;
        let mut at = 0usize;
        while !ended && at < piece.len() {
            let step = reader.step(&piece[at..]).map_err(|e| TarGzError::Unpack(UnpackError::Tar(e)))?;
            at += step.consumed;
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
                    if entry.path.is_empty() || entry.path.starts_with('/') || entry.path.as_bytes().contains(&0) {
                        return Err(outside());
                    }
                    let (first, rest) = match entry.path.split_once('/') {
                        Some((head, tail)) => (head, tail),
                        None => (entry.path, ""),
                    };
                    if first.is_empty() || first == "." || first == ".." {
                        return Err(outside());
                    }
                    let folder = match &mut top_folder {
                        Some(saved) => {
                            let saved_str = core::str::from_utf8(saved.as_slice()).map_err(|_| outside())?;
                            if first != saved_str {
                                return Err(outside());
                            }
                            saved_str
                        }
                        slot @ None => {
                            let mut saved = Vec::new_in(alloc);
                            saved
                                .try_reserve(first.len())
                                .map_err(|e| TarGzError::Unpack(UnpackError::Alloc(e)))?;
                            saved.extend_from_slice(first.as_bytes());
                            let saved_ref = slot.insert(saved);
                            core::str::from_utf8(saved_ref.as_slice()).map_err(|_| outside())?
                        }
                    };
                    let rel = rest.trim_end_matches('/');
                    if !rel.is_empty() && !check_stripped_rel(rel, limits.pack.most_path) {
                        return Err(outside());
                    }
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
                            files = files
                                .checked_add(1)
                                .filter(|&n| n <= limits.pack.most_files)
                                .ok_or(TarGzError::Unpack(UnpackError::Pack(PackRefused::FilesOver {
                                    most: limits.pack.most_files,
                                })))?;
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
                            let stays = !target.starts_with('/')
                                && !target.as_bytes().contains(&0)
                                && (resolved == folder
                                    || resolved.strip_prefix(folder).is_some_and(|r| r.starts_with('/')));
                            if !stays || rel.is_empty() {
                                return Err(outside());
                            }
                            files = files
                                .checked_add(1)
                                .filter(|&n| n <= limits.pack.most_files)
                                .ok_or(TarGzError::Unpack(UnpackError::Pack(PackRefused::FilesOver {
                                    most: limits.pack.most_files,
                                })))?;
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
        if fed.done || input.is_empty() {
            break;
        }
    }
    gzip.finish().map_err(|e| TarGzError::Unpack(UnpackError::Gzip(e)))?;
    let extra = archive.len() as u64 - gzip.stream_len();
    if extra != 0 {
        return Err(TarGzError::Unpack(UnpackError::AfterGzip { extra }));
    }
    drop(piece);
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
struct Listed {
    path_at: u32,
    path_len: u16,
    mode: Mode,
    payload: ListedPayload,
}

/// One file of a git commit walked from an on-demand object database.
#[derive(Clone, Copy)]
struct ListedOid {
    path_at: u32,
    path_len: u16,
    mode: Mode,
    oid: Oid,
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
    let mut db = ObjectDb::new(packs, limits.git_pack, alloc).map_err(|(_, why)| UnpackError::GitStore(why))?;
    let mut listed: Vec<ListedOid, Alloc<'a>> = Vec::new_in(alloc);
    let mut names: Vec<u8, Alloc<'a>> = Vec::new_in(alloc);
    let mut no_commit = false;
    let mut store_err: Option<StoreWhy> = None;
    let mut alloc_err: Option<AllocFailure> = None;
    let mut path_overflow = false;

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
            let (Ok(path_at), Ok(path_len)) = (u32::try_from(names.len()), u16::try_from(path.len())) else {
                path_overflow = true;
                return Err(blaze_git_fetch::TreeError::new_for_store(
                    path.as_bytes(),
                    blaze_git_fetch::TreeWhy::PathOver { most: u16::MAX },
                ));
            };
            let row = ListedOid { path_at, path_len, mode, oid };
            if let Err(why) = names.try_extend_from_slice(path.as_bytes()) {
                alloc_err = Some(why);
                return Err(blaze_git_fetch::TreeError::new_for_store(
                    path.as_bytes(),
                    blaze_git_fetch::TreeWhy::Alloc(why),
                ));
            }
            if let Err(refused) = listed.try_push(row) {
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
    if path_overflow {
        return Err(UnpackError::Pack(PackRefused::Form { why: "path table offset or length overflow" }));
    }
    if no_commit {
        return Err(UnpackError::NoCommit);
    }
    if let Some(why) = store_err {
        return Err(UnpackError::GitStore(why));
    }
    walked.map_err(UnpackError::GitTree)?;

    let mut source_id = [0u8; 32];
    source_id[..20].copy_from_slice(&commit.0);
    let mut builder =
        Builder::with_sink(pack::Kind::Git, source_id, limits.pack, 0, out, alloc).map_err(UnpackError::Pack)?;
    let mut blob = Vec::new_in(alloc);
    for row in listed.iter() {
        let Ok(at) = usize::try_from(row.path_at) else {
            return Err(UnpackError::Pack(PackRefused::Form { why: "path offset overflow" }));
        };
        let end = at.saturating_add(usize::from(row.path_len));
        let Some(path_bytes) = names.get(at..end) else {
            return Err(UnpackError::Pack(PackRefused::Form { why: "path slice out of bounds" }));
        };
        let Ok(path) = core::str::from_utf8(path_bytes) else {
            return Err(UnpackError::Pack(PackRefused::Form { why: "path not utf8" }));
        };
        if row.mode == Mode::Submodule {
            builder.file(path, Mode::Submodule, &row.oid.0).map_err(UnpackError::Pack)?;
            continue;
        }
        match db.read_object(&row.oid, source, &mut blob) {
            Ok(Some(GitKind::Blob)) => {}
            Ok(Some(_)) => {
                return Err(UnpackError::GitTree(blaze_git_fetch::TreeError::new_for_store(
                    path_bytes,
                    blaze_git_fetch::TreeWhy::NotKind { oid: row.oid, want: GitKind::Blob },
                )));
            }
            Ok(None) => {
                return Err(UnpackError::GitTree(blaze_git_fetch::TreeError::new_for_store(
                    path_bytes,
                    blaze_git_fetch::TreeWhy::Missing { oid: row.oid },
                )));
            }
            Err((_, why)) => return Err(UnpackError::GitStore(why)),
        }
        builder.file(path, row.mode, &blob).map_err(UnpackError::Pack)?;
    }
    drop(blob);
    drop(listed);
    drop(names);
    let (files, data) = builder.counts();
    let record = builder.finish().map_err(UnpackError::Pack)?;
    Ok((record, Made { files, bytes: data, cache: None }))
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
    let mut index = Index::new_in(pack, limits.git_pack, alloc).map_err(UnpackError::GitPack)?;
    // The commit is the lock's id, found only if an object of the pack hashes to it.
    let root = if planted(Plant::CommitFromServer) {
        index.objects().find(|object| object.kind == GitKind::Commit).map(|object| object.oid)
    } else {
        Some(commit)
    };
    let root = match root.and_then(|root| index.find(&root)) {
        Some(found) if found.kind == GitKind::Commit => found.oid,
        _ => return Err(UnpackError::NoCommit),
    };
    // Every file listed first, so the record is sized exactly before a byte is written.
    let mut listed: Vec<Listed, Alloc<'a>> = Vec::new_in(alloc);
    let mut names: Vec<u8, Alloc<'a>> = Vec::new_in(alloc);
    let mut total = 0u64;
    let mut failed: Option<AllocFailure> = None;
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
            (_, None) | (GitMode::Submodule, Some(_)) => return,
        };
        let row = Listed { path_at: names.len() as u32, path_len: file.path.len() as u16, mode, payload };
        total = total.saturating_add(size);
        if let Err(why) = names.try_extend_from_slice(file.path.as_bytes()) {
            failed = Some(why);
        } else if let Err(refused) = listed.try_push(row) {
            failed = Some(refused.why);
        }
    })
    .map_err(UnpackError::GitTree)?;
    if let Some(why) = failed {
        return Err(UnpackError::Alloc(why));
    }
    let mut source = [0u8; 32];
    source[..20].copy_from_slice(&commit.0);
    let mut builder =
        Builder::with_sink(pack::Kind::Git, source, limits.pack, total, out, alloc).map_err(UnpackError::Pack)?;
    for row in listed.iter() {
        let at = row.path_at as usize;
        let path = core::str::from_utf8(&names[at..at + usize::from(row.path_len)]).expect("joined `str`s, cut at their ends");
        match row.payload {
            ListedPayload::Blob(object) => {
                let slot = builder.slot(path, row.mode, object.size).map_err(UnpackError::Pack)?;
                index.read(object, slot).map_err(UnpackError::GitPack)?;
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
    let (files, data) = builder.counts();
    let record = builder.finish().map_err(UnpackError::Pack)?;
    Ok((record, Made { files, bytes: data, cache: Some(cache) }))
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
    blaze_git_fetch::fetched_pack(answer, most_pack, &mut bytes).map_err(UnpackError::GitAnswer)?;
    let made = git_pack_record_in(commit, &bytes, limits, out, alloc);
    drop(bytes);
    made
}
