//! A workspace member proc-macro crate's files, whole, as one leaf row (piece
//! member-macro-module-2; rules 10, 21 and 65).
//!
//! A member macro crate's module is keyed by `files <sha256>`: `blaze_proc_macro::module::
//! files_digest` over every regular file of its folder the one package rule takes
//! (blaze-build-script `served::in_package`: no VCS entry, no `target` or `.blaze` folder at the
//! crate's root), each by its package-relative path and its bytes. That digest has one home,
//! blaze-proc-macro's, and the bootstrap builder computes the same one for a path package
//! (scripts/src/bin/proc_macro_modules.rs `Origin::Path`).
//!
//! The command reads it here, through the effect layer (the checkout's `Dir` and the command's
//! `Cx`), and keeps it as a [`LeafKind::MacroFiles`] row: the row's id IS the digest. The layout
//! reads one such row per member macro crate (units.rs `lay`), so the digest is in the units'
//! source, hence in the dependency graph's source and in every `MacroModule` part's source: an
//! edit of any file of the crate moves the module lookup's key, and a module found for the old
//! files is never used for the new ones. The `MacroModule` task takes the digest from the row
//! (`blaze_world::procs::identify_files`) and reads no file again.
//!
//! Beside the digest row the layout keeps one [`LeafKind::MacroFile`] row a file (its stamp and
//! id, from the same read as the digest) and one [`LeafKind::MacroFolder`] row a folder (its
//! stamp and the listing of what the digest walks), by the sweep's one stamp mechanism
//! (sweep.rs `look`, `dir_stamp`, `listing_id`; piece member-macro-stamp, rule 77). The sweep
//! follows those as it follows manifests and listings, and the digest row stands while they all
//! do ([`proven`]): an unchanged crate costs one stat a file and a folder and no read; a file
//! touched with the same bytes is read once and the digest stands; an edit, or a file made or
//! removed, moves a row, and the layout reads the crate whole once (rule 21).

use std::alloc::Global;
use std::string::String;

use blaze_build_script::served::{InPackage, in_package};
use blaze_ids::ContentId;
use bstd::cx::Cx;
use bstd::fs::{Dir, EntryKind, ReadWrite};
use bstd::mem::{Bytes, Frame};
use bstd::path::Path;

use blaze_build_script::guarded::GuardedVec;


use crate::CliError;
use crate::sweep::{ABSENT, Leaf, LeafKind, Listing, Plant, Rows, Stamp, Stamps, dir_stamp, listing_id, look};

/// Why a member macro crate's files could not be read whole: each names the path, relative to
/// the checkout.
#[derive(Debug)]
pub enum MacroFilesError {
    /// An entry whose kind the listing could not tell, or that went between the listing and its
    /// read: the crate changed while it was read, or the file system does not say.
    Kind { at: String },
    /// A folder beneath the crate's that went while the crate was read.
    Gone { at: String },
    /// A required digest input is absent from the verified checkout.
    MissingInput { at: String },
    /// A virtual checkout read stopped before returning all bytes.
    ReadStopped { at: String, why: bstd::Stopped },
    /// The digest blaze-proc-macro made is not 64 hex digits (its form changed).
    Digest { dir: String },
}

impl core::fmt::Display for MacroFilesError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            MacroFilesError::Kind { at } => write!(f, "`{at}`, a file of a member proc-macro crate, is neither a file nor a folder as listed (it changed while read, or the file system does not say): the crate's module key covers every file (macro_files.rs)"),
            MacroFilesError::Gone { at } => write!(f, "the folder `{at}` of a member proc-macro crate went while the crate was read (macro_files.rs)"),
            MacroFilesError::MissingInput { at } => write!(f, "required module digest input `{at}` is missing"),
            MacroFilesError::ReadStopped { at, why } => write!(f, "reading module digest input `{at}`: {why}"),
            MacroFilesError::Digest { dir } => write!(f, "the files digest of the member proc-macro crate at `{dir}` is not 64 hex digits (macro_files.rs)"),
        }
    }
}

/// `rel` beneath the member folder `dir`, relative to the checkout.
fn under(dir: &str, rel: &str) -> String {
    match (dir.is_empty(), rel.is_empty()) {
        (true, _) => String::from(rel),
        (false, true) => String::from(dir),
        (false, false) => std::format!("{dir}/{rel}"),
    }
}

/// The entries of the folder `at` (relative to the checkout, "" for its root; `place`: the
/// macro crate's own folder or one beneath it) that the files digest walks, in name order
/// (bstd's `Dir::entries` sorts them): each folder and regular file the one package rule takes
/// (blaze-build-script `served::in_package`, as `blaze_proc_macro::module::package_files`
/// walks). A link and a device are left out, as `package_files` leaves them out; an entry
/// whose kind the listing cannot tell is refused by name. `None` when no folder is there.
pub(crate) fn walked<'f, #[blaze::linear] P: bstd::fs::Rights>(cx: &Cx, root: &Dir<P>, at: &str, place: InPackage, frame: &'f Frame) -> Result<Option<Listing<'f>>, CliError> {
    let arena = frame.arena();
    let mut listing = Listing::new(&arena);
    if let Some(tree) = crate::source_tree::active_source_tree().filter(|tree| !tree.has_disk_backing()) {
        match tree.list_dir(at) {
            crate::source_tree::Lookup::Hit(Some(entries)) => {
                for (name, is_dir) in entries {
                    if in_package(name.as_bytes(), is_dir, place) {
                        listing.try_push(&arena, &name, is_dir)?;
                    }
                }
                return Ok(Some(listing));
            }
            crate::source_tree::Lookup::Hit(None) => return Ok(None),
            crate::source_tree::Lookup::Miss => return Err(CliError::MacroFiles(MacroFilesError::Gone { at: String::from(at) })),
        }
    }
    let listed = match at.is_empty() {
        true => root.own_entries(cx)?,
        false => match root.entries(cx, &Path::new(at)?)? {
            Some(listed) => listed,
            None => return Ok(None),
        },
    };
    for i in 0..listed.len() {
        let name = listed.name(i);
        let is_dir = match listed.kind(i) {
            EntryKind::Dir => true,
            EntryKind::File => false,
            EntryKind::Link | EntryKind::Other => continue,
            EntryKind::Unknown | EntryKind::Gone => return Err(CliError::MacroFiles(MacroFilesError::Kind { at: under(at, name) })),
        };
        if !in_package(name.as_bytes(), is_dir, place) {
            continue;
        }
        listing.try_push(&arena, name, is_dir)?;
    }
    Ok(Some(listing))
}

/// A [`LeafKind::MacroFolder`] row today: `old`'s id kept, no listing, when the folder's settled
/// stamp equals `old`'s; else listed again ([`walked`], [`listing_id`]; `place`: the crate's own
/// folder, whose row's path is its `MacroFiles` row's, or one beneath it); absent when no folder
/// is there. The stat comes before the listing: an entry made after it moves the stamp the next
/// sweep sees.
#[expect(clippy::too_many_arguments, reason = "the sweep's handles, the row and where it is in its crate")]
pub(crate) fn folder_now(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    stamps: &impl Stamps,
    plant: Plant,
    dir: &str,
    place: InPackage,
    old: Option<&Leaf>,
    frame: &Frame,
) -> Result<(u8, Option<Stamp>, ContentId), CliError> {
    let Some(stamp) = dir_stamp(cx, root, stamps, plant, dir)? else {
        return Ok((ABSENT, None, ContentId([0; 32])));
    };
    let kept = old.filter(|old| !old.absent()).and_then(|old| old.stamp.map(|was| (was, old.id)));
    if let (Some(now), Some((was, id))) = (stamp, kept) {
        if now == was {
            return Ok((0, Some(now), id));
        }
    }
    let entries = walked(cx, root, dir, place, frame)?;
    let (flags, id) = listing_id(entries.as_ref().map(Listing::entries));
    Ok((flags, stamp.filter(|_| flags & ABSENT == 0), id))
}

/// Whether `path` is the folder `dir` or beneath it ("" is the checkout's root: everything).
fn beneath(dir: &str, path: &str) -> bool {
    dir.is_empty() || path == dir || path.strip_prefix(dir).map_or(false, |rest| rest.starts_with('/'))
}

/// Whether the [`LeafKind::MacroFiles`] row of the crate at `dir` stands today, with no file of
/// it read: its folder's own [`LeafKind::MacroFolder`] row is in the table, and no
/// [`LeafKind::MacroFile`] or [`LeafKind::MacroFolder`] row beneath `dir` changed (`now` against
/// `was`, the sweep's rows today and in the table, index by index). Sound because the layout
/// wrote the digest and those rows from one read of each file ([`read_row`]): equal ids and
/// equal listings are equal bytes under equal paths, so an equal digest. A row beneath `dir`
/// that is another crate's (a nested member) can only make it not stand: the safe side.
pub(crate) fn proven(now: &Rows<'_>, was: &[(u8, ContentId)], dir: &str) -> bool {
    let mut own = false;
    for (i, leaf) in now.rows.iter().enumerate() {
        if !matches!(leaf.kind, LeafKind::MacroFile | LeafKind::MacroFolder) {
            continue;
        }
        let path = now.path(leaf);
        if !beneath(dir, path) {
            continue;
        }
        own |= leaf.kind == LeafKind::MacroFolder && path == dir;
        if was.get(i) != Some(&leaf.state()) {
            return false;
        }
    }
    own
}

/// The 32 bytes of a SHA-256 written as 64 hex digits; `None` for any other text.
fn digest_bytes(hex: &str) -> Option<[u8; 32]> {
    let text = hex.as_bytes();
    if text.len() != 64 {
        return None;
    }
    let digit = |b: u8| match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        _ => None,
    };
    let mut out = [0u8; 32];
    for (byte, pair) in out.iter_mut().zip(text.chunks_exact(2)) {
        let &[hi, lo] = pair else { return None };
        *byte = digit(hi)? << 4 | digit(lo)?;
    }
    Some(out)
}

/// The row's id as the hex `blaze_proc_macro::module::files_digest` wrote: what a path macro
/// crate's module identity holds (`blaze_world::procs::identify_files`).
pub(crate) fn files_hex(id: &ContentId) -> String {
    use core::fmt::Write as _;
    let mut out = String::with_capacity(64);
    let _ = write!(out, "{}", blaze_hex::Hex(&id.0));
    out
}

/// The rows of the member macro crate at `dir` (relative to the checkout, "" for its root), onto
/// `rows`: one [`LeafKind::MacroFolder`] row a folder the digest walks (its stamp before its
/// listing), one [`LeafKind::MacroFile`] row a file (its stamp before its read, by `look`), and
/// the [`LeafKind::MacroFiles`] row whose id is `blaze_proc_macro::module::files_digest` of the
/// very bytes those ids are of; an absent folder row and an absent digest row when no folder is
/// there. Walked with a work list of folders, by the rules `package_files` walks by.
pub(crate) fn read_row(cx: &Cx, root: &Dir<ReadWrite>, stamps: &impl Stamps, dir: &str, rows: &mut Rows<'_>, frame: &Frame) -> Result<(), CliError> {
    read_row_with_flags(cx, root, stamps, dir, 0, rows, frame)
}

/// Like [`read_row`], tagging every emitted `MacroFolder`, `MacroFile`, and `MacroFiles` row
/// with `extra_flags` (e.g. [`crate::sweep::POST_GRAPH_MACRO`] for post-graph registry/git
/// proc-macro path closures kept out of `units_source` and `layout_moved`). Streams files in
/// sorted path order through a single reused frame buffer into [`blaze_proc_macro::module::FilesHasher`]
/// with zero global-heap copies of file contents.
pub(crate) fn read_row_with_flags(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    stamps: &impl Stamps,
    dir: &str,
    extra_flags: u8,
    rows: &mut Rows<'_>,
    frame: &Frame,
) -> Result<(), CliError> {
    let cx = cx.span("macro files: read a member proc-macro crate's files whole, each with its stamp");
    let mut folders: GuardedVec<'_, blaze_own::String<&Frame>> = GuardedVec::new_in(blaze_own::Alloc::of(frame));
    let mut rel_paths: GuardedVec<'_, blaze_own::String<&Frame>> = GuardedVec::new_in(blaze_own::Alloc::of(frame));
    folders.push(blaze_own::String::new_in(frame));
    while let Some(rel) = folders.pop() {
        let at = under_in(dir, rel.as_str(), frame);
        let stamp = dir_stamp(&cx, root, stamps, Plant::None, at.as_str())?;
        let listed = match stamp {
            Some(_) => walked(&cx, root, at.as_str(), if rel.is_empty() { InPackage::Root } else { InPackage::Beneath }, frame)?,
            None => None,
        };
        let Some(listed) = listed else {
            if rel.is_empty() {
                rows.push(LeafKind::MacroFolder, ABSENT | extra_flags, dir, None, ContentId([0; 32]));
                rows.push(LeafKind::MacroFiles, ABSENT | extra_flags, dir, None, ContentId([0; 32]));
                return Ok(());
            }
            return Err(CliError::MacroFiles(MacroFilesError::Gone { at: String::from(at.as_str()) }));
        };
        let (flags, id) = listing_id(Some(listed.entries()));
        rows.push(LeafKind::MacroFolder, flags | extra_flags, at.as_str(), stamp.flatten(), id);
        for (name, is_dir) in listed.entries() {
            let entry = if rel.is_empty() {
                blaze_own::String::from_str_in(name, frame)
            } else {
                let mut s = blaze_own::String::with_capacity_in(rel.len() + 1 + name.len(), frame);
                s.push_str(rel.as_str());
                s.push('/');
                s.push_str(name);
                s
            };
            if is_dir {
                folders.push(entry);
            } else {
                rel_paths.push(entry);
            }
        }
    }
    rel_paths.sort_unstable_by(|a, b| a.as_bytes().cmp(b.as_bytes()));
    let mut hasher = blaze_proc_macro::module::FilesHasher::new();
    let mut bytes = Bytes::new_in(frame, "a member proc-macro crate's file");
    for entry in rel_paths.iter() {
        let path = under_in(dir, entry.as_str(), frame);
        bytes.clear();
        let Some((stamp, id)) = look(&cx, root, stamps, Plant::None, path.as_str(), None, &mut bytes)? else {
            return Err(CliError::MacroFiles(MacroFilesError::Kind { at: String::from(path.as_str()) }));
        };
        rows.push(LeafKind::MacroFile, extra_flags, path.as_str(), stamp, id);
        hasher.update_file(entry.as_str(), bytes.as_slice());
    }
    let hex = hasher.finish_hex_in(frame);
    let Some(digest) = digest_bytes(hex.as_str()) else {
        return Err(CliError::MacroFiles(MacroFilesError::Digest { dir: String::from(dir) }));
    };
    rows.push(LeafKind::MacroFiles, extra_flags, dir, None, ContentId(digest));
    Ok(())
}

/// The digest of the member at `dir` as this command's rows hold it, in hex; `None` when no
/// present row names it.
pub(crate) fn member_hex(rows: &Rows<'_>, dir: &str) -> Option<String> {
    rows.of(LeafKind::MacroFiles).find(|leaf| !leaf.absent() && rows.path(leaf) == dir).map(|leaf| files_hex(&leaf.id))
}

const MACRO_FILES_DIGEST_DOMAIN: &str = "blaze-cli macro files digest 2";

/// Copy a proven-unchanged `dir`'s `MacroFiles`, `MacroFile`, and `MacroFolder` rows from
/// `followed` into `to` (tagged with [`crate::sweep::POST_GRAPH_MACRO`]) with zero filesystem
/// I/O (rules 74 & 77). Returns `false` when `followed` holds no present, unchanged `MacroFiles`
/// row for `dir` (so edited post-graph dirs are re-read fresh even under `Stood` graph read-back).
pub(crate) fn copy_standing_rows(followed: &crate::sweep::Followed<'_>, dir: &str, to: &mut Rows<'_>, frame: &Frame) -> bool {
    let from = &followed.now;
    let stands = from
        .rows
        .iter()
        .enumerate()
        .any(|(i, leaf)| leaf.kind == LeafKind::MacroFiles && !leaf.absent() && !followed.changed(i) && from.path(leaf) == dir);
    if !stands {
        return false;
    }
    let mut existing: blaze_own::BTreeSet<(LeafKind, &str), &Frame> = blaze_own::BTreeSet::new_in(frame);
    for leaf in to.rows.iter() {
        if matches!(leaf.kind, LeafKind::MacroFiles | LeafKind::MacroFile | LeafKind::MacroFolder) {
            existing.insert((leaf.kind, to.path(leaf)));
        }
    }
    let mut pending = GuardedVec::new_in(blaze_own::Alloc::of(frame));
    for leaf in from.rows.iter() {
        let path = from.path(leaf);
        let included = match leaf.kind {
            LeafKind::MacroFiles => path == dir,
            LeafKind::MacroFile | LeafKind::MacroFolder => beneath(dir, path),
            LeafKind::Slot | LeafKind::Manifest | LeafKind::Listing | LeafKind::HomeListing
            | LeafKind::ScriptFile | LeafKind::ScriptListing | LeafKind::ScriptStat
            | LeafKind::ScriptGit | LeafKind::DepProbes => false,
        };
        if !included { continue; }
        if existing.insert((leaf.kind, path)) {
            pending.push((leaf.kind, leaf.flags | crate::sweep::POST_GRAPH_MACRO, path, leaf.stamp, leaf.id));
        }
    }
    for (kind, flags, path, stamp, id) in pending.iter().copied() {
        to.push(kind, flags, path, stamp, id);
    }
    true
}

/// All present `LeafKind::MacroFiles` rows in `rows`, sorted and deduplicated by path, for
/// O(log N) per-closure digests ([`closure_digest`]).
pub(crate) fn present_macro_files<'r, 'f>(rows: &'r Rows<'_>, frame: &'f Frame) -> GuardedVec<'f, (&'r str, ContentId)> {
    let mut entries = GuardedVec::new_in(frame.arena().alloc());
    for leaf in rows.of(LeafKind::MacroFiles) {
        if !leaf.absent() {
            entries.push((rows.path(leaf), leaf.id));
        }
    }
    entries.sort_unstable_by(|a, b| a.0.cmp(b.0));
    entries.dedup_by(|a, b| a.0 == b.0);
    entries
}

/// The closure files digest of a proc-macro crate with no checkout path dependencies.
pub(crate) fn empty_closure_digest() -> ContentId {
    blaze_ids::Hasher::new(MACRO_FILES_DIGEST_DOMAIN).finish()
}

/// Deterministic digest of the `LeafKind::MacroFiles` rows for `dirs` (sorted, deduplicated),
/// scoped to a single proc-macro crate's `Cargo.lock` closure so editing a patched path
/// dependency only invalidates proc-macros whose closure reaches it (rules 21, 25, 60).
pub(crate) fn closure_digest(present: &[(&str, ContentId)], dirs: &[&str]) -> ContentId {
    let mut h = blaze_ids::Hasher::new(MACRO_FILES_DIGEST_DOMAIN);
    for &dir in dirs.iter() {
        if let Ok(at) = present.binary_search_by(|(path, _)| (*path).cmp(dir)) {
            if let Some((_, id)) = present.get(at) {
                h.part(dir.as_bytes()).update(&id.0);
            }
        }
    }
    h.finish()
}

/// Records `LeafKind::MacroFile` rows for the build-script files of the member/path package at
/// `dir` (whose package-relative script root is `script_root`, e.g. `build.rs` or `build/main.rs`):
/// `script_root`, top-level `*.rs` in `dir`, and any `*.rs` under `script_root`'s parent dir when
/// that dir is neither `""` nor `"src"`. Never touches `src/*.rs`, so editing library/binary code
/// does not move `units_source` (rule 60), while editing `build.rs` moves `units_source` and
/// invalidates the build-script module key (rule 21).
pub(crate) fn read_script_files(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    stamps: &impl Stamps,
    dir: &str,
    script_root: &str,
    rows: &mut Rows<'_>,
    frame: &Frame,
) -> Result<(), CliError> {
    let cx = cx.span("macro files: read a member build script's files with their stamps");
    let mut bytes = Bytes::new_in(frame, "a member build script's file");
    let mut seen: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let mut record_file = |rel: &str, rows: &mut Rows<'_>| -> Result<(), CliError> {
        let norm = rel.trim_start_matches("./");
        if norm.is_empty() || !seen.insert(String::from(norm)) {
            return Ok(());
        }
        let path = under(dir, norm);
        if let Some((stamp, id)) = look(&cx, root, stamps, Plant::None, &path, None, &mut bytes)? {
            rows.push(LeafKind::MacroFile, 0, &path, stamp, id);
        }
        Ok(())
    };
    record_file(script_root, rows)?;
    if let Some(listed) = walked(&cx, root, dir, InPackage::Root, frame)? {
        for (name, is_dir) in listed.entries() {
            if !is_dir && edition::is_source_path(name) {
                record_file(name, rows)?;
            }
        }
    }
    let script_rel = script_root.trim_start_matches("./");
    if let Some((parent, _)) = script_rel.rsplit_once('/').filter(|(parent, _)| {
        !parent.is_empty() && *parent != "src" && !parent.starts_with("src/")
    }) {
        let mut stack: std::vec::Vec<String, Global> = std::vec::Vec::new_in(Global);
        stack.push(String::from(parent));
        while let Some(dir_rel) = stack.pop() {
            let at = under(dir, &dir_rel);
            let stamp = dir_stamp(&cx, root, stamps, Plant::None, &at)?;
            let Some(listed) = (match stamp {
                Some(_) => walked(&cx, root, &at, InPackage::Beneath, frame)?,
                None => None,
            }) else {
                continue;
            };
            let (flags, id) = listing_id(Some(listed.entries()));
            rows.push(LeafKind::MacroFolder, flags, &at, stamp.flatten(), id);
            for (name, is_dir) in listed.entries() {
                let child = std::format!("{dir_rel}/{name}");
                if is_dir {
                    stack.push(child);
                } else if edition::is_source_path(name) {
                    record_file(&child, rows)?;
                }
            }
        }
    }
    Ok(())
}

/// `rel` beneath the member folder `dir`, relative to the checkout, allocated in `frame`.
fn under_in<'f>(dir: &str, rel: &str, frame: &'f Frame) -> blaze_own::String<&'f Frame> {
    let mut out = blaze_own::String::with_capacity_in(dir.len() + rel.len() + 1, frame);
    match (dir.is_empty(), rel.is_empty()) {
        (true, _) => out.push_str(rel),
        (false, true) => out.push_str(dir),
        (false, false) => {
            out.push_str(dir);
            out.push('/');
            out.push_str(rel);
        }
    }
    out
}

/// Read a digest input from the same checkout view as the folder walk. On a remote checkout
/// the anchor contains only metadata. Missing inputs must never produce a partial digest.
fn digest_input(cx: &Cx, root: &Dir<bstd::fs::ReadOnly>, path: &str, bytes: &mut Bytes<'_>) -> Result<(), CliError> {
    let path = Path::new(path)?;
    bytes.clear();
    if let Some(tree) = crate::source_tree::active_source_tree().filter(|tree| !tree.has_disk_backing()) {
        let read = tree.read_file(path.as_str(), bytes)
            .map_err(|why| CliError::MacroFiles(MacroFilesError::ReadStopped { at: String::from(path.as_str()), why }))?;
        return match read {
            crate::source_tree::Lookup::Hit(Some(_)) => Ok(()),
            crate::source_tree::Lookup::Hit(None) | crate::source_tree::Lookup::Miss => {
                Err(CliError::MacroFiles(MacroFilesError::MissingInput { at: String::from(path.as_str()) }))
            }
        };
    }
    root.read_all(cx, &path, bytes)?;
    Ok(())
}

fn digest_listing<'f>(
    cx: &Cx,
    root: &Dir<bstd::fs::ReadOnly>,
    at: &str,
    place: InPackage,
    scratch: &'f Frame,
) -> Result<Listing<'f>, CliError> {
    walked(cx, root, at, place, scratch)?
        .ok_or_else(|| CliError::MacroFiles(MacroFilesError::MissingInput { at: String::from(at) }))
}

/// Computes the exact same `files <sha256>` digest as `blaze_proc_macro::script_unit::script_files_digest`
/// through the sans-IO checkout `Dir<ReadOnly>` (so simulated test worlds and on-disk checkouts
/// produce identical digests). Streams one file at a time through a single reused frame buffer into
/// [`blaze_proc_macro::module::FilesHasher`], allocating zero bytes of file data on the global heap.
pub(crate) fn script_files_digest_in_dir<'f>(
    cx: &Cx,
    root: &Dir<bstd::fs::ReadOnly>,
    dir: &str,
    script_root: &str,
    out_frame: &'f Frame,
    scratch: &Frame,
) -> Result<&'f str, CliError> {
    let mut rel_paths: GuardedVec<'_, blaze_own::String<&Frame>> = GuardedVec::new_in(blaze_own::Alloc::of(scratch));
    let mut add_path = |rel: &str| {
        let norm = rel.trim_start_matches("./");
        if !norm.is_empty() {
            rel_paths.push(blaze_own::String::from_str_in(norm, scratch));
        }
    };
    add_path("Cargo.toml");
    add_path(script_root);
    let listed = digest_listing(cx, root, dir, InPackage::Root, scratch)?;
    for (name, is_dir) in listed.entries() {
        if !is_dir && edition::is_source_path(name) {
            add_path(name);
        }
    }
    let script_rel = script_root.trim_start_matches("./");
    if let Some((parent, _)) = script_rel.rsplit_once('/').filter(|(parent, _)| {
        !parent.is_empty() && *parent != "src" && !parent.starts_with("src/")
    }) {
        let mut stack: GuardedVec<'_, blaze_own::String<&Frame>> = GuardedVec::new_in(blaze_own::Alloc::of(scratch));
        stack.push(blaze_own::String::from_str_in(parent, scratch));
        while let Some(dir_rel) = stack.pop() {
            let at = under_in(dir, dir_rel.as_str(), scratch);
            let listed = digest_listing(cx, root, at.as_str(), InPackage::Beneath, scratch)?;
            for (name, is_dir) in listed.entries() {
                let mut child = blaze_own::String::with_capacity_in(dir_rel.len() + 1 + name.len(), scratch);
                child.push_str(dir_rel.as_str());
                child.push('/');
                child.push_str(name);
                if is_dir {
                    stack.push(child);
                } else if edition::is_source_path(name) {
                    add_path(child.as_str());
                }
            }
        }
    }
    rel_paths.sort_unstable_by(|a, b| a.as_bytes().cmp(b.as_bytes()));
    rel_paths.dedup_by(|a, b| a.as_str() == b.as_str());
    let mut hasher = blaze_proc_macro::module::FilesHasher::new();
    let mut bytes = Bytes::new_in(scratch, "script files digest read");
    for norm in rel_paths.iter() {
        let path = under_in(dir, norm.as_str(), scratch);
        digest_input(cx, root, path.as_str(), &mut bytes)?;
        hasher.update_file(norm.as_str(), bytes.as_slice());
    }
    let hex = hasher.finish_hex_in(scratch);
    Ok(out_frame.alloc_str(hex.as_str()))
}

/// Computes the exact same package-wide `files_digest` as `blaze_proc_macro::module::package_files`
/// through the sans-IO checkout `Dir<ReadOnly>`, used for path build-dependencies and path
/// proc-macro dependencies (rule 21). Collects & sorts relative paths in `scratch`, then streams
/// one file at a time into a single reused frame buffer feeding [`blaze_proc_macro::module::FilesHasher`]
/// with zero bytes of file data allocated on the global heap.
pub(crate) fn package_files_digest_in_dir<'f>(
    cx: &Cx,
    root: &Dir<bstd::fs::ReadOnly>,
    dir: &str,
    out_frame: &'f Frame,
    scratch: &Frame,
) -> Result<&'f str, CliError> {
    let mut rel_paths: GuardedVec<'_, blaze_own::String<&Frame>> = GuardedVec::new_in(blaze_own::Alloc::of(scratch));
    let mut folders: GuardedVec<'_, blaze_own::String<&Frame>> = GuardedVec::new_in(blaze_own::Alloc::of(scratch));
    folders.push(blaze_own::String::new_in(scratch));
    while let Some(rel) = folders.pop() {
        let at = under_in(dir, rel.as_str(), scratch);
        let place = if rel.is_empty() { InPackage::Root } else { InPackage::Beneath };
        let listed = digest_listing(cx, root, at.as_str(), place, scratch)?;
        for (name, is_dir) in listed.entries() {
            let entry = if rel.is_empty() {
                blaze_own::String::from_str_in(name, scratch)
            } else {
                let mut s = blaze_own::String::with_capacity_in(rel.len() + 1 + name.len(), scratch);
                s.push_str(rel.as_str());
                s.push('/');
                s.push_str(name);
                s
            };
            if is_dir {
                folders.push(entry);
            } else {
                rel_paths.push(entry);
            }
        }
    }
    rel_paths.sort_unstable_by(|a, b| a.as_bytes().cmp(b.as_bytes()));
    let mut hasher = blaze_proc_macro::module::FilesHasher::new();
    let mut bytes = Bytes::new_in(scratch, "package files digest read");
    for entry in rel_paths.iter() {
        let path = under_in(dir, entry.as_str(), scratch);
        digest_input(cx, root, path.as_str(), &mut bytes)?;
        hasher.update_file(entry.as_str(), bytes.as_slice());
    }
    let hex = hasher.finish_hex_in(scratch);
    Ok(out_frame.alloc_str(hex.as_str()))
}

#[cfg(test)]
mod stamp_tests;

#[cfg(test)]
mod tests {
    use super::{
        CliError, ContentId, Frame, Global, GuardedVec, MacroFilesError, Path, Rows, String,
        digest_bytes, files_hex, member_hex, package_files_digest_in_dir, read_row,
        script_files_digest_in_dir,
    };

    /// The row's id is the very digest blaze-proc-macro writes: hex out of it and back gives the
    /// same text, so `identify_files` keys by the bootstrap builder's digest.
    /// Prints nothing; passes as `.. macro_files::tests::the_row_id_is_the_files_digest ... ok`.
    #[test]
    fn the_row_id_is_the_files_digest() {
        let mut files: std::vec::Vec<(String, std::vec::Vec<u8, Global>), Global> = std::vec::Vec::new_in(Global);
        let mut lib = std::vec::Vec::new_in(Global);
        lib.extend_from_slice(b"#[proc_macro]\npub fn same(input: TokenStream) -> TokenStream { input }\n");
        files.push((String::from("src/lib.rs"), lib));
        let hex = blaze_proc_macro::module::files_digest(&mut files);
        let id = ContentId(digest_bytes(&hex).expect("64 hex digits"));
        assert_eq!(files_hex(&id), hex);
        assert_eq!(digest_bytes("not hex"), None);
    }

    #[test]
    fn streaming_in_dir_digests_match_exact_wire_format() {
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(42, bstd::io::Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, 4 << 20).expect("cx");
        let fs = io.need_fs().expect("fs");
        let root_rw = fs.open_dir(&cx, &Path::new("ws").expect("ws")).expect("open ws");
        let write = |rel: &str, data: &[u8]| {
            root_rw
                .publish(&cx, &Path::new(rel).expect("path"), bstd::fs::Content::bytes(data), bstd::fs::Durable::No)
                .expect("write");
        };
        write("pkg/Cargo.toml", b"[package]\nname = \"pkg\"\n");
        write("pkg/build/main.rs", b"mod aux; fn main() {}\n");
        write("pkg/build/aux.rs", b"pub const N: usize = 7;\n");
        write("pkg/build/.git/ignored.rs", b"ignored");
        write("pkg/extra.rs", b"// top-level rs\n");
        write("pkg/src/lib.rs", b"pub fn lib() {}\n");
        write("pkg/target/out.bin", b"excluded by in_package");

        let h = blaze_own::testing::heap();
        let wire_oracle = |entries: &[(&str, &[u8])]| -> String {
            let mut sorted = entries.to_vec();
            sorted.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
            let mut wire = GuardedVec::new_in(h.alloc());
            for (p, b) in sorted {
                wire.extend_from_slice(p.as_bytes());
                wire.push(0);
                wire.extend_from_slice(&u64::try_from(b.len()).expect("file length").to_le_bytes());
                wire.extend_from_slice(b);
            }
            blaze_proc_macro::module::sha256_hex(wire.as_slice())
        };

        let out_frame = Frame::new(bstd::mem::Tag::Other).expect("out_frame");
        let scratch = Frame::new(bstd::mem::Tag::Other).expect("scratch");
        let root_ro = root_rw.read_only();

        let pkg_got = package_files_digest_in_dir(&cx, &root_ro, "pkg", &out_frame, &scratch).expect("pkg digest");
        let pkg_want = wire_oracle(&[
            ("Cargo.toml", b"[package]\nname = \"pkg\"\n"),
            ("build/aux.rs", b"pub const N: usize = 7;\n"),
            ("build/main.rs", b"mod aux; fn main() {}\n"),
            ("extra.rs", b"// top-level rs\n"),
            ("src/lib.rs", b"pub fn lib() {}\n"),
        ]);
        assert_eq!(pkg_got, pkg_want, "streaming package_files_digest_in_dir must match exact wire digest");

        let script_got = script_files_digest_in_dir(&cx, &root_ro, "pkg", "./build/main.rs", &out_frame, &scratch).expect("script digest");
        let script_want = wire_oracle(&[
            ("Cargo.toml", b"[package]\nname = \"pkg\"\n"),
            ("build/aux.rs", b"pub const N: usize = 7;\n"),
            ("build/main.rs", b"mod aux; fn main() {}\n"),
            ("extra.rs", b"// top-level rs\n"),
        ]);
        assert_eq!(script_got, script_want, "streaming script_files_digest_in_dir must match exact wire digest");

        // A GitHub checkout has only an anchor on disk. Its virtual checkout must give the
        // same module key, including sibling sources discovered by the directory walk.
        let tree = std::sync::Arc::new(crate::source_tree::SourceTree::new_virtual(h));
        tree.apply_workspace_edit("Cargo.toml", b"[package]\nname = \"pkg\"\n", None).expect("manifest");
        tree.apply_workspace_edit("build/main.rs", b"mod aux; fn main() {}\n", None).expect("script");
        tree.apply_workspace_edit("build/aux.rs", b"pub const N: usize = 7;\n", None).expect("helper");
        tree.apply_workspace_edit("extra.rs", b"// top-level rs\n", None).expect("extra");
        tree.apply_workspace_edit("src/lib.rs", b"pub fn lib() {}\n", None).expect("library");
        let _guard = crate::source_tree::ActiveSourceTreeGuard::enter(Some(tree));
        assert_eq!(script_files_digest_in_dir(&cx, &root_ro, "", "./build/main.rs", &out_frame, &scratch).expect("virtual script"), script_got);
        assert_eq!(package_files_digest_in_dir(&cx, &root_ro, "", &out_frame, &scratch).expect("virtual package"), pkg_got);
        fn assert_missing(expected: &str, digest: Result<&str, CliError>) {
            match digest {
                Err(CliError::MacroFiles(MacroFilesError::MissingInput { at })) => assert_eq!(at, expected),
                Err(error) => panic!("unexpected digest error for {expected}: {error}"),
                Ok(_) => panic!("computed digest for missing input {expected}"),
            }
        }
        assert_missing("missing.rs", script_files_digest_in_dir(&cx, &root_ro, "", "missing.rs", &out_frame, &scratch));
        assert_missing("missing", package_files_digest_in_dir(&cx, &root_ro, "missing", &out_frame, &scratch));
    }

    #[test]
    fn resettable_io_scratch_reclaims_traversal_and_file_buffers_across_packages() {
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(43, bstd::io::Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, 4 << 20).expect("cx");
        let fs = io.need_fs().expect("fs");
        let root_rw = fs.open_dir(&cx, &Path::new("ws").expect("ws")).expect("open ws");
        let big = std::vec![b'x'; 64 * 1024];
        for i in 0..8usize {
            let p = std::format!("pkg{i}/src/blob.rs");
            root_rw
                .publish(&cx, &Path::new(&p).expect("path"), bstd::fs::Content::bytes(&big), bstd::fs::Durable::No)
                .expect("write");
        }
        let out_frame = Frame::new(bstd::mem::Tag::Other).expect("out_frame");
        let mut io_scratch = Frame::new(bstd::mem::Tag::Other).expect("io_scratch");
        let root_ro = root_rw.read_only();
        let h = blaze_own::testing::heap();
        let mut digests = GuardedVec::new_in(h.alloc());
        for i in 0..8usize {
            let dir = std::format!("pkg{i}");
            let hex = package_files_digest_in_dir(&cx, &root_ro, &dir, &out_frame, &io_scratch).expect("digest");
            digests.push(hex);
            assert!(io_scratch.used() > 0, "io_scratch should hold traversal/digest scratch before reset");
            io_scratch.reset();
            assert_eq!(io_scratch.used(), 0, "io_scratch must reclaim traversal and file buffers on reset");
        }
        // Control: sharing one non-reset frame for both output and scratch retains far more bytes
        // across packages than separating a resettable `io_scratch`.
        let shared_frame = Frame::new(bstd::mem::Tag::Other).expect("shared_frame");
        for i in 0..8usize {
            let dir = std::format!("pkg{i}");
            let hex = package_files_digest_in_dir(&cx, &root_ro, &dir, &shared_frame, &shared_frame).expect("digest");
            assert_eq!(hex, digests[i]);
        }
        assert!(
            out_frame.used() < 4096 && shared_frame.used() > out_frame.used() * 2,
            "persistent out_frame ({} B) must hold only the 64-byte hex digests vs shared non-reset frame ({} B)",
            out_frame.used(),
            shared_frame.used()
        );
        assert!(digests.iter().all(|h| h.len() == 64 && *h == digests[0]));
    }

    #[test]
    fn streaming_read_row_matches_files_digest_across_nested_dirs() {
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(44, bstd::io::Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, 4 << 20).expect("cx");
        let fs = io.need_fs().expect("fs");
        let root = fs.open_dir(&cx, &Path::new("ws").expect("ws")).expect("open ws");
        let entries: &[(&str, &[u8])] = &[
            ("Cargo.toml", b"[package]\nname = \"mac\"\nversion = \"0.1.0\"\n"),
            ("src/a-b/x.rs", b"pub const DASH: u8 = 1;\n"),
            ("src/a/x.rs", b"pub const SLASH: u8 = 2;\n"),
            ("src/lib.rs", b"pub mod a;\n"),
        ];
        let frame = Frame::new(bstd::mem::Tag::Other).expect("frame");
        for &(rel, body) in entries {
            let p = blaze_own::text::format(&frame, core::format_args!("mac/{rel}"));
            root.publish(&cx, &Path::new(p.as_str()).expect("path"), bstd::fs::Content::bytes(body), bstd::fs::Durable::No)
                .expect("write");
        }
        root.publish(&cx, &Path::new("mac/target/ignored.rs").expect("path"), bstd::fs::Content::bytes(b"ignored"), bstd::fs::Durable::No)
            .expect("write ignored");

        let mut rows = Rows::new_in(&frame);
        read_row(&cx, &root, &crate::sweep::FromMeta { swept_at_ns: 0 }, "mac", &mut rows, &frame).expect("read_row");
        let got = member_hex(&rows, "mac").expect("mac MacroFiles row");

        let mut hasher = blaze_proc_macro::module::FilesHasher::new();
        for &(rel, body) in entries {
            hasher.update_file(rel, body);
        }
        let digest = hasher.finish();
        let mut hex_buf = [0u8; 64];
        let want = blaze_hex::encode_into(&digest, &mut hex_buf).expect("hex");
        bstd::test::assert_eq!(got, want, "streaming read_row must produce the exact files_digest wire hash");
    }
}
