//! Read-only installation diagnostics. Host observations are collected before the report is evaluated.

use core::fmt::{self, Write as _};

use blaze_cas::plain::{self, Entry, PlaceName, ENTRY, FOOTER, HEADER};
use blaze_cli_spec::blaze_app::BLAZE_APP;
use blaze_own::{Alloc, Erased, String, Vec};
use blaze_paths::home::names::{BINS, BINS_CURRENT, BINS_GENERATIONS, BINS_PREVIOUS};
use blaze_report::frame::{self, Caps, FixBox, FixOption};
use blaze_report::palette::{Depth, Ground, Token};
use blaze_report::ui::Theme;
use blaze_toolchain::shelf::{self, Shelf};
use bstd::args::Args;
use bstd::cli::{ParseOutcome, parse_in};
use bstd::clock::Clock;
use bstd::data::{Int, Map, Value};
use bstd::entry::Status;
use bstd::env::Env;
use bstd::fs::{Dir, Entries, EntryKind, Fs, FsKind, ReadOnly};
use bstd::mem::{Bytes, Frame, Tag};
use bstd::out::Out;
use bstd::path::Path;
use bstd::Cx;

use crate::bin_shelf::{DEFAULT_KEEP_RECENT, doctor_history, is_snapshot_hash_name};
use crate::store::HomeRoot;
use crate::store::plain_place::{STORE_DIR, STORE_ROOT};
use crate::{CliError, toolchain};

const STORE_CLEAN: &str = "blaze clean --store";
const STORE_VERIFY: &str = "blaze doctor --verify-store";
const STORE_QUARANTINE: &str = "quarantine=$(mktemp -d \"$BLAZE_HOME/store-quarantine.XXXXXX\") && mv \"$BLAZE_HOME/store\" \"$quarantine/store\"";
const SHELF_LIST: &str = "blaze self list";
const SHELF_GC: &str = "blaze self gc";
const TOOLCHAIN_WARM: &str = "blaze warm-toolchain";
const HOME_ON_CHECKOUT_FS: &str = "BLAZE_HOME=\"${BLAZE_HOME_ON_CHECKOUT_FS:?Set this to your existing Blaze home on the checkout filesystem}\" TMPDIR=\"$PWD\" blaze doctor";
const STALE_NS: u64 = 24 * 60 * 60 * 1_000_000_000;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum CheckStatus {
    Pass,
    Warn,
    Fail,
}

impl CheckStatus {
    fn label(self) -> &'static str {
        match self {
            Self::Pass => "pass",
            Self::Warn => "warn",
            Self::Fail => "fail",
        }
    }

    fn badge(self) -> (&'static str, Token) {
        match self {
            Self::Pass => ("PASS", Token::Success),
            Self::Warn => ("WARN", Token::Warning),
            Self::Fail => ("FAIL", Token::Failure),
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum Looked {
    #[default]
    Missing,
    Present,
    Invalid,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Verification {
    good_segments: u64,
    corrupt_segments: u64,
    unreadable_segments: u64,
    good_records: u64,
    corrupt_records: u64,
}

#[derive(Clone, Copy, Debug, Default)]
struct StoreFacts {
    root: Looked,
    format: Looked,
    head: Looked,
    has_manifest: bool,
    recovered_head: bool,
    flip: Looked,
    custom_home: bool,
    stale: usize,
    verification: Option<Verification>,
}

impl StoreFacts {
    fn corrupt(self) -> bool {
        self.head == Looked::Invalid || self.flip == Looked::Invalid
            || self.verification.is_some_and(|scan| scan.corrupt_segments != 0 || scan.corrupt_records != 0)
    }
}

#[derive(Clone, Copy, Debug, Default)]
struct BinsFacts {
    directory: Looked,
    current: Looked,
    history: Looked,
    generations: usize,
    broken: usize,
    invalid_snapshots: usize,
    invalid_previous: bool,
    evictable: usize,
    active_mode: Option<u32>,
}

#[derive(Clone, Copy, Debug, Default)]
struct DoctorSnapshot {
    store: StoreFacts,
    bins: BinsFacts,
    devices: [Option<u64>; 3],
    pin: Looked,
    unix_modes: bool,
    home_mode: Option<u32>,
    store_access: Option<bool>,
    bins_access: Option<bool>,
}

#[derive(Clone, Copy, Debug)]
enum Detail {
    Text(&'static str),
    Store(StoreFacts),
    Generations(BinsFacts),
    Devices([Option<u64>; 3]),
}

impl fmt::Display for Detail {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Text(text) => out.write_str(text),
            Self::Store(store) => {
                let format = PlaceName::THIS;
                let head = match store.head {
                    Looked::Present if store.has_manifest => "head and manifest checksum checked",
                    Looked::Present => "empty head checked",
                    Looked::Missing => "head absent",
                    Looked::Invalid => "head or active manifest invalid",
                };
                let lock = match store.flip {
                    Looked::Present => "flip lock file present",
                    Looked::Missing => "flip lock file absent",
                    Looked::Invalid => "flip lock path invalid",
                };
                write!(out, "{}: {head}, {lock}, {} stale temporary files", format.as_str(), store.stale)?;
                if store.recovered_head {
                    out.write_str(". A newer or torn head slot could not be verified")?;
                }
                if let Some(scan) = store.verification {
                    write!(out, ". Segments: {} verified, {} corrupt, {} unreadable. Records: {} verified, {} corrupt (where the index was readable)",
                        scan.good_segments, scan.corrupt_segments, scan.unreadable_segments,
                        scan.good_records, scan.corrupt_records)?;
                }
                if store.custom_home && store.corrupt() {
                    out.write_str(". Stop other Blaze processes before moving this store aside")?;
                }
                Ok(())
            }
            Self::Generations(bins) => {
                write!(out, "{} generations, {} broken targets, {} snapshots eligible for GC", bins.generations, bins.broken, bins.evictable)?;
                if bins.invalid_snapshots != 0 {
                    write!(out, ", {} malformed snapshots", bins.invalid_snapshots)?;
                }
                if bins.history == Looked::Invalid {
                    out.write_str(". Generation history is invalid")?;
                }
                if bins.invalid_previous {
                    out.write_str(". The previous link has an invalid target")?;
                }
                match bins.current {
                    Looked::Present => out.write_str(". Current link resolves to a shelf binary"),
                    Looked::Missing => out.write_str(". Current link is missing"),
                    Looked::Invalid => out.write_str(". Current link has an invalid or broken target"),
                }
            }
            Self::Devices(devices @ [checkout, home, temp]) => {
                let mut first = true;
                for (title, device) in [("checkout", checkout), ("Blaze home", home), ("staging", temp)] {
                    if !first {
                        out.write_str(", ")?;
                    }
                    first = false;
                    match device {
                        Some(id) => write!(out, "{title} device {id}")?,
                        None => write!(out, "{title} device unknown")?,
                    }
                }
                if devices_differ(*devices) {
                    out.write_str(". Cross-device operations hit EXDEV. Place BLAZE_HOME and TMPDIR on the checkout filesystem to permit cloning")?;
                }
                Ok(())
            }
        }
    }
}

fn devices_differ(devices: [Option<u64>; 3]) -> bool {
    let mut known = devices.into_iter().flatten();
    known.next().is_some_and(|first| known.any(|device| device != first))
}

#[derive(Clone, Copy, Debug)]
struct DoctorCheck {
    id: &'static str,
    title: &'static str,
    status: CheckStatus,
    detail: Detail,
    remedy: Option<&'static str>,
}

struct DoctorReport {
    checks: [DoctorCheck; 5],
}

impl DoctorReport {
    fn counts(&self) -> [u64; 3] {
        let mut counts = [0; 3];
        for check in &self.checks {
            let index = match check.status {
                CheckStatus::Pass => 0,
                CheckStatus::Warn => 1,
                CheckStatus::Fail => 2,
            };
            counts[index] += 1;
        }
        counts
    }

    fn status(&self) -> Status {
        if self.counts()[2] == 0 { Status::OK } else { Status::FAILED }
    }
}

fn evaluate_doctor(snapshot: &DoctorSnapshot) -> DoctorReport {
    use CheckStatus::{Fail, Pass, Warn};
    use Detail::Text;

    let store = snapshot.store;
    let (status, detail, remedy) = match (store.root, store.format) {
        (Looked::Invalid, _) | (_, Looked::Invalid) =>
            (Fail, Text("The store root or current format directory cannot be read as a directory"), Some(STORE_VERIFY)),
        (Looked::Missing, _) | (_, Looked::Missing) =>
            (Warn, Text("The current store format directory is missing"), Some(TOOLCHAIN_WARM)),
        _ => {
            let unreadable = store.verification.is_some_and(|scan| scan.unreadable_segments != 0);
            let (status, remedy) = if store.corrupt() {
                (Fail, Some(if store.custom_home { STORE_QUARANTINE } else { STORE_CLEAN }))
            } else if unreadable {
                (Fail, Some(STORE_VERIFY))
            } else if store.recovered_head {
                (Warn, Some(STORE_VERIFY))
            } else if store.stale != 0 || (store.head == Looked::Present && store.flip != Looked::Present) {
                (Warn, Some("blaze gc --dry-run"))
            } else {
                (Pass, None)
            };
            (status, Detail::Store(store), remedy)
        }
    };
    let store_check = DoctorCheck { id: "store_integrity", title: "Store integrity", status, detail, remedy };

    let bins = snapshot.bins;
    let (status, remedy) = if bins.directory == Looked::Invalid || bins.history == Looked::Invalid
        || bins.current == Looked::Invalid || bins.broken != 0 || bins.invalid_snapshots != 0 || bins.invalid_previous
        || (bins.current == Looked::Missing && bins.generations != 0)
    {
        (Fail, Some(SHELF_LIST))
    } else if bins.evictable != 0 {
        (Warn, Some(SHELF_GC))
    } else if bins.current == Looked::Missing {
        (Warn, Some(SHELF_LIST))
    } else {
        (Pass, None)
    };
    let bins_check = DoctorCheck {
        id: "bins_generations", title: "Binary generations", status, detail: Detail::Generations(bins), remedy,
    };

    let detail = Detail::Devices(snapshot.devices);
    let mismatch = devices_differ(snapshot.devices);
    let [checkout, home, _] = snapshot.devices;
    let (status, remedy) = if checkout.zip(home).is_some_and(|(checkout, home)| checkout != home) {
        (Warn, Some(HOME_ON_CHECKOUT_FS))
    } else if mismatch {
        (Warn, Some("TMPDIR=\"$PWD\" blaze doctor"))
    } else if snapshot.devices.contains(&None) {
        (Warn, Some("blaze doctor --json"))
    } else {
        (Pass, None)
    };
    let device_check = DoctorCheck { id: "cross_fs_exdev", title: "Filesystem devices", status, detail, remedy };

    let (status, detail, remedy) = match snapshot.pin {
        Looked::Present => (Pass, "Pinned manifest digest and shelf pack lengths match", None),
        Looked::Missing => (Warn, "The pinned manifest or one of its packs is missing. Reinstall this Blaze toolchain if warming fails", Some(TOOLCHAIN_WARM)),
        Looked::Invalid => (Fail, "The pinned manifest or one of its pack lengths does not match the pin. Reinstall this Blaze toolchain if warming fails", Some(TOOLCHAIN_WARM)),
    };
    let pin_check = DoctorCheck { id: "toolchain_manifest", title: "Pinned toolchain", status, detail: Text(detail), remedy };

    let (status, detail, remedy) = if !snapshot.unix_modes {
        (Warn, "Unix mode checks are unavailable on this host", Some("blaze doctor --json"))
    } else if snapshot.home_mode.is_none() {
        (Warn, "Blaze home mode could not be read", Some("ls -ld \"${BLAZE_HOME:-$HOME/.blaze}\""))
    } else if snapshot.home_mode.is_some_and(|mode| mode & 0o002 != 0) {
        (Fail, "Blaze home is world-writable", Some("chmod o-w \"${BLAZE_HOME:-$HOME/.blaze}\""))
    } else if snapshot.store_access == Some(false) {
        (Fail, "The store requires owner read, write and search access and must be protected from world writes", Some("ls -ld \"${BLAZE_HOME:-$HOME/.blaze}/store\""))
    } else if snapshot.bins_access == Some(false) {
        (Fail, "The bins directory requires owner read, write and search access and must be protected from world writes", Some("ls -ld \"${BLAZE_HOME:-$HOME/.blaze}/bins\""))
    } else if snapshot.bins.active_mode.is_some_and(|mode| mode & 0o111 == 0) {
        (Fail, "The active Blaze binary has no execute bit", Some("chmod u+x \"${BLAZE_HOME:-$HOME/.blaze}/bins/current/blaze\""))
    } else {
        (Pass, "Home is protected and existing store and bins mode bits permit access", None)
    };
    let permission_check = DoctorCheck { id: "permissions", title: "Permissions", status, detail: Text(detail), remedy };

    DoctorReport { checks: [store_check, bins_check, device_check, pin_check, permission_check] }
}

#[derive(Clone, Copy)]
struct HeadSlot {
    generation: u64,
    log: u64,
    at: u64,
    len: usize,
    crc: u32,
}

fn read_u32(bytes: &[u8], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(bytes.get(at..)?.first_chunk::<4>().copied()?))
}

fn read_u64(bytes: &[u8], at: usize) -> Option<u64> {
    Some(u64::from_le_bytes(bytes.get(at..)?.first_chunk::<8>().copied()?))
}

const HEAD_LEN: usize = 4096 + 64;

fn head_slots(bytes: &[u8]) -> Option<([Option<HeadSlot>; 2], bool)> {
    // Two 64-byte BLPH slots on different pages, as in blaze-cas plain::format.
    if bytes.len() != HEAD_LEN {
        return None;
    }
    let mut slots = [None; 2];
    let mut torn = false;
    for (parity, (at, decoded)) in [0, 4096].into_iter().zip(&mut slots).enumerate() {
        let slot = bytes.get(at..at + 64)?;
        if slot.iter().all(|&byte| byte == 0) {
            continue;
        }
        let magic = slot.first_chunk::<4>()?;
        let matching = magic.iter().zip(b"BLPH").take_while(|(a, b)| a == b).count();
        if matching != 4 {
            if magic.get(matching..)?.iter().any(|&byte| byte != 0) {
                return None;
            }
            torn = true;
            continue;
        }
        if read_u32(slot, 60)? != blaze_ids::crc32c::crc32c(slot.get(..60)?) {
            torn = true;
            continue;
        }
        let generation = read_u64(slot, 8)?;
        if read_u32(slot, 4)? != plain::FORMAT || generation % 2 != parity as u64 {
            return None;
        }
        *decoded = Some(HeadSlot {
            generation,
            log: read_u64(slot, 16)?,
            at: read_u64(slot, 24)?,
            len: usize::try_from(read_u32(slot, 32)?).ok()?,
            crc: read_u32(slot, 36)?,
        });
    }
    slots.sort_unstable_by_key(|slot| core::cmp::Reverse(slot.map(|slot| slot.generation)));
    Some((slots, torn))
}

/// Whether a committed manifest was found and whether a head slot needed recovery.
fn verify_head(cx: &Cx, home: &Dir<ReadOnly>, entries: &Entries, index: usize) -> Option<(bool, bool)> {
    let path = entries.path(index).ok()?;
    let mut bytes = Bytes::new_in(cx.frame(), "doctor store head");
    if entries.kind(index) != EntryKind::File || entries.len_of(index) != HEAD_LEN as u64
        || !home.read_range_confined(cx, &path, 0, HEAD_LEN + 1, &mut bytes).is_ok_and(|read| read == HEAD_LEN)
    {
        return None;
    }
    let ([newest, older], torn) = head_slots(bytes.as_slice())?;
    let Some(newest) = newest else { return Some((false, torn)) };
    if verify_manifest(cx, home, entries, newest, &mut bytes)? {
        return Some((true, torn));
    }
    verify_manifest(cx, home, entries, older?, &mut bytes)?.then_some((true, true))
}

/// A missing or torn log allows recovery from the older slot. A complete log with an
/// unsupported layout, or a log that cannot be read, is an integrity failure.
fn verify_manifest(cx: &Cx, home: &Dir<ReadOnly>, entries: &Entries, slot: HeadSlot, bytes: &mut Bytes<'_>) -> Option<bool> {
    let name = bstd::mem::format_in!(cx.frame(), "manifests-{:016x}", slot.log);
    let Some(log) = entries.find(name.as_str()) else { return Some(false) };
    let path = entries.path(log).ok()?;
    if entries.kind(log) != EntryKind::File || !slot.at.is_multiple_of(plain::ALIGN) {
        return None;
    }
    if slot.at.checked_add(slot.len as u64)? > entries.len_of(log) {
        return Some(false);
    }
    let mut crc = 0;
    let mut offset = 0;
    let mut valid_header = false;
    while offset < slot.len {
        bytes.clear();
        let len = (slot.len - offset).min(64 * 1024);
        match home.read_range_confined(cx, &path, slot.at + offset as u64, len, bytes) {
            Ok(read) if read == len => {}
            Ok(_) => return Some(false),
            Err(error) if error.kind == FsKind::NotFound => return Some(false),
            Err(_) => return None,
        }
        if offset == 0 {
            let manifest = bytes.as_slice();
            let layout = match manifest.first_chunk::<4>() {
                Some(b"BLPM") => slot.len >= 40 && read_u32(manifest, 36) == Some(0),
                Some(b"BLPC") => read_u32(manifest, 16).and_then(|len| usize::try_from(len).ok())
                    .is_some_and(|decoded| (4096..=(1 << 20)).contains(&decoded) && decoded > slot.len),
                _ => false,
            };
            valid_header = layout && read_u32(manifest, 4) == Some(plain::FORMAT)
                && read_u64(manifest, 8) == Some(slot.generation);
        }
        crc = blaze_ids::crc32c::extend(crc, bytes.as_slice());
        offset += len;
    }
    if crc != slot.crc {
        return Some(false);
    }
    valid_header.then_some(true)
}

fn verify_segment(bytes: &[u8], id: u64, counts: &mut Verification) {
    let described = plain::check_segment(bytes);
    let structurally_readable = bytes.get(..HEADER).zip(bytes.last_chunk::<FOOTER>())
        .and_then(|(head, foot)| plain::describe(head, foot, bytes.len() as u64));
    let corrupt_before = counts.corrupt_records;
    if let Some(index_at) = structurally_readable.and_then(|desc| usize::try_from(desc.index_at).ok())
        && let Some(index) = bytes.get(index_at..bytes.len() - FOOTER)
    {
        for raw in index.chunks_exact(ENTRY) {
            let verified = Entry::decode(raw).ok().is_some_and(|entry| {
                let payload = || {
                    let at = usize::try_from(entry.at).ok()?;
                    let end = at.checked_add(usize::try_from(entry.len).ok()?)?;
                    (at >= HEADER && end <= index_at).then_some(())?;
                    bytes.get(at..end)
                };
                payload().is_some_and(|payload| plain::record_crc(&entry.key, entry.tag, payload) == entry.crc)
            });
            if verified {
                counts.good_records += 1;
            } else {
                counts.corrupt_records += 1;
            }
        }
    }
    if described.is_ok_and(|description| plain::Segment::of(&description, bytes.len() as u64).id == id)
        && counts.corrupt_records == corrupt_before
    {
        counts.good_segments += 1;
    } else {
        counts.corrupt_segments += 1;
    }
}

fn store_facts(cx: &Cx, home: &Dir<ReadOnly>, now_ns: u64, verify: bool) -> StoreFacts {
    let root = Path::new(STORE_ROOT).expect("store root is a relative path");
    let mut facts = StoreFacts::default();
    facts.root = match home.entries_confined(cx, &root) {
        Ok(Some(_)) => Looked::Present,
        Ok(None) => Looked::Missing,
        Err(_) => Looked::Invalid,
    };
    if facts.root != Looked::Present {
        return facts;
    }
    let format = Path::new(STORE_DIR).expect("store format is a relative path");
    let entries = match home.entries_confined(cx, &format) {
        Ok(Some(entries)) => entries,
        Ok(None) => return facts,
        Err(_) => {
            facts.format = Looked::Invalid;
            return facts;
        }
    };
    facts.format = Looked::Present;
    if let Some(index) = entries.find("head") {
        let head = verify_head(cx, home, &entries, index);
        facts.head = if head.is_some() { Looked::Present } else { Looked::Invalid };
        if let Some((has_manifest, recovered)) = head {
            facts.has_manifest = has_manifest;
            facts.recovered_head = recovered;
        }
    }
    if let Some(index) = entries.find("flip") {
        facts.flip = if entries.kind(index) == EntryKind::File { Looked::Present } else { Looked::Invalid };
    }
    let mut counts = Verification::default();
    for (index, (name, kind)) in entries.iter().enumerate() {
        if name.starts_with("ribbon-tmp-") && plain::store_leaf(name)
            && now_ns.saturating_sub(entries.look(index).modified_ns) >= STALE_NS
        {
            facts.stale += 1;
        }
        let Some(id) = name.strip_prefix("seg-").filter(|_| plain::store_leaf(name))
            .and_then(|hex| u64::from_str_radix(hex, 16).ok()) else { continue };
        if !facts.has_manifest {
            facts.head = Looked::Invalid;
        }
        if !verify {
            continue;
        }
        if kind != EntryKind::File {
            counts.corrupt_segments += 1;
            continue;
        }
        let Ok(path) = entries.path(index) else {
            counts.unreadable_segments += 1;
            continue;
        };
        if entries.len_of(index) < (HEADER + FOOTER) as u64 || entries.len_of(index) > plain::SEGMENT_MOST {
            counts.corrupt_segments += 1;
            continue;
        }
        let Ok(len) = usize::try_from(entries.len_of(index)) else {
            counts.unreadable_segments += 1;
            continue;
        };
        let Some(reserve) = len.checked_add(64 << 10) else {
            counts.unreadable_segments += 1;
            continue;
        };
        let Ok(frame) = Frame::with_reserve(reserve, Tag::Other) else {
            counts.unreadable_segments += 1;
            continue;
        };
        let mut bytes = Bytes::new_in(&frame, "doctor store segment");
        match home.read_range_confined(cx, &path, 0, len + 1, &mut bytes) {
            Ok(read) if read == len => verify_segment(bytes.as_slice(), id, &mut counts),
            Err(error) if error.kind == FsKind::NotFound => {}
            Ok(_) | Err(_) => counts.unreadable_segments += 1,
        }
    }
    facts.verification = verify.then_some(counts);
    facts
}

fn bins_facts(cx: &Cx, home: &Dir<ReadOnly>, alloc: Alloc<'_>) -> BinsFacts {
    let bins = Path::new(BINS).expect("bins is a relative path");
    let mut facts = BinsFacts::default();
    let entries = match home.entries_confined(cx, &bins) {
        Ok(Some(entries)) => entries,
        Ok(None) => return facts,
        Err(_) => {
            facts.directory = Looked::Invalid;
            return facts;
        }
    };
    facts.directory = Looked::Present;
    let frame = cx.frame();
    let binary = Path::new(blaze_paths::BLAZE_BIN).expect("binary name is a relative path");
    // The shelf's directory entries are sorted. Preserve that order for history lookups.
    let mut snapshots = Vec::new_in(frame);
    for (index, (hash, kind)) in entries.iter().enumerate() {
        if !is_snapshot_hash_name(hash) {
            continue;
        }
        let info = entries.path(index).ok().filter(|_| kind == EntryKind::Dir)
            .and_then(|path| home.look(cx, &path.join(&binary)).ok());
        if let Some(info) = info.filter(|info| info.look.kind == EntryKind::File) {
            snapshots.push((hash, info.mode, entries.look(index).modified_ns));
        } else {
            facts.invalid_snapshots += 1;
        }
    }

    let mut link = Bytes::new_in(frame, "doctor current generation");
    let current_index = entries.find(BINS_CURRENT);
    let read = current_index.filter(|&index| entries.kind(index) == EntryKind::Link)
        .and_then(|index| entries.path(index).ok())
        .is_some_and(|path| home.read_link(cx, &path, &mut link).is_ok());
    // Activation writes a relative symlink with exactly one hash component.
    let current = if read {
        core::str::from_utf8(link.as_slice()).ok().filter(|hash| is_snapshot_hash_name(hash))
            .and_then(|hash| snapshots.binary_search_by(|&(name, _, _)| name.cmp(hash)).ok())
            .and_then(|index| snapshots.get(index).copied())
    } else {
        None
    };
    facts.active_mode = current.map(|(_, mode, _)| mode);
    let current = current.map(|(hash, _, _)| hash);
    facts.current = match (current_index, current) {
        (None, _) => Looked::Missing,
        (Some(_), Some(_)) => Looked::Present,
        (Some(_), None) => Looked::Invalid,
    };

    if let Some(index) = entries.find(BINS_GENERATIONS) {
        let mut history = Bytes::new_in(frame, "doctor generation history");
        let read = entries.kind(index) == EntryKind::File && entries.path(index).ok()
            .is_some_and(|path| home.read_all_confined(cx, &path, &mut history).is_ok());
        if read {
            let exists = |hash: &str| snapshots.binary_search_by(|&(name, _, _)| name.cmp(hash)).is_ok();
            let hashes = snapshots.iter().map(|&(hash, _, _)| hash);
            if let Ok((generations, broken, evictable)) = doctor_history(history.as_slice(), current, exists, hashes, alloc) {
                facts.history = Looked::Present;
                facts.generations = generations;
                facts.broken = broken;
                facts.evictable = evictable;
            } else {
                facts.history = Looked::Invalid;
            }
        } else {
            facts.history = Looked::Invalid;
        }
    } else {
        facts.generations = snapshots.len();
        // Legacy GC preserves the most recent directories plus both activation links.
        link.clear();
        let previous = entries.find(BINS_PREVIOUS).filter(|&index| entries.kind(index) == EntryKind::Link)
            .and_then(|index| entries.path(index).ok())
            .filter(|path| home.read_link(cx, path, &mut link).is_ok())
            .and_then(|_| core::str::from_utf8(link.as_slice()).ok());
        facts.invalid_previous = entries.find(BINS_PREVIOUS).is_some() && !previous.is_some_and(is_snapshot_hash_name);
        snapshots.sort_unstable_by_key(|&(hash, _, modified)| core::cmp::Reverse((modified, hash)));
        facts.evictable = snapshots.iter().skip(DEFAULT_KEEP_RECENT)
            .filter(|&&(hash, _, _)| Some(hash) != current && Some(hash) != previous).count();
    }
    facts
}

fn toolchain_facts(cx: &Cx, fs: &Fs, user_home: Option<&str>) -> Looked {
    let Some(user_home) = user_home else { return Looked::Missing };
    let Ok(mut home) = toolchain::HomeShelf::open(cx, fs, user_home, cx.frame()) else {
        return Looked::Invalid;
    };
    let id = blaze_toolchain::PINNED;
    let manifest = match shelf::open_manifest(&mut home, id) {
        Ok(manifest) => manifest,
        Err(error) if matches!(error.why, shelf::Why::Absent) => return Looked::Missing,
        Err(_) => return Looked::Invalid,
    };
    let Ok(view) = blaze_toolchain::ToolchainView::open(manifest.as_ref(), id) else {
        return Looked::Invalid;
    };
    let mut missing = false;
    for krate in view.crates() {
        let hex = blaze_toolchain::Hex::of(&krate.pack);
        match home.size(hex.as_str()) {
            Ok(Some(len)) if len == krate.pack_len => {}
            Ok(None) => missing = true,
            _ => return Looked::Invalid,
        }
    }
    if missing { Looked::Missing } else { Looked::Present }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn native_stat(raw: &str) -> Result<blaze_sys::posix::proc::stat, blaze_sys::Errno> {
    let mut buffer = [0; 4096];
    let path = blaze_sys::Path::in_buffer(raw.as_bytes(), &mut buffer)?;
    blaze_sys::posix::proc::stat_at(blaze_sys::posix::io::CWD, path, 0)
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn native_device(meta: &blaze_sys::posix::proc::stat) -> u64 {
    #[cfg(target_os = "linux")]
    { meta.st_dev }
    #[cfg(target_os = "macos")]
    { u64::from(meta.st_dev.cast_unsigned()) }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn native_facts(snapshot: &mut DoctorSnapshot, home: Option<HomeRoot<'_>>, tmp: &str, frame: &Frame) {
    snapshot.unix_modes = true;
    let device = |path| native_stat(path).ok().as_ref().map(native_device);
    snapshot.devices[0] = device(".");
    snapshot.devices[2] = device(tmp);
    let Some(home) = home else { return };
    let full = home.format_subpath("", frame);
    if let Ok(meta) = native_stat(full.as_str()) {
        snapshot.devices[1] = Some(native_device(&meta));
        #[cfg(target_os = "linux")]
        { snapshot.home_mode = Some(meta.st_mode); }
        #[cfg(target_os = "macos")]
        { snapshot.home_mode = Some(u32::from(meta.st_mode)); }
    }
    let uid = blaze_sys::posix::thread::geteuid();
    let access = |relative| {
        let full = home.format_subpath(relative, frame);
        match native_stat(full.as_str()) {
            Ok(meta) => {
                let mode = meta.st_mode;
                Some(meta.st_uid == uid && mode & 0o170000 == 0o040000
                    && mode & 0o700 == 0o700 && mode & 0o002 == 0)
            }
            Err(blaze_sys::Errno::NoEnt) => None,
            Err(_) => Some(false),
        }
    };
    let root_access = access(STORE_ROOT);
    let format_access = access(STORE_DIR);
    snapshot.store_access = if root_access == Some(false) || format_access == Some(false) {
        Some(false)
    } else {
        root_access
    };
    snapshot.bins_access = access(BINS);
}

fn collect_doctor_snapshot(
    cx: &Cx,
    fs: &Fs,
    env: Option<&Env>,
    clock: &Clock,
    verify: bool,
    alloc: Alloc<'_>,
) -> Result<DoctorSnapshot, CliError> {
    let home = HomeRoot::from_env(env)?;
    let mut snapshot = DoctorSnapshot {
        pin: toolchain_facts(cx, fs, crate::user_home(env)?),
        ..DoctorSnapshot::default()
    };
    if let Some(home) = home {
        let opened = home.split_for_fs().ok()
            .and_then(|(base, leaf)| fs.home(cx, base, &Path::new(leaf).ok()?).ok());
        if let Some(dir) = opened {
            let dir = dir.read_only();
            snapshot.store = store_facts(cx, &dir, clock.wall().as_ns(), verify);
            snapshot.store.custom_home = matches!(home, HomeRoot::BlazeHome(_));
            snapshot.bins = bins_facts(cx, &dir, alloc);
        } else {
            snapshot.store.root = Looked::Invalid;
            snapshot.bins.directory = Looked::Invalid;
        }
    }
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    if !cx.is_simulated() {
        let staging = crate::env_var(env, "TMPDIR")?;
        native_facts(&mut snapshot, home, staging.filter(|path| !path.is_empty()).unwrap_or("/tmp"), cx.frame());
    }
    Ok(snapshot)
}

fn render_doctor_human<'a>(report: &DoctorReport, caps: Caps, alloc: Alloc<'a>) -> String<Alloc<'a>> {
    let mut output = String::new_in(alloc);
    let theme = Theme {
        depth: match caps.colour {
            frame::Colour::None => Depth::None,
            frame::Colour::Ansi16 => Depth::Ansi16,
            frame::Colour::Ansi256 => Depth::Ansi256,
            frame::Colour::True => Depth::True,
        },
        ground: if caps.background == frame::Background::Light { Ground::Light } else { Ground::Dark },
        width: usize::from(caps.width),
    };
    for check in &report.checks {
        if let Some(command) = check.remedy {
            let option = FixOption { label: "", file_hint: "", command, code_lines: &[] };
            frame::fix_box(&mut output, &FixBox { title: check.title, options: &[option] }, caps);
        }
        let (badge, token) = check.status.badge();
        let badge = theme.paint(token, badge);
        writeln!(output, "{badge}  {}: {}", check.title, check.detail).expect("writing to an owned string");
    }
    output
}

fn json_object<'a, const N: usize>(entries: [(&str, Value<Alloc<'a>>); N], alloc: Alloc<'a>) -> Value<Alloc<'a>> {
    let mut map = Map::new_in(alloc);
    for (key, value) in entries {
        drop(map.insert(String::from_str_in(key, alloc), value));
    }
    Value::Map(map)
}

fn render_doctor_json<'a>(report: &DoctorReport, alloc: Alloc<'a>) -> Result<String<Alloc<'a>>, CliError> {
    let label = |text| Value::Text(String::from_str_in(text, alloc));
    let [pass, warn, fail] = report.counts();
    let summary = json_object([
        ("pass", Value::Int(Int::from_u64(pass))),
        ("warn", Value::Int(Int::from_u64(warn))),
        ("fail", Value::Int(Int::from_u64(fail))),
        ("healthy", Value::Bool(fail == 0)),
    ], alloc);
    let mut checks = Vec::new_in(alloc);
    for check in &report.checks {
        let mut detail = String::new_in(alloc);
        write!(detail, "{}", check.detail).expect("writing to an owned string");
        checks.push(json_object([
            ("id", label(check.id)),
            ("title", label(check.title)),
            ("status", label(check.status.label())),
            ("detail", Value::Text(detail)),
            ("remedy", check.remedy.map_or(Value::Null, label)),
        ], alloc));
    }
    let root = json_object([("summary", summary), ("checks", Value::List(checks))], alloc);
    bstd::json::to_string_in(&root, bstd::json::WriteOptions::COMPACT, alloc)
        .map_err(|_| CliError::Text { what: "blaze doctor: could not encode the report" })
}

pub(crate) fn run(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    clock: &Clock,
    out: &Out,
) -> Result<Status, CliError> {
    let frame = cx.frame();
    let erased = Erased::new(frame);
    let alloc = erased.handle();
    let mut argv = Vec::with_capacity_in(args.len(), frame);
    argv.extend(args.each().skip(1));
    let parsed = match parse_in(&BLAZE_APP, argv.as_slice(), alloc).map_err(crate::parse_error_to_cli)? {
        ParseOutcome::Matched(matches) => matches,
        ParseOutcome::Help { .. } | ParseOutcome::Version { .. } => return crate::print_help(cx, Some("doctor"), out),
    };
    let snapshot = collect_doctor_snapshot(cx, fs, env, clock, parsed.flag("verify-store"), alloc)?;
    let report = evaluate_doctor(&snapshot);
    if parsed.flag("json") {
        let json = render_doctor_json(&report, alloc)?;
        out.line(cx, json.as_str())?;
    } else {
        let caps = crate::print::report_caps(env, out, frame::Choice::Auto)?;
        let text = render_doctor_human(&report, caps, alloc);
        out.write_all(cx, text.as_bytes())?;
    }
    Ok(report.status())
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_ids::ContentId;
    use blaze_keyed::exec::RecordRef;

    fn healthy() -> DoctorSnapshot {
        DoctorSnapshot {
            store: StoreFacts {
                root: Looked::Present,
                format: Looked::Present,
                head: Looked::Present,
                has_manifest: true,
                recovered_head: false,
                flip: Looked::Present,
                custom_home: false,
                stale: 0,
                verification: Some(Verification { good_segments: 1, good_records: 2, ..Verification::default() }),
            },
            bins: BinsFacts {
                directory: Looked::Present,
                current: Looked::Present,
                history: Looked::Present,
                generations: 2,
                active_mode: Some(0o555),
                ..BinsFacts::default()
            },
            devices: [Some(18); 3],
            pin: Looked::Present,
            unix_modes: true,
            home_mode: Some(0o700),
            store_access: Some(true),
            bins_access: Some(true),
        }
    }

    fn status(report: &DoctorReport, id: &str) -> CheckStatus {
        report.checks.iter().find(|check| check.id == id).expect("known check").status
    }

    #[test]
    fn healthy_snapshot_passes_every_check() {
        let report = evaluate_doctor(&healthy());
        assert_eq!(report.counts(), [5, 0, 0]);
        assert_eq!(report.status(), Status::OK);
    }

    #[test]
    fn broken_generation_history_target_fails() {
        let mut snapshot = healthy();
        snapshot.bins.broken = 1;
        let report = evaluate_doctor(&snapshot);
        assert_eq!(status(&report, "bins_generations"), CheckStatus::Fail);
        assert_eq!(report.status(), Status::FAILED);
    }

    #[test]
    fn cross_device_home_and_missing_pin_warn() {
        let mut snapshot = healthy();
        snapshot.devices[1] = Some(22);
        snapshot.pin = Looked::Missing;
        let report = evaluate_doctor(&snapshot);
        assert_eq!(status(&report, "cross_fs_exdev"), CheckStatus::Warn);
        assert_eq!(status(&report, "toolchain_manifest"), CheckStatus::Warn);
        assert_eq!(report.status(), Status::OK);
        assert!(report.checks[2].remedy.expect("EXDEV guidance").contains("BLAZE_HOME"));
    }

    #[test]
    fn world_writable_home_fails() {
        let mut snapshot = healthy();
        snapshot.home_mode = Some(0o702);
        assert_eq!(status(&evaluate_doctor(&snapshot), "permissions"), CheckStatus::Fail);
    }

    #[test]
    fn a_torn_slot_preserves_the_previous_committed_head() {
        let mut bytes = [0; HEAD_LEN];
        bytes[..4].copy_from_slice(b"BLPH");
        bytes[4..8].copy_from_slice(&plain::FORMAT.to_le_bytes());
        bytes[8..16].copy_from_slice(&2u64.to_le_bytes());
        let crc = blaze_ids::crc32c::crc32c(&bytes[..60]);
        bytes[60..64].copy_from_slice(&crc.to_le_bytes());
        bytes[4096..4100].copy_from_slice(b"BLPH");
        let ([newest, older], torn) = head_slots(&bytes).expect("recoverable head");
        assert!(torn);
        assert_eq!(newest.expect("previous head slot").generation, 2);
        assert!(older.is_none());
    }

    fn corrupt_store(snapshot: &mut DoctorSnapshot) {
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
        let record = RecordRef { key: ContentId([5; 32]), tag: plain::Tag(1) };
        let mut segment = std::vec::Vec::new_in(&frame);
        let description = plain::seal_segment(plain::Namespace(2), &[(record, b"record")], &mut segment).expect("seal fixture");
        let id = plain::Segment::of(&description, segment.len() as u64).id;
        let mut before = Verification::default();
        verify_segment(&segment, id, &mut before);
        assert_eq!(before.good_segments, 1);
        assert_eq!(before.good_records, 1);
        segment[HEADER] ^= 0x80;
        let mut after = Verification::default();
        verify_segment(&segment, id, &mut after);
        assert_eq!(after.corrupt_segments, 1);
        assert_eq!(after.corrupt_records, 1);
        assert_eq!(after.good_records, 0);
        snapshot.store.verification = Some(after);
    }

    fn store_oracle(report: &DoctorReport) -> bool {
        status(report, "store_integrity") == CheckStatus::Fail && report.status() == Status::FAILED
    }

    #[test]
    fn corrupt_f7s4_store_fails_with_verification_enabled() {
        let mut snapshot = healthy();
        corrupt_store(&mut snapshot);
        assert!(store_oracle(&evaluate_doctor(&snapshot)));
    }

    #[test]
    fn the_oracle_catches_missed_corrupt_store() {
        let mut snapshot = healthy();
        corrupt_store(&mut snapshot);
        assert!(store_oracle(&evaluate_doctor(&snapshot)));
        // Plant the forgotten verification result before the production evaluator sees the facts.
        snapshot.store.verification = None;
        assert!(!store_oracle(&evaluate_doctor(&snapshot)));
    }

    #[test]
    fn json_is_structured_and_contains_no_terminal_chrome() {
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let alloc = erased.handle();
        let mut snapshot = healthy();
        corrupt_store(&mut snapshot);
        let output = render_doctor_json(&evaluate_doctor(&snapshot), alloc).expect("encode");
        let text = output.as_str();
        assert!(!text.contains('\x1b') && !text.contains('╭') && !text.contains('│'));
        let parsed = bstd::json::read_in(output.as_bytes(), bstd::json::Limits::SHIPPED, alloc).expect("decode");
        let root = parsed.as_map().expect("root object");
        let summary = root.get("summary").and_then(Value::as_map).expect("summary object");
        assert_eq!(summary.get("fail").and_then(Value::as_u64), Some(1));
        assert_eq!(summary.get("healthy").and_then(Value::as_bool), Some(false));
        assert_eq!(root.get("checks").and_then(Value::as_list).expect("checks").len(), 5);
    }

    #[test]
    fn warning_renders_fix_box_and_blaze_remedies_parse() {
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let alloc = erased.handle();
        let mut snapshot = healthy();
        snapshot.bins.evictable = 2;
        let report = evaluate_doctor(&snapshot);
        let human = render_doctor_human(&report, Caps::FRAMES, alloc);
        assert!(human.as_str().contains('╭') && human.as_str().contains(SHELF_GC));
        let lines = render_doctor_human(&report, Caps::LINES, alloc);
        assert!(lines.as_str().contains(SHELF_GC));
        assert!(!lines.as_str().contains('\x1b') && !lines.as_str().contains('╭') && !lines.as_str().contains('│'));
        for remedy in [SHELF_GC, SHELF_LIST, STORE_CLEAN, STORE_VERIFY, TOOLCHAIN_WARM, "blaze gc --dry-run", "blaze doctor --json"] {
            let mut words = Vec::new_in(&frame);
            words.extend(remedy.split_ascii_whitespace().skip(1));
            assert!(matches!(parse_in(&BLAZE_APP, words.as_slice(), alloc), Ok(ParseOutcome::Matched(_))), "{remedy}");
        }
    }
}
