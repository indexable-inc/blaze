//! The parts of a checkout's `.git` that `log`, `status` and `describe` read (decision D54):
//! the object store (loose objects, version 2 pack indexes and their packs, `alternates`) and
//! the index (`.git/index`, versions 2 to 4). Sans-IO through [`GitFiles`]; the formats are
//! blaze-git-fetch's ([`blaze_git_fetch::store`]), shared with the fetched pack.
//!
//! What is read here is not the script's read list: the fact is the question and its answer's
//! digest. The answer for one commit id never changes (an object is named by its bytes), so
//! recomputing `log -1` costs one read of HEAD and its ref, plus the object only when HEAD moved
//! or the record is new.

use blaze_git_fetch::{
    Kind, Oid, oid_of,
    store::{self, Base, Commit, Idx},
};
use blaze_own::Alloc;
use blaze_own::cap::{String as CapString, Vec};

use crate::git::{FileKind, GitFile, GitFiles, LinkUnread, Refused, StoreFile};
use crate::guarded::{Guarded, GuardedString, Scratch, dedup_sorted, guard};

/// The most bytes of one object, inflated; a larger one is refused.
pub const MOST_OBJECT: u64 = 64 << 20;
/// The most deltas on one object's chain: git's own ceiling for `pack.depth` (4095).
pub const MOST_DEPTH: usize = 4095;
/// The most objects one pack index may list.
pub const MOST_IDX_OBJECTS: u32 = 1 << 28;
/// The most packs, and the most alternates, read.
pub const MOST_PACKS: usize = 1024;
pub const MOST_ALTERNATES: usize = 16;
/// The most index entries, and the most worktree entries walked for untracked files.
pub const MOST_ENTRIES: u32 = 4 << 20;
pub(crate) const MOST_WORKTREE_DEPTH: usize = 128;
/// Bound prefix expansion in v4 before copying or retaining the path.
const MOST_INDEX_PATH: usize = 4096;
/// Bound total retained names even if almost every byte comes from a v4 prefix.
const MOST_INDEX_PATH_BYTES: usize = 256 << 20;

/// The object folders: the repository's, then each alternate's.
pub(crate) struct Store<'a> {
    dirs: Scratch<'a, Guarded<'a, CapString>>,
    packs: Option<Scratch<'a, Pack<'a>>>,
}

/// One snapshot per store. Only open packs reached by a lookup, and share their
/// verified bytes and reverse index across every blob compared by status.
struct Pack<'a> {
    id: Oid,
    index_path: Guarded<'a, CapString>,
    path: Guarded<'a, CapString>,
    index: Option<Scratch<'a, u8>>,
    offsets: Option<ReverseIndex<'a>>,
}

struct ReverseIndex<'a> {
    end: u64,
    starts: Scratch<'a, u64>,
}

impl<'a> Pack<'a> {
    fn index(&mut self, files: &mut impl GitFiles) -> Result<(Idx<'_>, &str, &mut Option<ReverseIndex<'a>>), Refused> using alloc: Alloc<'a> {
        let file = StoreFile::Idx(self.id);
        let refuse = |(at, why)| Refused::Store { file, at, why };
        if self.index.is_none() {
            let mut bytes = Scratch::new();
            if !files.read(&self.index_path.0, &mut bytes) {
                return Err(refuse((0, store::StoreWhy::IdxShort)));
            }
            let idx = Idx::parse(&bytes, MOST_IDX_OBJECTS).map_err(refuse)?;
            idx.verify_checksum().map_err(refuse)?;
            idx.verify_ordering().map_err(refuse)?;
            self.index = Some(bytes);
        }
        let bytes = self.index.as_ref().ok_or(refuse((0, store::StoreWhy::IdxShort)))?;
        let idx = Idx::parse(bytes, MOST_IDX_OBJECTS).map_err(refuse)?;
        Ok((idx, self.path.0.as_str(), &mut self.offsets))
    }
}

impl<'a> Store<'a> {
    /// `common/objects` and its `info/alternates` (one level; an alternate with its own
    /// alternates is refused rather than followed).
    pub(crate) fn open(common: &str, files: &mut impl GitFiles) -> Result<Self, Refused> using alloc: Alloc<'a> {
        let mut objects = guard(CapString::from_str(common), alloc);
        if !common.is_empty() {
            objects.0.push('/');
        }
        objects.0.push_str("objects");
        let mut dirs = Scratch::new();
        let mut bytes = Scratch::new();
        if files.read(&crate::git::join(&objects.0, "info/alternates").0, &mut bytes) {
            let text = core::str::from_utf8(&bytes)
                .map_err(|why| Refused::FileUtf8 { file: GitFile::Alternates, at: 0, why })?;
            for line in text.lines() {
                if line.is_empty() || line.starts_with('#') {
                    continue;
                }
                if dirs.len() == MOST_ALTERNATES {
                    return Err(Refused::Malformed(GitFile::Alternates));
                }
                let dir = crate::git::locate(&objects.0, line, GitFile::Alternates, files)?;
                let mut nested = Scratch::new();
                if files.read(&crate::git::join(&dir.0, "info/alternates").0, &mut nested) {
                    return Err(Refused::NestedAlternates);
                }
                dirs.push(dir);
            }
        }
        dirs.insert_shift(0, objects);
        for dir in dirs.iter() {
            if files.stat(&crate::git::join(&dir.0, "pack/multi-pack-index").0).is_some() {
                return Err(Refused::MultiPackIndex);
            }
        }
        Ok(Store { dirs, packs: None })
    }

    /// The `pack-<id>` names under each folder, sorted.
    fn packs(&mut self, files: &mut impl GitFiles) -> Result<&mut [Pack<'a>], Refused> using alloc: Alloc<'a> {
        if let Some(ref mut packs) = self.packs {
            return Ok(packs.as_mut_slice());
        }
        let mut out = Scratch::new();
        for dir in self.dirs.iter() {
            let mut names = Scratch::new();
            files.list(&crate::git::join(&dir.0, "pack").0, &mut names);
            for name in names.iter() {
                let Some(id) = name.strip_prefix("pack-").and_then(|rest| rest.strip_suffix(".idx")) else { continue };
                let id = Oid::parse_hex(id.as_bytes()).ok_or(Refused::Malformed(GitFile::PackName))?;
                if out.len() == MOST_PACKS {
                    return Err(Refused::TooManyPacks);
                }
                out.push(Pack {
                    id,
                    index_path: Self::pack_path(&dir.0, &id, ".idx"),
                    path: Self::pack_path(&dir.0, &id, ".pack"),
                    index: None,
                    offsets: None,
                });
            }
        }
        Ok(self.packs.insert(out).as_mut_slice())
    }

    fn pack_path(dir: &str, id: &Oid, ext: &str) -> Guarded<'a, CapString> using alloc: Alloc<'a> {
        let mut out = crate::git::join(dir, "pack/pack-");
        out.0.push_str(blaze_hex::encode_array_str(&id.0, &mut [0; 40]));
        out.0.push_str(ext);
        out
    }

    /// Borrow the verified body while the decoder's output is live. The git fetch
    /// decoder owns its output format, so neither loose nor packed bytes need a copy.
    pub(crate) fn read<R>(
        &mut self, oid: &Oid, files: &mut impl GitFiles, inspect: impl FnOnce(Kind, &[u8]) -> R,
    ) -> Result<R, Refused> using alloc: Alloc<'a> {
        let mut digits = [0; 40];
        let hex = blaze_hex::encode_array_str(&oid.0, &mut digits);
        let prefix = hex.get(..2).ok_or(Refused::Malformed(GitFile::Head))?;
        let suffix = hex.get(2..).ok_or(Refused::Malformed(GitFile::Head))?;
        let mut file = Scratch::new();
        for dir in self.dirs.iter() {
            file.clear();
            let mut path = crate::git::join(&dir.0, prefix);
            path.0.push('/');
            path.0.push_str(suffix);
            if files.read(&path.0, &mut file) {
                let mut whole = blaze_own::Vec::new_in(alloc);
                let (kind, body) = store::loose(&file, oid, MOST_OBJECT, alloc, &mut whole)
                    .map_err(|(at, why)| Refused::Store { file: StoreFile::Loose(*oid), at, why })?;
                return Ok(inspect(kind, whole.get(body..).ok_or(Refused::ObjectMissing(*oid))?));
            }
        }
        let packs = self.packs(files)?;
        for pack in packs.iter_mut() {
            let id = pack.id;
            let (idx, path, offsets) = pack.index(files)?;
            let Ok(found) = idx.search(oid) else { continue };
            return read_packed(&idx, found, id, path, oid, files, inspect, offsets);
        }
        Err(Refused::ObjectMissing(*oid))
    }

    /// git's abbreviation of `oid` (`find_unique_abbrev` in git 2.51's object-name.c): at least
    /// `ceil((msb(n) + 1) / 2)` and at least 7 hex digits, `n` the objects of every pack index,
    /// then lengthened until no other object (packed or loose) shares the prefix.
    pub(crate) fn abbrev(&mut self, oid: &Oid, files: &mut impl GitFiles) -> Result<usize, Refused> using alloc: Alloc<'a> {
        self.abbrev_min(oid, None, files)
    }

    /// git's abbreviation of `oid` with an optional explicit minimum length (`--short=N` clamps
    /// `N` to `4..=40`; `None` uses git's auto length `max(7, ceil((msb(n) + 1) / 2))`), lengthened
    /// until unique across every pack index and loose object in the object store.
    pub(crate) fn abbrev_min(&mut self, oid: &Oid, min_len: Option<usize>, files: &mut impl GitFiles) -> Result<usize, Refused> using alloc: Alloc<'a> {
        let mut count: u64 = 0;
        let mut shared = 0;
        let packs = self.packs(files)?;
        for pack in packs.iter_mut() {
            let (idx, _, _) = pack.index(files)?;
            count += u64::from(idx.len());
            shared = shared.max(idx.shared_hex(oid));
        }
        let mut digits = [0; 40];
        let hex_text = blaze_hex::encode_array_str(&oid.0, &mut digits);
        let prefix = hex_text.get(..2).ok_or(Refused::Malformed(GitFile::Head))?;
        let suffix = hex_text.get(2..).ok_or(Refused::Malformed(GitFile::Head))?;
        for dir in self.dirs.iter() {
            let mut names = Scratch::new();
            let path = crate::git::join(&dir.0, prefix);
            files.list(&path.0, &mut names);
            for name in names.iter() {
                if name.len() == 38 && name.bytes().all(|b| b.is_ascii_hexdigit()) && !name.as_bytes().eq_ignore_ascii_case(suffix.as_bytes()) {
                    let same = name.bytes().zip(suffix.as_bytes().iter()).take_while(|(a, b)| a.eq_ignore_ascii_case(*b)).count();
                    shared = shared.max(2 + same);
                }
            }
        }
        let floor = match min_len {
            Some(n) => n.clamp(4, 40),
            None => {
                let msb = 63u32.saturating_sub(count.leading_zeros());
                // Even a full u64 count needs only 32 abbreviation digits.
                let [length, ..] = ((msb + 2) / 2).to_le_bytes();
                usize::from(length).max(7)
            }
        };
        Ok(floor.max(shared + 1).min(40))
    }
}

/// The packed object at `found` in `idx`: its chain of deltas walked back to a whole object
/// (each step a ranged read of the entry), then applied forward. Iterative, capped at
/// [`MOST_DEPTH`].
fn read_packed<'a, R>(
    idx: &Idx<'_>, found: u32, pack: Oid, path: &str, oid: &Oid,
    files: &mut impl GitFiles, inspect: impl FnOnce(Kind, &[u8]) -> R,
    reverse: &mut Option<ReverseIndex<'a>>,
) -> Result<R, Refused> using alloc: Alloc<'a> {
    let mut out = blaze_own::Vec::new_in(alloc);
    let refuse = |at: u64, why| Refused::Store { file: StoreFile::Pack(pack), at, why };
    let idx_refuse = |(at, why)| Refused::Store { file: StoreFile::Idx(pack), at, why };
    let size = match files.stat(path) {
        Some(stat) if stat.kind == FileKind::File && stat.size >= 32 => stat.size,
        Some(_) | None => return Err(refuse(0, store::StoreWhy::Entry(blaze_git_fetch::PackWhy::Short))),
    };
    let pack_end = size - 20;
    let mut window = Scratch::new();
    use blaze_git_fetch::PackWhy;
    if !files.read_range(path, 0, 12, &mut window) || window.len() != 12 {
        return Err(refuse(0, store::StoreWhy::Entry(PackWhy::Short)));
    }
    if !window.starts_with(b"PACK") {
        return Err(refuse(0, store::StoreWhy::Entry(PackWhy::Magic)));
    }
    let version = be(&window, 4).ok_or(refuse(4, store::StoreWhy::Entry(PackWhy::Short)))?;
    if !matches!(version, 2 | 3) {
        return Err(refuse(4, store::StoreWhy::Entry(PackWhy::Version { version })));
    }
    if be(&window, 8) != Some(idx.len()) || u64::from(idx.len()) > pack_end - 12 {
        return Err(refuse(8, store::StoreWhy::Entry(PackWhy::Header)));
    }
    // Build the reverse index once. Every OFS base must land on a real boundary.
    let offsets = match reverse {
        Some(table) if table.end == pack_end => &table.starts,
        Some(_) => return Err(refuse(0, store::StoreWhy::Entry(PackWhy::Header))),
        None => {
            let mut offsets = Scratch::new();
            for entry in 0..idx.len() {
                let offset = idx.offset(entry, pack_end).map_err(idx_refuse)?;
                if !(12..pack_end).contains(&offset) {
                    return Err(refuse(offset, store::StoreWhy::Entry(PackWhy::Header)));
                }
                // Grow geometrically with verified offsets, never from the header count.
                if entry == 0 || entry.is_power_of_two() {
                    let additional = offsets.len().max(1);
                    offsets.try_reserve_exact(additional)
                        .map_err(|why| refuse(0, store::StoreWhy::Entry(PackWhy::Alloc(why))))?;
                }
                offsets.push(offset);
            }
            offsets.sort_unstable();
            if offsets.first() != Some(&12) || offsets.windows(2).any(|pair| pair.first() == pair.last()) {
                return Err(refuse(12, store::StoreWhy::Entry(PackWhy::Header)));
            }
            &reverse.insert(ReverseIndex { end: pack_end, starts: offsets }).starts
        }
    };
    let mut read_entry = |at: u64, window: &mut Vec<u8>| -> Result<store::EntryHead, Refused> {
        let Ok(slot) = offsets.binary_search(&at) else {
            return Err(refuse(at, store::StoreWhy::Entry(PackWhy::Header)));
        };
        let end = offsets.get(slot + 1).copied().unwrap_or(pack_end);
        if end - at > MOST_OBJECT * 2 + 64 {
            return Err(refuse(at, store::StoreWhy::Entry(blaze_git_fetch::PackWhy::ObjectOver { size: end - at, most: MOST_OBJECT * 2 + 64 })));
        }
        window.clear();
        let read = with alloc = alloc { files.read_range(path, at, end - at, window) };
        if !read || crate::wire_len(window.len()) != end - at {
            return Err(refuse(at, store::StoreWhy::Entry(blaze_git_fetch::PackWhy::Header)));
        }
        store::entry_head(window).map_err(|why| refuse(at, why))
    };
    let mut chain = Scratch::new();
    let mut seen = blaze_own::BTreeSet::new_in(alloc);
    let mut at = idx.offset(found, pack_end).map_err(idx_refuse)?;
    let kind = loop {
        if chain.len() > MOST_DEPTH {
            return Err(Refused::DepthOver { pack });
        }
        if !seen.try_insert(at).map_err(|e| refuse(at, store::StoreWhy::Entry(PackWhy::Alloc(e.why))))? {
            return Err(refuse(at, store::StoreWhy::Entry(PackWhy::Header)));
        }
        let head = read_entry(at, &mut window)?;
        match head.base {
            Base::Whole(kind) => {
                store::inflate_entry(&window, &head, MOST_OBJECT, &mut out).map_err(|why| refuse(at, why))?;
                break kind;
            }
            Base::Ofs { back } => {
                chain.push(at);
                at = match at.checked_sub(back) {
                    Some(base) if back != 0 && offsets.binary_search(&base).is_ok() => base,
                    Some(_) | None => return Err(refuse(at, store::StoreWhy::Entry(blaze_git_fetch::PackWhy::BaseOffset { back }))),
                };
            }
            Base::Ref { base } => {
                chain.push(at);
                let Ok(base_at) = idx.search(&base) else { return Err(refuse(at, store::StoreWhy::Entry(blaze_git_fetch::PackWhy::MissingBase { base }))) };
                at = idx.offset(base_at, pack_end).map_err(idx_refuse)?;
            }
        }
    };
    let mut delta = blaze_own::Vec::new_in(alloc);
    let mut next = blaze_own::Vec::new_in(alloc);
    while let Some(delta_at) = chain.pop() {
        let head = read_entry(delta_at, &mut window)?;
        store::inflate_entry(&window, &head, MOST_OBJECT, &mut delta).map_err(|why| refuse(delta_at, why))?;
        store::apply_delta(&out, &delta, MOST_OBJECT, &mut next).map_err(|why| refuse(delta_at, why))?;
        core::mem::swap(&mut out, &mut next);
    }
    if oid_of(kind, &out) != *oid && !planted(Plant::NoObjectHashCheck) {
        return Err(refuse(0, store::StoreWhy::Id { want: *oid }));
    }
    Ok(inspect(kind, &out))
}

pub(crate) fn read_commit<'a, R>(
    store: &mut Store<'a>, oid: &Oid, files: &mut impl GitFiles,
    inspect: impl FnOnce(&Commit<'_>) -> Result<R, Refused>,
) -> Result<R, Refused> using alloc: Alloc<'a> {
    store.read(oid, files, |kind, body| {
        if kind != Kind::Commit {
            return Err(Refused::NotCommit(*oid));
        }
        let parsed = Commit::parse(body).map_err(|(at, why)| Refused::Commit { commit: *oid, at, why })?;
        inspect(&parsed)
    })?
}

/// Days since 1970-01-01 as (year, month, day) in the proleptic Gregorian calendar (the
/// civil-from-days algorithm), as git's `gmtime` gives them.
fn civil(days: i64) -> Result<(i64, u32, u32), Refused> {
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = u32::try_from(doy - (153 * mp + 2) / 5 + 1).map_err(Refused::DateConversion)?;
    let month = u32::try_from(if mp < 10 { mp + 3 } else { mp - 9 }).map_err(Refused::DateConversion)?;
    Ok((yoe + era * 400 + i64::from(month <= 2), month, day))
}

fn digits(out: &mut CapString, value: u64, width: usize) using alloc: Alloc<'_> {
    let mut buf = [b'0'; 20];
    let mut at = buf.len();
    let mut rest = value;
    for slot in buf.iter_mut().rev() {
        at -= 1;
        let [digit, ..] = (rest % 10).to_le_bytes();
        *slot = b'0' + digit;
        rest /= 10;
        if rest == 0 {
            break;
        }
    }
    for _ in (buf.len() - at)..width {
        out.push('0');
    }
    for &digit in buf.iter().skip(at) {
        out.push(char::from(digit));
    }
}

const WEEKDAYS: [&str; 7] = ["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"];
const MONTHS: [&str; 12] = ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"];

/// Decomposed commit timestamp in its own stored timezone offset (deterministic, zero host TZ).
struct BrokenDate {
    timestamp: u64,
    zone: i32,
    year: u64,
    month: u32,
    day: u32,
    weekday: &'static str,
    month_name: &'static str,
    hour: u64,
    minute: u64,
    second: u64,
}

impl BrokenDate {
    fn of(timestamp: i64, zone: i32) -> Result<BrokenDate, Refused> {
        let zone_minutes = i64::from(zone / 100) * 60 + i64::from(zone % 100);
        let local = timestamp.checked_add(zone_minutes * 60).ok_or(Refused::DateOutOfRange)?;
        let days = local.div_euclid(86_400);
        let (year, month, day) = civil(days)?;
        if !(0..=9999).contains(&year) {
            return Err(Refused::DateOutOfRange);
        }
        // 1970-01-01 was Thursday (index 4 in Sun=0..Sat=6).
        let weekday = usize::try_from((days + 4).rem_euclid(7)).map_err(Refused::DateConversion)?;
        let secs = u64::try_from(local.rem_euclid(86_400)).map_err(Refused::DateConversion)?;
        let month_index = usize::try_from(month.checked_sub(1).ok_or(Refused::DateOutOfRange)?)
            .map_err(Refused::DateConversion)?;
        Ok(BrokenDate {
            timestamp: u64::try_from(timestamp).map_err(Refused::DateConversion)?,
            zone,
            year: u64::try_from(year).map_err(Refused::DateConversion)?,
            month,
            day,
            weekday: *WEEKDAYS.get(weekday).ok_or(Refused::DateOutOfRange)?,
            month_name: *MONTHS.get(month_index).ok_or(Refused::DateOutOfRange)?,
            hour: secs / 3600,
            minute: (secs / 60) % 60,
            second: secs % 60,
        })
    }

    fn write_ymd(&self, out: &mut CapString) using alloc: Alloc<'_> {
        digits(out, self.year, 4);
        out.push('-');
        digits(out, u64::from(self.month), 2);
        out.push('-');
        digits(out, u64::from(self.day), 2);
    }

    fn write_hms(&self, out: &mut CapString) using alloc: Alloc<'_> {
        digits(out, self.hour, 2);
        out.push(':');
        digits(out, self.minute, 2);
        out.push(':');
        digits(out, self.second, 2);
    }

    fn write_zone(&self, out: &mut CapString, colon: bool) using alloc: Alloc<'_> {
        out.push(if self.zone < 0 { '-' } else { '+' });
        let zone = self.zone.unsigned_abs();
        digits(out, u64::from(zone / 100), 2);
        if colon {
            out.push(':');
        }
        digits(out, u64::from(zone % 100), 2);
    }

    fn write_iso_strict(&self, out: &mut CapString) using alloc: Alloc<'_> {
        self.write_ymd(out);
        out.push('T');
        self.write_hms(out);
        if self.zone == 0 {
            out.push('Z');
        } else {
            self.write_zone(out, true);
        }
    }

    fn write_iso(&self, out: &mut CapString) using alloc: Alloc<'_> {
        self.write_ymd(out);
        out.push(' ');
        self.write_hms(out);
        out.push(' ');
        self.write_zone(out, false);
    }

    fn write_default(&self, out: &mut CapString) using alloc: Alloc<'_> {
        out.push_str(self.weekday);
        out.push(' ');
        out.push_str(self.month_name);
        out.push(' ');
        digits(out, u64::from(self.day), 1);
        out.push(' ');
        self.write_hms(out);
        out.push(' ');
        digits(out, self.year, 4);
        out.push(' ');
        self.write_zone(out, false);
    }

    fn write_date_format(&self, out: &mut CapString, run: &mut Scratch<'_, u8>, fmt: crate::git::DateFormat) -> Result<(), Refused> using alloc: Alloc<'_> {
        use crate::git::{DateFormat, StrftimePiece, flush_literal};
        match fmt {
            DateFormat::Default => self.write_default(out),
            DateFormat::Short => self.write_ymd(out),
            DateFormat::Iso => self.write_iso(out),
            DateFormat::IsoStrict => self.write_iso_strict(out),
            DateFormat::Unix => digits(out, self.timestamp, 1),
            DateFormat::Raw => {
                digits(out, self.timestamp, 1);
                out.push(' ');
                self.write_zone(out, false);
            }
            DateFormat::Strftime(strftime) => {
                for piece in strftime.pieces() {
                    if !run.is_empty() && !matches!(piece, StrftimePiece::Byte(_)) {
                        flush_literal(out, run)?;
                    }
                    match *piece {
                        StrftimePiece::Byte(b) => run.push(b),
                        StrftimePiece::Year => digits(out, self.year, 4),
                        StrftimePiece::Month => digits(out, u64::from(self.month), 2),
                        StrftimePiece::Day => digits(out, u64::from(self.day), 2),
                        StrftimePiece::DaySpace => {
                            if self.day < 10 {
                                out.push(' ');
                                digits(out, u64::from(self.day), 1);
                            } else {
                                digits(out, u64::from(self.day), 2);
                            }
                        }
                        StrftimePiece::Hour => digits(out, self.hour, 2),
                        StrftimePiece::Minute => digits(out, self.minute, 2),
                        StrftimePiece::Second => digits(out, self.second, 2),
                        StrftimePiece::Zone => self.write_zone(out, false),
                        StrftimePiece::ZoneColon => self.write_zone(out, true),
                        StrftimePiece::IsoDate => self.write_ymd(out),
                        StrftimePiece::IsoTime => self.write_hms(out),
                        StrftimePiece::UnixSeconds => digits(out, self.timestamp, 1),
                        StrftimePiece::WeekdayShort => out.push_str(self.weekday),
                        StrftimePiece::MonthShort => out.push_str(self.month_name),
                        StrftimePiece::Percent => out.push('%'),
                    }
                }
                flush_literal(out, run)?;
            }
        }
        Ok(())
    }
}

/// One `--pretty=format:` / `--format=` placeholder of the commit, appended to `out`, as git 2.51
/// prints it in the commit's stored author or committer timezone offset (deterministic, rule 25).
pub(crate) fn placeholder(
    out: &mut CapString,
    run: &mut Scratch<'_, u8>,
    which: crate::git::Placeholder,
    date_format: crate::git::DateFormat,
    commit: &Commit<'_>,
    oid: &Oid,
) -> Result<(), Refused> using alloc: Alloc<'_> {
    use crate::git::Placeholder;
    match which {
        Placeholder::CommitterIsoStrict => BrokenDate::of(commit.committed, commit.zone)?.write_iso_strict(out),
        Placeholder::CommitterIso => BrokenDate::of(commit.committed, commit.zone)?.write_iso(out),
        Placeholder::CommitterShort => BrokenDate::of(commit.committed, commit.zone)?.write_ymd(out),
        Placeholder::CommitterSeconds => {
            digits(out, BrokenDate::of(commit.committed, commit.zone)?.timestamp, 1);
        }
        Placeholder::CommitterDate => BrokenDate::of(commit.committed, commit.zone)?.write_date_format(out, run, date_format)?,
        Placeholder::AuthorIsoStrict => BrokenDate::of(commit.authored, commit.author_zone)?.write_iso_strict(out),
        Placeholder::AuthorIso => BrokenDate::of(commit.authored, commit.author_zone)?.write_iso(out),
        Placeholder::AuthorShort => BrokenDate::of(commit.authored, commit.author_zone)?.write_ymd(out),
        Placeholder::AuthorSeconds => {
            digits(out, BrokenDate::of(commit.authored, commit.author_zone)?.timestamp, 1);
        }
        Placeholder::AuthorDate => BrokenDate::of(commit.authored, commit.author_zone)?.write_date_format(out, run, date_format)?,
        Placeholder::Hash => out.push_str(blaze_hex::encode_array_str(&oid.0, &mut [0; 40])),
        Placeholder::Percent => out.push('%'),
    }
    Ok(())
}

/// A bug planted on purpose, so the property tests' controls can show their oracles catch it
/// (rule dst-not-review). Only a test build can plant one; elsewhere [`planted`] is `false`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Plant {
    #[cfg(test)]
    None,
    /// An object read back is returned without its SHA-1 checked against its id.
    NoObjectHashCheck,
    /// An index entry's fixed 62 bytes are read before their length is checked.
    #[cfg(test)]
    IndexEntryLengthUnchecked,
}

#[cfg(test)]
thread_local! {
    /// The bug planted in this thread's reads; set by a control, `None` otherwise.
    pub(crate) static PLANT: core::cell::Cell<Plant> = const { core::cell::Cell::new(Plant::None) };
}

#[cfg(test)]
fn planted(plant: Plant) -> bool {
    PLANT.with(|it| it.get() == plant)
}

#[cfg(not(test))]
#[inline(always)]
const fn planted(_: Plant) -> bool {
    false
}

/// One entry of `.git/index` that `status` compares.
pub(crate) struct Entry<'i> {
    pub path: GuardedString<'i>,
    pub ctime: (u32, u32),
    pub mtime: (u32, u32),
    pub ino: u32,
    pub mode: u32,
    pub uid: u32,
    pub gid: u32,
    pub size: u32,
    pub id: Oid,
    pub assume_valid: bool,
}

/// `.git/index` read: its entries in order, and the cache tree's root when valid.
pub(crate) struct Index<'i> {
    pub entries: Scratch<'i, Entry<'i>>,
    pub root_tree: Option<Oid>,
}

fn field_bytes<const N: usize>(bytes: &[u8], at: usize) -> Option<[u8; N]> {
    let mut field = [0; N];
    field.copy_from_slice(bytes.get(at..)?.get(..N)?);
    Some(field)
}

fn be(bytes: &[u8], at: usize) -> Option<u32> {
    field_bytes(bytes, at).map(u32::from_be_bytes)
}

/// `.git/index`, versions 2 to 4 (git's index-format documentation): the header `DIRC`, the
/// version, the count; each entry's 62 bytes of stat data, id and flags (and two more flags
/// when bit 14 is set, version 3 on); its path NUL-terminated and padded to 8 bytes (2, 3), or
/// in version 4 a varint of bytes to drop from the previous path then the rest NUL-terminated.
/// Extensions follow, each a 4-byte signature and a 4-byte size; `TREE` gives the cache tree's
/// root. Unknown optional extensions start with an uppercase letter and can be skipped.
/// Mandatory extensions are refused. The trailing checksum is not verified per read: git verifies it
/// itself only on `fsck`, and a hostile index can lie in its entries just as well.
pub(crate) fn parse_index<'i>(bytes: &[u8]) -> Result<Index<'i>, Refused> using alloc: Alloc<'i> {
    let bad = |at: usize| Refused::IndexMalformed { at: crate::wire_len(at) };
    if bytes.len() < 12 + 20 || !bytes.starts_with(b"DIRC") {
        return Err(bad(0));
    }
    let version = be(bytes, 4).ok_or(bad(4))?;
    if !(2..=4).contains(&version) {
        return Err(bad(4));
    }
    let count = be(bytes, 8).ok_or(bad(8))?;
    if count > MOST_ENTRIES {
        return Err(Refused::TooManyEntries);
    }
    let end = bytes.len() - 20;
    let mut entries: Scratch<'i, Entry<'i>> = Scratch::new();
    let mut remaining_paths = MOST_INDEX_PATH_BYTES;
    let mut at = 12;
    let mut previous = Scratch::new();
    for _ in 0..count {
        let start = at;
        let field = |n: usize| be(bytes, start + n * 4).ok_or(bad(start));
        #[cfg(test)]
        if planted(Plant::IndexEntryLengthUnchecked) {
            let _flags = [bytes[start + 60], bytes[start + 61]];
        }
        if start + 62 > end {
            return Err(bad(start));
        }
        let flags = u16::from_be_bytes(field_bytes(bytes, start + 60).ok_or(bad(start))?);
        let id = Oid(field_bytes(bytes, start + 40).ok_or(bad(start))?);
        at = start + 62;
        if flags & 0x4000 != 0 {
            if version < 3 || at + 2 > end {
                return Err(bad(start));
            }
            let extended = u16::from_be_bytes(field_bytes(bytes, at).ok_or(bad(at))?);
            if extended & 0x4000 != 0 {
                return Err(Refused::SparseCheckout);
            }
            if extended != 0 {
                // Intent-to-add cannot certify a clean cache tree; other bits are reserved.
                return Err(bad(at));
            }
            at += 2;
        }
        if flags & 0x3000 != 0 {
            return Err(Refused::Conflict);
        }
        if version == 4 {
            let mut pos = at;
            let mut drop = 0usize;
            let mut byte = *bytes.get(pos).filter(|_| pos < end).ok_or(bad(pos))?;
            pos += 1;
            drop |= usize::from(byte & 0x7f);
            while byte & 0x80 != 0 {
                byte = *bytes.get(pos).filter(|_| pos < end).ok_or(bad(pos))?;
                pos += 1;
                drop = drop.checked_add(1).and_then(|d| d.checked_mul(128)).ok_or(bad(pos))? | usize::from(byte & 0x7f);
            }
            let kept = previous.len().checked_sub(drop).ok_or(bad(at))?;
            previous.truncate(kept);
            let nul = bytes.get(pos..end).ok_or(bad(pos))?.iter().position(|b| *b == 0).ok_or(bad(pos))?;
            if nul > MOST_INDEX_PATH - kept {
                return Err(bad(start));
            }
            previous.extend_from_slice(bytes.get(pos..pos + nul).ok_or(bad(pos))?);
            at = pos + nul + 1;
        } else {
            let nul = bytes.get(at..end).ok_or(bad(at))?.iter().position(|b| *b == 0).ok_or(bad(at))?;
            if nul > MOST_INDEX_PATH {
                return Err(bad(start));
            }
            previous.clear();
            previous.extend_from_slice(bytes.get(at..at + nul).ok_or(bad(at))?);
            let length = at + nul - start;
            at = start + (length + 8) / 8 * 8;
            if at > end || bytes.get(start + length..at).ok_or(bad(start))?.iter().any(|&b| b != 0) {
                return Err(bad(start));
            }
        }
        let path = core::str::from_utf8(&previous)
            .map_err(|why| Refused::FileUtf8 { file: GitFile::Index, at: start, why })?;
        if path.bytes().filter(|&b| b == b'/').count() > MOST_WORKTREE_DEPTH {
            return Err(Refused::WorktreeDepth);
        }
        // A directory already shared with the preceding entry was checked
        // when its first child arrived. Compare bytes even across UTF-8 splits.
        let shared = entries.last().map_or(0, |last| path.bytes().zip(last.path.bytes()).take_while(|(a, b)| a == b).count());
        if !index_path_ok(path) || tracked_parent(&entries, path, shared).is_some() {
            return Err(Refused::IndexPath { at: crate::wire_len(start) });
        }
        if usize::from(flags & 0xfff) != path.len().min(0xfff)
            || entries.last().is_some_and(|entry| entry.path.as_bytes() >= path.as_bytes())
        {
            return Err(bad(start));
        }
        remaining_paths = remaining_paths.checked_sub(path.len()).ok_or(Refused::TooManyEntries)?;
        entries.push(Entry {
            path: GuardedString::from_str(path),
            ctime: (field(0)?, field(1)?),
            mtime: (field(2)?, field(3)?),
            ino: field(5)?,
            mode: field(6)?,
            uid: field(7)?,
            gid: field(8)?,
            size: field(9)?,
            id,
            assume_valid: flags & 0x8000 != 0,
        });
    }
    let mut root_tree = None;
    let mut saw_tree = false;
    while at < end {
        if at + 8 > end {
            return Err(bad(at));
        }
        let signature = bytes.get(at..at + 4).ok_or(bad(at))?;
        let size = usize::try_from(be(bytes, at + 4).ok_or(bad(at + 4))?)
            .map_err(|why| Refused::IndexSize { at: at + 4, why })?;
        let data = bytes.get(at + 8..end).ok_or(bad(at))?.get(..size).ok_or(bad(at))?;
        match signature {
            b"link" | b"sdir" => return Err(Refused::SparseCheckout),
            b"TREE" => {
                if saw_tree {
                    return Err(bad(at));
                }
                saw_tree = true;
                // The root: an empty path, its entry count (-1 when invalid), a space, its
                // subtree count, a newline, then its id when valid.
                let line_end = data.iter().position(|b| *b == b'\n').ok_or(bad(at + 8))?;
                let head = core::str::from_utf8(data.get(..line_end).ok_or(bad(at + 8))?)
                    .map_err(|why| Refused::FileUtf8 { file: GitFile::Index, at: at + 8, why })?;
                let counts = head.strip_prefix('\0').ok_or(bad(at + 8))?;
                let (entry_count, subtrees) = counts.split_once(' ').ok_or(bad(at + 8))?;
                if subtrees.parse::<u32>().is_err() {
                    return Err(bad(at + 8));
                }
                if entry_count != "-1" {
                    if entry_count.parse::<u32>() != Ok(count) {
                        return Err(bad(at + 8));
                    }
                    root_tree = Some(Oid(field_bytes(data, line_end + 1).ok_or(bad(at + 8))?));
                }
            }
            _ if signature.first().is_some_and(u8::is_ascii_uppercase) => {}
            _ => return Err(bad(at)),
        }
        at += 8 + size;
    }
    Ok(Index { entries, root_tree })
}

/// Whether a repository's `config` can change what `status` reports in a way blaze does not
/// model: `filemode` set false (git then ignores the executable bit, blaze compares it), or an
/// `[include]`/`[includeIf]` section (another file, unread). Read line by line as git's config
/// syntax has it (`key = value`, keys case-insensitive; booleans `false`, `no`, `off`, `0`).
/// Other keys only make git hash more (`trustctime`, `checkStat`), matter only for a CR in a
/// file no `text` attribute covers (`core.autocrlf`; refused), or not at all on clean once
/// `text=auto` is in force (`core.eol`, `core.autocrlf`, `core.safecrlf`: see git_attributes).
fn config_changes_status(config: &[u8]) -> bool {
    fn trim(mut bytes: &[u8]) -> &[u8] {
        while let Some((first, rest)) = bytes.split_first() {
            if !first.is_ascii_whitespace() {
                break;
            }
            bytes = rest;
        }
        while let Some((last, rest)) = bytes.split_last() {
            if !last.is_ascii_whitespace() {
                break;
            }
            bytes = rest;
        }
        bytes
    }
    config.split(|b| *b == b'\n').any(|line| {
        let line = trim(line);
        if line.first() == Some(&b'[') {
            return line.get(1..8).is_some_and(|key| key.eq_ignore_ascii_case(b"include"));
        }
        let mut fields = line.splitn(2, |b| *b == b'=');
        let (Some(key), Some(value)) = (fields.next(), fields.next()) else { return false };
        let value = trim(value);
        trim(key).eq_ignore_ascii_case(b"filemode") && [b"false".as_slice(), b"no", b"off", b"0"].iter().any(|v| value.eq_ignore_ascii_case(v))
    })
}

/// Whether an index entry's path is one git itself would write (git 2.51 read-cache.c
/// `verify_path`): relative, no empty, `.` or `..` component, and no `.git` component in any
/// case. Anything else would make `status` stat a file outside the worktree or inside `.git`.
fn index_path_ok(path: &str) -> bool {
    crate::outputs::valid_output_name(path)
        && !path.contains(':')
        && !path.split('/').any(|part| part.eq_ignore_ascii_case(".git"))
}

/// Index entries are leaves, including links and gitlinks. An ancestor sorts
/// before its child but need not be adjacent (`a`, `a-b`, `a/c`).
fn tracked_parent(entries: &[Entry<'_>], path: &str, shared: usize) -> Option<usize> {
    path.match_indices('/').map(|(end, _)| end).find(|&end| {
        end >= shared && path.get(..end).is_some_and(|parent| entries.binary_search_by(|entry| entry.path.as_str().cmp(parent)).is_ok())
    })
}

/// A path as `status --porcelain` prints it, when git would print it unquoted (no control
/// byte, `"`, `\` or byte past ASCII: `core.quotePath`'s default).
fn plain(path: &str) -> Result<&str, Refused> {
    if path.bytes().all(|b| (0x20..0x7f).contains(&b) && b != b'"' && b != b'\\') { Ok(path) } else { Err(Refused::QuotedPath) }
}

/// `status --porcelain [--untracked-files=no]` of the worktree at `work` whose git folder is
/// `gitdir`, HEAD's tree being `head_tree`: one line per changed tracked file in index order
/// (` M` modified, ` D` deleted), then, when `untracked`, the untracked files that no checkout
/// ignore rule covers. `all` keeps every file below an untracked directory; otherwise Git's
/// default `?? dir/` collapse is used. Each ignore file is read through [`GitFiles`], so editing
/// one re-asks the status fact. The machine's global ignore files are deliberately not read
/// (D54 and rule 25).
///
/// A tracked file is clean when its stat (size, mtime, ctime, inode, device, owner) equals the
/// entry's and its mtime is older than the index file's (git's racy-git rule: an entry written
/// in the same instant as the index may hide a later change of the same size, so git hashes
/// it); else when its bytes hash as a blob to the entry's id (a symlink's bytes are its target
/// text, read and never followed: git's `ce_compare_link`). Staged changes: the index's cache
/// tree root must equal HEAD's tree, else refused (walking HEAD's tree is not built).
/// Cost: one index read, one stat per entry, a hash per file whose stat differs; with
/// `untracked`, a listing of every folder and a stat per name. Floor: the stats.
pub(crate) fn status<'a>(gitdir: &str, common: &str, work: &str, untracked: bool, all: bool, head_tree: Oid, files: &mut impl GitFiles) -> Result<Guarded<'a, CapString>, Refused> using alloc: Alloc<'a> {
    Ok(whole(gitdir, common, work, untracked, all, head_tree, files)?.text)
}

/// [`status`] whole, with what a record keeps of it for [`status_after`].
pub(crate) fn whole<'a>(gitdir: &str, common: &str, work: &str, untracked: bool, all: bool, head_tree: Oid, files: &mut impl GitFiles) -> Result<Computed<'a>, Refused> using alloc: Alloc<'a> {
    let prepared = prepare(gitdir, common, work, head_tree, files)?;
    let mut store: Option<Store<'a>> = None;
    let mut out = guard(CapString::new(), alloc);
    for entry in prepared.index.entries.iter() {
        tracked_line(entry, work, common, &prepared, files, &mut store, &mut out.0)?;
    }
    if untracked {
        let walk = Walk { work, common, index: &prepared.index, all };
        let mut ignores = crate::git_ignore::Ignores::new();
        let mut found = Scratch::new();
        let mut seen = 0u32;
        walk.untracked("", false, files, &mut ignores, &mut found, &mut seen)?;
        found.sort_unstable_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
        for path in found.iter() {
            push_line(&mut out.0, "?? ", &path.0)?;
        }
    }
    Ok(Computed { text: out, text_auto: prepared.text_auto })
}

/// A status computed: its porcelain text, and whether `* text=auto` was in force.
pub(crate) struct Computed<'a> {
    pub(crate) text: Guarded<'a, CapString>,
    pub(crate) text_auto: bool,
}

/// What a status reads before its first entry.
struct Prepared<'a> {
    index: Index<'a>,
    /// The index file's mtime: git's racy rule compares each entry's with it.
    index_time: (i64, u32),
    text_auto: bool,
}

/// `prefix path\n` appended to `out` (the path plain, else refused by name).
fn push_line(out: &mut CapString, prefix: &str, path: &str) -> Result<(), Refused> using alloc: Alloc<'_> {
    out.push_str(prefix);
    out.push_str(plain(path)?);
    out.push('\n');
    Ok(())
}

/// The index read (its cache tree proven HEAD's), the config's check, and the attributes'
/// `text=auto`: what [`status`] reads before its first entry.
fn prepare<'a>(gitdir: &str, common: &str, work: &str, head_tree: Oid, files: &mut impl GitFiles) -> Result<Prepared<'a>, Refused> using alloc: Alloc<'a> {
    let index_path = crate::git::join(gitdir, "index");
    let mut bytes = Scratch::new();
    if !files.read(&index_path.0, &mut bytes) {
        return Err(Refused::Malformed(GitFile::Index));
    }
    let index_time = files.stat(&index_path.0).ok_or(Refused::Malformed(GitFile::Index))?.mtime;
    let index = parse_index(&bytes)?;
    if index.root_tree != Some(head_tree) {
        return Err(Refused::StagedUnproven);
    }
    let mut config = Scratch::new();
    if files.read(&crate::git::join(common, "config").0, &mut config) && config_changes_status(&config) {
        return Err(Refused::ConfigNotRead);
    }
    let text_auto = crate::git_attributes::checkout_text_auto(&index, work, common, files)?;
    Ok(Prepared { index, index_time, text_auto })
}

/// One tracked entry's line of the status, appended to `out` (none when it is clean): ` D` for
/// a file gone, ` M` for one whose bytes or mode differ. The object store is opened at the first
/// file whose clean asks its index blob, and kept in `store` for the next.
fn tracked_line<'a>(entry: &Entry<'_>, work: &str, common: &str, prepared: &Prepared<'_>, files: &mut impl GitFiles, store: &mut Option<Store<'a>>, out: &mut CapString) -> Result<(), Refused> using alloc: Alloc<'a> {
    let path = crate::git::join(work, &entry.path);
    let path = path.0.as_str();
    let stat = files.stat(path);
    match entry.mode & 0o170000 {
        0o160000 => {
            // A submodule: clean only when not checked out (an empty folder or none).
            if stat.is_some_and(|s| s.kind != FileKind::Dir) {
                return Err(Refused::TypeChanged);
            }
            let mut names = Scratch::new();
            files.list(path, &mut names);
            if !names.is_empty() {
                return Err(Refused::Submodule);
            }
            return Ok(());
        }
        0o100000 | 0o120000 => {}
        _ => return Err(Refused::IndexMalformed { at: 0 }),
    }
    let Some(stat) = stat else {
        return push_line(out, " D ", &entry.path);
    };
    let want_kind = if entry.mode & 0o170000 == 0o120000 { FileKind::Symlink } else { FileKind::File };
    if stat.kind != want_kind {
        return Err(Refused::TypeChanged);
    }
    if entry.assume_valid {
        return Ok(());
    }
    let executable = entry.mode & 0o111 != 0;
    let mode_differs = want_kind == FileKind::File && stat.executable != executable;
    let same_stat = u64::from(entry.size) == stat.size & 0xffff_ffff
        && (i64::from(entry.mtime.0), entry.mtime.1) == (stat.mtime.0 & 0xffff_ffff, stat.mtime.1)
        && (i64::from(entry.ctime.0), entry.ctime.1) == (stat.ctime.0 & 0xffff_ffff, stat.ctime.1)
        && u64::from(entry.ino) == stat.ino & 0xffff_ffff
        && entry.uid == stat.uid
        && entry.gid == stat.gid;
    let racy = i64::from(entry.mtime.0) >= prepared.index_time.0;
    if !mode_differs && same_stat && !racy {
        return Ok(());
    }
    let changed = if mode_differs {
        true
    } else {
        let mut content = Scratch::new();
        if want_kind == FileKind::Symlink {
            // A link's blob is its target text (git's `ce_compare_link`); no attribute applies
            // to it, and it is never followed.
            files.read_link(path, &mut content).map_err(|why| match why {
                LinkUnread::NotALink => Refused::TypeChanged,
                LinkUnread::Unreadable | LinkUnread::ReaderCannot => Refused::LinkUnread(why),
            })?;
        } else {
            if !files.read(path, &mut content) {
                return Err(Refused::TypeChanged);
            }
            if prepared.text_auto {
                // git convert.c `crlf_to_git` under CRLF_AUTO: a text file with CR LF pairs is
                // converted unless its index blob is text holding CR LF already.
                if crate::git_attributes::auto_may_convert(&content) {
                    let mut opened = match store.take() {
                        Some(opened) => opened,
                        None => Store::open(common, files)?,
                    };
                    // `has_crlf_in_index` reads a blob; another kind reads as none.
                    let has_crlf = opened.read(&entry.id, files, |kind, blob| {
                        kind == Kind::Blob && crate::git_attributes::blob_has_crlf(blob)
                    })?;
                    *store = Some(opened);
                    if !has_crlf {
                        // Text under `auto` has no lone CR: every CR starts a CR LF pair.
                        content.retain_mut(|byte| *byte != b'\r');
                    }
                }
            } else if content.contains(&b'\r') {
                return Err(Refused::AttributesNotApplied);
            }
        }
        oid_of(Kind::Blob, &content) != entry.id
    };
    if changed {
        push_line(out, " M ", &entry.path)?;
    }
    Ok(())
}

/// Whether `path` is `region` or under it (`""`: everything).
fn within(region: &str, path: &str) -> bool {
    region.is_empty() || path == region || path.strip_prefix(region).is_some_and(|rest| rest.starts_with('/'))
}

/// The untracked walk of one status computation: the worktree, the git folder (its
/// `info/exclude`), the index and the mode (`all`: every file; else git's default collapse).
struct Walk<'w, 'a> {
    work: &'w str,
    common: &'w str,
    index: &'w Index<'a>,
    all: bool,
}

impl<'a> Walk<'_, 'a> {
    /// Whether the index tracks `path` itself.
    fn tracked(&self, path: &str) -> bool {
        self.index.entries.binary_search_by(|entry| entry.path.as_bytes().cmp(path.as_bytes())).is_ok()
    }

    /// Whether the index tracks a file under the folder `dir` (`""`: the root).
    fn tracked_below(&self, dir: &str) -> bool {
        if dir.is_empty() {
            return !self.index.entries.is_empty();
        }
        self.below(dir).first().is_some_and(|entry| within(dir, &entry.path))
    }

    fn below(&self, dir: &str) -> &[Entry<'a>] {
        // The paths under `dir/` are together in byte order: the first path not before `dir/`
        // (compared without making it) is under it, or none is.
        let d = dir.as_bytes();
        let at = self.index.entries.partition_point(|entry| {
            let path = entry.path.as_bytes();
            match path.strip_prefix(d) {
                Some(rest) => rest.first().map_or(true, |&byte| byte < b'/'),
                None => path < d,
            }
        });
        self.index.entries.get(at..).unwrap_or_default()
    }

    /// The untracked files under `rel` (`""`: the root), in porcelain form, pushed to `found` in
    /// walk order: a file by its path; in the default mode a folder the index tracks nothing
    /// under, holding at least one file no rule ignores, as `dir/` (git's collapse: the highest
    /// such folder, never one with a tracked file below). With `first`, nothing is pushed and
    /// the walk ends at the first such file: whether there is one. Bounded by [`MOST_ENTRIES`]
    /// names; ignore files are read once each per walk (`ignores`).
    fn untracked(&self, rel: &str, first: bool, files: &mut impl GitFiles, ignores: &mut crate::git_ignore::Ignores<'a>, found: &mut Scratch<'a, Guarded<'a, CapString>>, seen: &mut u32) -> Result<bool, Refused> using alloc: Alloc<'a> {
        if rel.bytes().filter(|&b| b == b'/').count() >= MOST_WORKTREE_DEPTH {
            return Err(Refused::WorktreeDepth);
        }
        let mut names = Scratch::new();
        files.list(&crate::git::join(self.work, rel).0, &mut names);
        let mut any = false;
        for name in names.iter() {
            *seen += 1;
            if *seen > MOST_ENTRIES {
                return Err(Refused::TooManyEntries);
            }
            if rel.is_empty() && name.as_str() == ".git" {
                continue;
            }
            if name.contains('/') || !index_path_ok(name) {
                return Err(Refused::QuotedPath);
            }
            let child = crate::git::join(rel, name);
            if self.tracked(&child.0) {
                continue;
            }
            if self.one(&child.0, first, files, ignores, found, seen)? {
                any = true;
                if first {
                    return Ok(true);
                }
            }
        }
        Ok(any)
    }

    /// One untracked name `child` (not tracked itself): a folder walked (or collapsed), a file
    /// kept unless a rule ignores it. Whether it holds or is an untracked file.
    fn one(&self, child: &str, first: bool, files: &mut impl GitFiles, ignores: &mut crate::git_ignore::Ignores<'a>, found: &mut Scratch<'a, Guarded<'a, CapString>>, seen: &mut u32) -> Result<bool, Refused> using alloc: Alloc<'a> {
        match files.stat(&crate::git::join(self.work, child).0).map(|stat| stat.kind) {
            Some(FileKind::Dir) => {
                let ignored = ignores.ignored(self.work, self.common, child, true, files)?;
                if ignored {
                    return Ok(false);
                }
                if first {
                    return self.untracked(child, true, files, ignores, found, seen);
                }
                if !self.all && !self.tracked_below(child) {
                    let holds = self.untracked(child, true, files, ignores, found, seen)?;
                    if holds {
                        let mut dir = guard(CapString::from_str(child), alloc);
                        dir.0.push('/');
                        found.push(dir);
                    }
                    return Ok(holds);
                }
                self.untracked(child, false, files, ignores, found, seen)
            }
            Some(FileKind::File | FileKind::Symlink | FileKind::Other) => {
                let ignored = ignores.ignored(self.work, self.common, child, false, files)?;
                if ignored {
                    return Ok(false);
                }
                if !first {
                    found.push(guard(CapString::from_str(child), alloc));
                }
                Ok(true)
            }
            None => Ok(false),
        }
    }
}

pub use after::{After, CoveredSince, Gen, Made, StatusAnswer, StatusPlant, WholeWhy};
pub(crate) use after::status_after;

/// The status after a change (E3, 2026-11-20): from the previous answer and the journal's
/// changed paths, byte-equal to [`whole`]. Its entry is git.rs `status_after`.
mod after {
    use super::{
        Alloc, CapString, GitFile, GitFiles, Guarded, GuardedString, MOST_WORKTREE_DEPTH, Oid, Prepared, Refused, Scratch,
        Store, Walk, dedup_sorted, guard, index_path_ok, parse_index, push_line, tracked_line, tracked_parent, whole, within,
    };

/// A place in a journal of changes: which journal (its identity, as bytes: the volume's event
/// store, a USN journal, the simulation's) and how far into it. Opaque here; blaze-cli
/// journal_sweep.rs makes it from the journal's cursor.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Gen {
    pub journal: [u8; 24],
    pub at: u64,
}

impl Gen {
    /// Whether `later` is a place of this journal, at or after this one.
    pub fn reaches(self, later: Gen) -> bool {
        self.journal == later.journal && self.at <= later.at
    }
}

/// Proof that `changed` names every path of the checkout that changed since the journal's place
/// `since` (rule 74): made by the journal's replay alone (blaze-cli journal_sweep.rs, where its
/// `judge` accepted the replay from `since`), its names and its lost subtrees, each relative to
/// the checkout, sorted. Not a boolean: [`status_after`] takes it, and with none computes the
/// status whole, saying so ([`WholeWhy::NotCovered`]).
#[derive(Clone, Copy, Debug)]
pub struct CoveredSince<'c> {
    since: Gen,
    changed: &'c [&'c str],
    /// A folder under which every untracked name is ignored all through the window
    /// ([`CoveredSince::ignoring`]), relative as `changed` is.
    ignored: Option<&'c str>,
}

impl<'c> CoveredSince<'c> {
    /// The replay's proof: from `since`, the paths `changed` (sorted, each once). At git.rs
    /// `status_after` they are relative to the served tree's root; [`status_after`] here takes
    /// them relative to the worktree (the entry rebases them, [`CoveredSince::rebased`]). Only a
    /// journal's replay makes one.
    pub fn replayed(since: Gen, changed: &'c [&'c str]) -> Self {
        CoveredSince { since, changed, ignored: None }
    }

    /// This proof, with `folder` known to ignore every untracked name beneath it from `since` to
    /// the place now: its own ignore file read exactly `*` before the replay, and not named by
    /// it (blaze-cli journal_sweep.rs `CheckoutChanges::ignored_whole` makes the claim; were the
    /// file named, the status is whole, [`WholeWhy::RulesChanged`]). A `*` in a folder's own
    /// ignore file outranks every outer rule for the names in it, and the walk does not enter a
    /// folder so ignored, so no untracked name under `folder` has a line, then or now: a region
    /// whose untracked unit is under it is not walked, and lists and reads nothing. A tracked
    /// name there is the index's, as anywhere.
    pub fn ignoring(self, folder: &'c str) -> Self {
        CoveredSince { ignored: Some(folder), ..self }
    }

    /// This proof rebased to the worktree `work` (git.rs `status_after`): `changed`, the paths
    /// the entry rebased, and the ignored folder rebased the same way, dropped when it is not
    /// beneath the worktree (no name of it is then in the status).
    pub fn rebased<'d>(&self, work: &str, changed: &'d [&'d str]) -> CoveredSince<'d>
    where
        'c: 'd,
    {
        let ignored = self.ignored.and_then(|folder| match work.is_empty() {
            true => Some(folder),
            false => folder.strip_prefix(work).and_then(|rest| rest.strip_prefix('/')),
        });
        CoveredSince { since: self.since, changed, ignored }
    }

    pub fn since(&self) -> Gen {
        self.since
    }

    pub fn changed(&self) -> &'c [&'c str] {
        self.changed
    }

    /// The folder [`CoveredSince::ignoring`] named, if any.
    pub fn ignored(&self) -> Option<&'c str> {
        self.ignored
    }
}

/// A status answer as the next command starts from it ([`status_after`]): two facts that are
/// stored apart (blaze-cli engine_script_reads.rs), never as one record:
/// - what a script observes: the porcelain `text` (byte-equal to the whole computation) for the
///   question `untracked`/`all`, kept as the answer record (the git answer's digest preimage,
///   [`crate::git::Answer::digest_bytes`]) under a key made from the cell's digest;
/// - its coverage: the `text=auto` it was computed under, HEAD's `tree` it was compared with,
///   and the journal's `place` (taken before any file was read), a small record hashed into no
///   cell.
#[derive(Debug, PartialEq, Eq)]
pub struct StatusAnswer<'a> {
    pub text: GuardedString<'a>,
    pub untracked: bool,
    pub all: bool,
    pub text_auto: bool,
    pub tree: Oid,
    pub place: Gen,
}

/// Why a status was computed whole, printed in the profile (rule 3: never a quiet fallback).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WholeWhy {
    /// No previous answer: the first command, an older record's form, or its records missing
    /// (a lapsed or never written coverage root).
    NoPrevious,
    /// The previous answer is of another question (`-uno`, `-uall`).
    OtherQuestion,
    /// The journal's replay does not start at the previous answer's place (no replay, a reset,
    /// a lost history, another journal, a replay from a later checkpoint).
    NotCovered,
    /// The journal and index may spell the same filesystem path differently.
    PathAlias,
    /// A path under a git folder changed: the index, HEAD, a ref, the config (a stage, a
    /// commit, a checkout).
    GitFolder,
    /// An ignore or attributes file changed: every path's rule may have moved.
    RulesChanged,
    /// The worktree's folder itself was named (a lost history of all of it).
    WorkNamed,
    /// The git folder is outside the worktree (a linked worktree's, a separate `--git-dir`):
    /// the worktree's journal does not see the index, HEAD or the refs change.
    GitFolderOutside,
}

impl core::fmt::Display for WholeWhy {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            WholeWhy::NoPrevious => "no previous answer of this form",
            WholeWhy::OtherQuestion => "the previous answer is of another question",
            WholeWhy::NotCovered => "the journal's replay does not start at the previous answer's place",
            WholeWhy::PathAlias => "journal paths may alias tracked paths under case folding or normalization",
            WholeWhy::GitFolder => "a path under a git folder changed (the index, HEAD, a ref, the config)",
            WholeWhy::RulesChanged => "an ignore or attributes file changed",
            WholeWhy::WorkNamed => "the worktree's folder itself was named",
            WholeWhy::GitFolderOutside => "the git folder is outside the worktree, where its journal does not see it",
        })
    }
}

/// How a status after a change was made.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Made {
    /// From the previous answer: `regions` subtrees named by the journal recomputed.
    Incremental { regions: u32 },
    /// Whole, for the reason given.
    Whole(WholeWhy),
}

/// What [`status_after`] answers: the status now, at the place `covered` reached, and how.
#[derive(Debug)]
pub struct After<'a> {
    pub answer: StatusAnswer<'a>,
    pub made: Made,
}

/// The decision [`status_after`] makes before any fact is read: the regions to recompute (each
/// worktree-relative, none under another, sorted), or why the status is computed whole.
fn decide<'a>(
    previous: &StatusAnswer<'_>,
    covered: Option<&CoveredSince<'_>>,
    untracked: bool,
    all: bool,
    gitdir: &str,
    common: &str,
    work: &str,
    now: Gen,
    plant: impl blaze_own::planted::Planted<StatusPlant>,
) -> Result<Scratch<'a, Guarded<'a, CapString>>, WholeWhy> using alloc: Alloc<'a> {
    if previous.untracked != untracked || (previous.all != all && untracked) {
        return Err(WholeWhy::OtherQuestion);
    }
    let covered = covered.ok_or(WholeWhy::NotCovered)?;
    // The replay must start exactly at the previous answer's place: a later start (a journal
    // checkpoint) hides the changes between, which a certificate proved left the answer's text
    // alone but not its `text=auto` (an attributes edit that changes no line).
    let reached = previous.place == covered.since && covered.since.reaches(now);
    if !reached && !plant.has(StatusPlant::CoverageIgnored) {
        return Err(WholeWhy::NotCovered);
    }
    // The journal is the worktree's: a git folder outside it (a linked worktree's, a separate
    // `--git-dir`) changes unseen.
    let inside = |folder: &str| match work.is_empty() {
        // The reader's namespace is the worktree: a relative folder is in it.
        true => !folder.is_empty() && !folder.starts_with('/') && !folder.starts_with("../") && folder != "..",
        false => folder.len() > work.len() && within(work, folder),
    };
    if !inside(gitdir) || !inside(common) {
        return Err(WholeWhy::GitFolderOutside);
    }
    let mut regions = Scratch::new();
    for &rel in covered.changed {
        if rel.is_empty() {
            return Err(WholeWhy::WorkNamed);
        }
        if rel.bytes().filter(|&b| b == b'/').count() > MOST_WORKTREE_DEPTH {
            return Err(WholeWhy::NotCovered);
        }
        if !index_path_ok(rel) {
            return Err(WholeWhy::GitFolder);
        }
        let full = crate::git::join(work, rel);
        if within(gitdir, &full.0) || within(common, &full.0) {
            return Err(WholeWhy::GitFolder);
        }
        let name = rel.rsplit('/').next().unwrap_or(rel);
        if name == ".gitignore" || name == ".gitattributes" {
            return Err(WholeWhy::RulesChanged);
        }
        regions.push(guard(CapString::from_str(rel), alloc));
    }
    Ok(outermost(regions))
}

/// `paths` sorted, each kept unless it is under another (`a/c` is under `a`, though `a-b`
/// sorts between them).
fn outermost<'a>(mut paths: Scratch<'a, Guarded<'a, CapString>>) -> Scratch<'a, Guarded<'a, CapString>> using alloc: Alloc<'a> {
    paths.sort_unstable_by(|a, b| b.0.as_bytes().cmp(a.0.as_bytes()));
    let mut kept: Scratch<'a, Guarded<'a, CapString>> = Scratch::new();
    while let Some(path) = paths.pop() {
        if !covered_path(&kept, &path.0) {
            kept.push(path);
        }
    }
    kept
}

/// Only exact component prefixes can cover a path. Names like a-b sort between
/// a and a/c, so checking the immediate predecessor would lose coverage.
fn covered_path(regions: &[Guarded<'_, CapString>], path: &str) -> bool {
    path.match_indices('/').map(|(end, _)| end).chain(core::iter::once(path.len())).any(|end| {
        path.get(..end).is_some_and(|prefix| regions.binary_search_by(|region| region.0.as_str().cmp(prefix)).is_ok())
    })
}

/// The path of a porcelain line (`XY path`, a collapsed folder with its `/`).
fn line_path(line: &str) -> &str {
    line.get(3..).unwrap_or_default()
}

/// The status of the worktree `work` now, from the `previous` answer and the paths the journal
/// says changed since it (`covered`), sans-IO through `files` (E3, 2026-11-20). Byte-equal to
/// [`whole`]'s text: the previous lines outside every region the journal named are kept, and
/// each region is computed as the whole computation computes it (its tracked entries, and its
/// untracked unit: in the default mode the highest folder above it the index tracks nothing
/// under, so the collapse is the whole's), then the lines are put in the whole's order (tracked
/// by path, untracked by path). Where the change-driven answer is not covered the decision is
/// made before walking the changed regions, typed ([`WholeWhy`]), and the status computed whole.
///
/// Incremental cost: one index read and its stat, lookups of path components in sorted journal
/// prefixes for case aliases; per region one index lookup, a stat per
/// tracked entry in it (a hash where the stat differs), and in an untracked unit the walk of
/// that unit alone; ignore files only for an untracked path, once each. No walk of the tree,
/// and no read of HEAD or the commit: `head_tree` (which may read a pack) is asked only for a
/// whole computation; after a change the previous answer's tree stands, as no path under the
/// git folder changed since it (else the decision is [`WholeWhy::GitFolder`]).
pub(crate) fn status_after<'a, F: GitFiles>(
    previous: Option<&StatusAnswer<'_>>,
    covered: Option<&CoveredSince<'_>>,
    untracked: bool,
    all: bool,
    gitdir: &str,
    common: &str,
    work: &str,
    head_tree: impl FnOnce(&mut F, Alloc<'a>) -> Result<Oid, Refused>,
    now: Gen,
    files: &mut F,
    plant: impl blaze_own::planted::Planted<StatusPlant>,
) -> Result<After<'a>, Refused> using alloc: Alloc<'a> {
    let all = all && untracked;
    // The folder the proof says ignores every untracked name beneath it (`CoveredSince::ignoring`).
    let ignored = covered.and_then(|covered| covered.ignored());
    let decided = match previous {
        Some(previous) => decide(previous, covered, untracked, all, gitdir, common, work, now, plant).map(|regions| (previous, regions)),
        None => Err(WholeWhy::NoPrevious),
    };
    let recompute = |why, files: &mut F| -> Result<After<'a>, Refused> {
        let tree = head_tree(files, alloc)?;
        let computed = whole(gitdir, common, work, untracked, all, tree, files)?;
        let text = GuardedString::from_guarded(computed.text);
        Ok(After { answer: StatusAnswer { text, untracked, all, text_auto: computed.text_auto, tree, place: now }, made: Made::Whole(why) })
    };
    let (previous, mut regions) = match decided {
        Ok(decided) => decided,
        Err(why) => return recompute(why, files),
    };
    let head_tree = previous.tree;
    // The index and its time: the racy rule's. Config and attributes are as the previous
    // answer read them (a change to any is a whole computation, above).
    let index_path = crate::git::join(gitdir, "index");
    let mut bytes = Scratch::new();
    if !files.read(&index_path.0, &mut bytes) {
        return Err(Refused::Malformed(GitFile::Index));
    }
    let index_time = files.stat(&index_path.0).ok_or(Refused::Malformed(GitFile::Index))?.mtime;
    let index = parse_index(&bytes)?;
    if index.root_tree != Some(head_tree) {
        return Err(Refused::StagedUnproven);
    }
    let prepared = Prepared { index, index_time, text_auto: previous.text_auto };
    let walk = Walk { work, common, index: &prepared.index, all };
    // GitFiles gives no filesystem folding or normalization guarantees. Prove
    // spelling agreement before any untracked walk could descend through an
    // alias of a tracked link. Outside ASCII the host's rules are unknown.
    if !regions.is_empty() {
        let mut prefixes = Scratch::new();
        for region in regions.iter() {
            let path = region.0.as_str();
            if !path.is_ascii() {
                return recompute(WholeWhy::PathAlias, files);
            }
            for (end, _) in path.match_indices('/') {
                prefixes.push(path.get(..end).ok_or(Refused::QuotedPath)?);
            }
            prefixes.push(path);
        }
        let folded_cmp = |a: &str, b: &str| {
            a.bytes().map(|c| c.to_ascii_lowercase()).cmp(b.bytes().map(|c| c.to_ascii_lowercase()))
        };
        prefixes.sort_unstable_by(|a, b| folded_cmp(a, b));
        if prefixes.windows(2).any(|pair| matches!(pair, [left, right] if left != right && left.eq_ignore_ascii_case(right))) {
            return recompute(WholeWhy::PathAlias, files);
        }
        for entry in prepared.index.entries.iter() {
            let path = entry.path.as_str();
            if !path.is_ascii() {
                return recompute(WholeWhy::PathAlias, files);
            }
            for end in path.match_indices('/').map(|(at, _)| at).chain(core::iter::once(path.len())) {
                let part = path.get(..end).ok_or(Refused::QuotedPath)?;
                let Ok(at) = prefixes.binary_search_by(|prefix| folded_cmp(prefix, part)) else { break };
                if prefixes.get(at).copied() != Some(part) {
                    return recompute(WholeWhy::PathAlias, files);
                }
            }
        }
    }
    // A journal may name only a child of a newly populated gitlink or a
    // replaced file. Recheck the tracked leaf as the whole walk would.
    let mut widened = false;
    for region in regions.iter_mut() {
        if let Some(end) = tracked_parent(&prepared.index.entries, &region.0, 0) {
            region.0.truncate(end);
            widened = true;
        }
    }
    if widened {
        regions = outermost(regions);
    }
    // Each region's untracked unit: itself in `-uall`; else the highest folder on its way the
    // index tracks nothing under (the whole's collapse), or itself.
    let mut units = Scratch::new();
    for region in regions.iter() {
        let region = &region.0;
        let mut unit = region.as_str();
        if !all && !plant.has(StatusPlant::NoCollapseUnit) {
            let ends = region.match_indices('/').map(|(at, _)| at).chain(core::iter::once(region.len()));
            for end in ends {
                let folder = region.as_str().get(..end).ok_or(Refused::QuotedPath)?;
                if !walk.tracked(folder) && !walk.tracked_below(folder) {
                    unit = folder;
                    break;
                }
            }
        }
        units.push(guard(CapString::from_str(unit), alloc));
    }
    let units = outermost(units);
    let keep_stale = plant.has(StatusPlant::KeepRevertedLine);
    let mut tracked = Scratch::new();
    let mut kept_untracked = Scratch::new();
    for line in previous.text.split_terminator('\n') {
        let path = line_path(line);
        let bare = path.strip_suffix('/').unwrap_or(path);
        if line.starts_with("?? ") {
            if !covered_path(&units, bare) {
                kept_untracked.push(line);
            }
        } else if !covered_path(&regions, path) || keep_stale {
            let mut kept = guard(CapString::from_str(line), alloc);
            kept.0.push('\n');
            let at = tracked.len();
            tracked.push((at, kept));
        }
    }
    // Each region's tracked entries, as the whole computes them.
    let mut store: Option<Store<'a>> = None;
    for region in regions.iter() {
        let region = &region.0;
        let entries = &prepared.index.entries;
        let exact = entries.binary_search_by(|entry| entry.path.as_bytes().cmp(region.as_bytes()));
        let children = walk.below(region).iter().take_while(|entry| within(region, &entry.path));
        for entry in exact.into_iter().filter_map(|at| entries.get(at)).chain(children) {
            let mut line = guard(CapString::new(), alloc);
            tracked_line(entry, work, common, &prepared, files, &mut store, &mut line.0)?;
            // With the line kept above (a planted bug), the region's own is not added twice.
            let twice = keep_stale && tracked.iter().any(|(_, it)| it.0.as_str() == line.0.as_str());
            if !line.0.is_empty() && !twice {
                let at = tracked.len();
                tracked.push((at, line));
            }
        }
    }
    // Break ties by insertion order when the planted bug keeps an older line for a path.
    tracked.sort_unstable_by(|(a_at, a), (b_at, b)| {
        line_path(&a.0).as_bytes().cmp(line_path(&b.0).as_bytes()).then_with(|| a_at.cmp(b_at))
    });
    // Each unit's untracked lines, as the whole computes them: the unit's folders above it
    // proven unignored (the whole's walk reaches it only through them), then the unit itself.
    let mut found = Scratch::new();
    if untracked {
        let mut ignores = crate::git_ignore::Ignores::new();
        let mut seen = 0u32;
        for unit in units.iter() {
            let unit = &unit.0;
            // A unit in a folder that ignored every untracked name all through the window (the
            // proof's, `CoveredSince::ignoring`: blaze's own, written by every command) has no
            // untracked line, then or now: neither listed nor its ignore files read.
            if ignored.is_some_and(|folder| !folder.is_empty() && within(folder, unit)) {
                continue;
            }
            // A tracked unit (an edited tracked file) has no untracked line: asked first, from
            // the index alone, so its edit reads no ignore file.
            if walk.tracked(unit) {
                continue;
            }
            let mut hidden = false;
            for (end, _) in unit.match_indices('/') {
                if ignores.ignored(work, common, unit.as_str().get(..end).ok_or(Refused::QuotedPath)?, true, files)? {
                    hidden = true;
                    break;
                }
            }
            if hidden {
                continue;
            }
            walk.one(unit, false, files, &mut ignores, &mut found, &mut seen)?;
        }
    }
    let mut out = guard(CapString::new(), alloc);
    for (_, line) in tracked.iter() {
        out.0.push_str(&line.0);
    }
    let mut lines = Scratch::new();
    lines.extend_from_iter(kept_untracked.iter().copied().map(line_path));
    lines.extend_from_iter(found.iter().map(|path| path.0.as_str()));
    lines.sort_unstable_by(|a, b| a.as_bytes().cmp(b.as_bytes()));
    dedup_sorted(&mut lines);
    for path in lines.iter() {
        push_line(&mut out.0, "?? ", path)?;
    }
    let regions = u32::try_from(regions.len()).unwrap_or(u32::MAX);
    let text = GuardedString::from_guarded(out);
    Ok(After { answer: StatusAnswer { text, untracked, all, text_auto: prepared.text_auto, tree: head_tree, place: now }, made: Made::Incremental { regions } })
}

/// The bugs a control plants in [`status_after`] (blaze_own::planted, D165).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StatusPlant {
    /// The status as it is.
    None,
    /// A previous tracked line in a named region is kept: a reverted edit keeps its ` M`.
    KeepRevertedLine,
    /// A region's untracked unit is the region itself: a new file in a folder already shown
    /// as `?? dir/` adds its own line.
    NoCollapseUnit,
    /// Lost coverage is taken as covered: the change-driven answer from a place the journal
    /// does not reach.
    CoverageIgnored,
    /// The proof claims a folder ignores every untracked name (`CoveredSince::ignoring`)
    /// without its ignore file read: planted where the claim is made (the tests' model), as
    /// blaze-cli journal_sweep.rs would be with its read skipped.
    IgnoringUnchecked,
}

impl blaze_own::planted::Plants for StatusPlant {}
}

/// Whether the repository has any tag: a name under `refs/tags/` or a `refs/tags/` line of
/// `packed-refs`.
pub(crate) fn has_tags(common: &str, files: &mut impl GitFiles) -> Result<bool, Refused> using alloc: Alloc<'_> {
    let mut names = Scratch::new();
    files.list(&crate::git::join(common, "refs/tags").0, &mut names);
    if !names.is_empty() {
        return Ok(true);
    }
    let mut packed = Scratch::new();
    if files.read(&crate::git::join(common, "packed-refs").0, &mut packed) {
        return crate::git::packed_has_tags(&packed);
    }
    Ok(false)
}
