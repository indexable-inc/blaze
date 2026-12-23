//! The crate's promises, each with its oracle and a planted bug it catches:
//!
//! - read of write is the entries written for any split. An independent ustar/pax check
//!   reads the output, and a GNU long-name fixture exercises the reader;
//! - the writer's bytes are a function of the entries;
//! - every escape is refused, naming its entry;
//! - each bound refuses an archive past it, and only such an archive: the bounds are drawn down
//!   to their least legal values (D165) and each refusal is reached.

use alloc::{borrow::ToOwned, format, string::String, vec::Vec as StdVec};
use core::fmt;

use blaze_own::{Alloc, AllocFailure, Int as _, cap::Vec};
use blaze_sim::{Broken, Config, NoPlant, Planted, Point, Tape, check, controls, points};

use crate::{
    Error, Event, Field, Kind, Limits, Links, Make, PathWhy, PlantedReader, PlantedWriter, TarPlant, Why,
    must_err, must_ok, must_some,
};

/// The test's allocator (D102): the process heap's handle, never `Global`.
fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

const LIMITS: Limits = Limits {
    most_path: 4096,
    most_meta: 1 << 16,
    most_entry: 1 << 24,
    most_total: 1 << 26,
    most_entries: 10_000,
    links: Links::Inside,
};

/// An entry as read back: path, what it is, its bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Got {
    path: String,
    what: String,
    bytes: StdVec<u8>,
}

/// Every entry of `archive`, fed in pieces of the sizes `splits` gives.
fn read_all(
    archive: &[u8],
    limits: Limits,
    splits: &[usize],
    plant: impl Planted<TarPlant>,
) -> Result<StdVec<Got>, Error> {
    let mut reader = PlantedReader::new_planted(limits, heap(), plant);
    let mut got: StdVec<Got> = StdVec::new();
    let mut at = 0usize;
    let mut sizes = splits.iter().copied().chain(core::iter::repeat(usize::MAX));
    loop {
        let end = at.saturating_add(sizes.next().unwrap_or(usize::MAX).max(1)).min(archive.len());
        let mut piece = &archive[at..end];
        let mut ended = false;
        loop {
            let step = reader.step(piece)?;
            piece = &piece[step.consumed..];
            at += step.consumed;
            match step.event {
                None => break,
                Some(Event::End) => {
                    ended = true;
                    break;
                }
                Some(Event::Entry(e)) => got.push(Got {
                    path: e.path.to_owned(),
                    what: match e.kind {
                        Kind::File => format!("file {:o}", e.mode),
                        Kind::Dir => String::from("dir"),
                        Kind::Symlink { resolved, .. } => format!("symlink {resolved}"),
                        Kind::HardLink { target } => format!("hardlink {target}"),
                    },
                    bytes: StdVec::new(),
                }),
                Some(Event::Data { bytes, .. }) => {
                    must_some(got.last_mut(), "data after an entry").bytes.extend_from_slice(bytes);
                }
            }
        }
        if ended || end == archive.len() {
            break;
        }
    }
    reader.finish()?;
    Ok(got)
}

type Entries = StdVec<(String, Make<'static>, StdVec<u8>)>;

/// How many entries, how deep and how large the generator makes them.
#[derive(Clone, Copy)]
struct Shape {
    most_entries: usize,
    most_depth: usize,
    most_bytes: usize,
}

/// The round trip's shape: paths that need ustar's prefix and pax, files of several blocks.
const ROUND_TRIP: Shape = Shape { most_entries: 12, most_depth: 4, most_bytes: 3000 };

/// Entries to write: files at depths and lengths that need ustar's prefix and pax, and
/// directories.
fn entries(tape: &Tape, shape: Shape) -> Entries {
    let mut out = StdVec::new();
    let count = tape.int_in(0usize..=shape.most_entries, "entries");
    for i in 0..count {
        let depth = tape.int_in(0usize..=shape.most_depth, "depth");
        let mut path = String::new();
        for d in 0..depth {
            let len = *must_some(tape.pick(&[1usize, 8, 40, 99, 160], "dir len"), "lens");
            path.push_str(&"d".repeat(len));
            path.push_str(&format!("{d}/"));
        }
        let len = *must_some(tape.pick(&[1usize, 30, 99, 100, 101, 200], "name len"), "lens");
        path.push_str(&"f".repeat(len));
        path.push_str(&format!("{i}"));
        match tape.below(4, "make") {
            0 => out.push((path, Make::Dir, StdVec::new())),
            1 => out.push((path, Make::File { exec: true }, tape.bytes(0..=shape.most_bytes, "bytes"))),
            _ => out.push((path, Make::File { exec: false }, tape.bytes(0..=shape.most_bytes, "bytes"))),
        }
    }
    out
}

impl crate::write::Output for (&mut Vec<u8>, Alloc<'_>) {
    fn room(&mut self, additional: usize) -> Result<(), AllocFailure> {
        with alloc = self.1 { self.0.try_reserve(additional) }
    }

    fn extend_reserved(&mut self, bytes: &[u8]) {
        with alloc = self.1 { self.0.extend_from_slice(bytes) }
    }

    fn pad(&mut self, size: u64) {
        let padded = self.0.len() + usize::from(crate::read::padding(size));
        with alloc = self.1 { self.0.resize(padded, 0) }
    }
}

fn write_all(entries: &[(String, Make<'_>, StdVec<u8>)], plant: impl Planted<TarPlant>) -> Vec<u8> using alloc: Alloc<'_> {
    let mut w = PlantedWriter::new_planted(plant);
    let mut out = Vec::new();
    let mut sink = (&mut out, alloc);
    for (path, make, bytes) in entries {
        must_ok(w.entry_into(path, *make, bytes, &mut sink), "written");
    }
    must_ok(w.finish_into(&mut sink), "finished");
    out
}

fn expected(entries: &[(String, Make<'_>, StdVec<u8>)]) -> StdVec<Got> {
    entries
        .iter()
        .map(|(path, make, bytes)| Got {
            path: path.clone(),
            what: match make {
                Make::File { exec: true } => String::from("file 755"),
                Make::File { exec: false } => String::from("file 644"),
                Make::Dir => String::from("dir"),
                Make::Symlink { target } => format!("symlink {target}"),
            },
            bytes: bytes.clone(),
        })
        .collect()
}

/// The round trip's invariants.
#[derive(Clone, PartialEq, Eq, Debug)]
enum TripBroken {
    /// The writer wrote other bytes for the same entries.
    NotDeterministic,
    /// Our reader refused our archive.
    Refused { why: Why },
    /// Our reader read other entries than were written.
    Differs { read: usize, written: usize },
    /// The reference failed on our archive.
    Reference { error: String },
    /// The reference read entry `entry` otherwise.
    ReferenceDiffers { entry: usize, path: String },
    /// The reference read another count of entries.
    ReferenceCount { read: usize, written: usize },
}

impl fmt::Display for TripBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TripBroken::NotDeterministic => write!(f, "the writer's bytes differ between runs"),
            TripBroken::Refused { why } => write!(f, "round trip refused: {why}"),
            TripBroken::Differs { read, written } => {
                write!(f, "round trip differs: {read} entries read, {written} written")
            }
            TripBroken::Reference { error } => write!(f, "the reference: {error}"),
            TripBroken::ReferenceDiffers { entry, path } => write!(f, "the reference reads entry {entry} as `{path}`"),
            TripBroken::ReferenceCount { read, written } => {
                write!(f, "the reference reads {read} entries, not {written}")
            }
        }
    }
}

blaze_sim::plants! {
    /// The bugs planted in the round trip.
    enum TripPlant breaks TripBroken {
        /// The writer as it is.
        None,
        /// The size field one short: a file reads back a byte short.
        SizeShort => TripBroken::Differs { .. },
    }
}

impl TripPlant {
    /// The crate's plant this control plants.
    fn planted(self) -> TarPlant {
        match self {
            TripPlant::None => TarPlant::None,
            TripPlant::SizeShort => TarPlant::SizeShort,
        }
    }
}

fn round_trip(tape: &Tape, plant: impl Planted<TarPlant>) -> Result<(), Broken<TripBroken>> using alloc: Alloc<'_> {
    let entries = entries(tape, ROUND_TRIP);
    let archive = write_all(&entries, plant);
    {
        let repeated = write_all(&entries, plant);
        if archive.as_slice() != repeated.as_slice() {
            return Err(Broken::Oracle(TripBroken::NotDeterministic));
        }
    }
    let splits = tape.vec(0..=8, "splits", |t| t.int_in(0usize..=2000, "split"));
    let got = read_all(&archive, LIMITS, &splits, NoPlant).map_err(|e| Broken::Oracle(TripBroken::Refused { why: e.why }))?;
    let want = expected(&entries);
    if got != want {
        return Err(Broken::Oracle(TripBroken::Differs { read: got.len(), written: want.len() }));
    }
    check_wire(&archive, &want).map_err(Broken::Oracle)
}

/// Verify the generated subset without the streaming reader's number, padding,
/// name or extension routines. ROUND_TRIP only needs pax for paths.
fn check_wire(mut archive: &[u8], want: &[Got]) -> Result<(), TripBroken> {
    fn fail(why: &str) -> TripBroken {
        TripBroken::Reference { error: String::from(why) }
    }

    fn field(bytes: &[u8]) -> Result<&str, TripBroken> {
        core::str::from_utf8(bytes).map(|s| s.trim_end_matches('\0')).map_err(|_| fail("encoding"))
    }

    let mut pax = None;
    let mut n = 0;
    while archive != &[0; 1024] {
        let (h, rest) = archive.split_at_checked(512).ok_or_else(|| fail("short header"))?;
        if &h[257..263] != b"ustar\0" || &h[263..265] != b"00" {
            return Err(fail("ustar magic or version"));
        }
        let sum = 8 * 32 + h[..148].iter().chain(&h[156..]).map(|&b| usize::from(b)).sum::<usize>();
        if usize::from_str_radix(field(&h[148..155])?, 8) != Ok(sum) {
            return Err(fail("checksum"));
        }
        let len = usize::from_str_radix(field(&h[124..136])?, 8).map_err(|_| fail("size"))?;
        let padded = len.checked_next_multiple_of(512).ok_or_else(|| fail("size overflow"))?;
        let (body, tail) = rest.split_at_checked(padded).ok_or_else(|| fail("short data"))?;
        archive = tail;
        let bytes = &body[..len];
        if h[156] == b'x' {
            let text = core::str::from_utf8(bytes).map_err(|_| fail("pax encoding"))?;
            let (count, record) = text.split_once(' ').ok_or_else(|| fail("pax record"))?;
            if count.parse::<usize>() != Ok(len) || pax.is_some() {
                return Err(fail("pax length or duplicate"));
            }
            let name = record.strip_prefix("path=").and_then(|s| s.strip_suffix('\n')).ok_or_else(|| fail("pax path"))?;
            pax = Some(name);
            continue;
        }
        let prefix = field(&h[345..500])?;
        let name = field(&h[..100])?;
        let path = match pax.take() {
            Some(path) => path.to_owned(),
            None if prefix.is_empty() => name.to_owned(),
            None => format!("{prefix}/{name}"),
        };
        let what = match h[156] {
            b'0' => format!("file {:o}", usize::from_str_radix(field(&h[100..108])?, 8).map_err(|_| fail("mode"))?),
            b'5' => String::from("dir"),
            _ => return Err(fail("entry type")),
        };
        if want.get(n).map_or(true, |w| {
            w.path != path.trim_end_matches('/') || w.what != what || w.bytes.as_slice() != bytes
        }) {
            return Err(TripBroken::ReferenceDiffers { entry: n, path });
        }
        n += 1;
    }
    if pax.is_some() {
        return Err(fail("unused pax path"));
    }
    if n != want.len() {
        return Err(TripBroken::ReferenceCount { read: n, written: want.len() });
    }
    Ok(())
}

#[test]
fn wire_check_rejects_corrupt_pax_length() {
    with alloc = heap() {
        let entries = [("p".repeat(101), Make::Dir, StdVec::new())];
        let mut bytes = write_all(&entries, NoPlant);
        let want = expected(&entries);
        assert_eq!(check_wire(&bytes, &want), Ok(()));
        bytes.as_mut_slice()[512] = b'9';
        assert!(matches!(check_wire(&bytes, &want), Err(TripBroken::Reference { .. })));
    }
}

#[test]
fn read_of_write_is_the_entries() {
    check(Config::cases(128), |tape| with alloc = heap() { round_trip(tape, NoPlant) });
}

#[test]
fn every_round_trip_plant_is_caught_by_its_invariant() {
    controls(Config::cases(128), |tape, plant: TripPlant| {
        with alloc = heap() { round_trip(tape, plant.planted()) }
    });
}

#[test]
fn reads_gnu_long_names() {
    // GNU L carries the NUL-terminated full path. The next header holds
    // only the first 100 bytes, as in a .crate archive.
    fn gnu(kind: u8, name: &[u8], data: &[u8]) -> StdVec<u8> {
        let mut entry = raw(kind, name, b"", data);
        entry[257..265].copy_from_slice(b"ustar  \0");
        entry[148..156].fill(b' ');
        let sum: u32 = entry[..512].iter().map(|&b| u32::from(b)).sum();
        entry[148..156].copy_from_slice(format!("{sum:07o}\0").as_bytes());
        entry
    }
    let long = format!("pkg-1.0.0/{}/lib.rs", "a".repeat(150));
    let archive = archive(&[
        gnu(b'0', b"pkg-1.0.0/Cargo.toml", b"[package]"),
        gnu(b'L', b"././@LongLink", format!("{long}\0").as_bytes()),
        gnu(b'0', &long.as_bytes()[..100], b"fn f() {}"),
    ]);
    let got = must_ok(read_all(&archive, LIMITS, &[], NoPlant), "read");
    assert_eq!(got.len(), 2);
    assert_eq!(got[0].path, "pkg-1.0.0/Cargo.toml");
    assert_eq!(got[0].bytes, b"[package]");
    assert_eq!(got[1].path, long);
    assert_eq!(got[1].bytes, b"fn f() {}");
}

/// One raw header block of `kind`, `name` and `link` (old format unless `ustar`), with `data`
/// after it padded: the shapes a hostile archive has, which no writer here makes.
fn raw(kind: u8, name: &[u8], link: &[u8], data: &[u8]) -> StdVec<u8> {
    let mut h = [0u8; 512];
    h[..name.len()].copy_from_slice(name);
    h[100..108].copy_from_slice(b"0000644\0");
    h[124..136].copy_from_slice(format!("{:011o}\0", data.len()).as_bytes());
    h[136..148].copy_from_slice(b"00000000000\0");
    h[156] = kind;
    h[157..157 + link.len()].copy_from_slice(link);
    h[148..156].fill(b' ');
    let sum: u32 = h.iter().map(|&b| u32::from(b)).sum();
    h[148..155].copy_from_slice(format!("{sum:06o}\0").as_bytes());
    let mut out = h.to_vec();
    out.extend_from_slice(data);
    let blocks = out.len() / 512 + if out.len() % 512 == 0 { 0 } else { 1 };
    out.resize(blocks * 512, 0);
    out
}

fn archive(parts: &[StdVec<u8>]) -> StdVec<u8> {
    let mut out: StdVec<u8> = parts.concat();
    out.extend_from_slice(&[0; 1024]);
    out
}

fn refused(parts: &[StdVec<u8>], limits: Limits) -> Why {
    match read_all(&archive(parts), limits, &[], NoPlant) {
        Err(e) => e.why,
        Ok(got) => panic!("not refused: {got:?}"),
    }
}

#[test]
fn every_escape_is_refused() {
    let file = |name: &[u8]| raw(b'0', name, b"", b"x");
    assert_eq!(refused(&[file(b"/etc/passwd")], LIMITS), Why::Path(PathWhy::Absolute));
    assert_eq!(refused(&[file(b"../x")], LIMITS), Why::Path(PathWhy::Parent));
    assert_eq!(refused(&[file(b"a\0../x")], LIMITS), Why::Path(PathWhy::Nul));
    for kind in [b'1', b'2'] {
        assert_eq!(refused(&[raw(kind, b"l", b"a\0../x", b"")], LIMITS), Why::Target(PathWhy::Nul));
    }
    assert_eq!(refused(&[file(b"a/../../x")], LIMITS), Why::Path(PathWhy::Parent));
    assert_eq!(refused(&[file(b"a\\..\\x")], LIMITS), Why::Path(PathWhy::Backslash));
    assert!(matches!(
        refused(&[file(b"a\xff")], LIMITS),
        Why::Path(PathWhy::NotUtf8(error)) if error.valid_up_to() == 1
    ));
    let short = Limits { most_path: 10, ..LIMITS };
    assert_eq!(refused(&[file(b"abcdefghijkl")], short), Why::Path(PathWhy::TooLong { len: 12, most: 10 }));
    // A pax path with a NUL in it.
    let pax = raw(b'x', b"pax", b"", b"15 path=a\0/b/c\n");
    assert_eq!(refused(&[pax, file(b"x")], LIMITS), Why::Path(PathWhy::Nul));
    for kind in [b'3', b'4', b'6'] {
        assert_eq!(refused(&[raw(kind, b"dev", b"", b"")], LIMITS), Why::Device(kind));
    }
    let refuse = Limits { links: Links::Refuse, ..LIMITS };
    assert_eq!(refused(&[raw(b'2', b"l", b"x", b"")], refuse), Why::LinksRefused);
    assert_eq!(refused(&[raw(b'1', b"l", b"x", b"")], refuse), Why::LinksRefused);
    assert_eq!(refused(&[raw(b'2', b"a/l", b"../../x", b"")], LIMITS), Why::TargetEscapes);
    assert_eq!(refused(&[raw(b'2', b"l", b"/etc", b"")], LIMITS), Why::Target(PathWhy::Absolute));
    // Through an earlier link, as a file and as a link's target.
    assert_eq!(refused(&[raw(b'2', b"l", b"d", b""), file(b"l/x")], LIMITS), Why::ThroughLink);
    assert_eq!(refused(&[raw(b'2', b"l", b"d", b""), file(b"l")], LIMITS), Why::ThroughLink);
    assert_eq!(refused(&[raw(b'2', b"l", b"d", b""), raw(b'2', b"m", b"l/x", b"")], LIMITS), Why::ThroughLink);
    assert_eq!(refused(&[raw(b'2', b"l", b"d", b""), raw(b'1', b"h", b"l/x", b"")], LIMITS), Why::ThroughLink);
    // A link made where an earlier link's target runs: `m -> x/y/z`, then `x/y -> .`.
    assert_eq!(refused(&[raw(b'2', b"m", b"x/y/z", b""), raw(b'2', b"x/y", b".", b"")], LIMITS), Why::UnderTarget);
    // Even a parent step that stays inside is refused.
    assert_eq!(refused(&[raw(b'2', b"a/b/l", b"../c", b"")], LIMITS), Why::TargetEscapes);
    for extension in [raw(b'K', b"n", b"", b"../x\0"), raw(b'x', b"n", b"", b"17 linkpath=../x\n")] {
        assert_eq!(refused(&[extension, raw(b'2', b"a/b/l", b"x", b"")], LIMITS), Why::TargetEscapes);
    }
    let got = must_ok(read_all(&archive(&[raw(b'2', b"a/b/l", b"./c", b"")]), LIMITS, &[], NoPlant), "inside");
    assert_eq!(got[0].what, "symlink a/b/c");
}

#[test]
fn symlink_aliases_guard_both_header_orders_without_lending_hard_link_identity() {
    let link = || raw(b'2', b"Pkg/Dir/L", b".", b"");
    let file = |path: &[u8]| raw(b'0', path, b"", b"");
    for path in [b"pkg/dir/l/file".as_slice(), b"PKG/DIR/l", b"pkg/dir/L"] {
        assert_eq!(refused(&[link(), file(path)], LIMITS), Why::ThroughLink);
        assert_eq!(refused(&[file(path), link()], LIMITS), Why::PathConflict);
    }
    let target = || raw(b'2', b"source", b"pkg/DIR/l/file", b"");
    assert_eq!(refused(&[target(), link()], LIMITS), Why::UnderTarget);
    assert_eq!(refused(&[link(), target()], LIMITS), Why::ThroughLink);
    let parent = || raw(b'2', b"source", b"pkg/DIR/l/../file", b"");
    assert_eq!(refused(&[parent(), link()], LIMITS), Why::TargetEscapes);
    assert_eq!(refused(&[link(), parent()], LIMITS), Why::ThroughLink);
    let hard = || raw(b'1', b"h", b"pkg/file", b"");
    assert_eq!(refused(&[file(b"Pkg/File"), hard()], LIMITS), Why::HardLinkTarget);
    let valid = archive(&[file(b"Pkg/File"), file(b"pkg/file"), hard()]);
    assert_eq!(must_ok(read_all(&valid, LIMITS, &[], NoPlant), "exact spellings").len(), 3);
}

#[test]
fn source_names_and_targets_share_listing_restrictions() {
    for (path, why) in [(b"d/.GiT/x".as_slice(), PathWhy::Repository), (b"d/a\nb", PathWhy::Newline)] {
        assert_eq!(refused(&[raw(b'0', path, b"", b"")], LIMITS), Why::Path(why));
        for kind in [b'1', b'2'] {
            assert_eq!(refused(&[raw(kind, b"l", path, b"")], LIMITS), Why::Target(why));
        }
    }
}

#[test]
fn parent_steps_cannot_pop_a_possible_unicode_alias() {
    for (name, alias) in [("É", "e\u{301}"), ("ß", "SS")] {
        let pivot = || raw(b'2', name.as_bytes(), b".", b"");
        let link = || raw(b'2', b"l", format!("{alias}/../file").as_bytes(), b"");
        assert_eq!(refused(&[link(), pivot()], LIMITS), Why::TargetEscapes);
        assert_eq!(refused(&[pivot(), link()], LIMITS), Why::TargetEscapes);
    }
    assert_eq!(refused(&[raw(b'2', b"d/l", b"x/./../file", b"")], LIMITS), Why::TargetEscapes);
}

#[test]
fn resolved_link_must_fit_and_stay_under_any_shared_top_folder() {
    let link = |target: &[u8]| raw(b'2', b"pkg/l", target, b"");
    for target in [b"../pkg/x".as_slice(), b"../PKG/x", b"sub/../.././pkg", b"../a/../pkg/x"] {
        assert_eq!(refused(&[link(target)], LIMITS), Why::TargetEscapes);
    }
    let short = Limits { most_path: 5, ..LIMITS };
    assert_eq!(refused(&[link(b"xx")], short), Why::Target(PathWhy::TooLong { len: 6, most: 5 }));
    assert_eq!(refused(&[link(b"../pkg2/x")], LIMITS), Why::TargetEscapes);
}

#[test]
fn writer_refuses_to_discard_data_and_keeps_pax_base_fields_valid() {
    let arena = heap();
    with alloc = arena {
        let mut writer = crate::Writer::new();
        let mut out = Vec::new();
        let mut sink = (&mut out, arena);
        for make in [Make::Dir, Make::Symlink { target: "x" }] {
            let err = must_err(writer.entry_into("p", make, b"x", &mut sink), "non-file data");
            assert_eq!(err.why, crate::WriteWhy::Size { declared: 0, written: 1 });
            assert!(sink.0.is_empty());
        }
        let escape = Make::Symlink { target: "d/../outside" };
        let err = must_err(writer.entry_into("p", escape, &[], &mut sink), "parent target");
        assert_eq!(err.why, crate::WriteWhy::Target(PathWhy::Parent));
        let file = Make::File { exec: false };
        let err = must_err(writer.begin_into("p", file, u64::MAX, &mut sink), "archive cursor overflow");
        assert!(matches!(err.why, crate::WriteWhy::Size { .. }));
        assert!(sink.0.is_empty());
        let path = format!("{}é", "p".repeat(99));
        let target = format!("{}é", "t".repeat(99));
        must_ok(writer.entry_into(&path, Make::Symlink { target: &target }, &[], &mut sink), "long link");
        must_ok(writer.finish_into(&mut sink), "end");
        let base = &out[1024..1536];
        assert!(core::str::from_utf8(&base[..100]).is_ok());
        assert!(core::str::from_utf8(&base[157..257]).is_ok());
        let got = must_ok(read_all(&out, LIMITS, &[1, 512, 513], NoPlant), "pax overrides both");
        assert_eq!(got[0].path, path);
        assert_eq!(got[0].what, format!("symlink {target}"));
    }
}

#[test]
fn failed_growth_releases_pax_buffers_and_component_keys() {
    use blaze_own::testing::every_failure;

    let path = format!("Pkg/{}", "A".repeat(160));
    let target = "target".repeat(20);
    let file_path = format!("data/{path}");
    must_ok(
        every_failure(&heap(), |alloc| {
            // Exercise the public caller-owned output boundary under allocation refusal.
            let mut out = blaze_own::Vec::new_in(alloc);
            let mut writer = crate::Writer::new();
            if let Err(error) = writer.entry(&file_path, Make::File { exec: false }, &[1; 4097], &mut out) {
                assert!(out.is_empty());
                return Err(error);
            }
            writer.entry(&path, Make::Symlink { target: &target }, &[], &mut out)?;
            writer.begin("file", Make::File { exec: false }, 1, &mut out)?;
            writer.data(b"x", &mut out)?;
            writer.end(&mut out)?;
            writer.finish(&mut out)
        }),
        "writer releases scratch on every refusal",
    );

    let archive = archive(&[
        raw(b'L', b"long", b"", path.as_bytes()),
        raw(b'K', b"link", b"", target.as_bytes()),
        raw(b'2', b"base", b".", b""),
    ]);
    must_ok(
        every_failure(&heap(), |alloc| {
            let mut reader = crate::Reader::new_in(LIMITS, alloc);
            let step = reader.step(&archive)?;
            assert!(matches!(step.event, Some(Event::Entry(entry)) if entry.path == path.as_str()));
            Ok::<(), Error>(())
        }),
        "reader releases pending names and trie keys on every refusal",
    );
}

#[test]
fn metadata_must_have_one_unambiguous_consumer() {
    let short = Limits { most_path: 2, ..LIMITS };
    let too_long = PathWhy::TooLong { len: 4, most: 2 };
    for (kind, why) in [(b'L', Why::Path(too_long)), (b'K', Why::Target(too_long))] {
        let header = raw(kind, b"n", b"", b"abcd");
        let mut reader = crate::Reader::new_in(short, heap());
        assert_eq!(must_err(reader.step(&header[..512]), "length alone exceeds bound").why, why);
    }
    let pax = |data: &[u8]| raw(b'x', b"pax", b"", data);
    let file = || raw(b'0', b"f", b"", b"");
    for data in [b"9 path=x\n".as_slice(), b"14 linkpath=x\n", b"9 size=1\n", b"0 a=b\n"] {
        assert_eq!(refused(&[raw(b'g', b"global", b"", data), file()], LIMITS), Why::PaxRecord);
    }
    let long = raw(b'L', b"long", b"", b"y\0");
    assert_eq!(refused(&[long, pax(b"9 path=x\n"), file()], LIMITS), Why::PaxRecord);
    assert_eq!(refused(&[pax(b"9 size=0\n9 size=1\n"), file()], LIMITS), Why::PaxRecord);
    assert_eq!(refused(&[pax(b"9 path=x\n")], LIMITS), Why::Truncated);
    assert_eq!(refused(&[pax(b"21 GNU.sparse.size=1\n"), file()], LIMITS), Why::Kind(b'S'));
    assert_eq!(refused(&[raw(b'5', b"d/", b"", b"x")], LIMITS), Why::Number(Field::Size));
    assert_eq!(refused(&[pax(b"18446744073709551616 path=x\n"), file()], LIMITS), Why::Number(Field::Pax));
    let valid = archive(&[
        raw(b'g', b"global", b"", b"13 comment=x\n"),
        pax(b"9 path=x\n9 size=1\n"),
        raw(b'0', b"f", b"", b"ab"),
        file(),
    ]);
    let got = must_ok(read_all(&valid, LIMITS, &[511, 1, 2], NoPlant), "global comment and local overrides");
    assert_eq!(got[0].path, "x");
    assert_eq!(got[0].bytes, b"a");
    assert_eq!(got[1].path, "f");
    assert!(got[1].bytes.is_empty());
}

#[test]
fn binary_size_preserves_the_full_unsigned_range_and_rejects_negative_or_wide_values() {
    let mut field = [0xff; 12];
    let size = |bytes: &[u8]| crate::read::number(bytes, Field::Size);
    assert_eq!(size(&field), Err(Why::Number(Field::Size)));
    field[..4].copy_from_slice(&[0x80, 0, 0, 1]);
    assert_eq!(size(&field), Err(Why::Number(Field::Size)));
    field[3] = 0;
    assert_eq!(size(&field), Ok(u64::MAX));
}

#[test]
fn signed_legacy_checksum_counts_non_ascii_bytes_as_i8() {
    let mut file = raw(b'0', "é".as_bytes(), b"", b"x");
    file[148..156].fill(b' ');
    let sum: i32 = file[..512].iter().map(|&b| i32::from(i8::from_ne_bytes([b]))).sum();
    file[148..155].copy_from_slice(format!("{sum:06o}\0").as_bytes());
    let got = must_ok(read_all(&archive(&[file]), LIMITS, &[], NoPlant), "signed legacy checksum");
    assert_eq!(got[0].path, "é");
}

#[test]
fn directory_obligations_survive_header_order() {
    let pivot = || raw(b'2', b"d/x", b".", b"");
    let parent = || raw(b'2', b"l", b"d/x/../../file", b"");
    assert_eq!(refused(&[pivot(), parent()], LIMITS), Why::ThroughLink);
    assert_eq!(refused(&[parent(), pivot()], LIMITS), Why::TargetEscapes);
    for target in [b"d/x/".as_slice(), b"d/x/.", b"d/x/y"] {
        let link = || raw(b'2', b"l", target, b"");
        assert_eq!(refused(&[pivot(), link()], LIMITS), Why::ThroughLink);
        assert_eq!(refused(&[link(), pivot()], LIMITS), Why::UnderTarget);
    }
    let child = || raw(b'0', b"d//x/./child", b"", b"");
    assert_eq!(refused(&[child(), pivot()], LIMITS), Why::PathConflict);
    assert_eq!(refused(&[child(), child()], LIMITS), Why::Duplicate);
    assert_eq!(refused(&[raw(b'0', b"d/x", b"", b""), child()], LIMITS), Why::PathConflict);
    assert_eq!(refused(&[raw(b'2', b"l", b"l/..", b"")], LIMITS), Why::ThroughLink);
    let valid = archive(&[
        child(),
        raw(b'5', b"d/x/", b"", b""),
        raw(b'2', b"d/xy", b"x/child", b""),
        raw(b'1', b"alias", b"./d/x/child", b""),
    ]);
    let got = must_ok(read_all(&valid, LIMITS, &[1, 511, 12], NoPlant), "directory after child, distinct sibling");
    assert_eq!(got[2].what, "symlink d/x/child");
    assert_eq!(got[3].what, "hardlink d/x/child");
}

#[test]
fn shared_link_prefixes_stay_distinct_across_index_growth() {
    let arena = heap();
    with alloc = arena {
        let mut out = Vec::new();
        let mut sink = (&mut out, arena);
        let mut writer = crate::Writer::new();
        for i in (0..1024).rev() {
            must_ok(
                writer.entry_into(&format!("pkg/l{i}"), Make::Symlink { target: "lib/tool" }, &[], &mut sink),
                "sibling link",
            );
        }
        must_ok(writer.entry_into("pkg/l1024", Make::File { exec: false }, b"x", &mut sink), "distinct name");
        must_ok(writer.entry_into("pkg/lib", Make::Symlink { target: "other" }, &[], &mut sink), "late link");
        must_ok(writer.finish_into(&mut sink), "finish");
        let error = must_err(read_all(&out, LIMITS, &[511, 1, 513], NoPlant), "shared target directory");
        assert_eq!(error.entry, 1025);
        assert_eq!(error.why, Why::UnderTarget);
    }
}

#[test]
fn hard_links_require_a_prior_file_and_unambiguous_names() {
    let hard = |target: &[u8]| raw(b'1', b"h", target, b"");
    let file = || raw(b'0', b"x", b"", b"");
    assert_eq!(refused(&[hard(b"x"), file()], LIMITS), Why::HardLinkTarget);
    assert_eq!(refused(&[raw(b'5', b"x", b"", b""), hard(b"x")], LIMITS), Why::HardLinkTarget);
    assert_eq!(refused(&[raw(b'2', b"x", b"y", b""), hard(b"x")], LIMITS), Why::ThroughLink);
    assert_eq!(refused(&[file(), hard(b"x/")], LIMITS), Why::Target(PathWhy::NotNormal));
    assert_eq!(refused(&[hard(b"../x")], LIMITS), Why::Target(PathWhy::Parent));
    assert_eq!(refused(&[hard(b"/x")], LIMITS), Why::Target(PathWhy::Absolute));
    assert_eq!(refused(&[hard(b"./c:x")], LIMITS), Why::Target(PathWhy::Absolute));
    assert_eq!(refused(&[raw(b'0', b"./C:/x", b"", b"")], LIMITS), Why::Path(PathWhy::Absolute));
    assert_eq!(refused(&[raw(b'2', b"l", b"../C:/x", b"")], LIMITS), Why::Target(PathWhy::Absolute));
    assert_eq!(refused(&[raw(b'L', b"long", b"", b"x\0y\0"), file()], LIMITS), Why::Path(PathWhy::Nul));
}

#[test]
fn premature_eof_is_terminal() {
    let mut reader = crate::Reader::new_in(LIMITS, heap());
    assert_eq!(must_ok(reader.step(&[0; 512]), "one zero block").consumed, 512);
    let error = must_err(reader.finish(), "missing second block");
    assert_eq!(error.why, Why::Truncated);
    assert_eq!(reader.step(&[0; 512]), Err(error));
    assert_eq!(reader.offset(), 512);
    assert_eq!(reader.finish(), Err(error));
}

#[test]
fn a_refused_link_cannot_be_followed_by_a_successful_finish() {
    let mut reader = crate::Reader::new_in(LIMITS, heap());
    let error = must_err(reader.step(&raw(b'2', b"l", b"../x", b"")), "escapes");
    assert_eq!(error.why, Why::TargetEscapes);
    assert_eq!(reader.step(&[0; 1024]), Err(error));
    assert_eq!(reader.finish(), Err(error));
}

#[test]
fn a_short_entry_stays_open_until_all_its_bytes_arrive() {
    let arena = heap();
    with alloc = arena {
        let mut writer = crate::Writer::new();
        let mut out = Vec::new();
        let mut sink = (&mut out, arena);
        must_ok(writer.begin_into("x", Make::File { exec: false }, 1, &mut sink), "header");
        assert_eq!(must_err(writer.end_into(&mut sink), "short").why, crate::WriteWhy::Size { declared: 1, written: 0 });
        assert_eq!(must_err(writer.finish_into(&mut sink), "still open").why, crate::WriteWhy::Order);
        must_ok(writer.data_into(b"x", &mut sink), "complete the file");
        must_ok(writer.end_into(&mut sink), "pad");
        must_ok(writer.finish_into(&mut sink), "finish");
        assert_eq!(must_ok(read_all(&out, LIMITS, &[], NoPlant), "valid")[0].bytes.as_slice(), b"x");
    }
}

/// The escape oracle's invariants: a hostile archive is refused.
#[derive(Clone, PartialEq, Eq, Debug)]
enum EscapeBroken {
    /// An entry whose path has a `..` component was taken.
    ParentTaken { path: String },
    /// An entry whose path runs through an earlier symbolic link was taken.
    ThroughLinkTaken { path: String, link: String },
    /// A hostile archive was read whole with neither of the above.
    Taken { entries: usize },
}

impl fmt::Display for EscapeBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EscapeBroken::ParentTaken { path } => write!(f, "escape not refused: `{path}` has a `..`"),
            EscapeBroken::ThroughLinkTaken { path, link } => {
                write!(f, "escape not refused: `{path}` runs through the link `{link}`")
            }
            EscapeBroken::Taken { entries } => write!(f, "escape not refused: {entries} entries read"),
        }
    }
}

blaze_sim::plants! {
    /// The bugs planted in the reader's path rules.
    enum EscapePlant breaks EscapeBroken {
        /// The reader as it is.
        None,
        /// `..` taken as a name: `../x` is read.
        ParentUnchecked => EscapeBroken::ParentTaken { .. },
        /// A path through an earlier link taken: `l/x` after `l -> d` is read.
        ThroughLinkUnchecked => EscapeBroken::ThroughLinkTaken { .. },
    }
}

impl EscapePlant {
    /// The crate's plant this control plants.
    fn planted(self) -> TarPlant {
        match self {
            EscapePlant::None => TarPlant::None,
            EscapePlant::ParentUnchecked => TarPlant::ParentUnchecked,
            EscapePlant::ThroughLinkUnchecked => TarPlant::ThroughLinkUnchecked,
        }
    }
}

/// One of two hostile archives, read: refused, or the escape it let through named.
fn escape(tape: &Tape, plant: impl Planted<TarPlant>) -> Result<(), Broken<EscapeBroken>> {
    let all = [
        StdVec::from([raw(b'0', b"../x", b"", b"x")]),
        StdVec::from([raw(b'2', b"l", b"d", b""), raw(b'0', b"l/x", b"", b"x")]),
    ];
    let parts = &all[tape.index(all.len(), "archive")];
    let Ok(got) = read_all(&archive(parts), LIMITS, &[], plant) else {
        return Ok(());
    };
    if let Some(e) = got.iter().find(|e| e.path.split('/').any(|part| part == "..")) {
        return Err(Broken::Oracle(EscapeBroken::ParentTaken { path: e.path.clone() }));
    }
    for (i, e) in got.iter().enumerate() {
        let link = got[..i].iter().find(|l| {
            l.what.starts_with("symlink")
                && e.path.starts_with(&l.path[..])
                && e.path.as_bytes().get(l.path.len()).map_or(true, |&b| b == b'/')
        });
        if let Some(link) = link {
            return Err(Broken::Oracle(EscapeBroken::ThroughLinkTaken { path: e.path.clone(), link: link.path.clone() }));
        }
    }
    Err(Broken::Oracle(EscapeBroken::Taken { entries: got.len() }))
}

#[test]
fn every_escape_plant_is_caught_by_its_invariant() {
    controls(Config::cases(32), |tape, plant: EscapePlant| escape(tape, plant.planted()));
}

#[test]
fn format_faults_are_refused() {
    let mut bad = raw(b'0', b"f", b"", b"x");
    bad[0] = b'g';
    assert!(matches!(refused(&[bad], LIMITS), Why::Checksum { .. }));
    // No end blocks: truncated.
    let only = raw(b'0', b"f", b"", b"x");
    assert_eq!(read_all(&only, LIMITS, &[], NoPlant).map_err(|e| e.why), Err(Why::Truncated));
    // One zero block, then a header.
    let mut half = StdVec::from([0u8; 512]);
    half.extend(raw(b'0', b"f", b"", b"x"));
    assert_eq!(read_all(&half, LIMITS, &[], NoPlant).map_err(|e| e.why), Err(Why::EndBlock));
    let small = Limits { most_entry: 2, most_meta: 8, ..LIMITS };
    assert_eq!(refused(&[raw(b'0', b"f", b"", b"xyz")], small), Why::EntryOver { size: 3, most: 2 });
    assert_eq!(refused(&[raw(b'L', b"././@LongLink", b"", b"0123456789\0")], small), Why::MetaOver { size: 11, most: 8 });
    // The error names its entry: the second, at byte 1024.
    let e = must_err(
        read_all(&archive(&[raw(b'0', b"ok", b"", b"x"), raw(b'0', b"../bad", b"", b"")]), LIMITS, &[], NoPlant),
        "refused",
    );
    assert_eq!((e.entry, e.at, e.name.bytes()), (1, 1024, &b"../bad"[..]));
}

#[test]
fn ustar_absolute_name_with_prefix_and_truncated_or_malformed_blocks_are_refused() {
    // A ustar header whose `prefix` is relative but whose `name` starts with `/`
    // must be rejected as absolute rather than merged into `prefix//name`.
    let mut h = [0u8; 512];
    let name = b"/etc/passwd";
    let prefix = b"pkg";
    h[..name.len()].copy_from_slice(name);
    h[100..108].copy_from_slice(b"0000644\0");
    h[124..136].copy_from_slice(b"00000000000\0");
    h[136..148].copy_from_slice(b"00000000000\0");
    h[156] = b'0';
    h[257..263].copy_from_slice(b"ustar\0");
    h[263..265].copy_from_slice(b"00");
    h[345..345 + prefix.len()].copy_from_slice(prefix);
    h[148..156].fill(b' ');
    let sum: u32 = h.iter().map(|&b| u32::from(b)).sum();
    h[148..155].copy_from_slice(format!("{sum:06o}\0").as_bytes());
    assert_eq!(refused(&[h.to_vec()], LIMITS), Why::Path(PathWhy::Absolute));

    // Truncated EOF trails: single zero block, partial second zero block, partial header.
    let file = raw(b'0', b"f", b"", b"x");
    let mut one_zero = file.clone();
    one_zero.extend_from_slice(&[0u8; 512]);
    assert_eq!(read_all(&one_zero, LIMITS, &[], NoPlant).map_err(|e| e.why), Err(Why::Truncated));
    let mut partial_second = one_zero;
    partial_second.extend_from_slice(&[0u8; 100]);
    assert_eq!(read_all(&partial_second, LIMITS, &[], NoPlant).map_err(|e| e.why), Err(Why::Truncated));
    assert_eq!(read_all(&file[..128], LIMITS, &[], NoPlant).map_err(|e| e.why), Err(Why::Truncated));

    // Malformed PAX records: under-sized length, missing newline, missing `=`, control key, empty meta.
    let ok_file = || raw(b'0', b"f", b"", b"");
    for bad_pax in [
        b"".as_slice(),
        b"1 a=b\n",
        b"9 path=x!",
        b"9 path_x\n",
        b"5 =x\n",
        b"8 a\x01b=x\n",
    ] {
        assert_eq!(refused(&[raw(b'x', b"pax", b"", bad_pax), ok_file()], LIMITS), Why::PaxRecord);
    }
}

impl blaze_sim::Limits for Limits {
    /// The bounds the crate's tests read with; the crate itself ships none (every field is its
    /// caller's choice).
    const SHIPPED: Limits = LIMITS;

    fn draw(tape: &Tape) -> Limits {
        Limits {
            most_path: tape.limit(LIMITS.most_path, 0, "most path"),
            most_meta: tape.limit(LIMITS.most_meta, 0, "most meta"),
            most_entry: tape.limit(LIMITS.most_entry, 0, "most entry"),
            most_total: tape.limit(LIMITS.most_total, 0, "most total"),
            most_entries: tape.limit(LIMITS.most_entries, 0, "most entries"),
            links: *tape.one_of(&[Links::Inside, Links::Refuse], "links"),
        }
    }
}

points! {
    /// Where the bounds' simulation has to get: each bound refusing an archive.
    enum BoundPoint {
        /// `Limits::most_path` refused a path.
        PathOver,
        /// `Limits::most_meta` refused a pax header.
        MetaOver,
        /// `Limits::most_entry` refused a file.
        EntryOver,
        /// `Limits::most_total` refused the files together.
        TotalOver,
        /// `Limits::most_entries` refused a header.
        EntriesOver,
    }
}

/// The bounds' invariants.
#[derive(Clone, PartialEq, Eq, Debug)]
enum BoundBroken {
    /// An archive past the bound `bound` was read whole.
    Passed { bound: &'static str, limits: Limits },
    /// An archive was refused at a bound it does not pass.
    RefusedEarly { why: Why, entry: u32, limits: Limits },
    /// An archive within its bounds was refused for another reason.
    Refused { why: Why },
    /// An archive within its bounds read back as other entries.
    Differs { read: usize, written: usize },
}

impl fmt::Display for BoundBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BoundBroken::Passed { bound, limits } => {
                write!(f, "an archive past its {bound} was read, limits {limits:?}")
            }
            BoundBroken::RefusedEarly { why, entry, limits } => {
                write!(f, "header {entry} refused ({why}) within its bounds, limits {limits:?}")
            }
            BoundBroken::Refused { why } => write!(f, "an archive was refused: {why}"),
            BoundBroken::Differs { read, written } => write!(f, "{read} entries read back, {written} written"),
        }
    }
}

/// Every header block of `archive` before its end: its type flag and its size field.
fn headers(archive: &[u8]) -> StdVec<(u8, u64)> {
    let mut out = StdVec::new();
    let mut at = 0usize;
    while at + 512 <= archive.len() {
        let block = &archive[at..at + 512];
        if block.iter().all(|&b| b == 0) {
            break;
        }
        let size = must_ok(crate::read::number(&block[124..136], Field::Size), "our writer's size field");
        out.push((block[156], size));
        let len = must_ok(usize::try_from(size), "generated entry fits in memory");
        let blocks = len / 512 + if len % 512 == 0 { 0 } else { 1 };
        at += 512 + blocks * 512;
    }
    out
}

/// The bounds' shape: few small entries, so a drawn bound of a few is often past them.
const BOUNDS: Shape = Shape { most_entries: 4, most_depth: 2, most_bytes: 1200 };

/// An archive written here, read under drawn bounds: refused only at a bound it passes.
fn bounds(tape: &Tape) -> Result<(), Broken<BoundBroken>> using alloc: Alloc<'_> {
    let limits: Limits = tape.limits();
    let entries = entries(tape, BOUNDS);
    let archive = write_all(&entries, NoPlant);
    let hs = headers(&archive);
    let files = |upto: usize| hs[..upto].iter().filter(|h| h.0 == b'0').map(|h| h.1);
    // A path as the reader sees it: a directory's with its trailing `/`.
    let longest = entries.iter().map(|(p, m, _)| p.len() + usize::from(*m == Make::Dir)).max().unwrap_or(0);
    match read_all(&archive, limits, &[], NoPlant) {
        Ok(got) => {
            let passed = |bound| Err(Broken::Oracle(BoundBroken::Passed { bound, limits }));
            if hs.len() > limits.most_entries.widen_to::<usize>() {
                return passed("most entries");
            }
            if longest > limits.most_path.widen_to::<usize>() {
                return passed("most path");
            }
            if hs.iter().any(|h| h.0 == b'x' && h.1 > u64::from(limits.most_meta)) {
                return passed("most meta");
            }
            if files(hs.len()).any(|size| size > limits.most_entry) {
                return passed("most entry");
            }
            if files(hs.len()).sum::<u64>() > limits.most_total {
                return passed("most total");
            }
            let want = expected(&entries);
            if got != want {
                return Err(Broken::Oracle(BoundBroken::Differs { read: got.len(), written: want.len() }));
            }
            Ok(())
        }
        Err(e) => {
            let at = e.entry.widen_to::<usize>();
            let header = hs.get(at).copied();
            let legal = match e.why {
                Why::EntriesOver { most } => {
                    tape.reach(BoundPoint::EntriesOver);
                    most == limits.most_entries && e.entry == most && at < hs.len()
                }
                Why::Path(PathWhy::TooLong { len, most }) => {
                    tape.reach(BoundPoint::PathOver);
                    most == limits.most_path && len > most
                }
                Why::MetaOver { size, most } => {
                    tape.reach(BoundPoint::MetaOver);
                    most == limits.most_meta && size > u64::from(most) && header.map(|h| h.1) == Some(size)
                }
                Why::EntryOver { size, most } => {
                    tape.reach(BoundPoint::EntryOver);
                    most == limits.most_entry && size > most && header == Some((b'0', size))
                }
                Why::TotalOver { most } => {
                    tape.reach(BoundPoint::TotalOver);
                    most == limits.most_total && at < hs.len() && files(at + 1).sum::<u64>() > most
                }
                Why::Checksum { .. }
                | Why::Number(_)
                | Why::EndBlock
                | Why::Truncated
                | Why::PaxRecord
                | Why::Kind(_)
                | Why::Device(_)
                | Why::LinksRefused
                | Why::Path(
                    PathWhy::Empty | PathWhy::Absolute | PathWhy::Parent | PathWhy::Nul
                    | PathWhy::Backslash | PathWhy::Newline | PathWhy::Repository | PathWhy::NotUtf8(_) | PathWhy::NotNormal,
                )
                | Why::Target(_)
                | Why::TargetEscapes
                | Why::ThroughLink
                | Why::UnderTarget
                | Why::Duplicate
                | Why::PathConflict
                | Why::HardLinkTarget
                | Why::Alloc(_) => return Err(Broken::Oracle(BoundBroken::Refused { why: e.why })),
            };
            match legal {
                true => Ok(()),
                false => Err(Broken::Oracle(BoundBroken::RefusedEarly { why: e.why, entry: e.entry, limits })),
            }
        }
    }
}

#[test]
fn each_bound_refuses_at_itself_and_nowhere_else() {
    check(Config::cases(1024).must_reach_points(<BoundPoint as Point>::IDS), |tape| {
        with alloc = heap() { bounds(tape) }
    });
}
