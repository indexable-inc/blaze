//! The audit's tests, on fixtures written here: no network, no database fetched.

use alloc::alloc::Global;
use alloc::borrow::ToOwned;
use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use blaze_fetch::{Algo, Digest};
use blaze_semver::{Limits, Op};
use blaze_sim::{Config, Tape};

use crate::advisory::{Advisory, AdvisoryRefused, Database, MOST_ADVISORIES, MOST_ADVISORY_BYTES, MOST_DATABASE_BYTES};
use crate::audit::{DatabaseInput, Index, Input, verify_database};
use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec as CapVec, testing::heap};
use crate::report::Report;
use blaze_manifest::lock::Lock;
use crate::date::Date;
use crate::fetch::{Effect, Event, Fetch, Refused};
use crate::pins::{DatabasePin, GitPin, SourcePins};
use crate::policy::{Settings, Severity};
use crate::source::{OutsidePath, PinRefused, Pinned, Trees, require_git};
use crate::tree::{Kind, TreeFile, TreeRefused, digest, escapes};
use crate::version::{admits, affected, fix, within};
use crate::yanked::{Yanked, yanked};
use crate::{STALE_ACCEPTANCE, UNMAINTAINED, VULNERABLE, WEAK_SOURCE_PIN, YANKED};

type Version = blaze_semver::Version<Global>;
type VersionReq = blaze_semver::VersionReq<Global>;

fn version(text: &str) -> Version {
    Version::parse_in(text, Limits::CARGO, Global).unwrap_or_else(|why| panic!("`{text}` is a version: {why}"))
}

fn version_req(text: &str) -> VersionReq {
    VersionReq::parse_in(text, Limits::CARGO, Global).unwrap_or_else(|why| panic!("`{text}` parses: {why}"))
}

/// `text` read as TOML and lowered, as a manifest's table is handed to [`Settings::parse`].
fn toml_value(text: &str) -> blaze_data::Value<Global> {
    blaze_toml::Document::with_parsed(text, blaze_toml::Limits::CARGO, Global, |doc| doc.to_value_in(Global))
        .unwrap_or_else(|why| panic!("`{text}` is TOML: {}", why.display(text)))
}

// ---------------------------------------------------------------------------------------
// The matcher against a brute-force model.

/// The operators the model knows, as written before a version.
const OPS: [&str; 8] = ["=", ">", ">=", "<", "<=", "~", "^", "*"];

/// One comparator as the model holds it: an operator of [`OPS`] and the parts it gives.
#[derive(Clone, Debug)]
struct Cmp {
    op: &'static str,
    parts: Vec<u64>,
}

impl Cmp {
    fn text(&self) -> String {
        let parts: Vec<String> = self.parts.iter().map(u64::to_string).collect();
        match self.op {
            "*" => format!("{}.*", parts.join(".")),
            op => format!("{op}{}", parts.join(".")),
        }
    }
}

/// The model: what each comparator admits, stated part by part, as cargo's book states it.
fn model_admits(c: &Cmp, v: (u64, u64, u64)) -> bool {
    let v = [v.0, v.1, v.2];
    let n = c.parts.len();
    let prefix = &v[..n];
    let given = c.parts.as_slice();
    let filled = |i: usize| given.get(i).copied().unwrap_or(0);
    let at_least_filled = v >= [filled(0), filled(1), filled(2)];
    match c.op {
        "=" | "*" => prefix == given,
        ">" => prefix > given,
        ">=" => prefix >= given,
        "<" => prefix < given,
        "<=" => prefix <= given,
        "~" if n == 1 => v[0] == given[0],
        "~" => v[0] == given[0] && v[1] == given[1] && at_least_filled,
        "^" => {
            // The left-most non-zero part given, or the last part given when all are zero:
            // every part up to it must equal.
            let keep = given.iter().position(|it| *it != 0).unwrap_or(n - 1);
            v[..=keep] == given[..=keep] && at_least_filled
        }
        _ => unreachable!("an operator of OPS"),
    }
}

fn model_affected(ranges: &[Vec<Cmp>], v: (u64, u64, u64)) -> bool {
    !ranges.iter().any(|range| range.iter().all(|c| model_admits(c, v)))
}

fn req(range: &[Cmp]) -> VersionReq {
    let text: Vec<String> = range.iter().map(Cmp::text).collect();
    version_req(&text.join(", "))
}

/// Parts up to this, so small ranges meet small versions often.
const MOST_PART: u64 = 3;

fn draw_cmp(tape: &Tape) -> Cmp {
    let op = *tape.one_of(&OPS, "op");
    let len = match op {
        "*" => tape.int_in(1usize..=2, "wildcard parts"),
        _ => tape.int_in(1usize..=3, "parts"),
    };
    let parts = (0..len).map(|_| tape.int_in(0u64..=MOST_PART, "part")).collect();
    Cmp { op, parts }
}

fn draw_ranges(tape: &Tape) -> Vec<Vec<Cmp>> {
    let ranges = tape.int_in(0usize..=3, "ranges");
    (0..ranges)
        .map(|_| {
            let wild = |c: &Cmp| c.op == "*";
            let first = draw_cmp(tape);
            // A wildcard stands alone in its range, as people write one.
            if wild(&first) || !tape.bool("a second comparator") {
                return vec![first];
            }
            let mut second = draw_cmp(tape);
            while wild(&second) {
                second = draw_cmp(tape);
            }
            vec![first, second]
        })
        .collect()
}

/// The refinement: for every set of `patched` ranges of one or two comparators of every
/// operator, with one, two or three parts, and every version with parts up to
/// [`MOST_PART`] + 1, [`affected`] says what the part-by-part model of cargo's comparators
/// says.
#[test]
fn the_matcher_agrees_with_the_model() {
    blaze_sim::check(Config::DEFAULT, |tape| {
        let ranges = draw_ranges(tape);
        let reqs: Vec<VersionReq> = ranges.iter().map(|it| req(it)).collect();
        let v = (
            tape.int_in(0u64..=MOST_PART + 1, "major"),
            tape.int_in(0u64..=MOST_PART + 1, "minor"),
            tape.int_in(0u64..=MOST_PART + 1, "patch"),
        );
        let version = Version::new(v.0, v.1, v.2);
        assert_eq!(
            affected(&reqs, &[], &version),
            model_affected(&ranges, v),
            "{version} against {:?}",
            reqs.iter().map(ToString::to_string).collect::<Vec<_>>()
        );
    });
}

/// The matcher with a planted bug: `^0.m.p` taken to keep the major only, as for `^1.m.p`.
fn planted_admits(c: &blaze_semver::Comparator<Global>, v: &Version) -> bool {
    if c.op == Op::Caret && c.major == 0 {
        return v >= &Version::new(0, c.minor.unwrap_or(0), c.patch.unwrap_or(0)) && v.major == 0;
    }
    admits(c, v)
}

/// The control: the oracle catches the planted bug. Over the same small space the property
/// draws from, some caret range and version split the planted matcher from the model.
#[test]
fn the_oracle_catches_a_caret_that_keeps_only_the_major() {
    let mut caught = None;
    'search: for minor in 0..=MOST_PART {
        for patch in 0..=MOST_PART {
            let c = Cmp { op: "^", parts: vec![0, minor, patch] };
            let parsed = req(core::slice::from_ref(&c));
            for v in [(0, minor + 1, 0), (0, minor, patch + 1), (0, 0, patch)] {
                let version = Version::new(v.0, v.1, v.2);
                let planted = parsed.comparators.iter().all(|it| planted_admits(it, &version));
                if planted != model_admits(&c, v) {
                    caught = Some((c.text(), version));
                    break 'search;
                }
            }
        }
    }
    assert!(caught.is_some(), "the model never told the planted caret from cargo's");
}

#[test]
fn a_pre_release_after_the_fix_has_the_fix() {
    let patched = [version_req(">= 1.2.3")];
    assert!(!affected(&patched, &[], &version("1.3.0-rc.1")));
    assert!(affected(&patched, &[], &version("1.2.3-rc.1")));
}

#[test]
fn build_metadata_does_not_change_advisory_precedence() {
    let locked = version("1.2.3+local.7");
    assert!(affected(&[version_req("> 1.2.3")], &[], &locked));
    for range in ["= 1.2.3", "<= 1.2.3", ">= 1.2.3"] {
        assert!(within(&version_req(range), &locked), "{range}");
    }
    let patched = [version_req(">= 1.2.3"), version_req(">= 1.2.4")];
    assert_eq!(fix(&patched, &locked), Some((version("1.2.4"), true)));
}

#[test]
fn less_than_a_release_excludes_its_pre_releases() {
    for (range, excluded) in [("< 2", "2.0.0-alpha.1"), ("< 1.2", "1.2.0-rc.1"), ("< 1.2.3", "1.2.3-rc.1")] {
        assert!(!within(&version_req(range), &version(excluded)), "{range}");
        assert!(within(&version_req(range), &version("1.1.9")), "{range}");
    }
    assert!(within(&version_req("< 1.2.3-rc.1"), &version("1.2.3-beta")));
}

#[test]
fn bounds_carry_across_maximum_parts_without_wrapping() {
    let m = u64::MAX;
    let last = Version::new(m, m, m);
    for range in [format!("> {m}"), format!("> {m}.{m}")] {
        let req = version_req(&range);
        assert!(!within(&req, &last));
        assert!(!within(&req, &version("0.0.0-0")));
        assert_eq!(fix(&[req], &version("1.0.0")), None);
    }
    for range in [format!("^{m}"), format!("~{m}.{m}"), format!("{m}.*"), format!("<= {m}.{m}")] {
        assert!(within(&version_req(&range), &last), "{range}");
    }
    let next = version("2.0.0-0");
    assert!(within(&version_req(&format!("> 1.{m}")), &next));
    assert!(!within(&version_req(&format!("~1.{m}")), &next));
    let patch = version_req(&format!("^0.0.{m}"));
    assert!(within(&patch, &Version::new(0, 0, m)));
    assert!(!within(&patch, &version("0.1.0-0")));
}

#[test]
fn the_fix_is_the_least_patched_start_above_the_version() {
    let patched = [version_req(">= 2.0.1"), version_req("^1.4.2")];
    assert_eq!(fix(&patched, &Version::new(1, 4, 0)), Some((Version::new(1, 4, 2), true)));
    assert_eq!(fix(&patched, &Version::new(1, 9, 0)), Some((Version::new(2, 0, 1), false)));
    assert_eq!(fix(&patched, &Version::new(2, 1, 0)), None);
}

// ---------------------------------------------------------------------------------------
// Advisories.

const ADVISORY: &str = r#"```toml
[advisory]
id = "RUSTSEC-2026-0101"
package = "foo"
date = "2026-10-01"
url = "https://example.com/advisories/0101"
categories = ["memory-corruption"]
keywords = ["overflow"]
aliases = ["CVE-2026-0001", "GHSA-xxxx-yyyy-zzzz"]
cvss = "CVSS:3.1/AV:N/AC:L/PR:N/UI:N/S:U/C:H/I:H/A:H"

[affected]
os = ["linux"]
functions = { "foo::parse" = ["< 1.2.4"] }

[versions]
patched = [">= 1.2.4"]
unaffected = ["< 1.0.0"]
```

# Out-of-bounds write in `foo::parse`

A long input writes past the buffer.
"#;

const UNMAINTAINED_ADVISORY: &str = r#"```toml
[advisory]
id = "RUSTSEC-2025-0007"
package = "bar"
date = "2025-03-02"
informational = "unmaintained"

[versions]
patched = []
```

# `bar` is unmaintained

Its author archived it.
"#;

fn read_advisory(file: &str, bytes: &[u8]) -> Result<Guarded<Advisory>, AdvisoryRefused> {
    let item = with alloc = heap().alloc() { Advisory::parse(file, bytes)? };
    Ok(guarded(item))
}

fn read_database(files: &[(&str, &[u8])]) -> Result<Guarded<Database>, AdvisoryRefused> {
    let db = with alloc = heap().alloc() { Database::parse(files)? };
    Ok(guarded(db))
}

#[test]
fn an_advisory_reads_back_what_it_renders() {
    let read = read_advisory("crates/foo/RUSTSEC-2026-0101.md", ADVISORY.as_bytes()).unwrap();
    assert_eq!(read.title, "Out-of-bounds write in `foo::parse`");
    assert_eq!(read.functions.len(), 1);
    assert_eq!(read.patched, [">= 1.2.4"]);
    let rendered = read.render();
    let again = read_advisory("crates/foo/RUSTSEC-2026-0101.md", rendered.as_bytes()).unwrap();
    assert_eq!(*again, *read);
    assert_eq!(again.render(), rendered, "a render is a fixed point");

    let informational = read_advisory("crates/bar/RUSTSEC-2025-0007.md", UNMAINTAINED_ADVISORY.as_bytes()).unwrap();
    let again = read_advisory("crates/bar/RUSTSEC-2025-0007.md", informational.render().as_bytes()).unwrap();
    assert_eq!(*again, *informational);
}

fn refused(file: &str, text: &str) -> String {
    match read_advisory(file, text.as_bytes()) {
        Ok(it) => panic!("`{file}` was read: {:?}", *it),
        Err(why) => why.to_string(),
    }
}

#[test]
fn a_malformed_advisory_is_refused_by_name() {
    let file = "crates/foo/RUSTSEC-2026-0101.md";
    let said = refused(file, &ADVISORY.replace("cvss =", "severity ="));
    assert!(said.contains("`advisory.severity`") && said.contains(file), "{said}");
    let said = refused(file, &ADVISORY.replace("[versions]", "[versions]\nfixed = []"));
    assert!(said.contains("`versions.fixed`"), "{said}");
    let said = refused("crates/bar/RUSTSEC-2026-0101.md", ADVISORY);
    assert!(said.contains("belongs at `crates/foo/RUSTSEC-2026-0101.md`"), "{said}");
    let said = refused(file, &ADVISORY.replace("RUSTSEC-2026-0101", "RUSTSEC-26-0101"));
    assert!(said.contains("no RUSTSEC-YYYY-NNNN"), "{said}");
    let said = refused(file, &ADVISORY.replace(">= 1.2.4", ">= one"));
    assert!(said.contains("`versions.patched` range `>= one`"), "{said}");
    let said = refused(file, &ADVISORY.replace("2026-10-01", "2026-13-01"));
    assert!(said.contains("`advisory.date`"), "{said}");
    let said = refused(file, &ADVISORY.replace("```toml", "```"));
    assert!(said.contains("```toml fence"), "{said}");
    let said = refused("crates/bar/RUSTSEC-2025-0007.md", &UNMAINTAINED_ADVISORY.replace("unmaintained\"", "abandoned\""));
    assert!(said.contains("`advisory.informational` = `abandoned`"), "{said}");
}

#[test]
fn advisory_requires_complete_fields_and_a_nonempty_heading() {
    let file = "crates/foo/RUSTSEC-2026-0101.md";
    let (front, _) = ADVISORY.split_once("# Out-of-bounds").unwrap();
    for partial in [b"".as_slice(), b"\xff", b"```toml\n[advisory]", front.as_bytes()] {
        assert!(matches!(read_advisory(file, partial), Err(AdvisoryRefused::Bad { .. })));
    }
    for invalid in [
        format!("{front}#  \t\nbody"),
        format!("{front}# title\0tail"),
        ADVISORY.replace("[versions]", "[versions"),
        ADVISORY.replace("id = \"RUSTSEC-2026-0101\"", ""),
        ADVISORY.replace("package = \"foo\"", ""),
        ADVISORY.replace("date = \"2026-10-01\"", ""),
        ADVISORY.replace("RUSTSEC-2026-0101", "RUSTSEC-2026-0é1"),
        ADVISORY.replace("2026-10-01", "1900-02-29"),
        ADVISORY.replace("[advisory]", "[advisory]\nwithdrawn = '2026-09-30'"),
        ADVISORY.replace("[advisory]", "[advisory]\npackage = 'foo'"),
        ADVISORY.replace("[\"linux\"]", &format!("{}0{}", "[".repeat(256), "]".repeat(256))),
    ] {
        assert!(refused(file, &invalid).contains(file));
    }
}

#[test]
fn advisory_validates_every_range_before_indexing() {
    let file = "crates/foo/RUSTSEC-2026-0101.md";
    for invalid in ["", "=>1", ">=18446744073709551616", ">=2, <1", ">1.2.3, <=1.2.3"] {
        for (old, field) in [
            (">= 1.2.4", "versions.patched"),
            ("< 1.0.0", "versions.unaffected"),
            ("< 1.2.4", "affected.functions.foo::parse"),
        ] {
            let said = refused(file, &ADVISORY.replace(old, invalid));
            assert!(said.contains(field), "{said}");
        }
    }
    let all = ADVISORY.replace(">= 1.2.4", "*");
    assert!(read_advisory(file, all.as_bytes()).is_ok());
}

#[test]
fn large_function_table_keeps_each_paths_ranges() {
    let functions = (1..=1024).rev().map(|n| format!("\"foo::f{n:04}\" = [\"={n}.0.0\"]"))
        .collect::<Vec<_>>().join(", ");
    let text = ADVISORY.replace("\"foo::parse\" = [\"< 1.2.4\"]", &functions);
    let advisory = read_advisory("crates/foo/RUSTSEC-2026-0101.md", text.as_bytes()).unwrap();
    assert_eq!(advisory.functions.len(), 1024);
    for (n, (path, ranges)) in (1..).zip(advisory.functions.iter()) {
        assert_eq!(path, &format!("foo::f{n:04}"));
        assert_eq!(ranges.as_slice(), &[format!("={n}.0.0")]);
    }
}

#[test]
fn database_indexes_many_ids_and_refuses_duplicate_paths_before_decoding() {
    let rows: Vec<_> = (1..=1024).rev().map(|n| {
        let id = format!("RUSTSEC-2026-{n:04}");
        let file = format!("crates/foo/{id}.md");
        let text = format!("```toml\n[advisory]\nid='{id}'\npackage='foo'\ndate='2026-01-01'\n[versions]\n```\n# Title");
        (file, text)
    }).collect();
    let mut files: Vec<_> = rows.iter().map(|(file, text)| (file.as_str(), text.as_bytes())).collect();
    let db = read_database(&files).unwrap();
    let found = db.of("FOO");
    assert_eq!(found.len(), 1024);
    assert!(found.iter().zip(found.iter().skip(1)).all(|(a, b)| a.id < b.id));
    assert!(db.of("other").is_empty());
    files.push(("crates/foo/RUSTSEC-2026-0512.md", b"truncated"));
    assert!(matches!(read_database(&files), Err(AdvisoryRefused::Bad { why, .. }) if why.contains("more than once")));
    let many = vec![("crates/foo/a.md", b"".as_slice()); MOST_ADVISORIES + 1];
    assert!(matches!(read_database(&many), Err(AdvisoryRefused::TooMany { .. })));
}

#[test]
fn withdrawn_advisories_still_reserve_their_ids() {
    let foo = "crates/foo/RUSTSEC-2026-0101.md";
    let bar = "crates/bar/RUSTSEC-2026-0101.md";
    let withdrawn = ADVISORY.replace("[advisory]", "[advisory]\nwithdrawn = \"2026-10-02\"");
    let other = withdrawn.replace("foo", "bar");
    let active = ADVISORY.replace("foo", "bar");
    let duplicate = read_database(&[(bar, active.as_bytes()), (foo, ADVISORY.as_bytes())]);
    assert!(matches!(duplicate, Err(AdvisoryRefused::Bad { why, .. }) if why.contains("RUSTSEC-2026-0101")));
    let db = read_database(&[(bar, other.as_bytes())]).unwrap();
    assert!(db.advisories.is_empty());
    assert_eq!(db.withdrawn, ["RUSTSEC-2026-0101"]);
    for first in [ADVISORY, withdrawn.as_str()] {
        let result = read_database(&[(foo, first.as_bytes()), (bar, other.as_bytes())]);
        assert!(matches!(result, Err(AdvisoryRefused::Bad { why, .. }) if why.contains("RUSTSEC-2026-0101")));
    }
}

#[test]
fn database_size_is_checked_before_parsing_files() {
    let block = vec![0u8; MOST_ADVISORY_BYTES];
    let files = vec![("crates/foo/test.md", block.as_slice()); MOST_DATABASE_BYTES / block.len() + 1];
    assert!(matches!(
        read_database(&files),
        Err(AdvisoryRefused::DatabaseTooBig { bytes }) if bytes == files.len() * block.len()
    ));
}

#[test]
fn an_oversized_advisory_is_refused_before_it_is_read() {
    let mut text = ADVISORY.to_owned();
    text.push_str(&"x".repeat(MOST_ADVISORY_BYTES));
    let said = read_advisory("crates/foo/RUSTSEC-2026-0101.md", text.as_bytes());
    assert!(matches!(&said, Err(AdvisoryRefused::TooBig { file, .. }) if file == "crates/foo/RUSTSEC-2026-0101.md"), "{:?}", said.as_ref().err());
}

// ---------------------------------------------------------------------------------------
// A workspace: a lock, a database, settings, pins.

const COMMIT: &str = "575ed6b8ceb79ffaf247ecf7e34333876b0d5be4";
const FORK: &str = "https://example.com/o/forked";
const SUM: &str = "0000000000000000000000000000000000000000000000000000000000000000";

fn blocks() -> Vec<String> {
    let registry = "registry+https://github.com/rust-lang/crates.io-index";
    vec![
        "[[package]]\nname = \"app\"\nversion = \"0.1.0\"\ndependencies = [\n \"bar\",\n \"forked\",\n \"foo\",\n]\n".to_owned(),
        "[[package]]\nname = \"tool\"\nversion = \"0.1.0\"\ndependencies = [\n \"bar\",\n]\n".to_owned(),
        format!("[[package]]\nname = \"bar\"\nversion = \"0.3.1\"\nsource = \"{registry}\"\nchecksum = \"{SUM}\"\ndependencies = [\n \"foo\",\n]\n"),
        format!("[[package]]\nname = \"foo\"\nversion = \"1.2.0\"\nsource = \"{registry}\"\nchecksum = \"{SUM}\"\n"),
        format!("[[package]]\nname = \"forked\"\nversion = \"0.2.0\"\nsource = \"git+{FORK}?branch=main#{COMMIT}\"\n"),
    ]
}

/// `text` read by the one lock reader, in the global allocator.
fn read_lock(text: &str) -> Lock<'static> {
    Lock::read(text.as_bytes(), blaze_own::testing::heap().alloc()).unwrap()
}

fn lock_of(order: &[usize]) -> Lock<'static> {
    let blocks = blocks();
    let mut text = "version = 4\n".to_owned();
    for at in order {
        text.push('\n');
        text.push_str(&blocks[*at]);
    }
    read_lock(&text)
}

fn database() -> Guarded<Database> {
    read_database(&[
        ("crates/foo/RUSTSEC-2026-0101.md", ADVISORY.as_bytes()),
        ("crates/bar/RUSTSEC-2025-0007.md", UNMAINTAINED_ADVISORY.as_bytes()),
        ("README.md", b"not an advisory"),
    ])
    .unwrap()
}

fn tree_of(text: &str) -> Digest {
    Digest::of(Algo::Blake3, text.as_bytes())
}

/// Trees the test says, by (url, commit).
struct Fixed(BTreeMap<(String, String), Result<Option<Digest>, String>>);

impl Trees for Fixed {
    fn tree(&mut self, url: &str, commit: &str, _: Algo) -> Result<Option<Digest>, String> {
        self.0.get(&(url.to_owned(), commit.to_owned())).cloned().unwrap_or(Ok(None))
    }
}

fn fork_on_disk(tree: Result<Option<Digest>, String>) -> Fixed {
    Fixed(BTreeMap::from([((FORK.to_owned(), COMMIT.to_owned()), tree)]))
}

type Guarded<T> = LinearGuard<T, fn(T)>;

fn guarded<T: DropWith<Alloc<'static>>>(#[blaze::consumes] value: T) -> Guarded<T> {
    LinearGuard::new(value, |it: T| it.drop_with(heap().alloc()))
}

fn pinned_fork(tree: Digest) -> Guarded<SourcePins> {
    let mut pins = guarded(SourcePins::default());
    with alloc = heap().alloc() { pins.set_git(GitPin { url: FORK.to_owned(), commit: COMMIT.to_owned(), tree }).expect("insert pin"); }
    pins.advisories = Some(DatabasePin { from: None, tree: tree_of("db") });
    pins
}

struct NoYanks;

impl Index for NoYanks {
    fn file(&mut self, _: &str, package: &str, out: &mut CapVec<u8>) -> bool using alloc: Alloc<'_> {
        assert!(out.is_empty());
        let line = match package {
            "foo" => "{\"name\":\"foo\",\"vers\":\"1.2.0\",\"yanked\":false}\n",
            "bar" => "{\"name\":\"bar\",\"vers\":\"0.3.1\",\"yanked\":true}\n",
            _ => return false,
        };
        out.extend_from_slice(line.as_bytes());
        true
    }
}

fn settings(accept: &str) -> Guarded<Settings> {
    let table = toml_value(&format!("accept = [{accept}]\n"));
    guarded(with alloc = heap().alloc() { Settings::parse(Some(&table)).unwrap() })
}

fn audit(input: Input<'_>) -> Guarded<Report> {
    let report = with alloc = heap().alloc() { crate::audit(input) };
    guarded(report)
}

fn report_on(order: &[usize], settings: &Settings, today: &str) -> Guarded<Report> {
    let lock = lock_of(order);
    let database = database();
    let pins = pinned_fork(tree_of("fork"));
    let mut trees = fork_on_disk(Ok(Some(tree_of("fork"))));
    let mut index = NoYanks;
    let members = ["app".to_owned(), "tool".to_owned()];
    audit(Input {
        lock: &lock,
        members: &members,
        outside: &[],
        pins: &pins,
        settings,
        database: DatabaseInput::Read { path: "advisory-db".to_owned(), tree: tree_of("db"), database: &database },
        trees: &mut trees,
        index: Some(&mut index),
        today: Date::parse(today).unwrap(),
    })
}

#[test]
fn a_dangling_public_lock_id_is_reported_without_losing_valid_chains() {
    let mut lock = lock_of(&[0, 1, 2, 3, 4]);
    lock.packages[0].deps.push(blaze_manifest::lock::LockId(u32::MAX));
    let report = audit(Input {
        lock: &lock,
        members: &[],
        outside: &[],
        pins: &guarded(SourcePins::default()),
        settings: &guarded(Settings::default()),
        database: DatabaseInput::Unset("offline".to_owned()),
        trees: &mut fork_on_disk(Ok(None)),
        index: None,
        today: Date::from_unix_days(0),
    });
    assert!(report.not_checked.iter().any(|it| it.contains("absent lock package")));
    assert!(report.findings.iter().any(|it| it.package == "forked" && it.chain.len() == 2));
}

#[test]
fn advisory_scope_agrees_with_the_fetch_plan() {
    let db = database();
    for (source, advised) in [
        ("registry+https://index.crates.io/", true),
        ("sparse+https://index.crates.io", true),
        ("registry+https://github.com/rust-lang/crates.io-index/", true),
        ("sparse+https://index.crates.io.example/", false),
    ] {
        let lock = read_lock(&format!(
            "[[package]]\nname='foo'\nversion='1.2.0+local'\nsource='{source}'\nchecksum='{SUM}'\n"
        ));
        let report = audit(Input {
            lock: &lock,
            members: &[],
            outside: &[],
            pins: &pinned_fork(tree_of("fork")),
            settings: &guarded(Settings::default()),
            database: DatabaseInput::Read { path: "db".to_owned(), tree: tree_of("db"), database: &db },
            trees: &mut fork_on_disk(Ok(None)),
            index: None,
            today: Date::parse("2026-11-13").unwrap(),
        });
        assert_eq!(report.findings.iter().any(|it| it.rule == VULNERABLE), advised, "{source}");
    }
}

#[test]
fn registry_checksum_conflicts_and_yanks_are_independent() {
    struct IndexRows;
    impl Index for IndexRows {
        fn file(&mut self, _: &str, _: &str, out: &mut CapVec<u8>) -> bool using alloc: Alloc<'_> {
            out.extend_from_slice(format!(
                r#"{{"name":"foo","vers":"1.2.0+a","cksum":"{SUM}","yanked":true}}
{{"name":"foo","vers":"1.2.0+b","cksum":"{}"}}
{{"name":"foo","vers":"1.2.0+c","cksum":null,"yanked":true}}"#, "A".repeat(64)
            ).as_bytes());
            true
        }
    }
    for (build, conflict) in [("a", true), ("b", false), ("c", true)] {
        let lock = read_lock(&format!(
            "[[package]]\nname='foo'\nversion='1.2.0+{build}'\nsource='sparse+https://index.crates.io/'\nchecksum='{}'\n",
            "a".repeat(64)
        ));
        let report = audit(Input {
            lock: &lock, members: &[], outside: &[], pins: &guarded(SourcePins::default()), settings: &guarded(Settings::default()),
            database: DatabaseInput::Unset("fixture".to_owned()), trees: &mut fork_on_disk(Ok(None)),
            index: Some(&mut IndexRows), today: Date::parse("2026-11-13").unwrap(),
        });
        assert_eq!(report.findings.iter().any(|it| it.rule == WEAK_SOURCE_PIN), conflict);
        assert_eq!(report.findings.iter().any(|it| it.rule == YANKED), conflict);
    }
}

#[test]
fn malformed_index_rows_never_clear_the_locked_version() {
    let locked = version("1.2.3");
    for row in [
        r#"{"name":"foo","vers":"1.2.3""#,
        r#"{"vers":"1.2.3"}"#,
        r#"{"name":"foo","vers":"1.2.3","yanked":"false"}"#,
        r#"{"name":"foo","vers":"1.2.3","yanked":true,"yanked":false}"#,
        r#"{"name":"foo","vers":"18446744073709551616.2.3"}"#,
        r#"{"name":"foo","vers":"1.2.3-01"}"#,
        r#"{"name":"foo","vers":"1.2.3+bad..build"}"#,
    ] {
        assert!(matches!(yanked("foo", &locked, row.as_bytes()), Yanked::NotChecked(why) if why.contains("line 1")));
    }
}

#[test]
fn an_invalid_index_version_invalidates_even_a_matching_line() {
    let valid = r#"{"name":"foo","vers":"1.2.3","yanked":false}"#;
    let bad = r#"{"name":"foo","vers":"broken","yanked":false}"#;
    let locked = version("1.2.3");
    assert_eq!(yanked("foo", &locked, valid.as_bytes()), Yanked::No);
    for lines in [format!("{valid}\n{bad}"), format!("{bad}\n{valid}")] {
        assert!(matches!(yanked("foo", &locked, lines.as_bytes()), Yanked::NotChecked(why) if why.contains("line")));
    }
}

#[test]
fn a_workspace_reports_each_package_once_with_its_chain_and_fix() {
    let report = report_on(&[0, 1, 2, 3, 4], &guarded(Settings::default()), "2026-11-13");
    let foo = report.findings.iter().find(|it| it.rule == VULNERABLE).unwrap();
    assert_eq!(foo.package, "foo");
    assert_eq!(foo.advisory.as_deref(), Some("RUSTSEC-2026-0101"));
    assert_eq!(foo.chain, ["app 0.1.0", "foo 1.2.0"], "the shortest chain, app's direct dependency");
    assert_eq!(foo.fix.as_deref(), Some("1.2.4"));
    assert!(foo.compatible);
    assert_eq!(foo.change.as_deref(), Some("in the manifest of `app 0.1.0`, `foo = \"1.2.4\"`"));
    assert_eq!(foo.functions, ["foo::parse"]);
    let bar = report.findings.iter().find(|it| it.rule == UNMAINTAINED).unwrap();
    assert_eq!(bar.severity, Severity::Warning);
    let yanked = report.findings.iter().find(|it| it.rule == YANKED).unwrap();
    assert_eq!((yanked.package.as_str(), yanked.version.as_str()), ("bar", "0.3.1"));
    assert!(!report.ok);
    assert_eq!(report.database.as_ref().and_then(|it| it.age_days), Some(43));
    assert!(report.pinned.iter().any(|it| it.package == "forked" && it.verified));
}

/// The invariant: the report, as JSON and as text, does not depend on the order of the
/// lock's packages.
#[test]
fn the_report_does_not_depend_on_the_lock_order() {
    blaze_sim::check(Config::DEFAULT, |tape| {
        let mut order: Vec<usize> = (0..blocks().len()).collect();
        tape.shuffle(&mut order, "lock order");
        let settings = settings("{ id = \"RUSTSEC-2024-0001\", reason = \"gone\", until = \"2027-01-01\" }");
        let base = report_on(&[0, 1, 2, 3, 4], &settings, "2026-11-13");
        let shuffled = report_on(&order, &settings, "2026-11-13");
        assert_eq!(shuffled.json(), base.json(), "order {order:?}");
        assert_eq!(shuffled.text(), base.text());
    });
}

#[test]
fn an_acceptance_holds_through_its_day_and_not_after() {
    let settings = settings("{ id = \"RUSTSEC-2026-0101\", reason = \"parse is fed only our own files\", until = \"2026-11-13\" }");
    let on = report_on(&[0, 1, 2, 3, 4], &settings, "2026-11-13");
    let foo = on.findings.iter().find(|it| it.rule == VULNERABLE).unwrap();
    assert_eq!(foo.severity, Severity::Accepted);
    assert_eq!(foo.expired, None);
    let after = report_on(&[0, 1, 2, 3, 4], &settings, "2026-11-14");
    let foo = after.findings.iter().find(|it| it.rule == VULNERABLE).unwrap();
    assert_eq!(foo.severity, Severity::Error);
    assert_eq!(foo.expired.as_deref(), Some("2026-11-13"));
    assert!(!on.findings.iter().any(|it| it.rule == STALE_ACCEPTANCE));
}

#[test]
fn an_acceptance_that_matches_nothing_is_stale() {
    let settings = settings("{ id = \"RUSTSEC-2024-0001\", reason = \"gone\", until = \"2027-01-01\" }");
    let report = report_on(&[0, 1, 2, 3, 4], &settings, "2026-11-13");
    let stale = report.findings.iter().find(|it| it.rule == STALE_ACCEPTANCE).unwrap();
    assert_eq!(stale.advisory.as_deref(), Some("RUSTSEC-2024-0001"));
}

#[test]
fn an_acceptance_needs_a_reason_and_an_expiry() {
    let parse = |accept: &str| {
        let table = toml_value(&format!("accept = [{accept}]\n"));
        with alloc = heap().alloc() {
            Settings::parse(Some(&table)).map(|it| it.drop_with(heap().alloc())).map_err(|it| it.to_string())
        }
    };
    let said = parse("{ id = \"RUSTSEC-2026-0101\", reason = \" \", until = \"2027-01-01\" }").unwrap_err();
    assert!(said.contains("empty reason"), "{said}");
    let said = parse("{ id = \"RUSTSEC-2026-0101\", reason = \"ok\" }").unwrap_err();
    assert!(said.contains("no `until`"), "{said}");
    let said = parse("{ id = \"RUSTSEC-2026-0101\", reason = \"ok\", until = \"soon\" }").unwrap_err();
    assert!(said.contains("YYYY-MM-DD"), "{said}");
}

// ---------------------------------------------------------------------------------------
// Source pins.

type SourceResults = (CapVec<PinRefused>, CapVec<Pinned>);

fn check(
    lock: &Lock<'_>,
    outside: &[OutsidePath],
    pins: &SourcePins,
    settings: &Settings,
    trees: &mut dyn Trees,
) -> Guarded<SourceResults> {
    let results = with alloc = heap().alloc() {
        crate::source::check(lock, outside, pins, settings, trees)
    };
    guarded(results)
}

fn sources(pins: &SourcePins, trees: &mut Fixed) -> Guarded<SourceResults> {
    check(&lock_of(&[0, 1, 2, 3, 4]), &[], pins, &guarded(Settings::default()), trees)
}

#[test]
fn source_findings_bind_versions_only_to_matching_lock_sources() {
    let blocks = blocks();
    let registry = blocks[3].replace(&format!("checksum = \"{SUM}\""), "");
    let lock = read_lock(&format!("version = 4\n{registry}{}", blocks[4]));
    let report = audit(Input {
        lock: &lock,
        members: &[],
        outside: &[OutsidePath { package: "foo".to_owned(), path: "/local/foo".to_owned() }],
        pins: &guarded(SourcePins::default()),
        settings: &guarded(Settings::default()),
        database: DatabaseInput::Unset("fixture".to_owned()),
        trees: &mut fork_on_disk(Ok(None)),
        index: None,
        today: Date::parse("2026-11-13").unwrap(),
    });
    for (rule, package, version) in [
        (WEAK_SOURCE_PIN, "forked", "0.2.0"),
        (WEAK_SOURCE_PIN, "foo", "1.2.0"),
        (crate::UNPINNED_PATH, "foo", ""),
    ] {
        assert!(report.findings.iter().any(|it| it.rule == rule && it.package == package && it.version == version));
    }
}

#[test]
fn digest_equality_covers_the_algorithm_and_every_byte() {
    let zeros = [0; 64];
    for algo in Algo::ALL {
        let digest = Digest::new(algo, &zeros[..algo.len()]).unwrap();
        assert!(crate::ct_eq_digest(&digest, &digest));
        for i in 0..algo.len() {
            let mut changed = zeros;
            changed[i] = 1;
            let other = Digest::new(algo, &changed[..algo.len()]).unwrap();
            assert!(!crate::ct_eq_digest(&digest, &other), "{algo:?} byte {i}");
        }
    }
    let blake = Digest::new(Algo::Blake3, &zeros[..32]).unwrap();
    let sha = Digest::new(Algo::Sha256, &zeros[..32]).unwrap();
    assert!(!crate::ct_eq_digest(&blake, &sha));
}

#[test]
fn a_git_source_without_its_tree_pinned_is_refused() {
    let (refused, _) = &*sources(&guarded(SourcePins::default()), &mut fork_on_disk(Ok(Some(tree_of("fork")))));
    assert_eq!(refused.len(), 1);
    let said = refused[0].to_string();
    assert!(matches!(refused[0], PinRefused::Missing { .. }));
    for part in ["`forked`", FORK, COMMIT, "`blaze audit pin`", WEAK_SOURCE_PIN] {
        assert!(said.contains(part), "`{said}` names {part}");
    }
}

#[test]
fn a_git_tree_that_is_not_its_pin_is_refused_naming_both() {
    let (refused, _) = &*sources(&pinned_fork(tree_of("fork")), &mut fork_on_disk(Ok(Some(tree_of("another")))));
    let said = refused[0].to_string();
    assert!(said.contains(&tree_of("fork").to_string()) && said.contains(&tree_of("another").to_string()), "{said}");
}

#[test]
fn a_git_tree_that_is_its_pin_is_accepted() {
    let (refused, passed) = &*sources(&pinned_fork(tree_of("fork")), &mut fork_on_disk(Ok(Some(tree_of("fork")))));
    assert!(refused.is_empty());
    assert!(matches!(&passed[..], [crate::source::Pinned::Git { verified: true, .. }]));
}

#[test]
fn symlinks_must_stay_inside_the_hashed_tree_at_every_step() {
    for target in ["", "a\0b", "/abs", "a\\b", "C:rel", ".GiT/../file", "a/../.cargo-ok", ".blaze-ok/../file"] {
        assert!(escapes("link", target), "{target:?}");
    }
    assert!(escapes("/dir/link", "file"));
    assert!(escapes("dir/C:link", "file"));
    assert!(!escapes("dir/name:link", "file"));
    assert!(escapes("dir/../link", "file"));
    assert!(escapes("dir//./link", "../../file"));
    assert!(escapes("dir/link", "../.cargo-ok"));
    assert!(!escapes("dir/link", ".cargo-ok"));
    assert!(!escapes("dir//./link", "../file"));
    let invalid = TreeFile { path: "link", kind: Kind::Link, bytes: b"\xff" };
    assert!(matches!(digest(&[invalid], Algo::Blake3), Err(TreeRefused::Escapes { .. })));
}

#[test]
fn link_components_expand_before_the_rest_of_the_target() {
    let up = TreeFile { path: "dir/up", kind: Kind::Link, bytes: b".." };
    for target in ["dir/up/../file", "dir/up/.cargo-ok", "dir/up/alias"] {
        assert!(!escapes("alias", target));
        let alias = TreeFile { path: "alias", kind: Kind::Link, bytes: target.as_bytes() };
        assert!(matches!(digest(&[alias, up], Algo::Blake3), Err(TreeRefused::Escapes { .. })), "{target}");
    }
    let safe = TreeFile { path: "alias", kind: Kind::Link, bytes: b"dir/up/file" };
    assert!(digest(&[up, safe], Algo::Blake3).is_ok());
    let deep = TreeFile { path: "d", kind: Kind::Link, bytes: b"x/y" };
    let back_in = TreeFile { path: "alias", kind: Kind::Link, bytes: b"d/../../file" };
    assert!(digest(&[deep, back_in], Algo::Blake3).is_ok());
}

#[test]
fn tree_paths_and_link_expansions_are_bounded() {
    assert!(escapes("link", "./link"));
    assert!(escapes("dir//./link", "link"));
    let cycle = [
        TreeFile { path: "one", kind: Kind::Link, bytes: b"two" },
        TreeFile { path: "two", kind: Kind::Link, bytes: b"one" },
    ];
    assert!(matches!(digest(&cycle, Algo::Blake3), Err(TreeRefused::Escapes { .. })));
    let repeat = [
        TreeFile { path: "here", kind: Kind::Link, bytes: b"." },
        TreeFile { path: "alias", kind: Kind::Link, bytes: b"here/here/file" },
    ];
    assert!(digest(&repeat, Algo::Blake3).is_ok());
    let deep = format!("{}leaf", "d/".repeat(256));
    let long = "x".repeat(crate::tree::MOST_PATH_BYTES + 1);
    for path in [deep.as_str(), long.as_str()] {
        let file = TreeFile { path, kind: Kind::File, bytes: b"" };
        assert!(matches!(digest(&[file], Algo::Blake3), Err(TreeRefused::Listing(_))));
        assert!(escapes("link", path));
    }
}

#[test]
fn symlink_resolution_allows_forty_hops() {
    let paths: Vec<String> = (0..=41).map(|i| format!("link{i}")).collect();
    let links: Vec<TreeFile<'_>> = paths.windows(2)
        .map(|pair| TreeFile { path: pair[0].as_str(), kind: Kind::Link, bytes: pair[1].as_bytes() })
        .collect();
    assert!(digest(&links[1..], Algo::Blake3).is_ok());
    assert!(matches!(digest(&links, Algo::Blake3), Err(TreeRefused::Escapes { .. })));
}

#[test]
fn a_tree_whose_symlink_escapes_is_refused() {
    let files = [
        TreeFile { path: "src/lib.rs", kind: Kind::File, bytes: b"pub fn f() {}" },
        TreeFile { path: "src/secrets", kind: Kind::Link, bytes: b"../../../home/.ssh/id_ed25519" },
    ];
    let said = digest(&files, Algo::Blake3);
    assert!(matches!(&said, Err(TreeRefused::Escapes { path, .. }) if path == "src/secrets"), "{said:?}");
    let inside = [
        TreeFile { path: "src/lib.rs", kind: Kind::File, bytes: b"pub fn f() {}" },
        TreeFile { path: "src/alias.rs", kind: Kind::Link, bytes: b"lib.rs" },
        TreeFile { path: ".git/HEAD", kind: Kind::File, bytes: b"ref: refs/heads/main" },
        TreeFile { path: ".cargo-ok", kind: Kind::File, bytes: b"ok" },
    ];
    let with_marks = digest(&inside, Algo::Blake3).unwrap();
    assert_eq!(with_marks, digest(&inside[..2], Algo::Blake3).unwrap(), "a .git and a fetcher's mark are not hashed");

    let why = digest(&files, Algo::Blake3).unwrap_err().to_string();
    let (refused, _) = &*sources(&pinned_fork(tree_of("fork")), &mut fork_on_disk(Err(why)));
    assert!(matches!(&refused[0], PinRefused::Tree { why, .. } if why.contains("outside the tree")), "{refused:?}");
}

#[test]
fn git_pins_distinguish_whole_ids_even_with_the_same_sha1_prefix() {
    let long = format!("{COMMIT}{}", "ab".repeat(12));
    let mut pins = pinned_fork(tree_of("fork"));
    with alloc = heap().alloc() { pins.set_git(GitPin { url: FORK.to_owned(), commit: long.clone(), tree: tree_of("other") }).expect("insert pin"); }
    for (commit, tree) in [(COMMIT, tree_of("fork")), (long.as_str(), tree_of("other"))] {
        assert_eq!(require_git(&pins, "forked", FORK, commit), Ok(&tree));
        let lock = read_lock(&format!("version = 4\n{}", blocks()[4].replace(COMMIT, commit)));
        let mut trees = Fixed(BTreeMap::from([((FORK.to_owned(), commit.to_owned()), Ok(Some(tree)))]));
        let (refused, passed) = &*check(&lock, &[], &pins, &guarded(Settings::default()), &mut trees);
        assert!(refused.is_empty());
        assert!(matches!(&passed[..], [crate::source::Pinned::Git { verified: true, .. }]));
    }
}

#[test]
fn a_commit_that_is_not_whole_is_no_pin() {
    let pins = pinned_fork(tree_of("fork"));
    let tree = tree_of("fork");
    for commit in [
        String::new(), "575ed6b".to_owned(), "a".repeat(39), "a".repeat(41), "a".repeat(63), "a".repeat(65),
        "A".repeat(40), "B".repeat(64), "g".repeat(40), format!("{}#", "a".repeat(63)),
    ] {
        assert!(matches!(require_git(&pins, "forked", FORK, &commit), Err(PinRefused::NoCommit { .. })));
        assert!(matches!(crate::source::verify_git(&tree, &tree, "forked", FORK, &commit), Err(PinRefused::NoCommit { .. })));
        let mut fetch = Fetch::new(FORK, "main", &pins);
        fetch.start().unwrap();
        assert!(matches!(fetch.step(Event::Fetched { commit, tree: tree.clone() }), Err(Refused::NoCommit { .. })));
    }
}

#[test]
fn refused_pin_and_advisory_allocations_keep_the_cause() {
    let failing = blaze_own::Erased::new(blaze_own::testing::FailAt::at(heap().alloc(), 0));
    let alloc = failing.handle();
    let mut pins = LinearGuard::new(SourcePins::default(), |pins: SourcePins| pins.drop_with(alloc));
    let pin = GitPin { url: FORK.to_owned(), commit: COMMIT.to_owned(), tree: tree_of("fork") };
    let result = with alloc = alloc { pins.set_git(pin) };
    assert!(matches!(result, Err(blaze_own::AllocFailure::Refused { .. })));
    assert!(pins.is_empty());

    let failing = blaze_own::Erased::new(blaze_own::testing::FailAt::at(heap().alloc(), 0));
    let result = with alloc = failing.handle() { Database::parse(&[("crates/foo/example.md", b"")]) };
    match result {
        Err(AdvisoryRefused::Allocation(blaze_own::AllocFailure::Refused { .. })) => {}
        Err(other) => panic!("unexpected advisory refusal: {other}"),
        Ok(db) => {
            db.drop_with(failing.handle());
            panic!("expected allocation refusal");
        }
    }
}

#[test]
fn reporting_a_directly_supplied_bad_pin_does_not_slice_through_a_character() {
    let mut pins = guarded(SourcePins::default());
    let commit = "12345678901é";
    with alloc = heap().alloc() { pins.set_git(GitPin { url: FORK.to_owned(), commit: commit.to_owned(), tree: tree_of("fork") }).expect("insert pin"); }
    let empty = guarded(SourcePins::default());
    let alloc = heap().alloc();
    for (new, old) in [(&pins, &empty), (&empty, &pins)] {
        let moves = with alloc = alloc { new.moves(old) }.expect("render pin moves");
        let lines = LinearGuard::new(moves, |v: CapVec<String>| v.drop_with(alloc));
        assert!(matches!(lines.as_slice(), [line] if line.contains(commit)));
    }
}

#[test]
fn pin_tables_reject_malformed_repository_urls_and_ids() {
    let tree = tree_of("fork");
    for (url, commit) in [
        ("https://", COMMIT), ("https://host/r#extra", COMMIT), ("https://host/r?rev=main", COMMIT),
        (FORK, "abc"), (FORK, "gggggggggggggggggggggggggggggggggggggggg"),
    ] {
        let text = format!(
            "[git.'{url}']\n'{commit}' = '{tree}'\n[advisories]\nurl = '{url}'\ncommit = '{commit}'\ntree = '{tree}'\n"
        );
        blaze_toml::Document::with_parsed(&text, blaze_toml::Limits::CARGO, Global, |doc| {
            let mut pins = guarded(SourcePins::default());
            with alloc = heap().alloc() { assert!(pins.parse_git(doc.root().get("git").unwrap(), &|why| why).is_err()); }
            assert!(pins.parse_advisories(doc.root().get("advisories").unwrap(), &|why| why).is_err());
        }).unwrap();
    }
}

#[test]
fn an_outside_path_is_refused_unless_allowed() {
    let outside = [OutsidePath { package: "local".to_owned(), path: "/elsewhere/local".to_owned() }];
    let lock = lock_of(&[0, 1, 2, 3, 4]);
    let pins = pinned_fork(tree_of("fork"));
    let (refused, _) = &*check(&lock, &outside, &pins, &guarded(Settings::default()), &mut fork_on_disk(Ok(None)));
    assert!(matches!(&refused[..], [PinRefused::OutsidePath { package, .. }] if package == "local"), "{refused:?}");
    let table = toml_value("allow-unpinned-paths = [\"local\"]");
    let allowed = guarded(with alloc = heap().alloc() { Settings::parse(Some(&table)).unwrap() });
    let (refused, _) = &*check(&lock, &outside, &pins, &allowed, &mut fork_on_disk(Ok(None)));
    assert!(refused.is_empty());
}

#[test]
fn a_registry_package_without_a_checksum_is_refused() {
    let text = "version = 4\n\n[[package]]\nname = \"foo\"\nversion = \"1.0.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\n";
    let mut lock = read_lock(text);
    let (refused, _) = &*check(&lock, &[], &guarded(SourcePins::default()), &guarded(Settings::default()), &mut fork_on_disk(Ok(None)));
    assert!(matches!(&refused[..], [PinRefused::NoChecksum { package, .. }] if package == "foo"), "{refused:?}");
    // Public package fields can also be populated directly. Apply the lock reader's rule there too.
    lock.packages[0].checksum = blaze_manifest::lock::Checksum::Sha256(
        blaze_own::String::from_str_in(&"A".repeat(64), blaze_own::testing::heap().alloc())
    );
    let (refused, _) = &*check(&lock, &[], &guarded(SourcePins::default()), &guarded(Settings::default()), &mut fork_on_disk(Ok(None)));
    assert!(matches!(&refused[..], [PinRefused::NoChecksum { .. }]));
}

#[test]
fn audit_rechecks_the_database_against_the_current_pins() {
    let report = audit(Input {
        lock: &lock_of(&[0, 1, 2, 3, 4]),
        members: &[],
        outside: &[],
        pins: &pinned_fork(tree_of("fork")),
        settings: &guarded(Settings::default()),
        database: DatabaseInput::Read { path: "db".to_owned(), tree: tree_of("changed"), database: &database() },
        trees: &mut fork_on_disk(Ok(None)),
        index: None,
        today: Date::from_unix_days(0),
    });
    assert!(report.database.is_none());
    assert!(report.findings.iter().any(|it| it.rule == WEAK_SOURCE_PIN && it.package == "advisory database"));
    assert!(!report.findings.iter().any(|it| it.rule == VULNERABLE));
}

#[test]
fn the_database_is_read_only_at_its_pin() {
    let pins = pinned_fork(tree_of("fork"));
    assert_eq!(verify_database(&pins, "advisory-db", &tree_of("db")), Ok(()));
    let said = verify_database(&pins, "advisory-db", &tree_of("changed")).unwrap_err().said;
    assert!(said.contains(&tree_of("db").to_string()) && said.contains(&tree_of("changed").to_string()), "{said}");
    assert!(verify_database(&guarded(SourcePins::default()), "advisory-db", &tree_of("db")).is_err());
}

#[test]
fn pins_read_back_what_they_render_and_refuse_sha1() {
    let mut pins = pinned_fork(tree_of("fork"));
    with alloc = heap().alloc() { pins.set_git(GitPin { url: FORK.to_owned(), commit: "a".repeat(64), tree: tree_of("older") }).expect("insert pin"); }
    pins.advisories = Some(DatabasePin { from: Some(("https://example.com/db".to_owned(), "b".repeat(64))), tree: tree_of("db") });
    let mut text = String::new();
    pins.render(&mut text);
    let mut again = guarded(SourcePins::default());
    let bad = |why: String| why;
    blaze_toml::Document::with_parsed(&text, blaze_toml::Limits::CARGO, Global, |doc| {
        with alloc = heap().alloc() { again.parse_git(doc.root().get("git").unwrap(), &bad).unwrap(); }
        again.parse_advisories(doc.root().get("advisories").unwrap(), &bad).unwrap();
    })
    .unwrap();
    assert_eq!(*again, *pins);
    let mut twice = String::new();
    again.render(&mut twice);
    assert_eq!(twice, text, "a render is a fixed point");

    let weak = format!("[git.\"{FORK}\"]\n{COMMIT} = \"sha1:{}\"\n", "0".repeat(40));
    let said = blaze_toml::Document::with_parsed(&weak, blaze_toml::Limits::CARGO, Global, |doc| {
        with alloc = heap().alloc() { guarded(SourcePins::default()).parse_git(doc.root().get("git").unwrap(), &bad).unwrap_err() }
    })
    .unwrap();
    assert!(said.contains("sha1") || said.contains("SHA-1"), "{said}");
}

// ---------------------------------------------------------------------------------------
// The fetch machine and days.

#[test]
fn invalid_requests_leave_fetch_at_start_without_an_effect() {
    let pins = guarded(SourcePins::default());
    for (url, rev) in [("https:///db", "main"), (FORK, ""), (FORK, "ma\nin"), (FORK, "main\u{85}")] {
        let mut fetch = Fetch::new(url, rev, &pins);
        let initial = fetch.clone();
        assert!(matches!(fetch.start(), Err(Refused::Failed { step: "start", .. })));
        assert_eq!(fetch, initial);
    }
}

#[test]
fn a_fetch_records_the_tree_it_fetched() {
    let mut fetch = Fetch::new("https://example.com/db", "main", &guarded(SourcePins::default()));
    assert_eq!(fetch.start(), Ok(Effect::Fetch { url: "https://example.com/db".to_owned(), rev: "main".to_owned() }));
    assert!(matches!(fetch.start(), Err(Refused::Failed { step: "start", .. })));
    let fetched = Event::Fetched { commit: "c".repeat(40), tree: tree_of("db") };
    assert_eq!(fetch.step(fetched), Ok(Effect::Place));
    let pin = DatabasePin { from: Some(("https://example.com/db".to_owned(), "c".repeat(40))), tree: tree_of("db") };
    assert_eq!(fetch.step(Event::Placed), Ok(Effect::Record(pin.clone())));
    assert_eq!(fetch.step(Event::Recorded), Ok(Effect::Done(pin)));
}

#[test]
fn a_fetch_at_a_whole_revision_requires_that_commit_before_placement() {
    let pins = guarded(SourcePins::default());
    for width in [40, 64] {
        let rev = "A".repeat(width);
        let mut fetch = Fetch::new(FORK, &rev, &pins);
        fetch.start().unwrap();
        let wrong = Event::Fetched { commit: "b".repeat(width), tree: tree_of("db") };
        assert!(matches!(fetch.step(wrong), Err(Refused::Failed { step: "fetch", .. })));
        let mut fetch = Fetch::new(FORK, &rev, &pins);
        fetch.start().unwrap();
        let right = Event::Fetched { commit: "a".repeat(width), tree: tree_of("db") };
        assert_eq!(fetch.step(right), Ok(Effect::Place));
    }
}

#[test]
fn a_fetch_of_a_pinned_commit_with_another_tree_is_refused() {
    let mut pins = guarded(SourcePins::default());
    pins.advisories = Some(DatabasePin { from: Some(("https://example.com/db".to_owned(), "c".repeat(40))), tree: tree_of("db") });
    let mut fetch = Fetch::new("https://example.com/db", "main", &pins);
    fetch.start().unwrap();
    let said = fetch.step(Event::Fetched { commit: "c".repeat(40), tree: tree_of("other") });
    assert!(matches!(said, Err(Refused::Mismatch { .. })), "{said:?}");
}

#[test]
fn days_count_and_turn() {
    for invalid in ["0000-01-01", "2024-+1-02", "2024-12-+1", "+024-01-01", "é24-01-01", "2024-1-01"] {
        assert!(matches!(Date::parse(invalid), Err(why) if why.text == invalid));
    }
    for valid in ["0001-01-01", "0099-10-31", "2000-02-29", "9999-12-31"] {
        assert_eq!(Date::parse(valid).map(|date| date.to_string()), Ok(valid.to_owned()));
    }
    let last = Date { year: u16::MAX, month: 12, day: 31 };
    assert_eq!(last.next(), last);
    assert_eq!(Date::from_unix_days(0).to_string(), "1970-01-01");
    assert_eq!(Date::from_unix_days(11016).to_string(), "2000-02-29");
    assert_eq!(Date::from_unix_days(20770).to_string(), "2026-11-13");
    assert_eq!(Date::parse("2026-11-13").unwrap().ordinal(), 739932);
    assert_eq!(Date::parse("2026-12-31").unwrap().next().to_string(), "2027-01-01");
    assert_eq!(Date::parse("2024-02-28").unwrap().next().to_string(), "2024-02-29");
    assert!(Date::parse("2025-02-29").is_err());
}
