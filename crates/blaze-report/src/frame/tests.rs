//! The frame's goldens (exact bytes for each ability level, one file each under `golden/`;
//! `BLAZE_BLESS=1` writes them), the wording table's own check, and its properties on
//! blaze-sim with a planted-bug control.

use blaze_sim::{Broke, Config, Tape};

use super::plain::{Plain, View, agent_into as agent, json_into as json};
use super::text::Plant;
use super::words::{Area, WORDINGS, fill, say_into as say, wording};
use super::{
    Background, Buffer, Caps, Closing, Colour, Counts, Edit, Finding, Fixes, Form, Input, LINK_FILE, Mark, Source,
    closing_into as closing, fix_box_into as fix_box, message_into as message, render_into as render, render_planted,
};
use crate::Severity;

#[track_caller]
pub(super) fn must_ok<T, E: core::fmt::Debug>(result: Result<T, E>, what: &str) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("{what}: {error:?}"),
    }
}

#[track_caller]
fn must_some<T>(value: Option<T>, what: &str) -> T {
    let Some(value) = value else { panic!("{what}") };
    value
}

/// The owner's program, as it stood when he ran `blaze run` (his file is not read here).
const HELLO: &str = "fn main(cx: &Cx, io: Io) -> Result<(), Error> {\n    io.need_out()?.line(cx, \"Hello, world!\")?;\n    Ok(())\n}\n";

/// The owner's manifest, likewise.
const MANIFEST: &str = "[package]\nname = \"hello-world\"\nversion = \"0.1.0\"\nedition = \"blaze-2026.11\"\n\n[dependencies]\nbstd = { package = \"blaze-std\", path = \"/Volumes/Projects/blaze-macbuild-1112/crates/blaze-std\" }\n";

/// The byte where the `nth` (from 0) `needle` starts in `text`.
pub(super) fn at(text: &str, needle: &str, nth: usize) -> u32 {
    let Some((offset, _)) = text.match_indices(needle).nth(nth) else {
        panic!("missing occurrence {nth} of {needle:?} in {text:?}");
    };
    super::frame_size(offset)
}

fn mark(text: &str, needle: &str, nth: usize, label: &'static str) -> Mark<'static> {
    let start = at(text, needle, nth);
    Mark { start, end: start + super::frame_size(needle.len()), label }
}

fn leak<T>(items: Vec<T>) -> &'static [T] {
    Vec::leak(items)
}

fn finding(severity: Severity, rule: &'static str, message: &'static str, primary: Mark<'static>) -> Finding<'static> {
    Finding { severity, rule, message, file: 0, item: None, primary, secondary: &[], fix: &[] }
}

/// A case: a file and its findings.
struct Case {
    name: &'static str,
    path: &'static str,
    text: &'static [u8],
    findings: Vec<Finding<'static>>,
}

fn source(text: &str) -> &'static str {
    String::leak(text.to_string())
}

fn cases() -> Vec<Case> {
    let mut cases = Vec::new();

    // The owner's `?`: two refusals on one line, worded by the table.
    let refusal = "the `?` operator is not supported by this build of blaze yet";
    let label = wording(Area::Ladder, 1).map_or("", |it| it.label);
    let mut question = finding(Severity::Error, "not-supported-yet", refusal, mark(HELLO, "?", 0, label));
    question.item = Some(0);
    let mut second = question;
    second.primary = mark(HELLO, "?", 1, label);
    cases.push(Case { name: "question", path: "src/main.rs", text: HELLO.as_bytes(), findings: vec![question, second] });

    // The owner's manifest: the dependency blaze cannot read yet.
    let mut headline = Buffer::new(blaze_own::testing::heap().alloc());
    let mut label = Buffer::new(blaze_own::testing::heap().alloc());
    let name = must_ok(say(Area::Cli, 2, &["bstd"], &mut headline, &mut label), "rule 2 has words");
    let headline = source(headline.as_str());
    let label = source(label.as_str());
    let dependency = finding(Severity::Error, name, headline, mark(MANIFEST, "bstd", 0, label));
    cases.push(Case { name: "manifest", path: "Cargo.toml", text: MANIFEST.as_bytes(), findings: vec![dependency] });

    let token = source("fn total(items: &[u32]) -> u32 {\n    let sum = items.iter().sum::<u32>();\n    sum + undefined_name\n}\n");
    let mut one = finding(Severity::Error, "resolve:unknown", "cannot find `undefined_name` here", mark(token, "undefined_name", 0, "not in scope"));
    one.item = Some(0);
    cases.push(Case { name: "token", path: "src/total.rs", text: token.as_bytes(), findings: vec![one] });

    let eol = source("fn main() {\n    let answer = compute(1, 2) // and the rest of this line\n    println!(\"{answer}\");\n}\n");
    let start = at(eol, "// and", 0);
    let end = at(eol, "\n    println", 0);
    let mut to_eol = finding(Severity::Warning, "syntax:semicolon", "a `;` is missing after this statement", Mark { start: at(eol, "compute", 0), end, label: "add `;` here" });
    to_eol.primary.start = start.min(to_eol.primary.start);
    to_eol.item = Some(0);
    cases.push(Case { name: "to-eol", path: "src/main.rs", text: eol.as_bytes(), findings: vec![to_eol] });

    let multi = source("fn run() {\n    let task = spawn(async {\n        let a = fetch().await;\n        let b = parse(a);\n        let c = check(b);\n        let d = store(c);\n        d\n    });\n    task.wait();\n}\n");
    let start = at(multi, "async {", 0);
    let end = at(multi, "    })", 0) + 5;
    let mut many = finding(Severity::Error, "ladder:async", "an `async` block is not supported by this build of blaze yet", Mark { start, end, label: "this block" });
    many.item = Some(0);
    cases.push(Case { name: "multiline", path: "src/run.rs", text: multi.as_bytes(), findings: vec![many] });

    let two = source("fn pick(v: Vec<u8>) -> u8 {\n    let first = v[0] as u32 + v.len() as u32;\n    first as u8\n}\n");
    let mut cast = finding(Severity::Warning, "lint:casts", "a bare `as` cast to an integer", mark(two, "v[0] as u32", 0, "use `u32::from`"));
    cast.item = Some(0);
    let mut len = finding(Severity::Error, "lint:truncate", "`v.len() as u32` can lose bits", mark(two, "v.len() as u32", 0, "truncates past 4 GiB"));
    len.item = Some(0);
    cases.push(Case { name: "two-on-line", path: "src/pick.rs", text: two.as_bytes(), findings: vec![cast, len] });

    let mut long_fn = String::from("/// Folds the rows.\npub fn fold(rows: &[Row]) -> Total {\n    let mut total = Total::default();\n");
    for i in 0..30 {
        long_fn.push_str(&format!("    total.add(rows[{i}].value);\n"));
    }
    long_fn.push_str("    total.finish(rows.len() as u64)\n}\n");
    let long_fn = source(&long_fn);
    let mut deep = finding(Severity::Error, "lint:casts", "a bare `as` cast to an integer", mark(long_fn, "rows.len() as u64", 0, "use `u64::try_from`"));
    deep.item = Some(0);
    cases.push(Case { name: "deep", path: "src/fold.rs", text: long_fn.as_bytes(), findings: vec![deep] });

    let mut wide_line = String::from("const TABLE: [u32; 64] = [");
    for i in 0..40 {
        wide_line.push_str(&format!("{}, ", i * 1_000_003));
    }
    wide_line.push_str("oops, 7];\n");
    let wide_line = source(&wide_line);
    let windowed = finding(Severity::Error, "resolve:unknown", "cannot find `oops` here", mark(wide_line, "oops", 0, "not a number"));
    cases.push(Case { name: "long-line", path: "src/table.rs", text: wide_line.as_bytes(), findings: vec![windowed] });

    let wide = source("fn greet() {\n\tlet 名前 = \"世界🌍\";\tlet n = 名前.len() as u8;\n}\n");
    let mut tabs = finding(Severity::Warning, "lint:casts", "a bare `as` cast to an integer", mark(wide, "名前.len() as u8", 0, "truncates"));
    tabs.item = Some(0);
    cases.push(Case { name: "wide", path: "src/greet.rs", text: wide.as_bytes(), findings: vec![tabs] });

    let fixed = source("fn copy(names: &Vec<String>) -> usize {\n    let names = names.clone();\n    names.len()\n}\n");
    let clone_at = at(fixed, ".clone()", 0);
    let edits = leak(vec![Edit { start: clone_at, end: clone_at + 8, insert: "" }, ]);
    let mut fix = finding(Severity::Warning, "lint:clones", "this `.clone()` copies a vector only read", Mark { start: clone_at, end: clone_at + 8, label: "not needed" });
    fix.item = Some(0);
    fix.fix = edits;
    let vec_at = at(fixed, "&Vec<String>", 0);
    let edits = leak(vec![Edit { start: vec_at, end: vec_at + 12, insert: "&[String]" }]);
    let mut slice = finding(Severity::Note, "lint:slices", "take a slice: `&[String]`", Mark { start: vec_at, end: vec_at + 12, label: "" });
    slice.item = Some(0);
    slice.fix = edits;
    cases.push(Case { name: "fix", path: "src/copy.rs", text: fixed.as_bytes(), findings: vec![fix, slice] });

    let borrow = source("fn last(mut v: Vec<u8>) -> u8 {\n    let first = &v[0];\n    v.push(1);\n    *first\n}\n");
    let mut moved = finding(Severity::Error, "borrow:mut-while-shared", "`v` is changed while `first` still borrows it", mark(borrow, "v.push(1)", 0, "changed here"));
    moved.item = Some(0);
    moved.secondary = leak(vec![mark(borrow, "&v[0]", 0, "borrowed here"), mark(borrow, "*first", 0, "and used here")]);
    cases.push(Case { name: "secondary", path: "src/last.rs", text: borrow.as_bytes(), findings: vec![moved] });

    // A hostile file: a title set, the screen cleared, a forged link, a right-to-left override,
    // a byte that is not UTF-8, and the same in the message, the label and the path.
    let mut hostile: Vec<u8> = b"fn evil() {\n    let s = \"\x1b]0;pwned\x07\x1b[2J\";\n    let t = \"\x1b]8;;http://evil.example\x1b\\\\click\x1b]8;;\x1b\\\\\"; // ".to_vec();
    hostile.extend_from_slice("\u{202e}desrever\n    let u = b\"".as_bytes());
    hostile.extend_from_slice(b"\xff\xfe\";\n}\n");
    let hostile = Vec::leak(hostile);
    let link_at = super::frame_size(must_some(hostile.windows(4).position(|w| w == b"\x1b]8;"), "the link is in the hostile file"));
    let mut bad = finding(
        Severity::Error,
        "evil\x1b[31m",
        "a message with \x1b]0;title\x07 and \x1b[2J in it",
        Mark { start: link_at, end: link_at + 12, label: "label \x1b[5m blinks" },
    );
    bad.item = Some(0);
    cases.push(Case { name: "hostile", path: "src/\x1b[2Jevil.rs", text: hostile, findings: vec![bad] });

    cases
}

fn levels() -> [(&'static str, Caps); 4] {
    [
        ("plain", Caps { width: 80, ..Caps::FRAMES }),
        ("ansi", Caps { width: 80, ..Caps::ANSI }),
        ("rich", Caps { width: 100, ..Caps::RICH }),
        ("narrow", Caps { width: 40, unicode: false, ..Caps::ANSI }),
    ]
}

fn draw(case: &Case, caps: Caps, plant: Plant) -> String {
    let sources = [Source { shown: case.path, absolute: "/work/hello world/src/main.rs", text: case.text, first_line: 0 }];
    // The goldens draw the day `--fix` exists; the spec tests draw both states.
    let input = Input { findings: &case.findings, sources: &sources, link: LINK_FILE, fixes: Fixes::Command, ids: &[] };
    let alloc = blaze_own::testing::heap().alloc();
    let mut out = Buffer::new(alloc);
    must_ok(render_planted(&mut out, &input, caps, alloc, plant), "the case's ranges are in its file");
    out.as_str().to_string()
}

#[test]
fn fix_preview_keeps_a_bare_cr_and_consumes_inserted_crlf() {
    let alloc = blaze_own::testing::heap().alloc();
    let sources = [Source { shown: "a", absolute: "", text: b"a\rb\r\n", first_line: 0 }];
    let edits = [Edit { start: 2, end: 3, insert: "x\r\ny" }];
    let base = finding(Severity::Error, "", "message", Mark { start: 2, end: 3, label: "" });
    let findings = [Finding { fix: &edits, ..base }];
    let input = Input { findings: &findings, sources: &sources, link: LINK_FILE, fixes: Fixes::ByHand, ids: &[] };
    let mut out = Buffer::new(alloc);
    must_ok(render(&mut out, &input, Caps::FRAMES, alloc), "valid replacement");
    assert!(out.as_str().contains("a␍[-b-]{+x\n"), "{out}");
    assert!(out.as_str().contains("y+}"), "{out}");
}

#[test]
fn overlapping_and_unsorted_edits_fail_before_output() {
    let alloc = blaze_own::testing::heap().alloc();
    let sources = [Source { shown: "a", absolute: "", text: b"abcd", first_line: 0 }];
    let base = finding(Severity::Error, "bad", "message", mark("abcd", "b", 0, ""));
    for start in [0, 2] {
        let edits = [Edit { start: 1, end: 3, insert: "" }, Edit { start, end: start, insert: "x" }];
        let findings = [base, Finding { fix: &edits, ..base }];
        let input = Input { findings: &findings, sources: &sources, link: LINK_FILE, fixes: Fixes::Command, ids: &[] };
        for caps in [Caps::LINES, Caps::RICH] {
            let mut out = Buffer::new(alloc);
            assert_eq!(render(&mut out, &input, caps, alloc),
                Err(super::FrameError::OutOfRange { finding: 1, start: 3, end: start, len: 4 }));
            assert!(out.as_str().is_empty());
        }
    }
}

#[test]
fn locations_count_bad_bytes_and_encode_unicode_link_templates() {
    let alloc = blaze_own::testing::heap().alloc();
    let text = b"\x80\xc3\xa9\xed\xa0\x80x";
    let sources = [Source { shown: "a", absolute: "/a", text, first_line: u32::MAX }];
    let findings = [6, 3, 2].map(|start| {
        finding(Severity::Error, "bad", "message", Mark { start, end: start, label: "" })
    });
    let input = Input { findings: &findings, sources: &sources, link: "file://é{path}:{line}:{col}", fixes: Fixes::ByHand, ids: &[] };
    let mut out = Buffer::new(alloc);
    must_ok(render(&mut out, &input, Caps::LINES, alloc), "lines");
    assert_eq!(out.as_str().matches("a:4294967295:3: ").count(), 2);
    assert!(out.as_str().contains("a:4294967295:6: "));
    out.clear();
    must_ok(render(&mut out, &input, Caps { width: 20, ..Caps::RICH }, alloc), "frames");
    assert!(out.as_str().contains("file://%C3%A9/a:4294967295:3"));
    assert!(out.as_str().lines().all(|line| crate::ui::visible_width(line) <= 20), "{out}");
}

#[test]
fn coincident_points_share_one_caret_and_nested_spans_keep_their_labels() {
    let alloc = blaze_own::testing::heap().alloc();
    let sources = [Source { shown: "a", absolute: "", text: b"a\nb\nc\nd\n", first_line: 0 }];
    let findings = [
        finding(Severity::Warning, "", "one", Mark { start: 0, end: 7, label: "outer" }),
        finding(Severity::Error, "", "two", Mark { start: 2, end: 5, label: "inner" }),
        finding(Severity::Note, "", "three", Mark { start: 8, end: 8, label: "end" }),
        finding(Severity::Note, "", "four", Mark { start: 8, end: 8, label: "end" }),
    ];
    let input = Input { findings: &findings, sources: &sources, link: LINK_FILE, fixes: Fixes::ByHand, ids: &[] };
    let mut out = Buffer::new(alloc);
    must_ok(render(&mut out, &input, Caps::FRAMES, alloc), "nested");
    assert_eq!(out.as_str().matches('^').count(), 5, "{out}");
    for label in ["outer", "inner", "end"] {
        assert_eq!(out.as_str().matches(label).count(), 1, "{out}");
    }
}

#[test]
fn coincident_labels_keep_their_shared_column() {
    let alloc = blaze_own::testing::heap().alloc();
    let sources = [Source { shown: "a", absolute: "", text: b"ab", first_line: 0 }];
    let findings = [
        finding(Severity::Warning, "", "one", Mark { start: 2, end: 2, label: "first" }),
        finding(Severity::Error, "", "two", Mark { start: 2, end: 2, label: "second" }),
    ];
    let input = Input { findings: &findings, sources: &sources, link: LINK_FILE, fixes: Fixes::ByHand, ids: &[] };
    let mut out = Buffer::new(alloc);
    must_ok(render(&mut out, &input, Caps::FRAMES, alloc), "coincident labels");
    assert_eq!(out.as_str().matches('^').count(), 1, "{out}");
    for label in ["first", "second"] {
        assert!(out.as_str().contains(&format!("│   ╰─ {label}")), "{out}");
    }
}

#[test]
fn maximum_counters_never_claim_success_or_wrap_time() {
    let mut counts = Counts { errors: u32::MAX, warnings: 1, fixable: u32::MAX, ..Counts::default() };
    let mut out = Buffer::new(blaze_own::testing::heap().alloc());
    closing(&mut out, &Closing { counts, nanos: u64::MAX, ..Closing::default() }, Caps::LINES);
    assert!(!out.as_str().contains("ok"), "{out}");
    assert!(out.as_str().contains("18446744073 s"), "{out}");
    counts.add(Severity::Error, true);
    assert_eq!((counts.errors, counts.fixable), (u32::MAX, u32::MAX));
}

#[test]
fn rendering_releases_scratch_and_output_on_success_and_error() {
    let counting = blaze_own::testing::Counting::new(blaze_own::testing::heap().alloc());
    let erased = blaze_own::Erased::new(&counting);
    let alloc = erased.handle();
    let sources = [Source { shown: "main.rs", absolute: "", text: HELLO.as_bytes(), first_line: 0 }];
    let findings = [finding(Severity::Error, "shared-lock", "shared state", mark(HELLO, "?", 0, "here"))];
    let input = Input { findings: &findings, sources: &sources, link: LINK_FILE, fixes: Fixes::ByHand, ids: &[] };
    for caps in [Caps::RICH, Caps::LINES] {
        let mut out = Buffer::new(alloc);
        must_ok(render(&mut out, &input, caps, alloc), "valid finding");
        assert!(!out.as_str().is_empty());
        assert_eq!(counting.live(), 1, "only the output buffer should remain");
        out.clear();
        let missing = Input { sources: &[], ..input };
        assert!(matches!(render(&mut out, &missing, caps, alloc), Err(super::FrameError::NoSource { .. })));
        assert!(out.as_str().is_empty());
        drop(out);
        must_ok(counting.check(), "all frame allocations released");
    }
}

fn golden(name: &str, got: &str) {
    let path = format!("{}/src/frame/golden/{name}.txt", env!("CARGO_MANIFEST_DIR"));
    if std::env::var_os("BLAZE_BLESS").is_some() {
        must_ok(std::fs::create_dir_all(format!("{}/src/frame/golden", env!("CARGO_MANIFEST_DIR"))), "the golden directory is made");
        use std::io::Write;
        let temp = format!("{path}.{}.tmp", std::process::id());
        let mut file = must_ok(std::fs::OpenOptions::new().write(true).create_new(true).open(&temp), "create golden staging file");
        let written = file.write_all(got.as_bytes()).and_then(|()| file.sync_all());
        drop(file);
        if let Err(error) = written.and_then(|()| std::fs::rename(&temp, &path)) {
            if let Err(cleanup) = std::fs::remove_file(&temp) {
                panic!("{path}: {error}, removing {temp}: {cleanup}");
            }
            panic!("{path}: {error}");
        }
        return;
    }
    let want = std::fs::read_to_string(&path).unwrap_or_else(|error| panic!("{path}: {error} (BLAZE_BLESS=1 writes it)"));
    assert!(want == got, "{name}: the frame differs from {path} (BLAZE_BLESS=1 rewrites it):\n--- want\n{want}\n--- got\n{got}");
}

#[test]
fn goldens() {
    for case in cases() {
        for (level, caps) in levels() {
            golden(&format!("{}.{level}", case.name), &draw(&case, caps, Plant::Clean));
        }
    }
    // The pipe's form: every case's findings, one line each.
    let mut lines = String::new();
    for case in cases() {
        lines.push_str(&draw(&case, Caps::LINES, Plant::Clean));
    }
    golden("lines", &lines);
    let mut ends = String::new();
    let failed = Closing { counts: Counts { errors: 1, files: 1, ..Counts::default() }, checked: 1, nanos: 1_090_000, changed: None, fixes: Fixes::ByHand, coverage: None, fix_with: "" };
    let clean = Closing { counts: Counts::default(), checked: 14, nanos: 480_000, changed: Some(0), fixes: Fixes::ByHand, coverage: None, fix_with: "" };
    let mixed = Closing {
        coverage: None,
        counts: Counts { failures: 0, errors: 2, warnings: 3, notes: 0, files: 2, fixable: 1 },
        checked: 213,
        nanos: 2_430_000_000,
        changed: Some(12),
        fixes: Fixes::Command,
        fix_with: "",
    };
    for (_, caps) in levels().into_iter().chain([("lines", Caps::LINES)]) {
        for end in [failed, clean, mixed] {
            let mut out = Buffer::new(blaze_own::testing::heap().alloc());
            closing(&mut out, &end, caps);
            ends.push_str(out.as_str());
        }
    }
    golden("closing", &ends);
}

/// Every rule the tree emits has a headline and a label, and its templates take exactly the
/// arguments it says. (blaze-cli's test lists the numbers the tree emits against this table.)
#[test]
fn every_wording_is_whole() {
    for wording in WORDINGS {
        assert!(!wording.headline.is_empty() && !wording.label.is_empty(), "{}: empty words", wording.name);
        let args: Vec<String> = (0..wording.args).map(|n| format!("<{n}>")).collect();
        let args: Vec<&str> = args.iter().map(String::as_str).collect();
        let mut both = Buffer::new(blaze_own::testing::heap().alloc());
        fill(&mut both, wording.headline, &args);
        fill(&mut both, wording.label, &args);
        assert!(!both.as_str().contains('{'), "{}: a placeholder past its arguments", wording.name);
        for n in 0..wording.args {
            assert!(both.as_str().contains(&format!("<{n}>")), "{}: argument {n} is never said", wording.name);
        }
        let same = WORDINGS.iter().filter(|it| it.area == wording.area && it.number == wording.number).count();
        assert_eq!(same, 1, "{}: two rows for one rule", wording.name);
    }
}

/// Escapes stripped: what a person reads.
fn strip(text: &str) -> String {
    let mut out = String::new();
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == 0x1b {
            match bytes.get(i + 1) {
                Some(b'[') => {
                    i += 2;
                    while i < bytes.len() && !(0x40..=0x7e).contains(&bytes[i]) {
                        i += 1;
                    }
                    i += 1;
                }
                Some(b']') => {
                    i += 2;
                    while i < bytes.len() && !(bytes[i] == 0x1b && bytes.get(i + 1) == Some(&b'\\')) {
                        i += 1;
                    }
                    i += 2;
                }
                Some(_) | None => i += 1,
            }
            continue;
        }
        let len = text[i..].chars().next().map_or(1, char::len_utf8);
        out.push_str(&text[i..i + len]);
        i += len;
    }
    out
}

#[test]
fn hostile_text_never_reaches_the_terminal() {
    let case = must_some(cases().into_iter().find(|case| case.name == "hostile"), "the hostile case");
    for (level, caps) in levels() {
        let out = draw(&case, caps, Plant::Clean);
        // Our own escapes are SGR (`ESC [ .. m`) and, with links on, OSC 8 with our URL; no
        // other escape, no BEL, no clear.
        let bytes = out.as_bytes();
        for (i, &byte) in bytes.iter().enumerate() {
            assert!(byte >= 0x20 || byte == b'\n' || byte == 0x1b, "{level}: control byte {byte:#x} at {i}");
            if byte == 0x1b {
                let rest = &out[i + 1..];
                let ours = rest.starts_with("[0") && rest[1..].find('m').is_some_and(|m| rest[1..1 + m].bytes().all(|b| b.is_ascii_digit() || b == b';' || b == b':'))
                    || rest.starts_with("]8;;file:///work/hello%20world/") || rest.starts_with("]8;;\x1b\\") || rest.starts_with('\\');
                assert!(ours, "{level}: an escape not the renderer's own at {i}: {:?}", &rest[..rest.len().min(20)]);
            }
        }
        assert!(!strip(&out).contains('\u{202e}'), "{level}: the override reached the terminal");
    }
}

/// A random file and findings in it, for the properties.
struct Drawn {
    text: String,
    findings: Vec<Finding<'static>>,
    caps: Caps,
}

const ALPHABET: &str = "abcxyz_ (){};.=+&:\"'#!\t名前🌍é\u{301}\u{1b}\u{7}\u{202e}0123";

fn draw_case(tape: &Tape, with_fix: bool) -> Drawn {
    let lines = 1 + tape.index(12, "lines");
    let mut text = String::new();
    for _ in 0..lines {
        text.push_str(&tape.text_from(ALPHABET, 0..=40, "line"));
        text.push('\n');
    }
    // The token the planted bug's oracle finds: after the line's other text, once.
    let qq_line = tape.index(lines, "qq line");
    let mut with_qq = String::new();
    for (n, line) in text.split_inclusive('\n').enumerate() {
        if n == qq_line {
            with_qq.push_str(line.trim_end_matches('\n').replace("QQ", "").as_str());
            with_qq.push_str(" QQ\n");
        } else {
            with_qq.push_str(line);
        }
    }
    let text = with_qq;
    let qq = at(&text, "QQ", 0);
    let len = super::frame_size(text.len());
    let boundary = |tape: &Tape, label: &'static str| {
        let mut at = must_ok(u32::try_from(tape.below(u64::from(len) + 1, label)), "bounded by len");
        while !text.is_char_boundary(super::index_of(at)) {
            at -= 1;
        }
        at
    };
    let mut findings = Vec::new();
    findings.push(Finding {
        severity: Severity::Error,
        rule: "test:qq",
        message: "the `QQ` token",
        file: 0,
        item: None,
        primary: Mark { start: qq, end: qq + 2, label: "here" },
        secondary: &[],
        fix: &[],
    });
    let others = tape.index(4, "findings");
    for _ in 0..others {
        let a = boundary(tape, "start");
        let b = boundary(tape, "end");
        let (start, end) = (a.min(b), a.max(b));
        let severity = *tape.one_of(&[Severity::Error, Severity::Warning, Severity::Note], "severity");
        let label = *tape.one_of(&["", "x", "a longer label with `code`", "label \u{1b}[2J"], "label");
        let fix: &'static [Edit<'static>] = if with_fix && tape.coin("fix") {
            leak(vec![Edit { start, end, insert: "fixed" }])
        } else {
            &[]
        };
        let secondary: &'static [Mark<'static>] = if tape.coin("secondary") {
            let a = boundary(tape, "secondary");
            leak(vec![Mark { start: a, end: a, label: "other" }])
        } else {
            &[]
        };
        let item = tape.coin("item").then_some(0);
        findings.push(Finding { severity, rule: "test:any", message: "words and `code` and more words to wrap", file: 0, item, primary: Mark { start, end, label }, secondary, fix });
    }
    let colour = *tape.one_of(&[Colour::None, Colour::Ansi16, Colour::Ansi256, Colour::True], "colour");
    let curly = colour != Colour::None && tape.coin("curly");
    let caps = Caps {
        form: Form::Frames,
        colour,
        curly,
        underline_colour: curly,
        hyperlinks: curly && tape.coin("links"),
        unicode: tape.coin("unicode"),
        width: 20 + must_ok(u16::try_from(tape.below(181, "width")), "below 181"),
        background: *tape.one_of(&[Background::Unknown, Background::Dark, Background::Light], "background"),
    };
    Drawn { text, findings, caps }
}

fn render_drawn(drawn: &Drawn, caps: Caps, plant: Plant) -> String {
    let text = String::leak(drawn.text.clone());
    let case = Case { name: "drawn", path: "src/a.rs", text: text.as_bytes(), findings: drawn.findings.clone() };
    draw(&case, caps, plant)
}

fn properties(tape: &Tape, plant: Plant) -> Result<(), Broke> {
    let drawn = draw_case(tape, true);
    let out = render_drawn(&drawn, drawn.caps, plant);
    let width = usize::from(drawn.caps.width);
    for line in strip(&out).lines() {
        let w = blaze_unicode::str_width(line);
        if w > width {
            return Err(Broke::Oracle(format!("a line {w} columns wide in {width}: {line:?}")));
        }
    }
    let plain = render_drawn(&drawn, Caps { colour: Colour::None, curly: false, underline_colour: false, hyperlinks: false, ..drawn.caps }, plant);
    if let Some(at) = plain.bytes().position(|b| b < 0x20 && b != b'\n') {
        return Err(Broke::Oracle(format!("a control byte with colour off at {at}")));
    }
    // With colour and `^` lines, what a person reads is the plain frame, but for a fix's
    // `[-` `-]` `{+` `+}` (colour shows those).
    if !drawn.caps.curly {
        let fixless: Vec<Finding<'static>> = drawn.findings.iter().map(|f| Finding { fix: &[], ..*f }).collect();
        let bare = Drawn { text: drawn.text.clone(), findings: fixless, caps: drawn.caps };
        let coloured = strip(&render_drawn(&bare, Caps { colour: Colour::Ansi16, ..bare.caps }, plant));
        let none = render_drawn(&bare, Caps { colour: Colour::None, ..bare.caps }, plant);
        if coloured != none {
            return Err(Broke::Oracle(format!("colour changed the text:\n{coloured}\n---\n{none}")));
        }
    }
    // The `^` under `QQ` starts where `QQ` does on the screen.
    let carets = render_drawn(&drawn, Caps { colour: Colour::None, curly: false, underline_colour: false, hyperlinks: false, ..drawn.caps }, plant);
    let lines: Vec<&str> = carets.lines().collect();
    for pair in lines.windows(2) {
        let (code, under) = (pair[0], pair[1]);
        let (Some(q), Some(c)) = (code.find(" QQ"), under.find('^')) else { continue };
        let q = blaze_unicode::str_width(&code[..q + 1]);
        let c = blaze_unicode::str_width(&under[..c]);
        if under[..under.find('^').unwrap_or(0)].contains(['-', '^']) || q == c {
            continue;
        }
        // Only a mark of QQ's alone: another span's carets may start first on this line.
        if drawn.findings.len() == 1 {
            return Err(Broke::Oracle(format!("caret column {c} under `QQ` at column {q}:\n{code}\n{under}")));
        }
    }
    emphasis(&out, drawn.caps)
}

/// What a printed character looks like: the SGR state it was drawn in.
#[derive(Clone, Copy, Default, Debug)]
struct Look {
    bold: bool,
    /// The SGR foreground code (31, 32, ..), or 38 for a 24-bit colour.
    fg: Option<u32>,
    rgb: Option<[u32; 3]>,
    curly: bool,
    under_colour: Option<u32>,
}

/// `out`'s rows: each character with its look and its display column. Every SGR the renderer
/// writes starts with `0`, a reset; OSC 8 links are passed over.
fn looks(out: &str) -> Vec<Vec<(char, Look, usize)>> {
    let mut rows = vec![Vec::new()];
    let mut look = Look::default();
    let mut col = 0;
    let mut chars = out.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '\x1b' if chars.peek() == Some(&'[') => {
                chars.next();
                let mut params = String::new();
                for c in chars.by_ref() {
                    if c == 'm' {
                        break;
                    }
                    params.push(c);
                }
                let parts: Vec<&str> = params.split(';').collect();
                let mut at = 0;
                while at < parts.len() {
                    match parts[at] {
                        "0" => look = Look::default(),
                        "1" => look.bold = true,
                        "4:3" => look.curly = true,
                        "38" => {
                            let n = |k: usize| parts.get(at + k).and_then(|it| it.parse().ok()).unwrap_or(0);
                            look.fg = Some(38);
                            look.rgb = Some([n(2), n(3), n(4)]);
                            at += 4;
                        }
                        "58" => {
                            look.under_colour = parts.get(at + 2).and_then(|it| it.parse().ok());
                            at += 2;
                        }
                        code => {
                            if let Ok(code @ (30..=37 | 90..=97)) = code.parse::<u32>() {
                                look.fg = Some(code);
                            }
                        }
                    }
                    at += 1;
                }
            }
            '\x1b' if chars.peek() == Some(&']') => {
                let mut last = ' ';
                for c in chars.by_ref() {
                    if last == '\x1b' && c == '\\' {
                        break;
                    }
                    last = c;
                }
            }
            '\n' => {
                rows.push(Vec::new());
                col = 0;
            }
            c => {
                let rows_len = rows.len();
                rows[rows_len - 1].push((c, look, col));
                col += blaze_unicode::char_width(c).unwrap_or(1);
            }
        }
    }
    rows
}

/// The emphasis budget (rule A and B of the frame's design): the severity's colour only on the
/// severity word, the underline (curly, or the `^` row) and the label; bold only on the
/// severity word, the span, the message's code and nothing else; no hue on code but the
/// literals' tint and a fix's green.
fn emphasis(out: &str, caps: Caps) -> Result<(), Broke> {
    let severe = |code: Option<u32>| matches!(code, Some(31 | 33 | 36 | 91 | 93 | 96));
    let rows = looks(out);
    for (index, row) in rows.iter().enumerate() {
        let text: String = row.iter().map(|it| it.0).collect();
        let body = text.trim_start_matches(' ');
        let lead = text.len() - body.len();
        let digits = body.trim_start_matches(|c: char| c.is_ascii_digit() || c == '+');
        let bar = |s: &str| s.starts_with('│') || s.starts_with('|');
        let code = digits.len() < body.len() && digits.strip_prefix(' ').is_some_and(bar);
        let under = bar(body);
        let frame_row = ["╭─", "╰─", ",-", "`-"].iter().any(|it| body.starts_with(it)) || body == "⋮" || body == ":";
        let headline = !code && !under && !frame_row;
        let word = if lead == 0 && headline { body.find(' ').unwrap_or(body.len()) } else { 0 };
        let mut ticks = 0;
        for (at, &(c, look, col)) in row.iter().enumerate() {
            if c == '`' {
                ticks += 1;
            }
            // A blank, or a mark of no width (a combining accent alone): nothing to see in any look.
            if c == ' ' || blaze_unicode::char_width(c) == Some(0) {
                continue;
            }
            let in_word = at < word;
            let say = |what: &str| Broke::Oracle(format!("emphasis: {what} at {c:?} (column {col}) of row {index}: {text:?}"));
            if severe(look.fg) && !(in_word || under) {
                return Err(say("the severity's colour off its three places"));
            }
            if code && look.fg.is_some_and(|fg| fg != 32 && fg != 38) {
                return Err(say("a hue on code"));
            }
            if look.rgb.is_some_and(|rgb| Some(rgb) != super::tint(caps).map(|it| it.map(u32::from))) {
                return Err(say("a 24-bit colour that is not the literals' tint"));
            }
            if look.under_colour.is_some() && !(code && look.bold && look.curly) {
                return Err(say("an underline colour off the span"));
            }
            if look.bold {
                let span = code
                    && if caps.curly && caps.colour != Colour::None {
                        look.curly && look.under_colour.is_some()
                    } else {
                        rows.get(index + 1).is_some_and(|next| next.iter().any(|it| it.2 == col && it.0 == '^'))
                    };
                let fragment = headline && ticks % 2 == 1 && c != '`';
                if !(in_word || span || fragment) {
                    return Err(say("bold off the severity word, the span and the message's code"));
                }
            }
        }
    }
    Ok(())
}

#[test]
fn frames_keep_their_promises() {
    blaze_sim::check(Config::cases(400), |tape: &Tape| properties(tape, Plant::Clean));
}

#[test]
fn a_loud_name_breaks_the_emphasis_budget_and_is_caught() {
    blaze_sim::control(Config::cases(400), Plant::Clean, Plant::LoudNames, "emphasis:", |tape, plant| {
        properties(tape, plant)
    });
}

#[test]
fn a_mark_off_by_one_after_a_wide_character_is_caught() {
    blaze_sim::control(Config::cases(400), Plant::Clean, Plant::WideOffByOne, "caret column", |tape, plant| {
        properties(tape, plant)
    });
}

/// The owner's case (2026-11-16): the fix for `c` is `b`, the parameter nobody used; the help
/// says why and draws the line before and after, from the fix's data (the hole's range and the
/// bytes of `b`'s declaration). Plain: no escapes.
#[test]
fn the_owners_case_says_why_b_and_draws_the_line_before_and_after() {
    use super::help_into as help;
    use super::words::{HelpKind, help_words_into as help_words};
    let text = "fn add(a: u32, b: u32) -> u32 { a + c }\n";
    let hole = at(text, "c }", 0);
    let b = super::index_of(at(text, "b:", 0));
    let mut words = Buffer::new(blaze_own::testing::heap().alloc());
    must_ok(help_words(&mut words, HelpKind::NeverUsed, &["b", "u32"]), "two arguments");
    let fix = Edit { start: hole, end: hole + 1, insert: &text[b..b + 1] };
    let mut out = Buffer::new(blaze_own::testing::heap().alloc());
    must_ok(help(&mut out, words.as_str(), text.as_bytes(), Some(fix), Caps { width: 80, ..Caps::FRAMES }), "the fix is on one line");
    let want = "help: `b` is in scope, is a `u32`, and is never used\n\
                1 - fn add(a: u32, b: u32) -> u32 { a + c }\n\
                1 + fn add(a: u32, b: u32) -> u32 { a + b }\n";
    assert_eq!(out.as_str(), want, "\n{}", out.as_str());
}

#[test]
fn help_checks_both_sides_of_a_single_line_edit_before_writing() {
    use super::{HelpError, help_into};
    let mut out = Buffer::new(blaze_own::testing::heap().alloc());
    let text = "a\r\né\r\n".as_bytes();
    for (start, end, insert) in [(3, 5, "x\ny"), (5, 6, ""), (6, 6, "x")] {
        let edit = Edit { start, end, insert };
        assert_eq!(help_into(&mut out, "edit", text, Some(edit), Caps::FRAMES),
            Err(HelpError::NotOneLine { start, end, len: text.len() }));
    }
    let split = Edit { start: 4, end: 4, insert: "x" };
    assert_eq!(help_into(&mut out, "edit", text, Some(split), Caps::FRAMES),
        Err(HelpError::NotText { line: 2 }));
    assert!(out.as_str().is_empty());
    let edit = Edit { start: 3, end: 5, insert: "x" };
    must_ok(help_into(&mut out, "edit", text, Some(edit), Caps::FRAMES), "one line");
    assert_eq!(out.as_str(), "help: edit\n2 - é\n2 + x\n");
}

#[test]
fn source_first_line_offsets_gutter_and_location() {
    let alloc = blaze_own::testing::heap().alloc();
    let snippet = "pub fn begin(ptr: *const u8) -> u8 {\n    unsafe { *ptr }\n}";
    let start = at(snippet, "unsafe", 0);
    let end = start + 6;
    let sources = [Source {
        shown: "syn v2.0.100 · src/buffer.rs",
        absolute: "",
        text: snippet.as_bytes(),
        first_line: 140,
    }];
    let findings = [Finding {
        severity: Severity::Error,
        rule: "unsafe-code",
        message: "uses `unsafe`",
        file: 0,
        item: None,
        primary: Mark { start, end, label: "`unsafe` block" },
        secondary: &[],
        fix: &[],
    }];
    let input = Input {
        findings: &findings,
        sources: &sources,
        link: LINK_FILE,
        fixes: Fixes::ByHand,
        ids: &[],
    };
    let mut frames_out = Buffer::new(alloc);
    must_ok(render(&mut frames_out, &input, Caps { width: 100, ..Caps::FRAMES }, alloc), "render frames");
    let text = frames_out.as_str();
    assert!(text.contains("src/buffer.rs:142:5"), "expected offset line 142:5:\n{text}");
    assert!(text.contains("141 │ pub fn begin"), "expected gutter 141:\n{text}");
    assert!(text.contains("142 │     unsafe { *ptr }"), "expected gutter 142:\n{text}");

    let mut lines_out = Buffer::new(alloc);
    must_ok(render(&mut lines_out, &input, Caps::LINES, alloc), "render lines");
    assert!(
        lines_out.as_str().contains("src/buffer.rs:142:5: error[unsafe-code]"),
        "expected offset line in Form::Lines:\n{}",
        lines_out.as_str()
    );
}

#[test]
fn fix_box_renders_rounded_unicode_ascii_lines_and_handles_hostile_bytes() {
    use super::{FixBox, FixOption};

    let alloc = blaze_own::testing::heap().alloc();
    let toml_lines = [
        "[workspace.metadata.blaze.grants]",
        "fs_ro = [\"./fixtures\"]",
    ];
    let options = [
        FixOption {
            label: "Run once",
            file_hint: "",
            command: "blaze check --allow-unsafe",
            code_lines: &[],
        },
        FixOption {
            label: "Allow in workspace",
            file_hint: "Cargo.toml",
            command: "",
            code_lines: &toml_lines,
        },
    ];
    let box_ = FixBox { title: "fix", options: &options };

    // 1. UTF-8 rich TTY: rounded box with ANSI styling and symmetrical borders.
    let mut rich = Buffer::new(alloc);
    fix_box(&mut rich, &box_, Caps { width: 100, ..Caps::RICH });
    let r = rich.as_str();
    assert!(r.contains('\x1b'), "Caps::RICH fix_box must emit ANSI styling:\n{r}");
    let r_plain = strip(r);
    assert!(r_plain.contains("╭─ fix ─"), "\n{r_plain}");
    assert!(r_plain.contains("╮\n"), "\n{r_plain}");
    assert!(r_plain.contains("╰─"), "\n{r_plain}");
    assert!(r_plain.contains("╯\n"), "\n{r_plain}");
    assert!(r_plain.contains("Run once"), "\n{r_plain}");
    assert!(r_plain.contains("blaze check --allow-unsafe"), "\n{r_plain}");
    assert!(r_plain.contains("Allow in workspace · Cargo.toml"), "\n{r_plain}");
    assert!(r_plain.contains("[workspace.metadata.blaze.grants]"), "\n{r_plain}");
    assert!(r_plain.contains("fs_ro = [\"./fixtures\"]"), "\n{r_plain}");
    assert!(!r_plain.contains('`'), "colored fix_box must not emit raw backticks:\n{r_plain}");
    // Every box row has identical visible width when all lines fit.
    let widths: Vec<usize> = r_plain.lines().map(blaze_unicode::str_width).collect();
    assert!(widths.iter().all(|&w| w == widths[0] && w <= 100), "unaligned box widths {widths:?}:\n{r_plain}");

    // 2. ASCII fallback: crisp +-/-| borders, no Unicode box chars, no ANSI escapes when plain.
    let mut ascii = Buffer::new(alloc);
    fix_box(&mut ascii, &box_, Caps { width: 100, unicode: false, ..Caps::FRAMES });
    let a = ascii.as_str();
    assert!(!a.contains('\x1b'), "\n{a}");
    assert!(a.contains("+- fix -"), "\n{a}");
    assert!(a.contains("Allow in workspace - Cargo.toml"), "\n{a}");
    assert!(!a.contains('╭') && !a.contains('╰') && !a.contains('│'), "\n{a}");

    // 3. Form::Lines: zero box-drawing chars, zero ANSI escapes.
    let mut lines = Buffer::new(alloc);
    fix_box(&mut lines, &box_, Caps::LINES);
    let l = lines.as_str();
    assert!(!l.contains('\x1b'), "\n{l}");
    assert!(!l.contains('╭') && !l.contains('│') && !l.contains("+-"), "\n{l}");
    assert!(l.contains("fix (Run once): blaze check --allow-unsafe"), "\n{l}");
    assert!(l.contains("fix (Allow in workspace, Cargo.toml):"), "\n{l}");

    // 4. Narrow terminal: copy-paste command stays intact (never truncated with ellipsis).
    let mut narrow = Buffer::new(alloc);
    fix_box(&mut narrow, &box_, Caps { width: 40, ..Caps::FRAMES });
    assert!(narrow.as_str().contains("blaze check --allow-unsafe"), "\n{}", narrow.as_str());

    // 5. Hostile bytes never reach the terminal unescaped.
    let evil_opt = [FixOption {
        label: "Run \x1b[2J",
        file_hint: "Cargo\u{202e}.toml",
        command: "blaze \x1b]0;pwn\x07check",
        code_lines: &[],
    }];
    let mut evil = Buffer::new(alloc);
    fix_box(&mut evil, &FixBox { title: "fix", options: &evil_opt }, Caps { width: 80, ..Caps::FRAMES });
    assert!(!evil.as_str().contains('\x1b'), "hostile escape leaked:\n{:?}", evil.as_str());
    assert!(!evil.as_str().contains('\u{202e}'), "hostile bidi leaked:\n{:?}", evil.as_str());
}

#[test]
fn message_colours_the_level_dims_details_and_stays_pure_in_lines() {
    let alloc = blaze_own::testing::heap().alloc();
    let details = ["github-release: no attested release", "`blaze run` runs only attested prebuilts"];

    let mut rich = Buffer::new(alloc);
    message(&mut rich, Severity::Warning, "no attested prebuilt of `ripgrep`", &details, Caps { width: 100, ..Caps::RICH });
    let r = rich.as_str();
    // The level word is bold yellow (SGR 1 + 33), and the details are dim (SGR 2).
    assert!(r.contains(";1;33mwarning"), "{r:?}");
    assert!(r.contains(";2mgithub-release"), "{r:?}");
    let plain = strip(r);
    assert_eq!(
        plain,
        "warning: no attested prebuilt of ripgrep\n  github-release: no attested release\n  blaze run runs only attested prebuilts\n"
    );

    let mut lines = Buffer::new(alloc);
    message(&mut lines, Severity::Error, "refused `x`", &details, Caps::LINES);
    assert_eq!(
        lines.as_str(),
        "error: refused `x`\n  github-release: no attested release\n  `blaze run` runs only attested prebuilts\n"
    );

    let mut evil = Buffer::new(alloc);
    message(&mut evil, Severity::Note, "a\x1b[2Jb", &["c\u{202e}d"], Caps::RICH);
    assert!(!strip(evil.as_str()).contains('\x1b') && !evil.as_str().contains('\u{202e}'), "{:?}", evil.as_str());
}

#[test]
fn shared_lock_and_prefer_expect_render_fix_box_and_keep_machine_views_pure() {
    let alloc = blaze_own::testing::heap().alloc();
    let src = b"fn f() { let _ = Mutex::new(0); }\n";
    let sources = [Source { shown: "src/lib.rs", absolute: "/ws/src/lib.rs", text: src, first_line: 0 }];
    let msg = "`Mutex::new`: shared lock contends across cores, serializes parallel work, and risks deadlocks; prefer a share-nothing actor (`bstd::actors` / `Inbox<M>`), a per-worker local buffer merged at end, an immutable snapshot + atomic swap, or an SPSC/MPSC ring; silence genuinely cold OS/init seams with `#[expect(blaze::shared_lock, reason = \"...\")]`";
    let finding = Finding {
        severity: Severity::Warning,
        rule: "shared-lock",
        message: msg,
        file: 0,
        item: Some(0),
        primary: Mark { start: 17, end: 27, label: "" },
        secondary: &[],
        fix: &[],
    };
    let input = Input {
        findings: core::slice::from_ref(&finding),
        sources: &sources,
        link: LINK_FILE,
        fixes: Fixes::Command,
        ids: &["abcde"],
    };

    // 1. Rich TTY: rounded emerald FixBox with share-nothing options & documented #[expect] hatch, zero raw backticks.
    let mut rich = Buffer::new(alloc);
    must_ok(render(&mut rich, &input, Caps { width: 100, ..Caps::RICH }, alloc), "rich render");
    let r = rich.as_str();
    assert!(r.contains('\x1b'), "Caps::RICH must emit ANSI styling:\n{r}");
    let r_plain = strip(r);
    assert!(r_plain.contains("╭─ fix ─"), "Caps::RICH must render rounded FixBox:\n{r_plain}");
    assert!(r_plain.contains("Inbox<M>"), "FixBox must suggest actor Inbox<M>:\n{r_plain}");
    assert!(
        r_plain.contains("#[expect(blaze::shared_lock, reason = \"cold OS/init seam\")]"),
        "FixBox must show documented #[expect] hatch:\n{r_plain}"
    );
    let fix_part = must_some(r_plain.split("╭─ fix").nth(1), "fix box slice");
    assert!(!fix_part.contains('`'), "colored FixBox must not emit raw backticks:\n{fix_part}");

    // 2. ASCII fallback (`unicode = false`): crisp ASCII box, zero Unicode chrome.
    let mut ascii = Buffer::new(alloc);
    must_ok(render(&mut ascii, &input, Caps { width: 100, unicode: false, ..Caps::FRAMES }, alloc), "ascii render");
    let a = ascii.as_str();
    assert!(!a.contains('\x1b') && !a.contains('╭') && !a.contains('│'), "\n{a}");
    assert!(a.contains("+- fix -"), "\n{a}");
    assert!(a.contains("#[expect(blaze::shared_lock, reason = \"cold OS/init seam\")]"), "\n{a}");

    // 3. Form::Lines: pure escape-free plain output, zero box-drawing chars.
    let mut lines = Buffer::new(alloc);
    must_ok(render(&mut lines, &input, Caps::LINES, alloc), "lines render");
    let l = lines.as_str();
    assert!(!l.contains('\x1b') && !l.contains('╭') && !l.contains('│'), "\n{l}");
    assert!(l.contains("warning[shared-lock]"), "\n{l}");
    assert!(l.contains("#[expect(blaze::shared_lock, reason = \"cold OS/init seam\")]"), "\n{l}");

    // 4. Machine views (Agent & JSON): 100% pure, zero ANSI escapes, zero box-drawing chrome.
    let plain = Plain {
        id: "abcde",
        severity: Severity::Warning,
        code: "shared-lock",
        path: "src/lib.rs",
        text: Some(src),
        start: 17,
        end: 27,
        message: msg,
        fix: None,
    };
    let mut agent_out = Buffer::new(alloc);
    must_ok(agent(&mut agent_out, &plain), "agent");
    let mut json_out = Buffer::new(alloc);
    must_ok(json(&mut json_out, &plain), "json");
    for s in [agent_out.as_str(), json_out.as_str()] {
        assert!(!s.contains('\x1b') && !s.contains('╭') && !s.contains('│'), "machine view not pure:\n{s}");
        assert!(s.contains("shared-lock"), "\n{s}");
    }

    // 5. `prefer-expect-over-allow` also renders its documented #[expect] FixBox cleanly.
    let allow_src = b"#[allow(foo)]\nfn f() {}\n";
    let allow_sources = [Source { shown: "src/lib.rs", absolute: "/ws/src/lib.rs", text: allow_src, first_line: 0 }];
    let allow_finding = Finding {
        severity: Severity::Error,
        rule: "prefer-expect-over-allow",
        message: "`#[allow(foo)]`: replace `#[allow(...)]` with `#[expect(..., reason = \"...\")]`",
        file: 0,
        item: Some(0),
        primary: Mark { start: 0, end: 13, label: "" },
        secondary: &[],
        fix: &[],
    };
    let allow_input = Input {
        findings: core::slice::from_ref(&allow_finding),
        sources: &allow_sources,
        link: LINK_FILE,
        fixes: Fixes::Command,
        ids: &["abcdf"],
    };
    let mut allow_rich = Buffer::new(alloc);
    must_ok(render(&mut allow_rich, &allow_input, Caps { width: 100, ..Caps::RICH }, alloc), "allow rich");
    let ar = strip(allow_rich.as_str());
    assert!(ar.contains("╭─ fix ─"), "\n{ar}");
    assert!(ar.contains("#[expect(<lint>, reason = \"why this suppression is needed\")]"), "\n{ar}");
    let ar_fix = must_some(ar.split("╭─ fix").nth(1), "allow fix box slice");
    assert!(!ar_fix.contains('`'), "colored FixBox must not emit raw backticks:\n{ar_fix}");
}

#[test]
fn collect_then_iter_and_alloc_in_loop_render_fix_box_and_keep_machine_views_pure() {
    let alloc = blaze_own::testing::heap().alloc();

    // 1. `collect-then-iter` FixBox (rich TTY, ASCII fallback, Form::Lines, Agent, JSON).
    let collect_src = b"fn f(xs: &[u32]) { let tmp: Vec<_> = xs.iter().copied().collect(); for x in tmp { emit(x); } }\n";
    let collect_sources = [Source { shown: "src/lib.rs", absolute: "/ws/src/lib.rs", text: collect_src, first_line: 0 }];
    let collect_msg = "`let tmp: Vec<_> = xs.iter().copied().collect();`: `.collect()` materializes a temporary `Vec` whose only use is linear iteration";
    let collect_finding = Finding {
        severity: Severity::Warning,
        rule: "collect-then-iter",
        message: collect_msg,
        file: 0,
        item: Some(0),
        primary: Mark { start: 19, end: 66, label: "" },
        secondary: &[],
        fix: &[],
    };
    let collect_input = Input {
        findings: core::slice::from_ref(&collect_finding),
        sources: &collect_sources,
        link: LINK_FILE,
        fixes: Fixes::Command,
        ids: &["c011e"],
    };

    let mut rich = Buffer::new(alloc);
    must_ok(render(&mut rich, &collect_input, Caps { width: 110, ..Caps::RICH }, alloc), "collect rich");
    let r = rich.as_str();
    assert!(r.contains('\x1b'), "\n{r}");
    let r_plain = strip(r);
    assert!(r_plain.contains("╭─ fix ─"), "\n{r_plain}");
    assert!(r_plain.contains("stream_fusion"), "\n{r_plain}");
    assert!(r_plain.contains("#[expect(blaze::collect_then_iter, reason = \"borrow release\")]"), "\n{r_plain}");
    let fix_part = must_some(r_plain.split("╭─ fix").nth(1), "collect fix box slice");
    assert!(!fix_part.contains('`'), "colored FixBox must not emit raw backticks:\n{fix_part}");

    let mut ascii = Buffer::new(alloc);
    must_ok(render(&mut ascii, &collect_input, Caps { width: 110, unicode: false, ..Caps::FRAMES }, alloc), "collect ascii");
    let a = ascii.as_str();
    assert!(!a.contains('\x1b') && !a.contains('╭') && !a.contains('│'), "\n{a}");
    assert!(a.contains("+- fix -"), "\n{a}");

    let mut lines = Buffer::new(alloc);
    must_ok(render(&mut lines, &collect_input, Caps::LINES, alloc), "collect lines");
    let l = lines.as_str();
    assert!(!l.contains('\x1b') && !l.contains('╭') && !l.contains('│'), "\n{l}");
    assert!(l.contains("warning[collect-then-iter]"), "\n{l}");
    assert!(l.contains("stream_fusion"), "\n{l}");

    // 2. `alloc-in-loop` FixBox (rich TTY, ASCII fallback, Form::Lines, Agent, JSON).
    let alloc_src = b"fn f(xs: &[u32]) { for _ in xs { let mut v = Vec::new(); v.push(1); } }\n";
    let alloc_sources = [Source { shown: "src/lib.rs", absolute: "/ws/src/lib.rs", text: alloc_src, first_line: 0 }];
    let alloc_msg = "`Vec::new`: non-escaping heap allocation inside a loop allocates and frees every iteration";
    let alloc_finding = Finding {
        severity: Severity::Warning,
        rule: "alloc-in-loop",
        message: alloc_msg,
        file: 0,
        item: Some(0),
        primary: Mark { start: 45, end: 53, label: "" },
        secondary: &[],
        fix: &[],
    };
    let alloc_input = Input {
        findings: core::slice::from_ref(&alloc_finding),
        sources: &alloc_sources,
        link: LINK_FILE,
        fixes: Fixes::Command,
        ids: &["a110c"],
    };

    let mut arich = Buffer::new(alloc);
    must_ok(render(&mut arich, &alloc_input, Caps { width: 110, ..Caps::RICH }, alloc), "alloc rich");
    let ar = strip(arich.as_str());
    assert!(ar.contains("╭─ fix ─"), "\n{ar}");
    assert!(ar.contains("buf.clear()"), "\n{ar}");
    assert!(ar.contains("region scratch = Arena::new();"), "\n{ar}");
    assert!(ar.contains("#[expect(blaze::alloc_in_loop, reason = \"cold path\")]"), "\n{ar}");
    let afix = must_some(ar.split("╭─ fix").nth(1), "alloc fix box slice");
    assert!(!afix.contains('`'), "colored FixBox must not emit raw backticks:\n{afix}");

    let mut alines = Buffer::new(alloc);
    must_ok(render(&mut alines, &alloc_input, Caps::LINES, alloc), "alloc lines");
    let al = alines.as_str();
    assert!(!al.contains('\x1b') && !al.contains('╭') && !al.contains('│'), "\n{al}");
    assert!(al.contains("warning[alloc-in-loop]"), "\n{al}");
    assert!(al.contains("buf.clear()"), "\n{al}");

    // 3. Machine views (Agent & JSON) remain 100% pure for both rules.
    for (code, src, start, end, msg) in [
        ("collect-then-iter", collect_src.as_slice(), 19u32, 66u32, collect_msg),
        ("alloc-in-loop", alloc_src.as_slice(), 45u32, 53u32, alloc_msg),
    ] {
        let plain = Plain {
            id: "abcde",
            severity: Severity::Warning,
            code,
            path: "src/lib.rs",
            text: Some(src),
            start,
            end,
            message: msg,
            fix: None,
        };
        let mut agent_out = Buffer::new(alloc);
        must_ok(agent(&mut agent_out, &plain), "agent");
        let mut json_out = Buffer::new(alloc);
        must_ok(json(&mut json_out, &plain), "json");
        for s in [agent_out.as_str(), json_out.as_str()] {
            assert!(!s.contains('\x1b') && !s.contains('╭') && !s.contains('│'), "machine view not pure:\n{s}");
            assert!(s.contains(code), "\n{s}");
        }
    }
}

#[test]
fn edition_gate_remedies_render_in_every_view() {
    let alloc = blaze_own::testing::heap().alloc();
    let src = "fn probe() {}\n";
    let sources = [Source { shown: "src/lib.rs", absolute: "/ws/src/lib.rs", text: src.as_bytes(), first_line: 0 }];
    let cases: &[(&str, &[&str])] = &[
        ("blaze-edition-forget", &["#[blaze::linear]", "ticket.finish();", "ManuallyDrop::new(value)"]),
        ("blaze-edition-proc-macro", &["#![feature(blaze_comptime)]", "#[blaze::reflect]", "inline for", "fields_of::<Header>", "header.[field]"]),
        ("blaze-edition-macro-rules", &[".{ name:", "#[blaze::reflect]", "comptime fn port(name: &str)"]),
        ("blaze-edition-deref-impl", &[".as_slice()", ".as_str()", "wrapper.inner"]),
        ("blaze-edition-manual-future", &["machine Transfer", "request.do"]),
        (
            "blaze-edition-as-cast",
            &["u64::from(x)", "u32::try_from(x)?", "x.truncate()", "f.to_bits()", "raw.cast::<u8>()"],
        ),
        (
            "blaze-edition-build-script",
            &[
                "comptime fn byte_masks()",
                "#[blaze::reflect]",
                "#[cfg(target_arch",
                "[workspace.metadata.blaze.native.codec]",
                "#[link(name =",
                "build = false",
            ],
        ),
        (
            "external-crate-dep",
            &["use bstd::json;", "use bstd::mem::Frame;", "my-crate.workspace = true"],
        ),
    ];
    for &(rule, fragments) in cases {
        let spot = mark(src, "probe", 0, "replace `this` construct");
        let finding = finding(Severity::Error, rule, "Blaze editions forbid `this`", spot);
        let input = Input {
            findings: core::slice::from_ref(&finding),
            sources: &sources,
            link: LINK_FILE,
            fixes: Fixes::Command,
            ids: &["short"],
        };
        for caps in [
            Caps { width: 110, ..Caps::RICH },
            Caps { width: 110, unicode: false, ..Caps::ANSI },
            Caps { width: 110, unicode: false, ..Caps::FRAMES },
            Caps::LINES,
        ] {
            let mut out = Buffer::new(alloc);
            must_ok(render(&mut out, &input, caps, alloc), "frame");
            let out = out.as_str();
            let shown = strip(out);
            match (caps.form, caps.unicode) {
                (Form::Frames, true) => {
                    assert!(shown.contains("╭─ fix ─") && shown.contains('╯'), "{rule}: {shown}");
                    assert!(out.contains(";38;2;63;185;80m"), "{rule}: missing emerald border");
                    assert!(!shown.contains('`'), "{rule}: {shown}");
                }
                (Form::Frames, false) => {
                    assert!(shown.contains("+- fix -"), "{rule}: {shown}");
                    assert!(!out.contains('╭') && !out.contains('│'), "{rule}: {out}");
                    if caps.colour == Colour::None {
                        assert!(!out.contains('\x1b'), "{rule}: {out}");
                    } else {
                        assert!(out.contains('\x1b') && !shown.contains('`'), "{rule}: {out}");
                    }
                }
                (Form::Lines, _) => {
                    assert!(shown.contains("  fix ("), "{rule}: {shown}");
                    assert!(!out.contains('\x1b') && !out.contains('╭') && !out.contains('│'), "{rule}: {out}");
                }
            }
            for &fragment in fragments {
                assert!(shown.contains(fragment), "{rule}: missing {fragment} in {shown}");
            }
        }

        let plain = Plain {
            id: "short",
            severity: Severity::Error,
            code: rule,
            path: "src/lib.rs",
            text: Some(src.as_bytes()),
            start: spot.start,
            end: spot.end,
            message: finding.message,
            fix: None,
        };
        for view in [View::Agent, View::Json] {
            let mut out = Buffer::new(alloc);
            let result = match view {
                View::Agent => agent(&mut out, &plain),
                View::Json => json(&mut out, &plain),
                View::Person => unreachable!("machine view"),
            };
            must_ok(result, "machine view");
            let out = out.as_str();
            assert!(!out.contains('\x1b') && !out.contains('╭') && !out.contains('│'), "{rule}: {out}");
            assert!(out.contains(rule), "{rule}: {out}");
            if view == View::Agent {
                assert!(out.contains("  fix ("), "{rule}: {out}");
                for &fragment in fragments {
                    assert!(out.contains(fragment), "{rule}: missing {fragment} in {out}");
                }
            } else {
                assert_eq!(out.lines().count(), 1, "{rule}: {out}");
                let parsed = must_ok(blaze_json::read_in(out.as_bytes(), blaze_json::Limits::DEFAULT, alloc), "JSON");
                let options = must_some(parsed.get("guidance").and_then(|it| it.as_list()), "remedy options");
                for &fragment in fragments {
                    assert!(options.iter().any(|option| {
                        option.get("label").and_then(|it| it.as_str()).is_some_and(|label| label.contains(fragment))
                            || option.get("code_lines").and_then(|it| it.as_list()).is_some_and(|lines| {
                                lines.iter().any(|line| line.as_str().is_some_and(|text| text.contains(fragment)))
                            })
                    }), "{rule}: missing {fragment} in {out}");
                }
            }
        }
    }
}

#[test]
fn fix_boxes_are_deduplicated_by_rule_within_each_frame_group() {
    let alloc = blaze_own::testing::heap().alloc();
    let src = "first second third fourth\n\n\n\nlast\n";
    let sources = [Source { shown: "src/lib.rs", absolute: "/ws/src/lib.rs", text: src.as_bytes(), first_line: 0 }];
    let findings = [
        finding(Severity::Error, "blaze-edition-forget", "forget", mark(src, "first", 0, "")),
        finding(Severity::Error, "blaze-edition-forget", "forget again", mark(src, "second", 0, "")),
        finding(Severity::Warning, "collect-then-iter", "temporary", mark(src, "third", 0, "")),
        finding(Severity::Warning, "collect-then-iter", "another temporary", mark(src, "fourth", 0, "")),
        finding(Severity::Error, "blaze-edition-forget", "separate group", mark(src, "last", 0, "")),
    ];
    let input = Input { findings: &findings, sources: &sources, link: LINK_FILE, fixes: Fixes::Command, ids: &[] };
    let mut out = Buffer::new(alloc);
    must_ok(render(&mut out, &input, Caps::FRAMES, alloc), "frames");
    let shown = out.as_str();
    assert_eq!(shown.matches("╭─ fix ─").count(), 3, "{shown}");
    assert_eq!(shown.matches("ticket.finish();").count(), 2, "{shown}");
    assert_eq!(shown.matches("stream_fusion").count(), 1, "{shown}");
}

#[test]
fn chained_str_match_renders_fix_box_and_keeps_machine_views_pure() {
    let alloc = blaze_own::testing::heap().alloc();
    let src = b"fn content_type(name: &str) -> &str { if name.ends_with(\".tar.gz\") { \"gz\" } else if name.ends_with(\".gz\") { \"gz\" } else if name.ends_with(\".bzex01\") { \"b\" } else { \"bin\" } }\n";
    let sources = [Source { shown: "src/lib.rs", absolute: "/ws/src/lib.rs", text: src, first_line: 0 }];
    let msg = "chained string `if`/`else if` (>= 3 branches) on the same target: replace with `match <target> { re\"...\" => ..., _ => ... }`";
    let finding = Finding {
        severity: Severity::Warning,
        rule: "chained-str-match",
        message: msg,
        file: 0,
        item: Some(0),
        primary: Mark { start: 38, end: 40, label: "" },
        secondary: &[],
        fix: &[],
    };
    let input = Input {
        findings: core::slice::from_ref(&finding),
        sources: &sources,
        link: LINK_FILE,
        fixes: Fixes::Command,
        ids: &["c57rm"],
    };

    // Rich TTY: rounded emerald FixBox with `match name { re"..." => ..., _ => ... }` and zero raw backticks.
    let mut rich = Buffer::new(alloc);
    must_ok(render(&mut rich, &input, Caps { width: 110, ..Caps::RICH }, alloc), "rich");
    let r = strip(rich.as_str());
    assert!(r.contains("╭─ fix ─"), "\n{r}");
    assert!(r.contains("match name {"), "\n{r}");
    assert!(r.contains("re\".*\\.tar\\.gz\" => ...,"), "\n{r}");
    assert!(r.contains("#[expect(blaze::chained_str_match, reason = \"...\")]"), "\n{r}");
    let fix_part = must_some(r.split("╭─ fix").nth(1), "fix box slice");
    assert!(!fix_part.contains('`'), "colored FixBox must not emit raw backticks:\n{fix_part}");

    // ASCII fallback renders `+- fix -`.
    let mut ascii = Buffer::new(alloc);
    must_ok(render(&mut ascii, &input, Caps { width: 110, unicode: false, ..Caps::FRAMES }, alloc), "ascii");
    assert!(ascii.as_str().contains("+- fix -"), "\n{}", ascii.as_str());

    // Form::Lines stays plain and escape-free while including the fix guidance.
    let mut lines = Buffer::new(alloc);
    must_ok(render(&mut lines, &input, Caps::LINES, alloc), "lines");
    let l = lines.as_str();
    assert!(!l.contains('\x1b') && !l.contains('╭') && !l.contains('│'), "\n{l}");
    assert!(l.contains("warning[chained-str-match]"), "\n{l}");
    assert!(l.contains("match name {"), "\n{l}");

    // Agent & JSON views stay 100% pure machine output.
    let plain = Plain {
        id: "c57rm",
        severity: Severity::Warning,
        code: "chained-str-match",
        path: "src/lib.rs",
        text: Some(src.as_slice()),
        start: 38,
        end: 40,
        message: msg,
        fix: None,
    };
    let mut agent_out = Buffer::new(alloc);
    must_ok(agent(&mut agent_out, &plain), "agent");
    let mut json_out = Buffer::new(alloc);
    must_ok(json(&mut json_out, &plain), "json");
    for s in [agent_out.as_str(), json_out.as_str()] {
        assert!(!s.contains('\x1b') && !s.contains('╭') && !s.contains('│'), "machine view not pure:\n{s}");
        assert!(s.contains("chained-str-match"), "\n{s}");
    }
}

#[test]
fn fix_rows_close_at_the_same_column_for_every_terminal_width() {
    use super::{FixBox, FixOption};
    use crate::ui::visible_width;

    let alloc = blaze_own::testing::heap().alloc();
    let options = [
        FixOption {
            label: "Build and attest a `prebuilt` (repo owner)",
            file_hint: ".github/workflows/release.yml",
            command: "blaze run --grant fs-read=. github:BurntSushi/ripgrep",
            code_lines: &["  café e\u{301} 界 🧑‍💻", "a\tb", "", "[workspace.metadata.blaze.grants]"],
        },
        FixOption {
            label: "\x1b[31mRun once with fs-read enabled\x1b[0m",
            file_hint: "\x1b]8;;file:///tmp/a b\x1b\\文件\x1b]8;;\x07",
            command: "https://example.com/one/very/long/unbreakable/path",
            code_lines: &[],
        },
    ];
    for base in [Caps::RICH, Caps::ANSI, Caps::FRAMES, Caps { unicode: false, ..Caps::ANSI }] {
        for width in 5..=110 {
            let caps = Caps { width, ..base };
            let mut out = Buffer::new(alloc);
            let title = if width < 32 { "Long title 界 for a narrow terminal" } else { "fix" };
            fix_box(&mut out, &FixBox { title, options: &options }, caps);
            let out = out.as_str();
            let plain = strip(out);
            let count = plain.lines().count();
            assert!(count >= 4);
            assert!(!plain.contains('\x1b') && !plain.contains("file:///"));
            assert_eq!(plain.contains('`'), caps.colour == Colour::None);
            let cols = visible_width(must_some(out.lines().next(), "top border"));
            assert!(cols <= usize::from(width), "width={width}\n{plain}");
            for (i, (styled, line)) in out.lines().zip(plain.lines()).enumerate() {
                assert_eq!(visible_width(styled), cols, "width={width}\n{plain}");
                assert_eq!(blaze_unicode::str_width(line), cols, "width={width}\n{plain}");
                let (left, right) = match (caps.unicode, i == 0, i + 1 == count) {
                    (true, true, _) => ('╭', '╮'),
                    (true, _, true) => ('╰', '╯'),
                    (true, false, false) => ('│', '│'),
                    (false, false, false) => ('|', '|'),
                    (false, _, _) => ('+', '+'),
                };
                assert!(line.trim_start().starts_with(left) && line.ends_with(right), "{line:?}");
                assert_eq!(line.len() - line.trim_start().len(), if width >= 16 { 2 } else { 0 });
            }
        }
    }
}

#[test]
fn fix_keeps_whole_words_and_reopens_colour_inside_each_rail() {
    use super::{FixBox, FixOption};

    let alloc = blaze_own::testing::heap().alloc();
    let options = [FixOption {
        label: "\x1b[31mRun once with fs-read enabled\x1b[0m",
        file_hint: "",
        command: "0123456789abcdef",
        code_lines: &[],
    }];
    let mut out = Buffer::new(alloc);
    fix_box(&mut out, &FixBox { title: "fix", options: &options }, Caps { width: 20, ..Caps::RICH });
    let plain = strip(out.as_str());
    let body: Vec<_> = plain
        .lines()
        .filter_map(|line| line.trim().strip_prefix('│')?.strip_suffix('│'))
        .map(str::trim)
        .collect();
    assert_eq!(body, ["Run once", "with fs-read", "enabled", "0123456789abcdef"]);
    for row in looks(out.as_str()).iter().skip(1).take(3) {
        for &(glyph, look, _) in row {
            if glyph == '│' {
                assert_eq!(look.rgb, Some([63, 185, 80]));
            } else if glyph != ' ' {
                assert_eq!(look.fg, Some(31), "{glyph}");
            }
        }
    }

    // Even in a wide terminal, a short fix uses exactly its text plus the box margins.
    let short = [FixOption { label: "", command: "rg 界", ..options[0] }];
    out.clear();
    fix_box(&mut out, &FixBox { title: "fix", options: &short }, Caps::ANSI);
    assert!(strip(out.as_str()).lines().all(|line| blaze_unicode::str_width(line) == 13));
}

#[test]
fn command_messages_wrap_rich_spans_but_machine_lines_stay_whole() {
    use super::code_into as code;
    use crate::ui::{visible_width, wrap_words};

    let alloc = blaze_own::testing::heap().alloc();
    let mut out = Buffer::new(alloc);
    message(
        &mut out,
        Severity::Error,
        "Run once with `fs-read` enabled",
        &["Try `blaze run` again"],
        Caps { width: 20, ..Caps::ANSI },
    );
    assert_eq!(strip(out.as_str()), "error: Run once with\n       fs-read\n       enabled\n  Try blaze run\n  again\n");
    assert!(out.as_str().lines().all(|line| visible_width(line) <= 20));
    out.clear();
    message(&mut out, Severity::Error, "run `0123456789abcdef`", &[], Caps { width: 20, ..Caps::ANSI });
    assert_eq!(strip(out.as_str()), "error: run\n    0123456789abcdef\n");
    out.clear();
    message(&mut out, Severity::Error, "`0123456789abcdef`", &["0123456789abcdefghij"], Caps { width: 20, ..Caps::ANSI });
    assert_eq!(strip(out.as_str()), "error:\n    0123456789abcdef\n0123456789abcdefghij\n");
    out.clear();
    code(&mut out, "rg \"ends up underfull\"", Caps::RICH);
    assert_eq!(strip(out.as_str()), "rg \"ends up underfull\"");
    assert!(out.as_str().ends_with("\x1b[0m"));
    out.clear();
    message(&mut out, Severity::Error, "Run once with `fs-read` enabled", &[], Caps { width: 20, ..Caps::LINES });
    assert_eq!(out.as_str(), "error: Run once with `fs-read` enabled\n");

    let linked = "\x1b]8;;https://example.org/a b\x1b\\界界 Run fs-read\x1b]8;;\x1b\\";
    let rows = wrap_words(linked, 9, "> ", "  ");
    assert_eq!(strip(&rows), "> 界界\n  Run\n  fs-read");
    assert!(rows.lines().all(|line| visible_width(line) <= 9 && line.ends_with("\x1b]8;;\x1b\\")));
    assert_eq!(visible_width("│🧑\x1b[31m‍💻\x1b[0me\u{301}│"), 5);
}

#[test]
fn tiny_terminals_fit_labels_and_graphemes_wider_than_the_row() {
    use super::{FixBox, FixOption, lint_fix_box};
    use crate::ui::visible_width;

    let mut out = Buffer::new(blaze_own::testing::heap().alloc());
    // Two Hangul leading consonants form one four-column cluster.
    let options = [FixOption { label: "", file_hint: "", command: "界 \u{1100}\u{1100}", code_lines: &[] }];
    for width in 1..=12 {
        let caps = Caps { width, ..Caps::RICH };
        out.clear();
        message(&mut out, Severity::Warning, "run \u{17d8}", &["界"], caps);
        fix_box(&mut out, &FixBox { title: "fix", options: &options }, caps);
        assert!(out.as_str().lines().all(|line| visible_width(line) <= usize::from(width)), "width={width}\n{out}");
        assert_eq!(out.as_str().contains('╭'), width >= 5);
    }
    out.clear();
    let guidance = must_some(lint_fix_box("unproven-unsafe"), "proof guidance");
    fix_box(&mut out, &guidance, Caps::RICH);
    assert!(!out.as_str().contains('`'), "{out}");
}
