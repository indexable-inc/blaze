//! The frame, in your terminal:
//! `demo [--caps truecolor|256|16|plain|lines] [--width N] [--bg dark|light|unknown]`.
//!
//! Each fixture finding is drawn as `blaze` draws it. The first two are the owner's own: /Volumes/Projects/tmp/hello-world/src/main.rs, read as it is and
//! never written (the two `?` `blaze run` refuses), and its Cargo.toml as it stood when he met
//! the finding (the dependency this build of blaze cannot read yet). Then a name deep in a
//! function, a span over lines, a label hung to the left, a lint with a fix, a borrow with
//! secondary spans, a warning and a note, and the closing line. `--bg` defaults to what
//! `COLORFGBG` says, as `blaze` reads it.

#![forbid(unsafe_code)]

use blaze_report::Severity;
use blaze_report::frame::words::{Area, say_into, wording};
use blaze_report::frame::{
    Background, Buffer, Caps, Closing, Colour, Counts, Edit, Finding, Fixes, Form, Input, LINK_FILE, Mark, Source,
    background, closing_into, render_into,
};

const PROJECT: &str = "/Volumes/Projects/tmp/hello-world";

fn span<'l>(text: &str, needle: &str, nth: usize, label: &'l str) -> Result<Mark<'l>, String> {
    let (offset, matched) = text.match_indices(needle).nth(nth)
        .ok_or_else(|| format!("missing occurrence {} of {needle:?} in fixture", nth + 1))?;
    // The match lies wholly inside text, so both offsets fit usize.
    let start = u32::try_from(offset).map_err(|error| format!("fixture span start: {error}"))?;
    let end = u32::try_from(offset + matched.len()).map_err(|error| format!("fixture span end: {error}"))?;
    Ok(Mark { start, end, label })
}

fn main() -> Result<(), String> {
    let heap = blaze_own::Heap::process();
    let mut caps = Caps::RICH;
    let mut width: u16 = 100;
    let mut bg = match std::env::var("COLORFGBG") {
        Ok(value) => background(Some(&value)),
        Err(std::env::VarError::NotPresent) => background(None),
        Err(error @ std::env::VarError::NotUnicode(_)) => return Err(format!("COLORFGBG: {error}")),
    };
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--caps" => {
                caps = match args.next().as_deref().ok_or("--caps requires a value")? {
                    "truecolor" | "rich" => Caps::RICH,
                    "256" => Caps { colour: Colour::Ansi256, ..Caps::ANSI },
                    "16" | "ansi" => Caps::ANSI,
                    "plain" => Caps::FRAMES,
                    "lines" => Caps::LINES,
                    other => return Err(format!("--caps takes truecolor, 256, 16, plain or lines, not {other:?}")),
                };
            }
            "--width" => {
                let value = args.next().ok_or("--width takes a number")?;
                width = value.parse::<u16>().map_err(|error| format!("--width {value:?}: {error}"))?;
            }
            "--bg" => {
                bg = match args.next().as_deref().ok_or("--bg requires a value")? {
                    "dark" => Background::Dark,
                    "light" => Background::Light,
                    "unknown" => Background::Unknown,
                    other => return Err(format!("--bg takes dark, light or unknown, not {other:?}")),
                };
            }
            other => return Err(format!("demo [--caps truecolor|256|16|plain|lines] [--width N] [--bg dark|light|unknown], not {other:?}")),
        }
    }
    let caps = Caps { width, background: bg, ..caps };

    let main_path = format!("{PROJECT}/src/main.rs");
    let manifest_path = format!("{PROJECT}/Cargo.toml");
    let main_rs = std::fs::read_to_string(&main_path).map_err(|error| format!("{main_path}: {error}"))?;
    // The manifest as it stood when he ran `blaze check` (the file has since lost the
    // dependency), the same text the spec tests draw.
    let manifest = String::from(
        "[package]\nname = \"hello-world\"\nversion = \"0.1.0\"\nedition = \"blaze-2026.11\"\n\n[dependencies]\nbstd = { package = \"blaze-std\", path = \"/Volumes/Projects/blaze-macbuild-1112/crates/blaze-std\" }\n",
    );

    let lint = "fn names(people: &Vec<Person>) -> Vec<String> {\n    let people = people.clone();\n    people.iter().map(|p| p.name.to_string()).collect()\n}\n";
    let borrow = "fn last(mut v: Vec<u8>) -> u8 {\n    let first = &v[0];\n    v.push(1);\n    *first\n}\n";
    let ledger = "impl Ledger {\n    /// Adds every row.\n    pub fn total(&self, rows: &[Row]) -> u64 {\n        let mut sum = 0;\n        for row in rows {\n            sum += row.value * undefined_rate;\n        }\n        sum\n    }\n}\n";
    let run = "fn run() {\n    let task = spawn(async {\n        let a = fetch().await;\n        let b = parse(a);\n    });\n    task.wait();\n}\n";
    let area = "fn area(w: u32, h: u32) -> u32 {\n    let scale = 2;\n    w * h * scaling\n}\n";
    let mut long = String::from("/// Folds every row into the total.\npub fn fold(rows: &[Row]) -> Total {\n    let mut total = Total::default();\n");
    for i in 0..24 {
        long.push_str(&format!("    total.add(rows[{i}].value, rows[{i}].weight);\n"));
    }
    long.push_str("    total.finish(rows.len() as u64, \"rows folded into one total, ready for the report\")\n}\n");

    let sources = [
        Source { shown: "src/main.rs", absolute: &main_path, text: main_rs.as_bytes(), first_line: 0 },
        Source { shown: "Cargo.toml", absolute: &manifest_path, text: manifest.as_bytes(), first_line: 0 },
        Source { shown: "src/ledger.rs", absolute: "/tmp/demo/src/ledger.rs", text: ledger.as_bytes(), first_line: 0 },
        Source { shown: "src/run.rs", absolute: "/tmp/demo/src/run.rs", text: run.as_bytes(), first_line: 0 },
        Source { shown: "src/fold.rs", absolute: "/tmp/demo/src/fold.rs", text: long.as_bytes(), first_line: 0 },
        Source { shown: "src/names.rs", absolute: "/tmp/demo/src/names.rs", text: lint.as_bytes(), first_line: 0 },
        Source { shown: "src/last.rs", absolute: "/tmp/demo/src/last.rs", text: borrow.as_bytes(), first_line: 0 },
        Source { shown: "src/area.rs", absolute: "/tmp/demo/src/area.rs", text: area.as_bytes(), first_line: 0 },
    ];

    // The owner's `?`: worded by the table, as the CLI will.
    let refused = wording(Area::Ladder, 1).ok_or("ladder rule 1 has no words")?;
    let question = "the `?` operator is not supported by this build of blaze yet";
    let first = Finding {
        severity: Severity::Error,
        rule: refused.name,
        message: question,
        file: 0,
        item: Some(0),
        primary: span(&main_rs, "?", 0, refused.label)?,
        secondary: &[],
        fix: &[],
    };
    let second = Finding { primary: span(&main_rs, "?", 1, refused.label)?, ..first };

    let mut headline = Buffer::new(heap.alloc());
    let mut label = Buffer::new(heap.alloc());
    let name = say_into(Area::Cli, 2, &["bstd"], &mut headline, &mut label).map_err(|error| format!("cli rule 2: {error:?}"))?;
    let dependency = Finding {
        severity: Severity::Error,
        rule: name,
        message: headline.as_str(),
        file: 1,
        item: None,
        primary: span(&manifest, "bstd", 0, label.as_str())?,
        secondary: &[],
        fix: &[],
    };

    let unknown = Finding {
        severity: Severity::Error,
        rule: "resolve:unknown",
        message: "cannot find `undefined_rate` in this scope",
        file: 2,
        item: Some(0),
        primary: span(ledger, "undefined_rate", 0, "not a name here")?,
        secondary: &[],
        fix: &[],
    };

    let block_start = span(run, "async {", 0, "this block")?;
    let block_end = span(run, "    }", 0, "")?;
    let block = Finding {
        severity: Severity::Error,
        rule: "ladder:async",
        message: "an `async` block is not supported by this build of blaze yet",
        file: 3,
        item: Some(0),
        primary: Mark { end: block_end.end, ..block_start },
        secondary: &[],
        fix: &[],
    };

    let cast = Finding {
        severity: Severity::Warning,
        rule: "lint:casts",
        message: "a bare `as` cast to an integer",
        file: 4,
        item: Some(0),
        primary: span(&long, "rows.len() as u64", 0, "use `u64::try_from` and say what happens past 2^64 rows")?,
        secondary: &[],
        fix: &[],
    };

    let clone_span = span(lint, ".clone()", 0, "not needed")?;
    let fix = [Edit { start: clone_span.start, end: clone_span.end, insert: "" }];
    let clone = Finding {
        severity: Severity::Warning,
        rule: "lint:clones",
        message: "this `.clone()` copies a vector that is only read",
        file: 5,
        item: Some(0),
        primary: clone_span,
        secondary: &[],
        fix: &fix,
    };

    let others = [span(borrow, "&v[0]", 0, "borrowed here")?, span(borrow, "*first", 0, "and used here")?];
    let shared = Finding {
        severity: Severity::Error,
        rule: "borrow:mut-while-shared",
        message: "`v` is changed while `first` still borrows it",
        file: 6,
        item: Some(0),
        primary: span(borrow, "v.push(1)", 0, "changed here")?,
        secondary: &others,
        fix: &[],
    };

    let advice = Finding {
        severity: Severity::Note,
        rule: "resolve:unknown",
        message: "cannot find `scaling` in this scope",
        file: 7,
        item: Some(0),
        primary: span(area, "scaling", 0, "did you mean `scale`?")?,
        secondary: &[],
        fix: &[],
    };

    let fixtures: [&[Finding<'_>]; 9] = [
        &[first, second],
        &[dependency],
        &[unknown],
        &[block],
        &[cast],
        &[clone],
        &[shared],
        &[Finding { severity: Severity::Warning, ..advice }],
        &[advice],
    ];
    let mut out = Buffer::new(heap.alloc());
    let mut counts = Counts { files: 8, ..Counts::default() };
    for findings in fixtures {
        render_into(&mut out, &Input { findings, sources: &sources, link: LINK_FILE, fixes: Fixes::ByHand, ids: &[] }, caps, heap.alloc())
            .map_err(|error| format!("render fixture: {error:?}"))?;
        out.push_str("\n");
        for finding in findings {
            counts.add(finding.severity, !finding.fix.is_empty());
        }
    }
    if caps.form == Form::Frames {
        out.push_str("── the closing line ──\n");
    }
    closing_into(&mut out, &Closing { counts, checked: 8, nanos: 2_400_000, changed: Some(0), fixes: Fixes::ByHand, coverage: None, fix_with: "" }, caps);
    print!("{}", out.as_str());
    Ok(())
}
