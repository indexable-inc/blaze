//! Stable diagnostic fixtures, independent of the caller's filesystem and terminal.
use core::fmt::Write as _;
use core::str::FromStr;
use blaze_own::{Erased, FixedString, Inline};
use crate::Severity;
use crate::frame::words::{Area, WordsError, say_into, wording};
use crate::frame::{
    Background, Buffer, Caps, Closing, Colour, Counts, Edit, Finding, Fixes, Form, FrameError, Input, LINK_FILE, Mark,
    Source, closing_into, render_into,
};

impl FromStr for Caps {
    type Err = &'static str;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        match text {
            "truecolor" | "rich" => Ok(Self::RICH),
            "256" => Ok(Self { colour: Colour::Ansi256, ..Self::ANSI }),
            "16" | "ansi" => Ok(Self::ANSI),
            "plain" => Ok(Self::FRAMES),
            "lines" => Ok(Self::LINES),
            _ => Err("expected truecolor, 256, 16, plain or lines"),
        }
    }
}

impl FromStr for Background {
    type Err = &'static str;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        match text {
            "dark" => Ok(Self::Dark),
            "light" => Ok(Self::Light),
            "unknown" => Ok(Self::Unknown),
            _ => Err("expected dark, light or unknown"),
        }
    }
}

#[derive(Debug)]
pub enum DemoError {
    Span,
    Wording,
    Words(WordsError),
    Frame(FrameError),
    Row,
    Output,
}

fn span<'l>(text: &str, needle: &str, nth: usize, label: &'l str) -> Result<Mark<'l>, DemoError> {
    let (offset, matched) = text.match_indices(needle).nth(nth).ok_or(DemoError::Span)?;
    let start = u32::try_from(offset).map_err(|_| DemoError::Span)?;
    let end = u32::try_from(offset + matched.len()).map_err(|_| DemoError::Span)?;
    Ok(Mark { start, end, label })
}

pub(super) fn render(caps: Caps) -> Result<FixedString<32768>, DemoError> {
    let storage = Inline::<262144>::new();
    let scratch = Erased::new(&storage);
    let alloc = scratch.handle();
    let main_rs = "fn main() {\n    let bytes = read()?;\n    write(bytes)?;\n}\n";
    let manifest = "[package]\nname = \"hello-world\"\n\n[dependencies]\nbstd = { path = \"../bstd\" }\n";
    let lint = "fn names(people: &Vec<Person>) -> Vec<String> {\n    let people = people.clone();\n    people.iter().map(|p| p.name.to_string()).collect()\n}\n";
    let borrow = "fn last(mut v: Vec<u8>) -> u8 {\n    let first = &v[0];\n    v.push(1);\n    *first\n}\n";
    let ledger = "impl Ledger {\n    /// Adds every row.\n    pub fn total(&self, rows: &[Row]) -> u64 {\n        let mut sum = 0;\n        for row in rows {\n            sum += row.value * undefined_rate;\n        }\n        sum\n    }\n}\n";
    let run = "fn run() {\n    let task = spawn(async {\n        let a = fetch().await;\n        let b = parse(a);\n    });\n    task.wait();\n}\n";
    let area = "fn area(w: u32, h: u32) -> u32 {\n    let scale = 2;\n    w * h * scaling\n}\n";
    let mut long = Buffer::from_str_in("/// Folds every row into the total.\npub fn fold(rows: &[Row]) -> Total {\n    let mut total = Total::default();\n", alloc);
    for i in 0..24 {
        let mut row = FixedString::<80>::new();
        writeln!(row, "    total.add(rows[{i}].value, rows[{i}].weight);").map_err(|_| DemoError::Row)?;
        long.push_str(row.as_str());
    }
    long.push_str("    total.finish(rows.len() as u64, \"rows folded into one total, ready for the report\")\n}\n");

    let sources = [
        Source { shown: "src/main.rs", absolute: "src/main.rs", text: main_rs.as_bytes(), first_line: 0 },
        Source { shown: "Cargo.toml", absolute: "Cargo.toml", text: manifest.as_bytes(), first_line: 0 },
        Source { shown: "src/ledger.rs", absolute: "/tmp/demo/src/ledger.rs", text: ledger.as_bytes(), first_line: 0 },
        Source { shown: "src/run.rs", absolute: "/tmp/demo/src/run.rs", text: run.as_bytes(), first_line: 0 },
        Source { shown: "src/fold.rs", absolute: "/tmp/demo/src/fold.rs", text: long.as_str().as_bytes(), first_line: 0 },
        Source { shown: "src/names.rs", absolute: "/tmp/demo/src/names.rs", text: lint.as_bytes(), first_line: 0 },
        Source { shown: "src/last.rs", absolute: "/tmp/demo/src/last.rs", text: borrow.as_bytes(), first_line: 0 },
        Source { shown: "src/area.rs", absolute: "/tmp/demo/src/area.rs", text: area.as_bytes(), first_line: 0 },
    ];

    // The owner's `?`: worded by the table, as the CLI will.
    let refused = wording(Area::Ladder, 1).ok_or(DemoError::Wording)?;
    let question = "the `?` operator is not supported by this build of blaze yet";
    let first = Finding {
        severity: Severity::Error,
        rule: refused.name,
        message: question,
        file: 0,
        item: Some(0),
        primary: span(main_rs, "?", 0, refused.label)?,
        secondary: &[],
        fix: &[],
    };
    let second = Finding { primary: span(main_rs, "?", 1, refused.label)?, ..first };

    let mut headline = Buffer::new(alloc);
    let mut label = Buffer::new(alloc);
    let name = say_into(Area::Cli, 2, &["bstd"], &mut headline, &mut label).map_err(DemoError::Words)?;
    let dependency = Finding {
        severity: Severity::Error,
        rule: name,
        message: headline.as_str(),
        file: 1,
        item: None,
        primary: span(manifest, "bstd", 0, label.as_str())?,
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
        primary: span(long.as_str(), "rows.len() as u64", 0, "use `u64::try_from` and say what happens past 2^64 rows")?,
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
    let mut out = Buffer::new(alloc);
    let mut counts = Counts { files: 8, ..Counts::default() };
    for findings in fixtures {
        render_into(&mut out, &Input { findings, sources: &sources, link: LINK_FILE, fixes: Fixes::ByHand, ids: &[] }, caps, alloc)
            .map_err(DemoError::Frame)?;
        out.push_str("\n");
        for finding in findings {
            counts.add(finding.severity, !finding.fix.is_empty());
        }
    }
    if caps.form == Form::Frames {
        out.push_str("── the closing line ──\n");
    }
    closing_into(&mut out, &Closing { counts, checked: 8, nanos: 2_400_000, changed: Some(0), fixes: Fixes::ByHand, coverage: None, fix_with: "" }, caps);
    let mut text = FixedString::new();
    text.try_push_str(out.as_str()).map_err(|_| DemoError::Output)?;
    Ok(text)
}

#[test]
fn fixed_fixtures_cover_each_terminal() -> Result<(), DemoError> {
    for caps in [Caps::RICH, Caps::ANSI, Caps::FRAMES, Caps::LINES] {
        let report = crate::demo(caps, 100, Background::Dark)?;
        assert!(report.as_str().contains("main.rs"));
    }
    assert!("bad".parse::<Caps>().is_err());
    assert!("dark".parse::<Background>().is_ok());
    Ok(())
}
