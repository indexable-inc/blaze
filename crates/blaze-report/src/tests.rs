//! Goldens of the renderer for the report a build script that can't find LLVM fails with, as
//! a terminal without colour (wrapped), a pipe and JSON show it; the bytes a words-only report
//! keeps from before reports; the API encoding; the rules, the script directive and the
//! terminal's capabilities.

use crate::terminal::{self, Config, Notifier, Progress};
use crate::{Blocks, Caps, Fix, PatchEdit, Report, Roots, Text, WitnessChain, WitnessStep, json, render, rules, script};

const ROOTS: Roots<'static> = Roots { workspace: Some("/w"), home: Some("/home/u") };

fn example() -> Report {
    Report::error(Text::plain("llvm-sys can't find LLVM"))
        .rule("llvm:pin")
        .at(Text::new()
            .words("build script of ")
            .package("llvm-sys", Some("231.0.1"))
            .words("  (")
            .path("/w/vendor/llvm-sys/build.rs")
            .words(")"))
        .fact(
            "needs",
            Text::new()
                .words("needs LLVM ")
                .version("23.1.4")
                .words(" (")
                .hash("e152d9fa3c71b2d4")
                .words("), pinned in ")
                .path("/w/crates/blaze-toolchain/pins/llvm.json"),
        )
        .fact("found", Text::new().var("LLVM_SYS_231_PREFIX").words(" is not set"))
        .blocks(Blocks {
            all: vec!["blaze-engine".to_owned(), "blaze-cargo".to_owned()],
            what: "packages".to_owned(),
            count: 247,
            notable: vec!["blaze-engine".to_owned()],
        })
        .fix(Fix::run(&["nix develop"]))
        .fix(Fix::run(&[
            "python3 .github/scripts/llvm.py '{\"command\": \"fetch\", \"target\": \"aarch64-apple-darwin\", \"dir\": \"~/.blaze/llvm\"}'",
            "export LLVM_SYS_231_PREFIX=~/.blaze/llvm",
        ]))
        .log("/home/u/.cache/blaze/workers/67e8ace3/log")
}

#[test]
fn example_piped() {
    let expected = "\
error: llvm-sys can't find LLVM  [llvm: pin]
  ┌ build script of llvm-sys 231.0.1  (vendor/llvm-sys/build.rs)
  │ needs LLVM 23.1.4 (e152d9fa), pinned in crates/blaze-toolchain/pins/llvm.json
  │ `LLVM_SYS_231_PREFIX` is not set
  └ blocks 247 packages, including blaze-engine

  fix   nix develop
   or   python3 .github/scripts/llvm.py '{\"command\": \"fetch\", \"target\": \"aarch64-apple-darwin\", \"dir\": \"~/.blaze/llvm\"}'
        export LLVM_SYS_231_PREFIX=~/.blaze/llvm

  log   ~/.cache/blaze/workers/67e8ace3/log      more: blaze explain llvm-sys
";
    assert_eq!(render(&example(), Caps::PLAIN, &ROOTS), expected);
}

#[test]
fn example_on_a_narrow_terminal_without_colour() {
    // The box wraps at words, a span whole with what is glued to it; the commands never wrap.
    let expected = "\
error: llvm-sys can't find LLVM  [llvm: pin]
  ┌ build script of llvm-sys 231.0.1
  │ (vendor/llvm-sys/build.rs)
  │ needs LLVM 23.1.4 (e152d9fa), pinned in
  │ crates/blaze-toolchain/pins/llvm.json
  │ `LLVM_SYS_231_PREFIX` is not set
  └ blocks 247 packages, including blaze-engine

  fix   nix develop
   or   python3 .github/scripts/llvm.py '{\"command\": \"fetch\", \"target\": \"aarch64-apple-darwin\", \"dir\": \"~/.blaze/llvm\"}'
        export LLVM_SYS_231_PREFIX=~/.blaze/llvm

  log   ~/.cache/blaze/workers/67e8ace3/log      more: blaze explain llvm-sys
";
    let caps = Caps { color: false, links: false, width: Some(60) };
    assert_eq!(render(&example(), caps, &ROOTS), expected);
}

#[test]
fn example_as_json() {
    let expected = concat!(
        r#"{"at":[{"Plain":"build script of "},{"Package":{"name":"llvm-sys","version":"231.0.1"}},"#,
        r#"{"Plain":"  ("},{"Path":"/w/vendor/llvm-sys/build.rs"},{"Plain":")"}],"#,
        r#""log":"/home/u/.cache/blaze/workers/67e8ace3/log","rule":"llvm:pin","#,
        r#""facts":[{"key":"needs","text":[{"Plain":"needs LLVM "},{"Version":"23.1.4"},{"Plain":" ("},"#,
        r#"{"Hash":"e152d9fa3c71b2d4"},{"Plain":"), pinned in "},{"Path":"/w/crates/blaze-toolchain/pins/llvm.json"}]},"#,
        r#"{"key":"found","text":[{"Var":"LLVM_SYS_231_PREFIX"},{"Plain":" is not set"}]}],"#,
        r#""fixes":[{"note":null,"lines":["nix develop"]},{"note":null,"lines":["#,
        r#""python3 .github/scripts/llvm.py '{\"command\": \"fetch\", \"target\": \"aarch64-apple-darwin\", \"dir\": \"~/.blaze/llvm\"}'","#,
        r#""export LLVM_SYS_231_PREFIX=~/.blaze/llvm"]}],"#,
        r#""blocks":{"all":["blaze-engine","blaze-cargo"],"what":"packages","count":247,"notable":["blaze-engine"]},"#,
        r#""causes":[],"headline":[{"Plain":"llvm-sys can't find LLVM"}],"severity":"Error"}"#,
    );
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let text = json(&example());
        assert_eq!(text.as_str(), expected);
        text.free();
    }
    let Ok(back) = blaze_json::from_slice_in::<Report, _>(expected.as_bytes(), blaze_json::Limits::SHIPPED, alloc) else {
        panic!("the golden report must decode");
    };
    assert_eq!(back, example());
    // The `--message-format=json` line wraps the same text.
    with alloc = alloc {
        let line = crate::json_message(&example());
        assert_eq!(line.as_str(), format!("{{\"reason\":\"blaze-report\",\"report\":{expected}}}"));
        line.free();
    }
}

#[test]
fn wraps_words_and_spans_of_multi_byte_characters_by_columns() {
    // Words with `é`, `ï` and an emoji (two columns), runs of spaces kept, a code span of them
    // wrapped whole, the space at the end of one span carried to the next.
    let text = Text::new()
        .words("caf\u{e9}  na\u{ef}ve \u{1f980} crab ")
        .code("\u{e9}\u{1f980}")
        .words(" fin");
    let report = Report::error(Text::plain("x")).at(text);
    let caps = Caps { color: false, links: false, width: Some(24) };
    let expected = "error: x\n  ─ caf\u{e9}  na\u{ef}ve \u{1f980} crab\n    `\u{e9}\u{1f980}` fin\n";
    assert_eq!(render(&report, caps, &ROOTS), expected);
}

#[test]
fn causes_keep_sibling_and_footer_order() {
    let report = Report::text("root", None)
        .cause(Report::text("first", None).cause(Report::text("leaf", None)).log("details"))
        .cause(Report::text("second", None))
        .fix(Fix::run(&["retry"]));
    assert_eq!(
        render(&report, Caps::PLAIN, &Roots::NONE),
        "error: root\n  caused by: first\n    caused by: leaf\n\n    log   details\n  caused by: second\n\n  fix   retry\n"
    );
    assert_eq!(
        report.flat(),
        "root\n  fix: retry\n  caused by: first\n  log: details\n  caused by: leaf\n  caused by: second"
    );
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let text = json(&report);
        let Ok(back) = blaze_json::from_slice_in::<Report, _>(text.as_str().as_bytes(), blaze_json::Limits::SHIPPED, alloc) else {
            panic!("a report with causes must decode");
        };
        assert_eq!(back, report);
        text.free();
    }
}

#[test]
fn direct_report_decode_bounds_malformed_cause_chains() {
    let alloc = blaze_own::testing::heap().alloc();
    let levels = blaze_json::Limits::SHIPPED.most_depth / 2;
    let open = r#"{"facts":[],"fixes":[],"causes":["#;
    let mut valid = open.repeat(levels);
    valid.push_str(&r#"],"headline":[],"severity":"Note"}"#.repeat(levels));
    let Ok(mut report) = blaze_json::from_slice_in::<Report, _>(valid.as_bytes(), blaze_json::Limits::SHIPPED, alloc) else {
        panic!("a chain at the depth limit must decode");
    };
    for _ in 1..levels {
        let Some(child) = report.causes.pop() else { panic!("missing nested cause") };
        report = child;
    }
    assert!(report.causes.is_empty());

    // A relaxed reader can construct a much deeper value than a report may own.
    let depth = 4096;
    let mut text = open.repeat(depth);
    text.push_str("null");
    text.push_str(&"]}".repeat(depth));
    let limits = blaze_json::Limits { most_depth: depth * 2, ..blaze_json::Limits::SHIPPED };
    let Ok(value) = blaze_json::read_in(text.as_bytes(), limits, alloc) else { panic!("invalid fixture") };
    let Err(error) = blaze_data::Cursor::root(&value, alloc).get::<Report>() else { panic!("accepted deep report") };
    assert_eq!(error.path.as_str().matches("causes[0]").count(), levels);
    assert!(error.note.as_str().contains("cause nesting"));
}

#[test]
fn deep_causes_have_bounded_indentation() {
    let depth = 4096;
    let mut report = Report::text("leaf", None);
    for _ in 0..depth {
        report = Report::text("x", None).cause(report);
    }
    let caps = Caps { width: Some(32), ..Caps::PLAIN };
    let drawn = render(&report, caps, &Roots::NONE);
    let flat = report.flat();
    let alloc = blaze_own::testing::heap().alloc();
    let encoded;
    with alloc = alloc {
        let text = json(&report);
        encoded = text.as_str().matches("\"causes\"").count();
        text.free();
    }
    // Release the fixture one node at a time, independently of the renderer.
    while let Some(cause) = report.causes.pop() {
        report = cause;
    }
    assert_eq!(encoded, depth + 1);
    assert_eq!(drawn.lines().count(), depth + 1);
    assert!(drawn.lines().all(|line| line.len() <= 32));
    assert_eq!(flat.matches("caused by: ").count(), depth);
    assert!(flat.ends_with("caused by: leaf"));
}

#[test]
fn narrow_box_counts_visible_control_pictures() {
    let report = Report::error(Text::plain("x")).at(Text::plain("\x1bab c ef"));
    let caps = Caps { width: Some(9), ..Caps::PLAIN };
    assert_eq!(render(&report, caps, &ROOTS), "error: x\n  ─ ␛ab c\n    ef\n");
}

#[test]
fn fields_cannot_write_terminal_instructions() {
    use crate::ui::{Theme, wrap_words};
    let field = "界\x1b]52;;x\x07\x1b[2J\u{9b}\u{202e}";
    let report = Report::error(Text::plain(field)).rule(field)
        .at(Text::new().command(field).path(field))
        .fix(Fix::run(&[field])).log(field);
    for output in [
        render(&report, Caps::PLAIN, &ROOTS),
        Theme::PLAIN.table(&[field], &[vec![field.to_owned()]], &[]),
        Theme::PLAIN.notice_group(field, crate::palette::Token::Warning, field, &[(field, field)], Some(field)),
        wrap_words(field, 80, field, field),
    ] {
        assert!(output.contains("界"));
        assert!(!output.contains(['\x1b', '\x07', '\u{9b}', '\u{202e}']));
    }
    let caps = Caps { color: true, links: true, width: Some(20) };
    let rich = render(&report, caps, &ROOTS);
    assert!(!rich.contains("\x1b]52") && !rich.contains("\x1b[2J"));
    assert!(rich.contains("%1B%5D52%3B%3Bx%07"));
    let hash = Text::new().hash("1234567e\u{301}tail");
    assert_eq!(render(&Report::note(hash), Caps::PLAIN, &ROOTS), "note: 1234567e\u{301}\n");
}

#[test]
fn a_linked_path_of_multi_byte_characters_is_measured_without_its_escapes() {
    // The path shows as 8 columns (`ré/🦀.rs`) and fits the 20 to the column; the word after
    // it wraps.
    let text = Text::new()
        .words("v\u{e9}rifi\u{e9} \u{1f980}\u{e9} ")
        .path("/w/r\u{e9}/\u{1f980}.rs")
        .words(" \u{fc}");
    let report = Report::error(Text::plain("x")).at(text);
    let caps = Caps { color: true, links: true, width: Some(24) };
    let expected = concat!(
        "\x1b[1m\x1b[91merror\x1b[0m: x\n",
        "  \x1b[2m─\x1b[0m v\u{e9}rifi\u{e9} \u{1f980}\u{e9} ",
        "\x1b]8;;file:///w/r%C3%A9/%F0%9F%A6%80.rs\x1b\\",
        "\x1b[2mr\u{e9}/\u{1f980}.rs\x1b[0m\x1b]8;;\x1b\\\n",
        "    \u{fc}\n",
    );
    assert_eq!(render(&report, caps, &ROOTS), expected);
}

#[test]
fn renders_the_same_twice() {
    let caps = Caps { color: true, links: true, width: Some(60) };
    assert_eq!(render(&example(), caps, &ROOTS), render(&example(), caps, &ROOTS));
}

fn witnessed() -> Report {
    let chain = WitnessChain::new()
        .with_summary("missing capability")
        .effect_call("callee adds / {state}", Some("Foo::bar:42"))
        .counterexample("idx=0, len=0", None)
        .capability("requires using alloc: Alloc<'_>", None)
        .step(WitnessStep::origin("introduced here", Some("src/lib.rs:42:5")));
    let Ok(fix) = PatchEdit::new("src/lib.rs", 2, 5, "old", "new", "pass alloc").and_then(Fix::patch) else {
        panic!("the golden patch must be valid");
    };
    Report::text("failed", None)
        .witness(chain)
        .witness_step(WitnessStep::note("check caller", None))
        .fix(fix)
}

#[test]
fn agent_fact_keys_cannot_impersonate_labels() {
    for key in ["fix", "patch", "patch[1]", "witness[note]", "log", "blocks"] {
        let report = Report::text("issue", None).fact(key, Text::plain("detail"));
        assert_eq!(
            crate::render_agent(&report, &Roots::NONE),
            format!("error  issue\n       fact[{key}]: detail\n")
        );
    }
    let injected = Report::text("issue", None).fact("key\n       fix", Text::plain("detail"));
    assert_eq!(crate::render_agent(&injected, &Roots::NONE).lines().count(), 2);
}

#[test]
fn agent_and_flat_separate_alternative_fixes_from_joint_patches() -> Result<(), crate::PatchError> {
    let a = PatchEdit::new("f", 0, 1, "a", "", "")?;
    let b = PatchEdit::new("f", 1, 2, "b", "", "")?;
    let alternatives = Report::text("issue", None)
        .fix(Fix::note(Text::plain("first")).with_patch(a.clone())?)
        .fix(Fix::run(&["second"]).with_patch(b.clone())?);
    assert_eq!(
        crate::render_agent(&alternatives, &Roots::NONE),
        concat!(
            "error  issue\n",
            "       fix[1]: first\n",
            "       patch[1]: f [0..1]: delete `a`\n",
            "       fix[2]: second\n",
            "       patch[2]: f [1..2]: delete `b`\n",
        )
    );
    assert_eq!(
        alternatives.flat(),
        concat!(
            "issue\n",
            "  fix[1]: first\n",
            "  patch[1]: f [0..1]: delete `a`\n",
            "  fix[2]: second\n",
            "  patch[2]: f [1..2]: delete `b`",
        )
    );
    let joint = Report::text("issue", None)
        .fix(Fix::run(&["both"]).with_patch(a)?.with_patch(b)?);
    assert_eq!(
        crate::render_agent(&joint, &Roots::NONE),
        concat!(
            "error  issue\n",
            "       fix: both\n",
            "       patch: f [0..1]: delete `a`\n",
            "       patch: f [1..2]: delete `b`\n",
        )
    );
    assert_eq!(
        joint.flat(),
        concat!(
            "issue\n",
            "  fix: both\n",
            "  patch: f [0..1]: delete `a`\n",
            "  patch: f [1..2]: delete `b`",
        )
    );
    Ok(())
}

#[test]
fn fix_json_rejects_invalid_edits_and_conflicts() {
    let alloc = blaze_own::testing::heap().alloc();
    let decode = |patches: &str| {
        let wire = format!(r#"{{"note":null,"lines":[],"patches":[{patches}]}}"#);
        blaze_json::from_slice_in::<Fix, _>(wire.as_bytes(), blaze_json::Limits::SHIPPED, alloc)
    };
    let valid = r#"{"path":"f","start":1,"end":3,"replace":"ab","with":"","reason":""}"#;
    let reversed = r#"{"path":"f","start":3,"end":1,"replace":"","with":"","reason":""}"#;
    let short = r#"{"path":"f","start":1,"end":3,"replace":"a","with":"","reason":""}"#;
    let overlap = r#"{"path":"f","start":2,"end":4,"replace":"bc","with":"","reason":""}"#;
    let insert = r#"{"path":"f","start":2,"end":2,"replace":"","with":"x","reason":""}"#;
    assert!(decode(valid).is_ok());
    assert!(decode(reversed).is_err());
    assert!(decode(short).is_err());
    assert!(decode(&format!("{valid},{overlap}")).is_err());
    assert!(decode(&format!("{insert},{insert}")).is_err());
    assert!(decode(&format!("{valid},{insert}")).is_err());
}

#[test]
fn witness_and_patch_json() {
    let report = witnessed();
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let text = json(&report);
        assert!(text.as_str().contains(
            r#""patches":[{"end":5,"path":"src/lib.rs","with":"new","start":2,"reason":"pass alloc","replace":"old"}]"#
        ));
        assert!(text.as_str().contains(concat!(
            r#""causes":[],"witness":{"steps":[{"at":"Foo::bar:42","kind":"effect_call","detail":"callee adds / {state}"},"#,
            r#"{"at":null,"kind":"counterexample","detail":"idx=0, len=0"}"#,
        )));
        assert!(text.as_str().contains(r#""summary":"missing capability"},"headline":"#));
        let Ok(back) = blaze_json::from_slice_in::<Report, _>(text.as_str().as_bytes(), blaze_json::Limits::SHIPPED, alloc) else {
            panic!("witness and patch must decode");
        };
        assert_eq!(back, report);
        let line = crate::json_message(&report);
        assert!(line.as_str().contains(text.as_str()));
        line.free();
        text.free();
    }
}

#[test]
fn cbor_is_deterministic_and_in_key_order() {
    check_cbor(example().cause(Report::text("inner", None)));
    check_cbor(witnessed().cause(witnessed()));
}

fn check_cbor(report: Report) {
    use blaze_data::{Order, ToValue, Visit, Walk};

    let alloc = blaze_own::testing::heap().alloc();
    let value = report.to_value(alloc);
    // Every struct declares its fields in deterministic CBOR's key order (the shorter key first,
    // then bytewise) and its value inserts them so: the writer has nothing to put in order.
    let keys = |order: Order| {
        use blaze_own::{DropWith, LinearGuard, cap};
        let mut keys = LinearGuard::new(cap::Vec::new(), move |v| v.drop_with(alloc));
        for visit in Walk::new_in(&value, order, alloc) {
            if let Visit::Key(_, key) = visit {
                with alloc = alloc {
                    keys.push(key);
                }
            }
        }
        keys
    };
    assert_eq!(keys(Order::Insertion).as_slice(), keys(Order::LengthFirst).as_slice());
    let bytes = blaze_cbor::to_vec_in(&value, alloc);
    // The same report gives the same bytes.
    assert_eq!(bytes.as_slice(), blaze_cbor::to_vec_in(&report.to_value(alloc), alloc).as_slice());
    // The reader refuses any encoding that is not the deterministic one.
    let Ok(read) = blaze_cbor::read_in(bytes.as_slice(), blaze_cbor::Limits::SHIPPED, alloc) else {
        panic!("invalid deterministic CBOR");
    };
    let Ok(back) = blaze_data::Cursor::root(&read, alloc).get::<Report>() else { panic!("invalid report") };
    assert_eq!(back, report);
}

#[test]
fn words_only_keep_their_bytes() {
    // What `say::error` printed before reports, byte for byte.
    let text = Report::text("what", None);
    assert!(text.is_text());
    assert_eq!(render(&text, Caps::PLAIN, &Roots::NONE), "error: what\n");
    let color = Caps { color: true, links: false, width: Some(80) };
    assert_eq!(render(&text, color, &Roots::NONE), "\x1b[1m\x1b[91merror\x1b[0m: what\n");
    let warning = crate::Report::warning(Text::plain("what"));
    assert_eq!(render(&warning, color, &Roots::NONE), "\x1b[1m\x1b[93mwarning\x1b[0m: what\n");
    // `at` is a line of the box.
    let at = Report::text("two\nlines", Some("src/lib.rs".to_owned()));
    assert_eq!(render(&at, Caps::PLAIN, &Roots::NONE), "error: two\nlines\n  ─ src/lib.rs\n");
    assert_eq!(at.flat(), "two\nlines");
}

#[test]
fn colour_styles_spans_not_lines() {
    let report =
        Report::error(Text::new().words("run ").code("nix develop").words(" in ").path("/w/a b"));
    let caps = Caps { color: true, links: true, width: None };
    assert_eq!(
        render(&report, caps, &ROOTS),
        "\x1b[1m\x1b[91merror\x1b[0m: run \x1b[1mnix develop\x1b[0m in \
         \x1b]8;;file:///w/a%20b\x1b\\\x1b[2ma b\x1b[0m\x1b]8;;\x1b\\\n"
    );
}

#[test]
fn paths_from_workspace_then_home() {
    let line = |path: &str| render(&Report::error(Text::new().path(path)), Caps::PLAIN, &ROOTS);
    assert_eq!(line("/w/crates/x"), "error: crates/x\n");
    assert_eq!(line("/w"), "error: .\n");
    assert_eq!(line("/wx/y"), "error: /wx/y\n");
    assert_eq!(line("/home/u/.blaze"), "error: ~/.blaze\n");
    assert_eq!(line("/etc/hosts"), "error: /etc/hosts\n");
}

#[test]
fn times() {
    let took = |ns: u64| {
        let mut out = String::new();
        crate::render::took_into(&mut out, ns);
        out
    };
    assert_eq!(took(120_000_000), "0.12s");
    assert_eq!(took(38_000_000_000), "38s");
    assert_eq!(took(72_000_000_000), "1m12s");
    assert_eq!(took(7_500_000_000_000), "2h05m");
}

#[test]
fn marked_text() {
    let text = Text::marked("set `A` or `B");
    assert_eq!(text, Text::new().words("set ").code("A").words(" or ").words("`B"));
}

#[test]
fn rules_are_sorted_and_found() {
    assert!(rules::RULES.windows(2).all(|it| it[0].id < it[1].id));
    assert!(rules::RULES.iter().all(|rule| rules::find(rule.id) == Some(rule)));
    assert_eq!(rules::find("sandbox:nothing"), None);
}

#[test]
fn script_says_its_report() {
    let Some(said) = script::read(concat!(
        "cargo:rerun-if-env-changed=X\n",
        "cargo:blaze-report=headline=llvm-sys can't find LLVM\n",
        "cargo:blaze-report=rule=llvm:pin\n",
        "cargo:blaze-report=fact.found=`LLVM_SYS_231_PREFIX` is not set\r\n",
        "cargo:blaze-report=fix=nix develop\n",
        "cargo:blaze-report=fix=python3 fetch\n",
        "cargo:blaze-report=fix+=export A=b\n",
        "cargo:blaze-report=bogus=1\n",
        "cargo::error=blaze links only the LLVM\n",
    )) else { panic!("missing script report") };
    assert_eq!(said.headline, Some(Text::plain("llvm-sys can't find LLVM")));
    assert_eq!(said.rule.as_deref(), Some("llvm:pin"));
    assert_eq!(said.facts.len(), 1);
    assert_eq!(said.facts[0].text, Text::new().code("LLVM_SYS_231_PREFIX").words(" is not set"));
    assert_eq!(
        said.fixes,
        vec![Fix::run(&["nix develop"]), Fix::run(&["python3 fetch", "export A=b"])]
    );
    assert_eq!(said.unread, vec!["cargo:blaze-report=bogus=1".to_owned()]);
    assert_eq!(script::read("cargo::error=x\n"), None);
}

/// The variables of a terminal, as `detect` reads them.
fn env<'a>(vars: &'a [(&'a str, &'a str)]) -> impl Fn(&str) -> Option<String> + 'a {
    move |name| vars.iter().find(|(key, _)| *key == name).map(|(_, value)| (*value).to_owned())
}

#[test]
fn terminals() {
    let config = Config::DEFAULT;
    let ghostty = terminal::detect(
        &config,
        env(&[("TERM_PROGRAM", "ghostty"), ("TERM_PROGRAM_VERSION", "1.2.3")]),
        true,
        Some(100),
    );
    assert_eq!(ghostty.caps, Caps { color: true, links: true, width: Some(100) });
    assert!(ghostty.progress);
    assert_eq!(ghostty.notifier, Some(Notifier::Osc777));

    let iterm = terminal::detect(&config, env(&[("TERM_PROGRAM", "iTerm.app")]), true, None);
    assert_eq!(iterm.notifier, Some(Notifier::Osc9));
    assert!(!iterm.progress);

    let kitty = terminal::detect(&config, env(&[("TERM", "xterm-kitty")]), true, None);
    assert_eq!(kitty.notifier, Some(Notifier::Kitty));

    // A pipe, CI and a dumb terminal get no escape but colour, and colour only when asked.
    for (vars, terminal) in [
        (&[("TERM_PROGRAM", "ghostty")][..], false),
        (&[("TERM_PROGRAM", "ghostty"), ("CI", "true")][..], true),
        (&[("TERM_PROGRAM", "ghostty"), ("TF_BUILD", "1")][..], true),
        (&[("TERM", "dumb")][..], true),
    ] {
        let it = terminal::detect(&config, env(vars), terminal, Some(80));
        assert!(!it.caps.color && !it.caps.links && !it.progress && it.notifier.is_none(), "{vars:?}");
    }
    assert!(terminal::detect(&config, env(&[("CI", "0")]), true, None).caps.color);
    assert!(!terminal::detect(&config, env(&[("CLICOLOR_FORCE", "")]), false, None).caps.color);
    assert!(!terminal::detect(&config, env(&[("NO_COLOR", "1")]), true, None).caps.color);

    // Behind tmux: nothing but colour, unless its passthrough is said to be on.
    let tmux = [
        ("TERM", "screen-256color"),
        ("TERM_PROGRAM", "ghostty"),
        ("TERM_PROGRAM_VERSION", "1.2.0"),
        ("TMUX", "/run/tmux-1/default,1,0"),
    ];
    let behind = terminal::detect(&config, env(&tmux), true, None);
    assert!(!behind.progress && behind.notifier.is_none() && !behind.caps.links);
    let mut through = Config::DEFAULT;
    through.tmux_passthrough = true;
    for marker in [("STY", "123.session"), ("TERM", "screen-256color")] {
        let screen = [marker, ("TERM_PROGRAM", "ghostty"), ("TERM_PROGRAM_VERSION", "1.2.0")];
        let it = terminal::detect(&through, env(&screen), true, None);
        assert!(!it.tmux && !it.progress && it.notifier.is_none() && !it.caps.links);
    }
    let behind = terminal::detect(&through, env(&tmux), true, None);
    let mut out = String::new();
    behind.progress_into(&mut out, Progress::Normal(42));
    assert_eq!(out, "\x1bPtmux;\x1b\x1b]9;4;1;42\x07\x1b\\");
}

#[test]
fn escapes() {
    let ghostty = terminal::detect(
        &Config::DEFAULT,
        env(&[("TERM_PROGRAM", "ghostty"), ("TERM_PROGRAM_VERSION", "1.2.0")]),
        true,
        None,
    );
    let mut out = String::new();
    ghostty.progress_into(&mut out, Progress::Error(130));
    ghostty.progress_into(&mut out, Progress::Clear);
    ghostty.notify_into(&mut out, "blaze test; failed", "1 failed\n");
    assert_eq!(
        out,
        "\x1b]9;4;2;100\x07\x1b]9;4;0\x07\x1b]777;notify;blaze test  failed;1 failed \x07"
    );
    out.clear();
    let iterm = terminal::detect(&Config::DEFAULT, env(&[("TERM_PROGRAM", "iTerm.app")]), true, None);
    iterm.notify_into(&mut out, "4;1;100", "done");
    assert_eq!(out, "\x1b]9;4 1 100: done\x07");
    assert!(ghostty.notifies(true, 0));
    assert!(!ghostty.notifies(false, 3600));
    let mut always = Config::DEFAULT;
    always.notify = terminal::Notify::Always;
    let ghostty = terminal::detect(&always, env(&[("TERM_PROGRAM", "ghostty")]), true, None);
    assert!(ghostty.notifies(false, 10) && !ghostty.notifies(false, 9));
}

#[test]
fn config() {
    let alloc = blaze_own::testing::heap().alloc();
    assert_eq!(Config::from_toml("[update]\nchannel = \"main\"\n", alloc), Ok(Config::DEFAULT));
    let Ok(config) = Config::from_toml(
        "[terminal]\ncolor = \"never\"\nnotify = \"off\"\nnotify_after_secs = 30\n",
        alloc,
    ) else { panic!("valid terminal config rejected") };
    assert_eq!(config.color, terminal::Color::Never);
    assert_eq!(config.notify, terminal::Notify::Off);
    assert_eq!(config.notify_after_secs, 30);
    let Err(color) = Config::from_toml("[terminal]\ncolor = \"blue\"\n", alloc) else { panic!("accepted blue") };
    assert!(color.to_string().contains("terminal.color` (line 2, column 9) takes"));
    let Err(beep) = Config::from_toml("[terminal]\nbeep = true\n", alloc) else { panic!("accepted beep") };
    assert!(beep.to_string().contains("`beep`"));
}

#[test]
fn ui_formatting_wrapping_notice_group_and_run_history() {
    use crate::ui::{
        RunRecord, Theme, fmt_bytes, fmt_count, fmt_delta_pct, fmt_duration_ns, fmt_rate_per_core,
        render_run_history, visible_width, wrap_words,
    };

    assert_eq!(fmt_bytes(740_076_616), "705.8 MiB");
    assert_eq!(fmt_bytes(3_188_185_530), "2.97 GiB");
    assert_eq!(fmt_count(1_234_567), "1,234,567");
    assert_eq!(fmt_duration_ns(4_020_000_000), "4.02 s");
    assert_eq!(fmt_duration_ns(452_000), "452.0 µs");
    assert_eq!(fmt_rate_per_core(143_100_000, 1_000_000_000, 1), "143.1 MB/s/core (1 cores)");
    assert_eq!(fmt_delta_pct(4_000_000_000, 200_000_000), "-95.0%");

    // Word wrapping never splits mid-word and respects visible width (ignoring ANSI escapes).
    let wrapped = wrap_words("alpha beta gamma delta epsilon zeta", 28, "  note  ", "        ");
    for line in wrapped.lines() {
        assert!(visible_width(line) <= 28, "line exceeded 28 cols: {line:?}");
    }
    assert!(!wrapped.contains("epsil\non"));
    assert_eq!(wrap_words("one two", 3, "note", "    "), "not\ne\none\ntwo");
    assert_eq!(wrap_words("one\r\ntwo\tend", 5, ">", " "), ">one\n two\n end");
    assert_eq!(wrap_words("word", 5, ">> ", " "), ">> \n word");
    assert!(wrap_words("one", 0, ">", " ").is_empty());
    let unknown = Theme::from_caps(&Caps { width: Some(0), ..Caps::PLAIN });
    assert!(unknown.notice("note", crate::palette::Token::Warning, "visible").contains("visible"));

    // NoticeGroup collapses multiple stale stores into one scannable block.
    let store_home = format!("~/{}", blaze_paths::home::STORE);
    let store_sub = format!("{store_home}/f5s3");
    let block = Theme::PLAIN.notice_group(
        "note",
        crate::palette::Token::Warning,
        "2 old stores (3.68 GiB)",
        &[(store_home.as_str(), "8 files · 705.8 MiB"), (store_sub.as_str(), "239 files · 2.97 GiB")],
        Some("run `blaze clean` to remove (auto-expires after 30 days)"),
    );
    assert!(block.contains("705.8 MiB"));
    assert!(block.contains("2.97 GiB"));
    assert!(block.contains("blaze clean"));
    let long = "x".repeat(1024);
    let group = Theme::PLAIN.notice_group(
        "note", crate::palette::Token::Warning, "paths", &[(&long, "first"), ("a", "second")], None,
    );
    assert!(group.contains(&long));
    assert!(group.contains("a  second"));
    let rows = [vec![long.clone()], vec!["a".to_owned()]];
    let table = Theme::PLAIN.table(&["p"], &rows, &[]);
    assert!(table.contains(&long));
    assert!(table.ends_with("  a\n"));

    // RunRecord wire round-trip + history trend table.
    let r1 = RunRecord {
        run_id: 1,
        timestamp_unix_s: 1_700_000_000,
        duration_ns: 4_000_000_000,
        compiled: 106,
        cached: 0,
        peak_rss_bytes: 120 * 1024 * 1024,
        bytes_processed: 4_000_000,
        cores: 18,
    };
    let r2 = RunRecord {
        run_id: 2,
        timestamp_unix_s: 1_700_000_010,
        duration_ns: 140_000_000,
        compiled: 1,
        cached: 105,
        peak_rss_bytes: 48 * 1024 * 1024,
        bytes_processed: 4_000_000,
        cores: 18,
    };
    assert_eq!(RunRecord::from_bytes(&r1.to_bytes()), Some(r1));
    let mut record = r1.to_bytes();
    for len in 0..record.len() {
        assert_eq!(RunRecord::from_bytes(&record[..len]), None);
    }
    let mut extended = record.to_vec();
    extended.push(0);
    assert_eq!(RunRecord::from_bytes(&extended), None);
    record[52] = 1;
    assert_eq!(RunRecord::from_bytes(&record), None);
    let table = render_run_history(&Theme::PLAIN, &[r1, r2]);
    assert!(table.contains("-96.5%"));
    assert!(table.contains("99% (105/106)"));
    let large = RunRecord { compiled: u32::MAX, cached: u32::MAX, ..r1 };
    assert!(render_run_history(&Theme::PLAIN, &[large]).contains("50% (4294967295/8589934590)"));
}
