use core::fmt::Write;

use blaze_own::{DropWith, FixedString, LinearGuard, cap::String, testing::heap};

use crate::{MdBlock, MdStyle, PreviewBody, PreviewDoc, PreviewLimits, TokenKind, build_preview};

fn preview(name: &str, bytes: &[u8]) -> LinearGuard<PreviewDoc, fn(PreviewDoc)> {
    let size = u64::try_from(bytes.len()).expect("fixture length");
    let doc = with alloc = heap().alloc() {
        build_preview(name, bytes, size, PreviewLimits::SHIPPED)
    };
    LinearGuard::new(doc, |doc| doc.drop_with(heap().alloc()))
}

fn repeated(unit: &str) -> LinearGuard<String, fn(String)> {
    let mut text = LinearGuard::<String, fn(String)>::new(String::new(), |s| {
        s.drop_with(heap().alloc())
    });
    with alloc = heap().alloc() {
        for _ in 0..4096 {
            text.try_push_str(unit).expect("fixture allocation");
        }
    };
    text
}

#[test]
fn previews_uv_lock_as_clean_package_table() {
    let raw = r#"
version = 1
revision = 5

[[package]]
name = "blake3"
version = "1.0.11"
source = { registry = "https://pypi.org/simple" }

[[package]]
name = "blaze-scripts"
version = "0.1.0"
source = { virtual = "." }
"#;
    let doc = preview("uv.lock", raw.as_bytes());
    let PreviewBody::Table(tbl) = &doc.body else {
        panic!("expected tabular preview for uv.lock");
    };
    assert_eq!(tbl.headers.len(), 3);
    assert_eq!(tbl.rows.len(), 2);
    assert_eq!(tbl.rows[0][0].as_str(), "blake3");
    assert_eq!(tbl.rows[0][1].as_str(), "1.0.11");
    assert_eq!(tbl.rows[0][2].as_str(), "pypi");
    assert_eq!(tbl.rows[1][0].as_str(), "blaze-scripts");
    assert_eq!(tbl.rows[1][2].as_str(), "workspace");
}

#[test]
fn lockfile_prefix_does_not_invent_workspace_packages() {
    let heap = blaze_own::testing::heap().alloc();
    for first in ["", "[[package]]\nname = \"done\"\nversion = \"1.0.0\"\n"] {
        let mut prefix = FixedString::<128>::new();
        write!(prefix, "{first}[[package]]\nname = \"remote\"\nsource = \"git+https://")
            .expect("lockfile prefix fits");
        let size = u64::try_from(prefix.len()).expect("fixture length") + 20;
        let raw = with alloc = heap {
            build_preview("Cargo.lock", prefix.as_bytes(), size, PreviewLimits::SHIPPED)
        };
        let doc = LinearGuard::new(raw, |doc| doc.drop_with(heap));
        if first.is_empty() {
            assert!(matches!(&doc.body, PreviewBody::Code { truncated: true, .. }));
        } else {
            let PreviewBody::Table(tbl) = &doc.body else { panic!("expected completed packages") };
            assert_eq!(tbl.total_rows, 1);
            assert_eq!(tbl.rows.len(), 1);
            assert_eq!(tbl.rows[0][0].as_str(), "done");
            assert!(tbl.subtitle.as_str().contains("partial"));
        }
    }
}

#[test]
fn previews_markdown_as_rendered_blocks_with_inline_formatting() {
    let md = "# blaze\n\nFast **incremental** compiler with `zero` lag.\n\n- item one\n- item two\n\n```rust\nfn main() { let s = \"hi\"; }\n```\n";
    let doc = preview("README.md", md.as_bytes());
    let PreviewBody::Markdown { blocks, .. } = &doc.body else {
        panic!("expected rendered markdown preview");
    };
    assert!(matches!(blocks[0], MdBlock::Heading { level: 1, .. }));
    assert!(blocks.iter().any(|b| matches!(b, MdBlock::Bullet { .. })));
    assert!(blocks.iter().any(|b| matches!(b, MdBlock::CodeFence { .. })));
    let para = blocks.iter().find_map(|b| match b {
        MdBlock::Paragraph { spans, .. } => Some(spans),
        MdBlock::Heading { .. } | MdBlock::Image { .. } | MdBlock::Bullet { .. }
        | MdBlock::Quote { .. } | MdBlock::Alert { .. } | MdBlock::CodeFence { .. }
        | MdBlock::Table(_) | MdBlock::Details { .. } | MdBlock::Rule | MdBlock::Blank => None,
    }).expect("paragraph");
    assert!(para.iter().any(|s| s.style == MdStyle::Bold && s.text.as_str() == "incremental"));
    assert!(para.iter().any(|s| s.style == MdStyle::Code && s.text.as_str() == "zero"));
}

#[test]
fn preview_links_keep_labels_and_apply_html_url_policy() {
    let md = "[local](/docs) [blocked](data:text/plain,x) <a href='file&#58;notes'>notes</a>\n\n![icon](file:icon)";
    let doc = preview("README.md", md.as_bytes());
    let PreviewBody::Markdown { blocks, .. } = &doc.body else {
        panic!("expected markdown doc");
    };
    let MdBlock::Paragraph { spans, .. } = &blocks[0] else { panic!("expected paragraph") };
    assert!(spans.iter().any(|s| s.text.as_str() == "local" && s.href.as_deref() == Some("/docs")));
    for label in ["blocked", "notes"] {
        assert!(spans.iter().any(|s| s.text.as_str() == label && s.href.is_none()));
    }
    assert!(blocks.iter().any(|b| matches!(b, MdBlock::Image { src, alt, .. }
        if src.as_str() == "#" && alt.as_str() == "icon")));
}

#[test]
fn preview_destinations_follow_the_same_rules_in_markdown_and_html() {
    let md = concat!(
        "[docs](/docs?q=one&lang=en) [parent](../notes) [space](two words)\n\n",
        "![logo](img/logo.png \"Logo\")\n\n",
        "<p><a href=\"../notes\">other</a></p>\n\n",
        "<img src=\"../logo.png\" alt=\"outside\">",
    );
    let doc = preview("README.md", md.as_bytes());
    let PreviewBody::Markdown { blocks, .. } = &doc.body else {
        panic!("expected rendered markdown");
    };
    let MdBlock::Paragraph { spans, .. } = &blocks[0] else { panic!("expected paragraph") };
    assert_eq!(spans[0].href.as_deref(), Some("/docs?q=one&lang=en"));
    for label in ["parent", "space", "other"] {
        assert!(blocks.iter().any(|block| matches!(block, MdBlock::Paragraph { spans, .. }
            if spans.iter().any(|span| span.text.as_str() == label && span.href.is_none()))));
    }
    for (label, expected) in [("logo", "img/logo.png"), ("outside", "#")] {
        assert!(blocks.iter().any(|block| matches!(block, MdBlock::Image { src, alt, .. }
            if alt.as_str() == label && src.as_str() == expected)));
    }
}

#[test]
fn previews_markdown_with_embedded_html_picture_comments_and_gfm_table() {
    let md = r##"
<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/brand/readme-dark.gif">
    <img alt="blaze" src="docs/brand/readme-light.gif" width="344" height="184">
  </picture>
</p>

<h3 align="center">Rebuild Rust in milliseconds.</h3>

<p align="center">Type <code>blaze</code> wherever you'd type <code>cargo</code>.<br>Blazingly fast Rust, literally.</p>

<!-- benchpick:start -->
| Project | `cargo build` | `blaze build` |
|---|---:|---:|
| ripgrep | 508 ms | **56 ms** |
<!-- benchpick:end -->
"##;
    let doc = preview("README.md", md.as_bytes());
    let PreviewBody::Markdown { blocks, .. } = &doc.body else {
        panic!("expected markdown doc");
    };
    assert!(blocks.iter().any(|b| matches!(
        b,
        MdBlock::Image { src, width: Some(344), height: Some(184), align: crate::TextAlign::Center, .. }
            if src.as_str() == "docs/brand/readme-dark.gif"
    )));
    assert!(blocks.iter().any(|b| matches!(
        b,
        MdBlock::Heading { level: 3, align: crate::TextAlign::Center, .. }
    )));
    assert!(blocks.iter().any(|b| matches!(
        b,
        MdBlock::Table(t) if t.headers.len() == 3 && t.rows.len() == 1 && t.alignments.get(2) == Some(&crate::TextAlign::Right)
    )));
}

#[test]
fn markdown_table_pipes_follow_backslash_parity() {
    let text = r"| a\|b | c |
|---|---|
| x\\| y\|
| **名\\\|字** | `a\|b` |";
    let doc = preview("README.md", text.as_bytes());
    let PreviewBody::Markdown { blocks, .. } = &doc.body else { panic!("expected markdown") };
    let Some(MdBlock::Table(table)) = blocks.first() else { panic!("expected table") };
    assert_eq!(table.headers.len(), 2);
    assert_eq!(table.headers[0][0].text.as_str(), "a|b");
    assert_eq!(table.headers[1][0].text.as_str(), "c");
    assert_eq!(table.rows.len(), 2);
    assert_eq!(table.rows[0].len(), 2);
    assert_eq!(table.rows[0][0][0].text.as_str(), "x\\");
    assert_eq!(table.rows[0][1][0].text.as_str(), "y|");
    assert_eq!(table.rows[1][0][0].style, MdStyle::Bold);
    assert_eq!(table.rows[1][0][0].text.as_str(), r"名\|字");
    assert_eq!(table.rows[1][1][0].style, MdStyle::Code);
    assert_eq!(table.rows[1][1][0].text.as_str(), "a|b");

    // Unmatched or escaped backticks must not swallow subsequent table delimiters,
    // and a lone `|` body row produces one empty cell.
    let edge = "| `a | b |\n|---|---|\n| \\` | ok |\n|";
    let doc = preview("README.md", edge.as_bytes());
    let PreviewBody::Markdown { blocks, .. } = &doc.body else { panic!("expected markdown") };
    let Some(MdBlock::Table(table)) = blocks.first() else { panic!("expected table") };
    assert_eq!(table.headers.len(), 2);
    assert_eq!(table.rows.len(), 2);
    assert_eq!(table.rows[0].len(), 2);
    assert_eq!(table.rows[1].len(), 1);
}

#[test]
fn markdown_requires_one_alignment_per_header_cell() {
    for separator in ["|---|", "|---|---|---|", "|---|::---|"] {
        for header in ["| 名 | B |", r"| 名\|字 | B |"] {
            let mut text = FixedString::<64>::new();
            write!(text, "{header}\n{separator}\n| a | b |").expect("table fixture fits");
            let doc = preview("README.md", text.as_bytes());
            let PreviewBody::Markdown { blocks, .. } = &doc.body else { panic!("expected markdown") };
            assert!(!blocks.iter().any(|block| matches!(block, MdBlock::Table(_))));
        }
    }
}

#[test]
fn previews_standalone_html_document() {
    let html = "<!DOCTYPE html><html><body><h1>Title</h1><p>Hello <b>world</b></p></body></html>";
    let doc = preview("index.html", html.as_bytes());
    let PreviewBody::Markdown { blocks, .. } = &doc.body else {
        panic!("expected rendered HTML document preview");
    };
    assert!(matches!(blocks.first(), Some(MdBlock::Heading { level: 1, .. })));
    assert!(blocks.iter().any(|b| matches!(
        b,
        MdBlock::Paragraph { spans, .. } if spans.iter().any(|s| s.style == MdStyle::Bold && s.text.as_str() == "world")
    )));
}

#[test]
fn previews_rust_code_with_syntax_tokens() {
    let rs = "pub fn hello() -> &'static str {\n    // greet\n    \"world\"\n}\n";
    let doc = preview("main.rs", rs.as_bytes());
    let PreviewBody::Code { lang, lines, .. } = &doc.body else {
        panic!("expected syntax-highlighted code preview");
    };
    assert_eq!(*lang, "Rust");
    assert!(lines[0].spans.iter().any(|s| s.kind == TokenKind::Keyword && s.text.as_str() == "fn"));
    assert!(lines[1].spans.iter().any(|s| s.kind == TokenKind::Comment));
    assert!(lines[2].spans.iter().any(|s| s.kind == TokenKind::String && s.text.as_str() == "\"world\""));
}

#[test]
fn previews_github_alerts_and_task_checkboxes() {
    let md = "> [!WARNING]\n> Watch out for **sharp** edges.\n\n- [x] Shipped Metal GPU\n- [ ] Next milestone\n";
    let doc = preview("NOTES.md", md.as_bytes());
    let PreviewBody::Markdown { blocks, .. } = &doc.body else {
        panic!("expected markdown preview");
    };
    assert!(blocks.iter().any(|b| matches!(
        b,
        MdBlock::Alert { kind: crate::MdAlertKind::Warning, spans }
            if spans.iter().any(|s| s.style == MdStyle::Bold && s.text.as_str() == "sharp")
    )));
    assert!(blocks.iter().any(|b| matches!(
        b,
        MdBlock::Bullet { marker, .. } if marker.as_str() == "☑"
    )));
    assert!(blocks.iter().any(|b| matches!(
        b,
        MdBlock::Bullet { marker, .. } if marker.as_str() == "☐"
    )));
}

#[test]
fn shell_hash_mid_word_is_not_comment() {
    let sh = "nix run github:indexable-inc/blaze#life # actual comment\n";
    let alloc = blaze_own::testing::heap().alloc();
    let result = with alloc = alloc { crate::highlight_code(sh, "Shell", 8) };
    let raw = match result {
        Ok(lines) => lines,
        Err(prefix) => {
            prefix.value.drop_with_alloc_elems(alloc);
            panic!("highlighting failed: {:?}", prefix.why);
        }
    };
    let lines = LinearGuard::new(raw, |lines| lines.drop_with_alloc_elems(alloc));
    assert_eq!(lines.len(), 1);
    assert!(!lines[0].spans.iter().any(|s| s.kind == TokenKind::Comment && s.text.as_str().contains("#life")));
    assert!(lines[0].spans.iter().any(|s| s.kind == TokenKind::Comment && s.text.as_str().contains("# actual comment")));
}

#[test]
fn fence_allocation_failure_keeps_only_complete_blocks() {
    let source = "<!--intro-->```rust\nlet x = 1;\nlet y = 2;\n```\n```go\nfunc main() {}\n```";
    blaze_own::testing::every_failure(&blaze_own::testing::TestHeap, |allocator| {
        let erased = blaze_own::Erased::new(allocator);
        let alloc = erased.handle();
        let result = with alloc = alloc { crate::parse_markdown(source, 8) };
        let (blocks, outcome) = match result {
            Ok(blocks) => (blocks, Ok(())),
            Err(prefix) => (prefix.value, Err(prefix.why)),
        };
        let blocks = LinearGuard::new(blocks, |v| v.drop_with_alloc_elems(alloc));
        if outcome.is_ok() {
            assert_eq!(blocks.len(), 2);
        } else {
            assert!(blocks.len() < 2);
        }
        if let Some(first) = blocks.first() {
            assert!(matches!(first, MdBlock::CodeFence { lines, .. } if lines.len() == 2));
        }
        outcome
    }).expect("all fence allocation failures must release partial output");
}

#[test]
fn table_allocation_failures_release_rows_and_cells() {
    let csv = b"key,value\nname,example\nlocale,en\n";
    blaze_own::testing::every_failure(&blaze_own::testing::TestHeap, |allocator| {
        let erased = blaze_own::Erased::new(allocator);
        let alloc = erased.handle();
        let sniff = blaze_sniff::sniff_file("example.csv", csv);
        let size = u64::try_from(csv.len()).expect("fixture length");
        let result = with alloc = alloc {
            crate::try_build_preview(sniff, csv, size, PreviewLimits::SHIPPED)
        };
        let doc = LinearGuard::new(result?, |doc| doc.drop_with(alloc));
        assert!(matches!(&doc.body, PreviewBody::Table(table) if table.rows.len() == 2));
        Ok::<(), blaze_own::AllocFailure>(())
    }).expect("refused CSV allocation");
}

#[test]
fn unmatched_openers_preserve_text_and_allow_other_inline_styles() {
    let heap = blaze_own::testing::heap().alloc();
    for opener in ["[", "[x](", "<a>", "<a ", "<B>", "<code>"] {
        let mut text = repeated(opener);
        let prefix_len = text.len();
        let result = with alloc = heap {
            text.try_push_str("<strong>λ</strong>").expect("fixture allocation");
            crate::markdown::parse_inline(text.as_str())
        };
        let raw = result.expect("inline text allocation");
        let spans = LinearGuard::new(raw, |spans| spans.drop_with_alloc_elems(heap));
        assert_eq!(spans.len(), 2);
        assert_eq!(spans[0].text.as_str(), &text.as_str()[..prefix_len]);
        assert_eq!(spans[0].style, MdStyle::Plain);
        assert_eq!(spans[1].text.as_str(), "λ");
        assert_eq!(spans[1].style, MdStyle::Bold);
    }
}

#[test]
fn manifest_previews_share_layout_and_keep_toml_value_types() {
    let toml = r#"
[package]
name = "app"
released = 2026-10-01
tags = ["a", "b"]
revision = -2
ratio = 1.5
publish = false
[dependencies]
local = { path = "../lib" }
pinned = { version = "2" }
shared = { workspace = true }
"#;
    let json = r#"{
        "package": {"name":"app","released":"2026-10-01","tags":["a","b"],
                    "revision":-2,"ratio":1.5,"publish":false},
        "dependencies": {"local":{"path":"../lib"},"pinned":{"version":"2"},"shared":{"workspace":true}}
    }"#;
    for (name, text) in [("Cargo.toml", toml), ("package.json", json)] {
        let doc = preview(name, text.as_bytes());
        let PreviewBody::KeyValues(kv) = &doc.body else { panic!("expected manifest") };
        assert!(kv.pairs.iter().map(|(_, value)| value.as_str()).eq([
            "app", "2026-10-01", "[2 items]", "-2", "1.5", "false",
        ]));
        let table = kv.table.as_ref().expect("dependencies");
        assert_eq!(table.total_rows, 3);
        assert!(table.rows.iter().map(|row| row[1].as_str()).eq(["path: ../lib", "2", "workspace"]));
    }
}

#[test]
fn toml_dependency_cells_bound_retained_capacity() {
    let heap = blaze_own::testing::heap().alloc();
    let long = repeated("λ");
    let mut text = LinearGuard::new(String::new(), |s| s.drop_with(heap));
    with alloc = heap {
        for part in [
            "[dependencies]\na = { path = \"", long.as_str(),
            "\" }\nb = { version = \"", long.as_str(), "\" }",
        ] {
            text.try_push_str(part).expect("manifest fixture allocation");
        }
    };
    let size = u64::try_from(text.len()).expect("fixture length");
    for (width, path, version) in [(0, "", ""), (3, "pa…", "λλ…"), (8, "path: λ…", "λλλλλλλ…")] {
        let limits = PreviewLimits { max_cell_chars: width, ..PreviewLimits::SHIPPED };
        let raw = with alloc = heap {
            build_preview("Cargo.toml", text.as_bytes(), size, limits)
        };
        let doc = LinearGuard::new(raw, |doc| doc.drop_with(heap));
        let PreviewBody::KeyValues(kv) = &doc.body else { panic!("expected manifest") };
        let rows = &kv.table.as_ref().expect("dependencies").rows;
        for (cell, expected) in [(&rows[0][1], path), (&rows[1][1], version)] {
            assert_eq!(cell.as_str(), expected);
            assert!(cell.capacity() < long.len());
        }
    }
}

#[test]
fn release_nested_previews_and_rejected_tables() {
    let counting = blaze_own::testing::Counting::new(blaze_own::testing::heap().alloc());
    let erased = blaze_own::Erased::new(&counting);
    let heap = erased.handle();
    for (name, text) in [
        ("README.md", "text\n| A | B |\n|---|---|\n| [x](y) | **z** |\n\n| bad |\n|---|X|"),
        ("README.md", "| a\\|b | c |\n|---|---|\n| x\\\\| y\\|"),
        ("README.md", "<a href=\"url\">A &amp; B</a>\n\n```rust\nfn main() {}\n```"),
        ("index.html", "<table><tr><th>A</th></tr><tr><td>body</td></tr></table>"),
        ("data.csv", "one,two\n1,2"),
        ("data.jsonl", "{\"a\":1}\n{\"b\":2}"),
        ("data.json", "[{\"key\":\"long unicode value λ\"}]"),
        ("Cargo.toml", "[package]\nname = \"app\"\n[dependencies]\nlib = \"1\""),
        ("uv.lock", "[[package]]\nname = \"test\""),
        ("image.png", "\0\0\0"),
    ] {
        for limits in [
            PreviewLimits::SHIPPED,
            PreviewLimits { max_cols: 1, max_rows: 0, ..PreviewLimits::SHIPPED },
            PreviewLimits { max_cols: 0, max_cell_chars: 2, ..PreviewLimits::SHIPPED },
            PreviewLimits { max_cell_chars: 3, max_lines: 1, ..PreviewLimits::SHIPPED },
        ] {
            let size = u64::try_from(text.len()).expect("fixture length");
            let doc = with alloc = heap { build_preview(name, text.as_bytes(), size, limits) };
            doc.drop_with(heap);
            counting.assert_empty();
        }
    }
}

#[test]
fn sim_preview_never_panics_on_arbitrary_inputs() {
    use blaze_sim::{Config, check};

    check(Config::cases(120), |tape| {
        let mut buf = [0_u8; 96];
        let n = tape.int_in(0..=buf.len(), "len");
        for byte in &mut buf[..n] {
            *byte = tape.int_in(0..=u8::MAX, "b");
        }
        let names = ["uv.lock", "Cargo.toml", "README.md", "main.rs", "data.csv", "a.json", "bin"];
        let name = tape.pick(&names, "name").expect("nonempty fixture names");
        drop(preview(name, &buf[..n]));
    });
}

#[test]
fn table_previews_preserve_record_boundaries_and_integers() {
    let csv = preview("rows.csv", b"name,note\r\n\"a,b\",\"one\n\"\"two\"\"\"\r\n");
    let PreviewBody::Table(table) = &csv.body else { panic!("expected CSV table") };
    assert_eq!(table.total_rows, 1);
    assert_eq!(table.rows[0][0].as_str(), "a,b");
    assert_eq!(table.rows[0][1].as_str(), "one\n\"two\"");

    let json = preview("rows.json", br#"[{"id":18446744073709551615}]"#);
    let PreviewBody::Table(table) = &json.body else { panic!("expected JSON table") };
    assert_eq!(table.rows[0][0].as_str(), "18446744073709551615");

    for (name, input) in [
        ("rows.json", "[{\"id\":1},false]"),
        ("rows.jsonl", "{\"id\":1}\ninvalid\n{\"id\":2}"),
        ("rows.csv", "a,b\n1,\"unfinished"),
    ] {
        let doc = preview(name, input.as_bytes());
        assert!(matches!(&doc.body, PreviewBody::Code { .. }));
    }
}
