//! Synthesize the manifest and source of a standalone script in the caller's allocator.
//! Removing a shebang or frontmatter must preserve the original line numbers.

use crate::source_scan::{MainScan, significant_tokens, unraw};
use blaze_own::{Alloc, String};
use bstd::toml::{Document, Edit, Limits, Origin};

/// Returns `true` when `raw` names a single Blaze or Rust source file (`*.bl` or `*.rs`).
pub fn is_script_arg(raw: &str) -> bool {
    edition::is_source_path(raw) && raw.len() > 3
}

/// Parsed single-file script: synthesized `Cargo.toml` text and line-preserving `src/main.rs` text.
#[derive(Debug, PartialEq, Eq)]
pub struct Synthesized<'f> {
    pub extension: &'static str,
    pub package_name: String<Alloc<'f>>,
    pub manifest: String<Alloc<'f>>,
    pub source: String<Alloc<'f>>,
}

/// Extract the file stem of a slash-separated script path.
fn file_stem(raw: &str) -> &str {
    let base = match raw.rsplit_once('/') {
        Some((_, tail)) => tail,
        None => raw,
    };
    edition::strip_source_ext(base).map_or(base, |(stem, _)| stem)
}

/// Sanitize a file stem into a valid Cargo package name (`[a-z0-9_-]`, starting with ASCII letter).
fn sanitize_package_name<'f>(stem: &str, alloc: Alloc<'f>) -> String<Alloc<'f>> {
    let mut raw = String::with_capacity_in(stem.len().max(6), alloc);
    for ch in stem.chars() {
        if ch.is_ascii_alphanumeric() || ch == '-' || ch == '_' {
            raw.push(ch.to_ascii_lowercase());
        } else {
            raw.push('-');
        }
    }
    let trimmed = raw.as_str().trim_matches(|c| c == '-' || c == '_');
    let mut out = String::with_capacity_in(trimmed.len() + 7, alloc);
    if !trimmed.as_bytes().first().is_some_and(u8::is_ascii_alphabetic) {
        out.push_str("script-");
        if trimmed.is_empty() {
            out.push_str("main");
        } else {
            out.push_str(trimmed);
        }
    } else {
        out.push_str(trimmed);
    }
    out
}

/// Mirror the parser's `using_brace` lookahead just after the opening brace.
fn using_brace(tail: &str) -> bool {
    use blaze_lex::TokenKind;

    let mut tokens = significant_tokens(tail).peekable();
    if tokens.next_if(|next| next.3 == "}").is_some() {
        // An empty list is unambiguous only when a separate body follows.
        return tokens.next().is_some_and(|next| next.3 == "{");
    }
    let _ = tokens.next_if(|next| next.3 == "mut");
    tokens.next().is_some_and(|name| matches!(name.0, TokenKind::Ident | TokenKind::RawIdent))
        && tokens.next().is_some_and(|(_, start, _, word)| {
            word == ":" && !tail.get(start..).is_some_and(|rest| rest.starts_with("::"))
        })
}

/// Detect whether `body` is a Blaze-edition (`bstd`) script or a standard Rust 2024 script.
/// Native `.bl` scripts always default to `blaze-2026.11`.
fn detect_edition(is_bl: bool, body: &str) -> &'static str {
    use blaze_lex::TokenKind;

    if is_bl {
        return edition::BlazeEdition::LATEST.manifest();
    }
    let blaze = edition::BlazeEdition::Blaze2026_11.manifest();
    let mut tokens = significant_tokens(body).peekable();
    let mut main = MainScan::default();
    let mut in_signature = false;
    let mut disabled = false;
    let mut previous = ("", "");
    while let Some((_, _, _, word)) = tokens.next() {
        if word == "#" {
            let outer = tokens.next_if(|next| next.3 == "!").is_none();
            if let Some((_, _, start, _)) = tokens.next_if(|next| next.3 == "[") {
                let cfg = outer && main.at_root() && tokens.peek().is_some_and(|next| next.3 == "cfg");
                // Balance nested token trees independently of the surrounding code.
                let mut attribute = MainScan::default();
                let _ = attribute.push("[");
                for (_, end, _, token) in tokens.by_ref() {
                    let _ = attribute.push(token);
                    if attribute.at_root() {
                        if cfg && body.get(start..end).is_some_and(|attr| {
                            let words = || significant_tokens(attr).map(|token| token.3);
                            words().eq(["cfg", "(", "any", "(", ")", ")"])
                                || words().eq(["cfg", "(", "false", ")"])
                        }) {
                            disabled = true;
                        }
                        break;
                    }
                }
                continue;
            }
        }
        // Visibility and qualifiers still belong to the attributed item.
        if disabled && matches!(word, "pub" | "async" | "const" | "unsafe" | "extern") {
            if word == "pub" && tokens.next_if(|next| next.3 == "(").is_some() {
                let _ = main.push("(");
                for (_, _, _, token) in tokens.by_ref() {
                    let _ = main.push(token);
                    if main.at_root() {
                        break;
                    }
                }
            } else if word == "extern" {
                let _ = tokens.next_if(|next| matches!(next.0, TokenKind::Literal { .. }));
            }
            continue;
        }
        if core::mem::take(&mut disabled) && word == "fn"
            && tokens.peek().is_some_and(|next| unraw(next.3) == "main")
        {
            // MainScan balances token trees. Only count signature angles outside
            // them so comparisons in const arguments cannot change the depth.
            let mut angles = 0usize;
            let mut prev = "";
            for (_, _, _, token) in tokens.by_ref() {
                if main.at_root() {
                    if token == "<" {
                        angles += 1;
                    } else if token == ">" && prev != "-" {
                        angles = angles.saturating_sub(1);
                    }
                }
                prev = token;
                let _ = main.push(token);
                if angles == 0 && main.at_root() && matches!(token, "}" | ";") {
                    break;
                }
            }
            continue;
        }
        // Trivia can precede the path separator, but the two colons must be joint.
        if unraw(word) == "bstd" && tokens.peek().is_some_and(|&(_, start, _, next)| {
            next == ":" && body.get(start..).is_some_and(|tail| tail.starts_with("::"))
        }) {
            return blaze;
        }
        if in_signature && main.at_root() {
            // A type or trait bound can itself be named `using`. The lexer splits `->`.
            if word == "using" && !previous.1.starts_with('\'')
                && !matches!(previous, ("-", ">") | (_, ":" | "+" | "&" | "<" | "," | "=" | "*" | "?"
                    | "impl" | "dyn" | "mut" | "const" | "as" | "where"))
                && tokens.peek().is_some_and(|next| {
                    matches!(next.0, TokenKind::Ident | TokenKind::RawIdent | TokenKind::OpenParen)
                        || (next.3 == "{" && body.get(next.2..).is_some_and(using_brace))
                })
            {
                return blaze;
            }
            if matches!(word, "{" | ";") {
                in_signature = false;
            }
        }
        previous = (previous.1, word);
        if main.push(word) && word == "(" {
            // Rust entry points take no arguments. Blaze accepts named grants.
            if tokens.peek().is_some_and(|next| next.3 != ")") {
                return blaze;
            }
            in_signature = true;
        }
    }
    "2024"
}

/// Resolve keys in the parsed document so quoted keys, comments, nested tables and
/// multiline values cannot change which section receives the edition.
fn script_manifest<'f>(
    fm: &str,
    name: &str,
    edition: impl Fn() -> &'static str,
    alloc: Alloc<'f>,
) -> String<Alloc<'f>> {
    let new_package = || {
        // Append after any root keys so they cannot become package fields.
        let mut manifest = String::with_capacity_in(fm.len() + name.len() + 96, alloc);
        if !fm.is_empty() {
            manifest.push_str(fm);
            manifest.push('\n');
        }
        manifest.push_str("[package]\nname = \"");
        manifest.push_str(name);
        manifest.push_str("\"\nversion = \"0.1.0\"\nedition = \"");
        manifest.push_str(edition());
        manifest.push_str("\"\n");
        manifest
    };
    if fm.is_empty() {
        return new_package();
    }
    let parsed = Document::with_parsed(fm, Limits::CARGO, alloc, |doc| {
        let Some(table) = doc.root().get("package") else { return Ok(new_package()) };
        if table.get("edition").is_some() {
            return Ok(String::from_str_in(fm, alloc));
        }
        match table.origin() {
            Origin::Header if !table.is_table() => Ok(String::from_str_in(fm, alloc)),
            Origin::Header | Origin::Inline => {
                let mut edit = Edit::new_in(doc, alloc);
                let value = bstd::data::Value::Text(String::from_str_in(edition(), alloc));
                edit.set(table, "edition", &value)?;
                edit.finish()
            }
            Origin::Dotted => Ok(blaze_own::text::format(
                alloc, format_args!("package.edition = \"{}\"\n{fm}", edition()),
            )),
            Origin::Implicit => Ok(new_package()),
            Origin::Value => Ok(String::from_str_in(fm, alloc)),
        }
    });
    match parsed {
        Ok(Ok(manifest)) => manifest,
        // Preserve invalid input for the caller's manifest diagnostics.
        Err(_) => String::from_str_in(fm, alloc),
        Ok(Err(error)) => blaze_own::text::format(alloc, format_args!("# {error}\n{fm}")),
    }
}

/// Parse a single-file `.bl` or `.rs` script into its `Cargo.toml` and line-preserving source.
pub fn synthesize<'f>(path: &str, raw_text: &str, alloc: Alloc<'f>) -> Synthesized<'f> {
    let package_name = sanitize_package_name(file_stem(path), alloc);
    let is_bl = edition::is_bl_file(path);

    // Scan only the prefix. A missing closing fence leaves the candidate block in the source.
    let lines = raw_text.split('\n').map(|line| line.strip_suffix('\r').unwrap_or(line));
    let mut prefix = lines.clone().enumerate();
    let has_shebang = raw_text.starts_with("#!") && !raw_text.starts_with("#![");
    if has_shebang {
        let _ = prefix.next();
    }
    let block = prefix.find(|(_, line)| !line.trim().is_empty()).and_then(|(start, first)| {
        let fence = first.trim();
        if fence.len() < 3 || !fence.bytes().all(|b| b == b'-') {
            return None;
        }
        prefix.find(|(_, line)| line.trim() == fence).map(|(end, _)| start..=end)
    });
    let mut frontmatter = String::new_in(alloc);
    let mut source = String::with_capacity_in(raw_text.len(), alloc);
    for (i, line) in lines.enumerate() {
        if i > 0 {
            source.push('\n');
        }
        if let Some(range) = block.as_ref().filter(|range| range.contains(&i)) {
            if i != *range.start() && i != *range.end() {
                frontmatter.push_str(line);
                frontmatter.push('\n');
            }
        } else if i != 0 || !has_shebang {
            source.push_str(line);
        }
    }

    let manifest = script_manifest(
        frontmatter.as_str(), package_name.as_str(), || detect_edition(is_bl, source.as_str()), alloc,
    );

    Synthesized { extension: if is_bl { "bl" } else { "rs" }, package_name, manifest, source }
}

#[cfg(test)]
mod tests {
    use super::{Document, Limits, detect_edition, file_stem, is_script_arg, synthesize};

    #[test]
    fn only_package_edition_controls_the_manifest() -> Result<(), bstd::toml::Error> {
        let alloc = blaze_own::testing::heap().alloc();
        for (path, script, name, expected) in [
            ("app.rs", "---\n# [package]\n# edition = '2018'\n[dependencies]\nedition-helper = '1'\n---\nfn main() {}", "app", "2024"),
            ("app.bl", "---\n[dependencies]\nedition = '1'\n---\nfn main() {}", "app", "blaze-2026.11"),
            ("app.rs", "---\n[ package ] # header\nname = 'mine'\n# edition = '2018'\n[dependencies]\nedition = '1'\n---\nfn main() {}", "mine", "2024"),
            ("app.bl", "---\n[package]\nname = 'mine'\nedition-helper = '1'\n[package.metadata]\nedition = '2018'\n---", "mine", "blaze-2026.11"),
            ("app.rs", "---\n[package]\nname = 'mine'\n[[bin]]\nname = 'app'\n---\nuse bstd::io;", "mine", "blaze-2026.11"),
            ("app.bl", "---\n['package']\nname = 'mine'\n\"edition\" = '2021' # explicit\n---", "mine", "2021"),
            ("app.rs", "---\n[package]\nname = 'mine'\ndescription = '''# text\n[dependencies]\nedition = '2018'\n'''\n---", "mine", "2024"),
            ("app.rs", "---\n[dependencies]\nhelper = { git = 'https://example.org/# [package]' }\n---", "app", "2024"),
            ("app.rs", "---\npackage.name = 'mine'\n---", "mine", "2024"),
            ("app.rs", "---\npackage = { name = 'mine' }\n---", "mine", "2024"),
            ("app.rs", "---\n[package.metadata]\nedition = '2018'\n---", "app", "2024"),
            ("app.rs", "---\nedition = '2018'\n---", "app", "2024"),
        ] {
            let generated = synthesize(path, script, alloc);
            Document::with_parsed(generated.manifest.as_str(), Limits::CARGO, alloc, |doc| {
                let package = doc.root().get("package");
                assert_eq!(package.and_then(|p| p.get("name")?.as_str()), Some(name), "{script}");
                assert_eq!(package.and_then(|p| p.get("edition")?.as_str()), Some(expected), "{script}");
            })?;
        }
        Ok(())
    }

    #[test]
    fn explicit_editions_and_invalid_toml_reach_the_manifest_reader_unchanged() {
        let alloc = blaze_own::testing::heap().alloc();
        for fm in [
            "[package]\nname = 'app'\nedition = '2021' # pinned\n",
            "[package]\nname = 'app'\nedition.workspace = true\n",
            "[package\nname = 'app'\n",
        ] {
            let script = blaze_own::text::format(alloc, format_args!("---\n{fm}---\nfn main() {{}}"));
            assert_eq!(synthesize("app.bl", script.as_str(), alloc).manifest.as_str(), fm);
        }
    }

    #[test]
    fn braced_capabilities_require_a_single_colon_after_the_name() {
        assert!(super::using_brace("mut out /* gap */ : Out }"));
        assert!(!super::using_brace("out::write() }"));
    }

    #[test]
    fn disabled_main_keeps_its_attributes_through_qualifiers() {
        for body in [
            "#[cfg(any())] pub fn main(x: i32) {} fn main() {}",
            "#[cfg(any())] #[inline] pub(crate) async fn main(x: i32) {} fn main() {}",
            r#"#[cfg(false)] pub(in crate) const unsafe extern "C" fn main(x: i32) {} fn main() {}"#,
        ] {
            assert_eq!(detect_edition(false, body), "2024", "{body}");
        }
    }

    #[test]
    fn edition_signals_must_be_code() {
        for body in [
            r#"fn main() { let message = "bstd::"; }"#,
            r##"fn main() { let _ = (r#"bstd::"#, b"bstd::", br"fn main(cx:", ':', b':'); }"##,
            "// use bstd::io;\n/* fn main(cx: &Cx) {} /* bstd:: */ */ fn main() {}",
            "mod inner { fn main(cx: i32) {} } fn main() { let using = 1; }",
            "fn main() { let bstd: u8 = 0; my_bstd::f(); }",
            "fn main(/* no parameters */) {}",
            "fn main() -> using { todo!() }",
            "fn main() -> using where u8: Copy {}",
            "fn main() -> module::using {}",
            "#[cfg_attr(any(), bstd::marker)] fn main() {}",
            "#![cfg_attr(any(), nested([a], bstd::marker))] fn main() {}",
        ] {
            assert_eq!(detect_edition(false, body), "2024", "{body}");
        }
        for body in [
            "use bstd::io;",
            "fn main() { bstd::io::read(); }",
            "use r#bstd /* gap */ ::io;",
            "fn /* gap */ r#main ( _cx : &Cx ) {}",
            "fn main(out: Out) {}",
            "fn main() using (alloc, out) {}",
            "fn main() using { out: Out, cx: Cx } {}",
            "fn main() using { mut out: Out } {}",
            "fn main() using {} {}",
            "fn main() -> using where u8: Copy using { out: Out } {}",
            "#[cfg_attr(any(), nested([a]))] fn main() { bstd::io::read(); }",
            "fn main() -> Result<(), E> using alloc {}",
        ] {
            assert_eq!(detect_edition(false, body), "blaze-2026.11", "{body}");
        }
    }

    #[test]
    fn shebang_and_frontmatter_preserve_line_numbers() {
        let alloc = blaze_own::testing::heap().alloc();
        let script = "#!/usr/bin/env -S blaze run\n---\nedition = \"blaze-2026.11\"\n---\nfn main(cx: &Cx, out: Out) -> Result<(), Error> {\n    out.line(cx, \"hi\")?;\n    Ok(())\n}\n";
        let s = synthesize("hello_script.rs", script, alloc);
        assert_eq!(s.package_name.as_str(), "hello_script");
        assert!(s.manifest.as_str().contains("edition = \"blaze-2026.11\""));
        let orig_line = script.lines().position(|l| l.starts_with("fn main"));
        let gen_line = s.source.as_str().lines().position(|l| l.starts_with("fn main"));
        assert!(orig_line.is_some());
        assert_eq!(orig_line, gen_line, "line numbers must match 1-to-1");
    }

    #[test]
    fn unclosed_frontmatter_stays_in_the_source() {
        let script = "#!/bin/blaze\r\n\r\n---\r\nfn main() {}\r\n";
        let s = synthesize("bin/9-TEST.bl", script, blaze_own::testing::heap().alloc());
        assert_eq!(s.package_name.as_str(), "script-9-test");
        assert_eq!(s.source.as_str(), "\n\n---\nfn main() {}\n");
        assert_eq!(s.extension, "bl");
    }

    #[test]
    fn auto_detects_blaze_vs_rust_edition() {
        let alloc = blaze_own::testing::heap().alloc();
        let bstd_script = "fn main(cx: &Cx, out: Out) -> Result<(), Error> { out.line(cx, \"ok\")?; Ok(()) }\n";
        assert!(synthesize("a.rs", bstd_script, alloc).manifest.as_str().contains("edition = \"blaze-2026.11\""));

        let rust_script = "fn main() { println!(\"ok\"); }\n";
        assert!(synthesize("b.rs", rust_script, alloc).manifest.as_str().contains("edition = \"2024\""));
        assert!(synthesize("c.bl", rust_script, alloc).manifest.as_str().contains("edition = \"blaze-2026.11\""));
        assert!(is_script_arg("hello.bl"));
        assert!(is_script_arg("hello.rs"));
        assert_eq!(file_stem("dir/hello.bl"), "hello");
    }
}
