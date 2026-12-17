//! Synthesize the manifest and source of a standalone script in the caller's allocator.
//! Removing a shebang or frontmatter must preserve the original line numbers.

use blaze_own::{Alloc, String};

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

/// Detect whether `body` is a Blaze-edition (`bstd`) script or a standard Rust 2024 script.
/// Native `.bl` scripts always default to `blaze-2026.11`.
fn detect_edition(is_bl: bool, body: &str) -> &'static str {
    if is_bl {
        return edition::BlazeEdition::LATEST.manifest();
    }
    let uses_bstd_main = body.contains("fn main(cx:")
        || body.contains("fn main(cx :")
        || body.contains("fn main(_cx:")
        || body.contains("fn main(_cx :")
        || body.contains("bstd::");
    if uses_bstd_main { edition::BlazeEdition::Blaze2026_11.manifest() } else { "2024" }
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

    let fm_trim = frontmatter.as_str().trim();
    let has_package = fm_trim.contains("[package]");
    let has_edition = fm_trim
        .lines()
        .any(|l| l.trim_start().starts_with("edition") && l.contains('='));

    let mut manifest = String::with_capacity_in(fm_trim.len() + 128, alloc);
    if has_package {
        manifest.push_str(fm_trim);
        manifest.push('\n');
    } else {
        let edition = detect_edition(is_bl, source.as_str());
        manifest.push_str("[package]\n");
        manifest.push_str("name = \"");
        manifest.push_str(package_name.as_str());
        manifest.push_str("\"\n");
        manifest.push_str("version = \"0.1.0\"\n");
        if !has_edition {
            manifest.push_str("edition = \"");
            manifest.push_str(edition);
            manifest.push_str("\"\n");
        }
        if !fm_trim.is_empty() {
            manifest.push('\n');
            manifest.push_str(fm_trim);
            manifest.push('\n');
        }
    }

    Synthesized { extension: if is_bl { "bl" } else { "rs" }, package_name, manifest, source }
}

#[cfg(test)]
mod tests {
    use super::{file_stem, is_script_arg, synthesize};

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
