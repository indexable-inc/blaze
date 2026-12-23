//! blaze's rules (`packages/astlog/rules/<name>.astlog`) against their fixtures in
//! `rules/tests/<name>/`: `bad.fixture` reports exactly the findings `bad.expected` lists
//! (`line:column rule`, in scan order), fixing it gives `good.fixture` (unchanged when the rules
//! have no rewrites), and every `good*.fixture` reports nothing and needs no fix.

#![forbid(unsafe_code)]

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use astlog_core::Analysis;

type TestResult = Result<(), Box<dyn std::error::Error>>;

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new() -> std::io::Result<Self> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let builder = std::fs::DirBuilder::new();
        #[cfg(unix)]
        let builder = {
            use std::os::unix::fs::DirBuilderExt;
            let mut builder = builder;
            builder.mode(0o700);
            builder
        };
        let base = std::env::temp_dir().canonicalize()?;
        for _ in 0..64 {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let path = base.join(format!("astlog-core-rules-{}-{id}", std::process::id()));
            match builder.create(&path) {
                Ok(()) => return Ok(Self { path }),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
                Err(e) => return Err(e),
            }
        }
        Err(std::io::ErrorKind::AlreadyExists.into())
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        if let Err(error) = std::fs::remove_dir_all(&self.path) {
            // The directory may already be gone. Never panic twice during unwinding.
            assert!(
                error.kind() == std::io::ErrorKind::NotFound || std::thread::panicking(),
                "failed to remove {}: {error}",
                self.path.display()
            );
        }
    }
}

/// Every rules file with a test below.
const TESTED: &[&str] = &[
    "package-dropin-batteries",
    "expand-hand-extent",
    "rust-locks",
    "std-to-core",
];

fn rules_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../rules")
}

/// `fixture` analyzed by `rules` as the Rust file `place` (a relative path: what a rule's
/// `file-path` sees). The temporary directory holds the file the analysis read, so it lives as
/// long as the analysis.
fn analyze(
    rules: &str,
    fixture: &Path,
    place: &Path,
) -> Result<(TempDir, Analysis), Box<dyn std::error::Error>> {
    if place.file_name().is_none()
        || !place.components().all(|part| matches!(part, std::path::Component::Normal(_)))
    {
        return Err(format!("invalid relative fixture path: {}", place.display()).into());
    }
    let dir = TempDir::new()?;
    let source = dir.path().join(place);
    if let Some(parent) = source.parent() {
        std::fs::create_dir_all(parent)?;
    }
    std::fs::copy(fixture, &source)?;
    let analysis = astlog_core::analyze(rules, &[source])?;
    Ok((dir, analysis))
}

fn findings(analysis: &Analysis) -> Result<Vec<String>, Box<dyn std::error::Error>> {
    let found = analysis.findings()?;
    Ok(found.iter().map(|f| format!("{}:{} {}", f.line, f.column, f.rule)).collect())
}

fn check(name: &str) -> TestResult {
    let rules = std::fs::read_to_string(rules_dir().join(format!("{name}.astlog")))?;
    let fixtures = rules_dir().join("tests").join(name);
    let bad = fixtures.join("bad.fixture");
    // Where the fixtures are placed: `fixture.rs`, or the path a `path` file names (a rule
    // scoped by `file-path` to one tree).
    let named = fixtures.join("path");
    let place = match std::fs::read_to_string(&named) {
        Ok(path) => PathBuf::from(path.trim()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => PathBuf::from("fixture.rs"),
        Err(e) => return Err(e.into()),
    };

    let (_dir, analysis) = analyze(&rules, &bad, &place)?;
    let expected = std::fs::read_to_string(fixtures.join("bad.expected"))?;
    assert_eq!(
        findings(&analysis)?,
        expected.lines().collect::<Vec<_>>(),
        "{name}: bad.fixture's findings"
    );

    let good = std::fs::read_to_string(fixtures.join("good.fixture"))?;
    let fixed = analysis.rewritten();
    if analysis.program.rewrites.is_empty() {
        assert!(fixed.is_empty(), "{name} has no rewrites, yet fixing bad.fixture changed it");
    } else {
        let [fixed] = fixed.as_slice() else {
            panic!("{name}: fixing bad.fixture rewrote {} files, not 1", fixed.len());
        };
        assert_eq!(fixed.content, good, "{name}: bad.fixture fixed is not good.fixture");
    }

    let mut goods = 0;
    for entry in std::fs::read_dir(&fixtures)? {
        let path = entry?.path();
        let Some(file) = path.file_name().and_then(|f| f.to_str()) else { continue };
        if !(file.starts_with("good") && file.ends_with(".fixture")) {
            continue;
        }
        let (_dir, analysis) = analyze(&rules, &path, &place)?;
        assert_eq!(findings(&analysis)?, Vec::<String>::new(), "{name}: {file}'s findings");
        assert!(analysis.edits.is_empty(), "{name}: {file} needs a fix: {}", analysis.diff());
        goods += 1;
    }
    assert!(goods >= 1, "{name}: no good fixture");
    Ok(())
}

#[test]
fn expand_hand_extent() -> TestResult {
    check("expand-hand-extent")
}

#[test]
fn rust_locks() -> TestResult {
    check("rust-locks")
}

#[test]
fn std_to_core() -> TestResult {
    check("std-to-core")
}

#[test]
fn package_dropin_batteries() -> TestResult {
    check("package-dropin-batteries")
}

fn analyze_inline(
    rules_name: &str,
    source: &str,
) -> Result<(TempDir, Analysis), Box<dyn std::error::Error>> {
    let rules = std::fs::read_to_string(rules_dir().join(format!("{rules_name}.astlog")))?;
    let dir = TempDir::new()?;
    let file = dir.path().join("sample.rs");
    std::fs::write(&file, source)?;
    let analysis = astlog_core::analyze(&rules, &[file])?;
    Ok((dir, analysis))
}

#[test]
fn std_to_core_covers_all_pure_core_modules_and_leaves_std_modules_untouched() -> TestResult {
    let input = "\
use std::any::Any;
use std::array::from_fn;
use std::ascii::escape_default;
use std::cell::{Cell, RefCell};
use std::char::from_u32;
use std::clone::Clone;
use std::cmp::{min, max};
use std::convert::Infallible;
use std::default::Default;
use std::fmt::{self, Display};
use std::future::Future;
use std::hash::{Hash, Hasher};
use std::hint::black_box;
use std::iter::once;
use std::marker::PhantomData;
use std::mem::swap;
use std::num::NonZeroU32;
use std::ops::Range;
use std::option::Option;
use std::pin::Pin;
use std::ptr::null_mut;
use std::result::Result;
use std::slice::from_ref;
use std::str::from_utf8;
use std::task::{Context, Poll};
use std::fs::read;
use std::io::Write;
use std::net::TcpStream;
use std::sync::Arc;
use std::collections::HashMap;
use std::vec::Vec;
use std::string::String;
use std::env::var;
use std::path::Path;
use std::process::Command;
use std::thread::spawn;
use std::time::Instant;
use std::hash::{Hash as H, RandomState};
use std::fmt::{Display as D, format};
use std::task::Wake;

fn f() -> std::io::Result<()> {
    let _ = std::ptr::null_mut::<u8>();
    let x: std::option::Option<u32> = std::option::Option::None;
    let _ = x;
    Ok(())
}
";
    let expected = "\
use core::any::Any;
use core::array::from_fn;
use core::ascii::escape_default;
use core::cell::{Cell, RefCell};
use core::char::from_u32;
use core::clone::Clone;
use core::cmp::{min, max};
use core::convert::Infallible;
use core::default::Default;
use core::fmt::{self, Display};
use core::future::Future;
use core::hash::{Hash, Hasher};
use core::hint::black_box;
use core::iter::once;
use core::marker::PhantomData;
use core::mem::swap;
use core::num::NonZeroU32;
use core::ops::Range;
use core::option::Option;
use core::pin::Pin;
use core::ptr::null_mut;
use core::result::Result;
use core::slice::from_ref;
use core::str::from_utf8;
use core::task::{Context, Poll};
use std::fs::read;
use std::io::Write;
use std::net::TcpStream;
use std::sync::Arc;
use std::collections::HashMap;
use std::vec::Vec;
use std::string::String;
use std::env::var;
use std::path::Path;
use std::process::Command;
use std::thread::spawn;
use std::time::Instant;
use std::hash::{Hash as H, RandomState};
use std::fmt::{Display as D, format};
use std::task::Wake;

fn f() -> std::io::Result<()> {
    let _ = core::ptr::null_mut::<u8>();
    let x: core::option::Option<u32> = core::option::Option::None;
    let _ = x;
    Ok(())
}
";
    let (_dir, analysis) = analyze_inline("std-to-core", input)?;
    let found = analysis.findings()?;
    // 25 pure core `use` lines + 3 qualified sites in `f()` = 28 findings, all warnings.
    assert_eq!(found.len(), 28, "unexpected findings: {found:?}");
    assert!(found.iter().all(|f| f.rule == "std-to-core" && f.severity == astlog_core::Severity::Warning));
    let [rewritten]: [astlog_core::FileRewrite; 1] = analysis
        .rewritten()
        .try_into()
        .map_err(|files: Vec<_>| format!("expected one rewritten file, got {}", files.len()))?;
    assert_eq!(rewritten.content, expected);
    Ok(())
}

#[test]
fn package_dropin_batteries_rewrites_exact_dropins_and_guides_partial_and_lint_only() -> TestResult {
    // 1. Exact drop-ins including `Memchr` type position, `memchr_iter`, `memchr3`, `memrchr2`,
    //    `use ... as ...` aliases, `memmem::Finder`, `unicode_ident::UNICODE_VERSION`.
    let dropin_input = "\
use memchr::{memchr as find_b, memchr3, memrchr2, memchr_iter};
use memchr::memmem::{find_iter, FindIter};
use unicode_ident::UNICODE_VERSION;

fn scan<'a>(hay: &'a [u8]) -> (memchr::Memchr<'a>, memchr::memmem::Finder<'static>) {
    let _ = (find_b, memchr3, memrchr2, find_iter, UNICODE_VERSION);
    let _: Option<FindIter<'_, '_>> = None;
    (memchr_iter(b'x', hay), memchr::memmem::Finder::new(b\"abc\"))
}
";
    let dropin_expected = "\
use blaze_memchr::{memchr as find_b, memchr3, memrchr2, memchr_iter};
use blaze_memchr::memmem::{find_iter, FindIter};
use blaze_unicode::UNICODE_VERSION;

fn scan<'a>(hay: &'a [u8]) -> (blaze_memchr::Memchr<'a>, blaze_memchr::memmem::Finder<'static>) {
    let _ = (find_b, memchr3, memrchr2, find_iter, UNICODE_VERSION);
    let _: Option<FindIter<'_, '_>> = None;
    (memchr_iter(b'x', hay), blaze_memchr::memmem::Finder::new(b\"abc\"))
}
";
    let (_dir, analysis) = analyze_inline("package-dropin-batteries", dropin_input)?;
    let [rewritten]: [astlog_core::FileRewrite; 1] = analysis
        .rewritten()
        .try_into()
        .map_err(|files: Vec<_>| format!("expected one rewritten file, got {}", files.len()))?;
    assert_eq!(rewritten.content, dropin_expected);

    // 2. Lint-only batteries and non-drop-in imports emit warnings with ZERO edits.
    let guided_input = "\
use memchr::{memchr, memchr2_iter};
use memchr::memmem::rfind;
use crc32c::crc32c_append;
use hex::encode;
use base64::Engine;
use semver::Version;
use glob::Pattern;
use blake3::Hasher;
use sha2::Sha256;
use crc32fast::Hasher as Crc;
use bytemuck::Pod;
use serde_json::Value;
use toml::Table;
use flate2::read::GzDecoder;
use uuid::Uuid;
";
    let (_dir2, guided) = analyze_inline("package-dropin-batteries", guided_input)?;
    assert!(
        guided.edits.is_empty(),
        "lint-only batteries and partial drop-ins must never produce edits: {}",
        guided.diff()
    );
    let found = findings(&guided)?;
    assert_eq!(
        found,
        vec![
            "1:5 package-battery-memchr-manual",
            "2:5 package-battery-memchr-manual",
            "3:5 package-battery-crc32c-manual",
            "4:5 package-battery-hex",
            "5:5 package-battery-base64",
            "6:5 package-battery-semver",
            "7:5 package-battery-glob",
            "8:5 package-battery-blake3",
            "9:5 package-battery-sha2",
            "10:5 package-battery-crc32fast",
            "11:5 package-battery-bytemuck",
            "12:5 package-battery-json",
            "13:5 package-battery-toml",
            "14:5 package-battery-compress",
            "15:5 package-battery-text-id",
        ]
    );
    Ok(())
}

#[test]
fn every_rules_file_has_a_test() -> TestResult {
    let mut found = Vec::new();
    for entry in std::fs::read_dir(rules_dir())? {
        let path = entry?.path();
        if path.extension().is_some_and(|e| e == "astlog") {
            if let Some(stem) = path.file_stem().and_then(|s| s.to_str()) {
                found.push(stem.to_owned());
            }
        }
    }
    found.sort();
    assert_eq!(
        found, TESTED,
        "a rules file in packages/astlog/rules with no test in this file, or the reverse"
    );
    Ok(())
}
