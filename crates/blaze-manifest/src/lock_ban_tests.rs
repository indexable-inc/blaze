//! The ban of reading a `Cargo.lock` by text (rule 30: [`crate::lock::Lock::read`] is the one
//! reader). A text split at the package headers made a package named "" of a malformed entry
//! and misread comments and inline tables (duct-tape audit 2026-11-21, row 6). This test fails
//! when any crate's `src/` splits text at that header again.
//!
//! Left, outside `src/` and so not scanned: the interim bootstrap builder's copies
//! (scripts/src/bin/proc_macro_modules.rs and its build_scripts.rs) and the example
//! crates/blaze-proc-macro/examples/tempo_pipeline.rs; they go with the builder (D193 point 1).
//! Exempt by name: blaze-proc-macro's module_lock_tests.rs, which keeps the old reader as the
//! control of its byte-equality test.
//!
//! Prints `no_crate_reads_a_lock_by_text: N files scanned, 0 uses`.
//! Control: the same scan over a planted line finds it.

use std::string::{String, ToString};

use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith, LinearGuard};

/// The split, spelled in two pieces so this file does not hold it whole.
fn banned() -> String {
    let mut out = String::from("split(\"[[pack");
    out.push_str("age]]\")");
    out
}

const EXEMPT: [&str; 2] = ["lock_ban_tests.rs", "module_lock_tests.rs"];

fn uses(file: &str, text: &str, banned: &str, out: &mut Vec<(String, usize)>) using alloc: Alloc<'_> {
    for (n, line) in text.lines().enumerate() {
        if line.contains(banned) {
            out.push((file.to_string(), n + 1));
        }
    }
}

/// Read one file at a time and retain only matches.
fn sources(crates: &std::path::Path, banned: &str, out: &mut Vec<(String, usize)>) -> std::io::Result<(usize, bool)>
using alloc: Alloc<'_> {
    let mut work = LinearGuard::new(Vec::new(), |paths: Vec<std::path::PathBuf>| paths.drop_with(alloc));
    let mut files = 0;
    let mut saw_reader = false;
    for entry in std::fs::read_dir(crates)? {
        let src = entry?.path().join("src");
        if src.is_dir() {
            work.push(src);
        }
    }
    while let Some(d) = work.pop() {
        for entry in std::fs::read_dir(&d)? {
            let p = entry?.path();
            if p.is_dir() {
                work.push(p);
            } else if p.extension().is_some_and(|e| e == "rs") && !p.file_name().is_some_and(|f| EXEMPT.iter().any(|x| f == *x)) {
                match std::fs::read_to_string(&p) {
                    Ok(text) => {
                        files += 1;
                        saw_reader |= p.ends_with("blaze-proc-macro/src/module.rs");
                        uses(&p.display().to_string(), &text, banned, out);
                    }
                    // A non-UTF-8 source is no Rust file.
                    Err(error) if error.kind() == std::io::ErrorKind::InvalidData => {}
                    Err(error) => return Err(error),
                }
            }
        }
    }
    out.sort_unstable();
    Ok((files, saw_reader))
}

#[test]
fn no_crate_reads_a_lock_by_text() -> std::io::Result<()> {
    let crates = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let banned = banned();
    let alloc = blaze_own::testing::heap().alloc();
    let mut found = LinearGuard::new(Vec::new(), |hits: Vec<(String, usize)>| hits.drop_with(alloc));
    with alloc = alloc {
        let (files, saw_reader) = sources(&crates, &banned, &mut found)?;
        assert!(files > 1000, "the scan saw the workspace's crates: {files} files under {}", crates.display());
        assert!(saw_reader, "the scan saw the module key's reader");
        assert!(found.is_empty(), "only the shared reader may read Cargo.lock: {:?}", found.as_slice());
        let line = std::format!("    for entry in lock.{banned}.skip(1) {{");
        uses("planted.rs", &std::format!("fn f(lock: &str) {{\n{line}\n    }}\n}}\n"), &banned, &mut found);
        assert_eq!(found.as_slice(), [("planted.rs".to_string(), 2)], "the scan finds a planted split");
        std::println!("no_crate_reads_a_lock_by_text: {files} files scanned, 0 uses");
    }
    Ok(())
}
