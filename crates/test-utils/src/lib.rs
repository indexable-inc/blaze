//! Testing utilities for the crates that came from rust-analyzer (parser, syntax, rustc_lexer,
//! blaze-fmt, blaze-graph), each a dev-dependency only; no shipped binary reaches this crate.
//!
//! * Snapshot tests: [`expect!`] and [`expect_file!`] ([`expect`]).
//! * Rich text comparison, which outputs a diff: [`assert_eq_text!`].
//! * A range marked by two `$0` markers in a fixture string: [`extract_range`].
//! * The workspace root ([`project_root`]), the benchmarks' inputs ([`bench_fixture`]) and a
//!   benchmark's timer ([`bench`]).
//!
//! Test tooling reads the process's environment and files by design (`UPDATE_EXPECT`, snapshot
//! files, the benchmarks' inputs) and prints to standard error; those lines stay on Rust's `std`
//! until a test is handed bstd's capabilities (std.md, row S5b).

#![allow(clippy::print_stderr)]

pub mod bench_fixture;
mod diff;
pub mod expect;

use std::{path::PathBuf, time::Instant};

use blaze_text_size::{TextRange, TextSize};
use paths::Utf8PathBuf;

pub use crate::diff::{Chunk, diff as __diff};

pub use crate::expect::{Expect, ExpectFile};

const CURSOR_MARKER: &str = "$0";

/// Asserts that two strings are equal, otherwise displays a rich diff between them.
///
/// The diff shows changes from the "original" left string to the "actual" right string.
///
/// All arguments starting from and including the 3rd one are passed to
/// `eprintln!()` macro in case of text inequality.
#[macro_export]
macro_rules! assert_eq_text {
    ($left:expr, $right:expr) => {
        $crate::assert_eq_text!($left, $right,)
    };
    ($left:expr, $right:expr, $($tt:tt)*) => {{
        let left = $left;
        let right = $right;
        if left != right {
            if left.trim() == right.trim() {
                std::eprintln!("Left:\n{:?}\n\nRight:\n{:?}\n\nWhitespace difference\n", left, right);
            } else {
                let diff = $crate::__diff(left, right);
                std::eprintln!("Left:\n{}\n\nRight:\n{}\n\nDiff:\n{}\n", left, right, $crate::format_diff(diff));
            }
            std::eprintln!($($tt)*);
            panic!("text differs");
        }
    }};
}

/// Returns the offset of the first occurrence of `$0` marker and the copy of `text`
/// without the marker.
fn try_extract_offset(text: &str) -> Option<(TextSize, String)> {
    let cursor_pos = text.find(CURSOR_MARKER)?;
    let mut new_text = String::with_capacity(text.len() - CURSOR_MARKER.len());
    new_text.push_str(&text[..cursor_pos]);
    new_text.push_str(&text[cursor_pos + CURSOR_MARKER.len()..]);
    let cursor_pos = TextSize::from(cursor_pos as u32);
    Some((cursor_pos, new_text))
}

/// Infallible version of `try_extract_range()`.
pub fn extract_range(text: &str) -> (TextRange, String) {
    match try_extract_range(text) {
        None => panic!("text should contain cursor marker"),
        Some(result) => result,
    }
}

/// Returns `TextRange` between the first two markers `$0...$0` and the copy
/// of `text` without both of these markers.
fn try_extract_range(text: &str) -> Option<(TextRange, String)> {
    let (start, text) = try_extract_offset(text)?;
    let (end, text) = try_extract_offset(&text)?;
    Some((TextRange::new(start, end), text))
}

/// Finds the repository root by walking upward from `start` until a directory containing both
/// a root `Cargo.toml` and `crates/` is found. Works at any crate nesting depth.
pub fn repo_root_from(start: &std::path::Path) -> Option<PathBuf> {
    for dir in start.ancestors() {
        if dir.join("Cargo.toml").is_file() && dir.join("crates").is_dir() {
            return Some(dir.to_path_buf());
        }
    }
    None
}

/// Returns the repository root directory by walking upward from `CARGO_MANIFEST_DIR` to the
/// workspace root marker (`Cargo.toml` + `crates/`).
pub fn repo_root() -> PathBuf {
    let start = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    repo_root_from(start).unwrap_or_else(|| start.parent().unwrap().parent().unwrap().to_owned())
}

/// Returns the path to the root directory of the workspace.
pub fn project_root() -> Utf8PathBuf {
    Utf8PathBuf::from_path_buf(repo_root()).unwrap()
}

pub fn format_diff(chunks: Vec<Chunk<'_>>) -> String {
    use core::fmt::Write as _;

    let mut buf = String::new();
    for chunk in chunks {
        match chunk {
            Chunk::Equal(text) => buf.push_str(text),
            Chunk::Delete(text) => {
                let _ = write!(buf, "\x1b[41m{text}\x1b[0m\x1b[K");
            }
            Chunk::Insert(text) => {
                let _ = write!(buf, "\x1b[42m{text}\x1b[0m\x1b[K");
            }
        }
    }
    buf
}

/// Utility for writing benchmark tests.
///
/// A benchmark test looks like this:
///
/// ```ignore
/// #[test]
/// fn benchmark_foo() {
///     let data = bench_fixture::some_fixture();
///     let analysis = some_setup();
///
///     let hash = {
///         let _b = bench("foo");
///         actual_work(analysis)
///     };
///     assert_eq!(hash, 92);
/// }
/// ```
///
/// * We don't count preparation as part of the benchmark
/// * The benchmark itself returns some kind of numeric hash.
///   The hash is used as a sanity check that some code is actually run.
///   Otherwise, it's too easy to win the benchmark by just doing nothing.
pub fn bench(label: &'static str) -> impl Drop {
    struct Bencher {
        start: Instant,
        label: &'static str,
    }

    impl Drop for Bencher {
        fn drop(&mut self) {
            eprintln!("{}: {:.2?}", self.label, self.start.elapsed());
        }
    }

    Bencher { start: Instant::now(), label }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repo_root_and_project_root_resolve_workspace_root() {
        let root = repo_root();
        assert!(root.join("Cargo.toml").is_file());
        assert!(root.join("crates").is_dir());
        assert_eq!(project_root().as_std_path(), root.as_path());
        // Simulates 2-, 3-, and 4-level crate paths under `crates/`.
        for sub in [
            "crates/flat-crate",
            "crates/std/blaze-std",
            "crates/blaze/front/blaze-scope",
            "crates/apps/harness/harness",
        ] {
            let synthetic = root.join(sub);
            assert_eq!(repo_root_from(&synthetic).as_deref(), Some(root.as_path()));
        }
    }
}
