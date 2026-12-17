//! Testing utilities for the crates that came from rust-analyzer (parser, syntax, rustc_lexer,
//! blaze-fmt, blaze-graph), each a dev-dependency only; no shipped binary reaches this crate.
//!
//! * Snapshot tests: [`expect!`] and [`expect_file!`] ([`expect`]).
//! * Rich text comparison, which outputs a diff: [`assert_eq_text!`].
//! * A range marked by two `$0` markers in a fixture string: [`extract_range`].
//! * The workspace root ([`repo_root`]), the benchmarks' inputs ([`bench_fixture`]) and a
//!   benchmark's timer ([`bench`]).
//!
//! Test tooling reads the process's environment and files by design (`UPDATE_EXPECT`, snapshot
//! files) and prints to standard error; those lines stay on Rust's `std`
//! until a test is handed bstd's capabilities (std.md, row S5b).

#![forbid(unsafe_code)]

pub mod bench_fixture;
mod diff;
#[expect(clippy::print_stderr, reason = "snapshot diagnostics belong on stderr")]
pub mod expect;

use std::{path::PathBuf, time::Instant};

use blaze_text_size::{TextRange, TextSize};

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
                let diff = $crate::__diff(&left, &right);
                std::eprintln!("Left:\n{}\n\nRight:\n{}\n\nDiff:\n{}\n",
                    $crate::format_diff(std::vec![$crate::Chunk::Equal(&left)]),
                    $crate::format_diff(std::vec![$crate::Chunk::Equal(&right)]),
                    $crate::format_diff(diff));
            }
            std::eprintln!($($tt)*);
            panic!("text differs");
        }
    }};
}

/// Returns `TextRange` between the first two markers `$0...$0` and the copy
/// of `text` without both of these markers.
///
/// Panics at the fixture's call site if a marker is missing or the range exceeds TextSize.
#[track_caller]
pub fn extract_range(text: &str) -> (TextRange, String) {
    // Locate both markers before joining slices, which can itself form a new marker.
    let Some((before, rest)) = text.split_once(CURSOR_MARKER) else {
        panic!("fixture lacks opening $0");
    };
    let Some((inside, after)) = rest.split_once(CURSOR_MARKER) else {
        panic!("fixture lacks closing $0");
    };
    let Ok(start) = u32::try_from(before.len()) else {
        panic!("fixture start exceeds TextSize");
    };
    // The two disjoint slices together are shorter than the original input.
    let Ok(end) = u32::try_from(before.len() + inside.len()) else {
        panic!("fixture end exceeds TextSize");
    };
    (TextRange::new(TextSize::from(start), TextSize::from(end)), [before, inside, after].concat())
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
pub fn repo_root() -> std::io::Result<PathBuf> {
    let start = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    repo_root_from(start).ok_or_else(|| {
        std::io::Error::new(
            std::io::ErrorKind::NotFound,
            format!("no workspace root above {}", start.display()),
        )
    })
}

/// UTF-8 workspace root for the syntax tests. Once they use [`repo_root`], remove this
/// function, its equality assertion below and the single `paths.workspace = true` manifest line.
#[track_caller]
pub fn project_root() -> paths::Utf8PathBuf {
    // Every ancestor is a component prefix of the UTF-8 manifest directory.
    let root = repo_root().unwrap_or_else(|error| panic!("{error}"));
    paths::Utf8PathBuf::from_path_buf(root)
        .unwrap_or_else(|path| panic!("workspace root is not UTF-8: {path:?}"))
}

pub fn format_diff(chunks: Vec<Chunk<'_>>) -> String {
    let mut buf = String::new();
    for chunk in chunks {
        let (color, text) = match chunk {
            Chunk::Equal(text) => ("", text),
            Chunk::Delete(text) => ("\x1b[41m", text),
            Chunk::Insert(text) => ("\x1b[42m", text),
        };
        buf.push_str(color);
        for ch in text.chars() {
            if ch.is_control() && !matches!(ch, '\n' | '\t') {
                buf.extend(ch.escape_default());
            } else {
                buf.push(ch);
            }
        }
        if !color.is_empty() {
            buf.push_str("\x1b[0m\x1b[K");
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
            use std::io::Write;
            // Timing is best effort, including when a benchmark is already unwinding.
            let _ = writeln!(std::io::stderr().lock(), "{}: {:.2?}", self.label, self.start.elapsed());
        }
    }

    Bencher { start: Instant::now(), label }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn marker_offsets_count_bytes_and_do_not_rescan_joined_text() {
        let (range, text) = extract_range("λ$$00🦀$0!");
        assert_eq!(text, "λ$0🦀!");
        assert_eq!(range, TextRange::new(3u32.into(), 8u32.into()));
    }

    #[test]
    #[should_panic(expected = "fixture lacks closing $0")]
    fn lone_marker_diagnoses_the_fixture() {
        extract_range("λ$0");
    }

    #[test]
    fn diff_escapes_untrusted_controls() {
        let rendered = format_diff(vec![Chunk::Equal("λ\x1b]0;title\x07\u{9b}\n")]);
        assert_eq!(rendered, "λ\\u{1b}]0;title\\u{7}\\u{9b}\n");
    }

    #[test]
    fn resolves_workspace_root_at_any_depth() -> std::io::Result<()> {
        let root = repo_root()?;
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
        Ok(())
    }
}
