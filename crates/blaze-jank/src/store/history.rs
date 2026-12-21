//! Weak supervision from old-side Git hunks. Never read a file from HEAD
//! when constructing an example, even if its current path still exists.

use std::{path::Path, time::Duration};

use crate::{
    features::{MOTIF_NAMES, prior},
    graph, proc, store, syntax,
    types::{Rating, Slice, SliceKind},
};

fn git(root: &Path, argv: &[&str]) -> Result<String, String> {
    let output = proc::run_within(argv, root, Duration::from_secs(30))?
        .ok_or_else(|| format!("{} timed out", argv.join(" ")))?;
    if output.status != 0 {
        return Err(format!("{} failed: {}", argv.join(" "), output.err()));
    }
    String::from_utf8(output.stdout).map_err(|e| format!("{}: {e}", argv.join(" ")))
}

// A zero-count old range is an insertion *after* start. A gap between
// functions belongs to neither, even when it touches a closing brace.
struct Hunk {
    start: usize,
    count: usize,
}

impl Hunk {
    fn range(text: &str) -> Option<Self> {
        let (start, count) = text.split_once(',').unwrap_or((text, "1"));
        if !start
            .bytes()
            .chain(count.bytes())
            .all(|b| b.is_ascii_digit())
        {
            return None;
        }
        let start = start.parse::<usize>().ok()?;
        let count = count.parse::<usize>().ok()?;
        if count != 0 {
            start.checked_sub(1)?.checked_add(count)?;
        }
        Some(Self { start, count })
    }

    fn parse(header: &str, old_lines: usize) -> Result<Self, String> {
        let bad = || format!("invalid git hunk header: {header}");
        let (ranges, _) = header
            .strip_prefix("@@ -")
            .and_then(|s| s.split_once(" @@"))
            .ok_or_else(bad)?;
        let (old, new) = ranges.split_once(" +").ok_or_else(bad)?;
        let old = Self::range(old).ok_or_else(bad)?;
        let new = Self::range(new).ok_or_else(bad)?;
        if old.start > old_lines
            || old.count.saturating_sub(1) > old_lines - old.start
            || (old.count == 0 && new.count == 0)
        {
            return Err(bad());
        }
        Ok(old)
    }

    fn touches(&self, first: usize, last: usize) -> bool {
        if self.count == 0 {
            first <= self.start && self.start < last
        } else {
            self.start <= last && first.saturating_sub(self.start) < self.count
        }
    }
}

fn issue(subject: &str) -> Option<&'static str> {
    let lower = subject.to_ascii_lowercase();
    let words = lower.split(|c: char| !c.is_ascii_alphanumeric());
    [
        "deadlock",
        "overflow",
        "soundness",
        "unsound",
        "corrupt",
        "leak",
        "panic",
        "race",
        "bug",
        "fix",
    ]
    .into_iter()
    .find(|&term| {
        words.clone().any(|word| {
            if term == "fix" {
                matches!(
                    word,
                    "fix" | "fixes" | "fixed" | "fixing" | "hotfix" | "bugfix"
                )
            } else {
                word.starts_with(term)
            }
        })
    })
}

fn bug_class(reason: &str, slice: &Slice) -> String {
    let mut active = slice
        .counts
        .iter()
        .enumerate()
        .filter(|(_, count)| **count > 0)
        .collect::<Vec<_>>();
    active.sort_by_key(|&(i, count)| (std::cmp::Reverse(*count), i));
    let mut class = reason.to_owned();
    for (i, _) in active.into_iter().take(2) {
        class.push(':');
        class.push_str(MOTIF_NAMES[i]);
    }
    class
}

struct Fix<'a> {
    root: &'a Path,
    commit: &'a str,
    subject: &'a str,
    reason: &'static str,
    time: String,
}

impl Fix<'_> {
    fn examples(
        &self,
        path: &str,
        old: &str,
        new: &str,
    ) -> Result<Vec<(Slice, Rating, String)>, String> {
        let source = git(self.root, &["git", "cat-file", "blob", old])?;
        let old_lines = source.lines().count();
        let hunks = if new.bytes().all(|b| b == b'0') {
            vec![Hunk {
                start: 1,
                count: old_lines,
            }]
        } else {
            let patch = git(
                self.root,
                &[
                    "git",
                    "diff",
                    "--no-color",
                    "--no-ext-diff",
                    "--no-textconv",
                    "--no-relative",
                    "--unified=0",
                    "--inter-hunk-context=0",
                    old,
                    new,
                    "--",
                ],
            )?;
            patch
                .lines()
                .filter(|line| line.starts_with("@@"))
                .map(|line| Hunk::parse(line, old_lines))
                .collect::<Result<Vec<_>, _>>()?
        };
        if hunks.is_empty() {
            return Ok(Vec::new());
        }
        let krate = path
            .strip_prefix("crates/")
            .unwrap_or(path)
            .split_once('/')
            .map_or("root", |(part, _)| part);
        let (index, blob) = graph::build(vec![syntax::parse(krate, path, &source)])?;
        let (mut bugs, mut others): (Vec<_>, Vec<_>) = index
            .slices
            .into_iter()
            .filter(|s| s.kind == SliceKind::Fn)
            .partition(|s| hunks.iter().any(|h| h.touches(s.line_start, s.line_end)));
        if bugs.is_empty() {
            return Ok(Vec::new());
        }

        // Don't let a one-line fix in a large file flood the model with
        // unconfirmed negatives. Pair at most one quiet sibling per hit.
        others.retain(|s| prior(&s.counts) <= 0.25);
        others.sort_by(|a, b| {
            prior(&a.counts)
                .total_cmp(&prior(&b.counts))
                .then_with(|| a.id.cmp(&b.id))
        });
        let hits = bugs.len();
        bugs.extend(others.into_iter().take(hits));
        bugs.into_iter()
            .enumerate()
            .map(|(i, mut slice)| {
                let bug = i < hits;
                slice.id = format!("git-{}-{}", self.commit, slice.id);
                let rating = Rating {
                    id: slice.id.clone(),
                    bug,
                    class: if bug {
                        bug_class(self.reason, &slice)
                    } else {
                        "soft_negative".into()
                    },
                    note: self.subject.into(),
                    source: format!("git:{}", self.commit),
                    time: self.time.clone(),
                    vector: slice.vector,
                };
                let code = store::source_text(&blob, slice.code_offset, slice.code_len)
                    .map_err(|e| format!("{path}: {e}"))?;
                Ok((slice, rating, code.to_owned()))
            })
            .collect()
    }

    fn collect(&self) -> Result<Vec<(Slice, Rating, String)>, String> {
        // NUL-delimited raw records preserve spaces, tabs and newlines in paths.
        // Diff the two blob IDs directly so renames use the correct old file.
        let raw = git(
            self.root,
            &[
                "git",
                "-c",
                "log.showSignature=false",
                "show",
                "--format=",
                "--no-notes",
                "--no-decorate",
                "--no-relative",
                "--raw",
                "--no-abbrev",
                "-z",
                "--no-color",
                "--no-ext-diff",
                "--no-textconv",
                "--find-renames",
                "--diff-filter=MDR",
                self.commit,
                "--",
                "*.rs",
                "*.bl",
            ],
        )?;
        let mut records = raw.split_terminator('\0');
        let mut examples = Vec::new();
        while let Some(header) = records.next() {
            if header.trim().is_empty() {
                continue;
            }
            let mut fields = header.split_ascii_whitespace();
            let (Some(mode), Some(_new_mode), Some(old), Some(new), Some(status)) = (
                fields.next(),
                fields.next(),
                fields.next(),
                fields.next(),
                fields.next(),
            ) else {
                return Err(format!("invalid git raw header: {header}"));
            };
            let path = records.next().ok_or("missing old path in git show")?;
            if status.starts_with('R') {
                records.next().ok_or("missing new path in git show")?;
            }
            if mode.starts_with(":100") && old != new {
                examples.extend(self.examples(path, old, new)?);
            }
        }
        Ok(examples)
    }
}

pub(crate) fn bootstrap_git(root: &Path, dir: &Path, limit: usize) -> Result<usize, String> {
    let log = git(
        root,
        &[
            "git",
            "-c",
            "log.showSignature=false",
            "log",
            "--no-merges",
            "--no-notes",
            "--no-decorate",
            "--no-color",
            "--format=%H%x09%s",
            &format!("--max-count={limit}"),
            "--",
            "*.rs",
            "*.bl",
        ],
    )?;
    let mut examples = Vec::new();
    for line in log.lines() {
        let (commit, subject) = line.split_once('\t').ok_or("malformed git log record")?;
        let Some(reason) = issue(subject) else {
            continue;
        };
        let fix = Fix {
            root,
            commit,
            subject,
            reason,
            time: proc::utc_now(),
        };
        examples.extend(fix.collect()?);
    }
    if examples.is_empty() {
        return Ok(0);
    }
    let rows = examples
        .iter()
        .map(|(s, r, code)| (s, r, Some(code.as_str())))
        .collect::<Vec<_>>();
    store::record(dir, &rows)
}

#[cfg(test)]
mod tests {
    use super::Hunk;

    #[test]
    fn old_ranges_are_inclusive_and_insertions_fall_between_lines() -> Result<(), String> {
        let deletion = Hunk::parse("@@ -3,2 +2,0 @@ fn old()", 5)?;
        assert!(!deletion.touches(1, 2));
        assert!(deletion.touches(2, 3));
        assert!(deletion.touches(4, 5));
        assert!(!deletion.touches(5, 5));
        let insertion = Hunk::parse("@@ -3,0 +4 @@ fn new()", 5)?;
        assert!(!insertion.touches(1, 3));
        assert!(insertion.touches(3, 4));
        assert!(!insertion.touches(4, 5));
        assert!(!Hunk::parse("@@ -0,0 +1 @@", 5)?.touches(1, 5));
        assert!(Hunk::parse("@@ -5 +5 @@", 5)?.touches(5, 5));
        Ok(())
    }

    #[test]
    fn malformed_hunks_are_never_negative_evidence() {
        for header in [
            "@@ 1 +1 @@",
            "@@ -0 +1 @@",
            "@@ -1 +0 @@",
            "@@ -1 +1",
            "@@ -1 +x @@",
            "@@ -1,0 +1,0 @@",
            "@@ -4,3 +4 @@",
            "@@ -6,0 +7 @@",
        ] {
            assert!(Hunk::parse(header, 5).is_err(), "{header}");
        }
        assert!(Hunk::parse(&format!("@@ -2,{} +1 @@", usize::MAX), usize::MAX).is_err());
    }
}
