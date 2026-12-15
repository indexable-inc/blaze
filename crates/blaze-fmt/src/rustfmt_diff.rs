// Follows `src/tools/rustfmt/src/rustfmt_diff.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

use std::collections::VecDeque;
use core::fmt;
use std::io;
use std::io::Write;

use crate::config::{Color, Config, Verbosity};
use crate::term;

#[derive(Debug, PartialEq)]
pub(crate) enum DiffLine {
    Context(String),
    Expected(String),
    Resulting(String),
}

#[derive(Debug, PartialEq)]
pub(crate) struct Mismatch {
    /// The line number in the formatted version.
    pub(crate) line_number: u32,
    /// The line number in the original version.
    pub(crate) line_number_orig: u32,
    /// The set of lines (context and old/new) in the mismatch.
    pub(crate) lines: Vec<DiffLine>,
}

impl Mismatch {
    fn new(line_number: u32, line_number_orig: u32) -> Mismatch {
        Mismatch {
            line_number,
            line_number_orig,
            lines: Vec::new(),
        }
    }
}

/// A single span of changed lines, with 0 or more removed lines
/// and a vector of 0 or more inserted lines.
#[derive(Debug, PartialEq, Eq)]
pub struct ModifiedChunk {
    /// The first to be removed from the original text
    pub line_number_orig: u32,
    /// The number of lines which have been replaced
    pub lines_removed: u32,
    /// The new lines
    pub lines: Vec<String>,
}

/// Set of changed sections of a file.
#[derive(Debug, PartialEq, Eq)]
pub struct ModifiedLines {
    /// The set of changed chunks.
    pub chunks: Vec<ModifiedChunk>,
}

impl From<Vec<Mismatch>> for ModifiedLines {
    fn from(mismatches: Vec<Mismatch>) -> ModifiedLines {
        let chunks = mismatches.into_iter().map(|mismatch| {
            let lines = mismatch.lines.iter();
            let num_removed = lines
                .filter(|line| matches!(line, DiffLine::Resulting(_)))
                .count();

            let new_lines = mismatch.lines.into_iter().filter_map(|line| match line {
                DiffLine::Context(_) | DiffLine::Resulting(_) => None,
                DiffLine::Expected(str) => Some(str),
            });

            ModifiedChunk {
                line_number_orig: mismatch.line_number_orig,
                lines_removed: num_removed as u32,
                lines: new_lines.collect(),
            }
        });

        ModifiedLines {
            chunks: chunks.collect(),
        }
    }
}

// Converts a `Mismatch` into a serialized form, which just includes
// enough information to modify the original file.
// Each section starts with a line with three integers, space separated:
//     lineno num_removed num_added
// followed by (`num_added`) lines of added text. The line numbers are
// relative to the original file.
impl fmt::Display for ModifiedLines {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for chunk in &self.chunks {
            writeln!(
                f,
                "{} {} {}",
                chunk.line_number_orig,
                chunk.lines_removed,
                chunk.lines.len()
            )?;

            for line in &chunk.lines {
                writeln!(f, "{line}")?;
            }
        }

        Ok(())
    }
}

// Allows to convert `Display`ed `ModifiedLines` back to the structural data.
impl core::str::FromStr for ModifiedLines {
    type Err = ();

    fn from_str(s: &str) -> Result<ModifiedLines, ()> {
        let mut chunks = vec![];

        let mut lines = s.lines();
        while let Some(header) = lines.next() {
            let mut header = header.split_whitespace();
            let (orig, rem, new_lines) = match (header.next(), header.next(), header.next()) {
                (Some(orig), Some(removed), Some(added)) => (orig, removed, added),
                _ => return Err(()),
            };
            let (orig, rem, new_lines): (u32, u32, usize) =
                match (orig.parse(), rem.parse(), new_lines.parse()) {
                    (Ok(a), Ok(b), Ok(c)) => (a, b, c),
                    _ => return Err(()),
                };
            let lines = lines.by_ref().take(new_lines);
            let lines: Vec<_> = lines.map(ToOwned::to_owned).collect();
            if lines.len() != new_lines {
                return Err(());
            }

            chunks.push(ModifiedChunk {
                line_number_orig: orig,
                lines_removed: rem,
                lines,
            });
        }

        Ok(ModifiedLines { chunks })
    }
}

// This struct handles writing output to stdout and abstracts away the logic
// of printing in color, if it's possible in the executing environment.
pub(crate) struct OutputWriter {
    terminal: Option<term::AnsiTerminal<io::Stdout>>,
}

impl OutputWriter {
    // Create a new OutputWriter instance based on the caller's preference
    // for colorized output and the capabilities of the terminal.
    pub(crate) fn new(color: Color) -> Self {
        if let Some(t) = term::stdout() {
            if color.use_colored_tty() && t.supports_color() {
                return OutputWriter { terminal: Some(t) };
            }
        }
        OutputWriter { terminal: None }
    }

    // Write output in the optionally specified color. The output is written
    // in the specified color if this OutputWriter instance contains a
    // Terminal in its `terminal` field.
    pub(crate) fn writeln(&mut self, msg: &str, color: Option<term::color::Color>) {
        match &mut self.terminal {
            Some(t) => {
                if let Some(color) = color {
                    t.fg(color).unwrap();
                }
                writeln!(t, "{msg}").unwrap();
                if color.is_some() {
                    t.reset().unwrap();
                }
            }
            None => println!("{msg}"),
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
enum LineDiff<'a> {
    Left(&'a str),
    Right(&'a str),
    Both(&'a str),
}

/// Line-by-line minimal diff over Myers O((N+M)D) divide-and-conquer, matching `diff::lines` as
/// `make_diff` expects it: compares lines independent of `\r\n` vs `\n` (so newline-style-only
/// changes produce no mismatch and `Emitter::Diff` reports them as "Incorrect newline style"), and
/// appends a trailing empty-line edit when only one non-empty side ends with `'\n'`.
fn diff_lines<'a>(left: &'a str, right: &'a str) -> Vec<LineDiff<'a>> {
    let left_lines: Vec<&'a str> = left.lines().collect();
    let right_lines: Vec<&'a str> = right.lines().collect();
    let ops = myers::diff(&left_lines, &right_lines);
    let mut out = Vec::with_capacity(left_lines.len().max(right_lines.len()) + 1);
    for op in ops {
        match op.tag {
            myers::Tag::Equal => {
                for &line in &left_lines[op.old] {
                    out.push(LineDiff::Both(line));
                }
            }
            myers::Tag::Delete => {
                for &line in &left_lines[op.old] {
                    out.push(LineDiff::Left(line));
                }
            }
            myers::Tag::Insert => {
                for &line in &right_lines[op.new] {
                    out.push(LineDiff::Right(line));
                }
            }
        }
    }
    if !left.is_empty() && !right.is_empty() {
        match (left.ends_with('\n'), right.ends_with('\n')) {
            (true, false) => out.push(LineDiff::Left("")),
            (false, true) => out.push(LineDiff::Right("")),
            (true, true) | (false, false) => {}
        }
    }
    out
}

/// Linear-space Myers O((N+M)D) edit script (Myers 1986, section 4b), canonical with deletes
/// before inserts.
mod myers {
    use core::ops::{Index, IndexMut, Range};

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub(super) enum Tag {
        Equal,
        Delete,
        Insert,
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub(super) struct Op {
        pub(super) tag: Tag,
        pub(super) old: Range<usize>,
        pub(super) new: Range<usize>,
    }

    pub(super) fn diff<T: PartialEq>(old: &[T], new: &[T]) -> Vec<Op> {
        let max_d = (old.len() + new.len()).div_ceil(2) + 1;
        let mut forward = V::new(max_d);
        let mut backward = V::new(max_d);
        let mut ops = Vec::new();
        conquer(old, 0..old.len(), new, 0..new.len(), &mut forward, &mut backward, &mut ops);
        ops
    }

    struct V {
        offset: isize,
        v: Vec<usize>,
    }

    impl V {
        fn new(max_d: usize) -> Self {
            Self { offset: max_d as isize, v: vec![0; 2 * max_d] }
        }
    }

    impl Index<isize> for V {
        type Output = usize;
        fn index(&self, k: isize) -> &usize {
            &self.v[(k + self.offset) as usize]
        }
    }

    impl IndexMut<isize> for V {
        fn index_mut(&mut self, k: isize) -> &mut usize {
            &mut self.v[(k + self.offset) as usize]
        }
    }

    fn prefix<T: PartialEq>(old: &[T], new: &[T]) -> usize {
        old.iter().zip(new).take_while(|(a, b)| a == b).count()
    }

    fn suffix<T: PartialEq>(old: &[T], new: &[T]) -> usize {
        old.iter().rev().zip(new.iter().rev()).take_while(|(a, b)| a == b).count()
    }

    fn conquer<T: PartialEq>(
        old: &[T],
        mut o: Range<usize>,
        new: &[T],
        mut n: Range<usize>,
        forward: &mut V,
        backward: &mut V,
        ops: &mut Vec<Op>,
    ) {
        let head = prefix(&old[o.clone()], &new[n.clone()]);
        push(ops, Tag::Equal, o.start..o.start + head, n.start..n.start + head);
        o.start += head;
        n.start += head;
        let tail = suffix(&old[o.clone()], &new[n.clone()]);
        o.end -= tail;
        n.end -= tail;
        if o.is_empty() || n.is_empty() {
            push(ops, Tag::Delete, o.clone(), n.start..n.start);
            push(ops, Tag::Insert, o.end..o.end, n.clone());
        } else {
            let (x, y) = middle_snake(old, o.clone(), new, n.clone(), forward, backward);
            conquer(old, o.start..x, new, n.start..y, forward, backward, ops);
            conquer(old, x..o.end, new, y..n.end, forward, backward, ops);
        }
        push(ops, Tag::Equal, o.end..o.end + tail, n.end..n.end + tail);
    }

    fn middle_snake<T: PartialEq>(
        old: &[T],
        o: Range<usize>,
        new: &[T],
        n: Range<usize>,
        forward: &mut V,
        backward: &mut V,
    ) -> (usize, usize) {
        let (rows, cols) = (o.len(), n.len());
        let delta = rows as isize - cols as isize;
        let odd = delta & 1 == 1;
        forward[1] = 0;
        backward[1] = 0;
        for d in 0..=(rows + cols).div_ceil(2) as isize {
            for k in (-d..=d).rev().step_by(2) {
                let mut x = if k == -d || (k != d && forward[k - 1] < forward[k + 1]) {
                    forward[k + 1]
                } else {
                    forward[k - 1] + 1
                };
                let y = (x as isize - k) as usize;
                let start = (x, y);
                if x < rows && y < cols {
                    x += prefix(&old[o.start + x..o.end], &new[n.start + y..n.end]);
                }
                forward[k] = x;
                if odd && (k - delta).abs() < d && forward[k] + backward[-(k - delta)] >= rows {
                    return (o.start + start.0, n.start + start.1);
                }
            }
            for k in (-d..=d).rev().step_by(2) {
                let mut x = if k == -d || (k != d && backward[k - 1] < backward[k + 1]) {
                    backward[k + 1]
                } else {
                    backward[k - 1] + 1
                };
                let mut y = (x as isize - k) as usize;
                if x < rows && y < cols {
                    let run = suffix(&old[o.start..o.end - x], &new[n.start..n.end - y]);
                    x += run;
                    y += run;
                }
                backward[k] = x;
                if !odd && (k - delta).abs() <= d && backward[k] + forward[-(k - delta)] >= rows {
                    return (o.end - x, n.end - y);
                }
            }
        }
        unreachable!("the forward and backward searches of Myers' algorithm always meet")
    }

    fn push(ops: &mut Vec<Op>, tag: Tag, old: Range<usize>, new: Range<usize>) {
        if old.is_empty() && new.is_empty() {
            return;
        }
        if tag == Tag::Delete
            && let Some(last) = ops.last()
            && last.tag == Tag::Insert
        {
            let Some(insert) = ops.pop() else { return };
            push(ops, Tag::Delete, old.clone(), insert.new.start..insert.new.start);
            push(ops, Tag::Insert, old.end..old.end, insert.new);
            return;
        }
        if let Some(last) = ops.last_mut()
            && last.tag == tag
        {
            last.old.end = old.end;
            last.new.end = new.end;
            return;
        }
        ops.push(Op { tag, old, new });
    }
}

// Produces a diff between the expected output and actual output of rustfmt.
pub(crate) fn make_diff(expected: &str, actual: &str, context_size: usize) -> Vec<Mismatch> {
    let mut line_number = 1;
    let mut line_number_orig = 1;
    let mut context_queue: VecDeque<&str> = VecDeque::with_capacity(context_size);
    let mut lines_since_mismatch = context_size + 1;
    let mut results = Vec::new();
    let mut mismatch = Mismatch::new(0, 0);

    for result in diff_lines(expected, actual) {
        match result {
            LineDiff::Left(str) => {
                if lines_since_mismatch >= context_size && lines_since_mismatch > 0 {
                    results.push(mismatch);
                    mismatch = Mismatch::new(
                        line_number - context_queue.len() as u32,
                        line_number_orig - context_queue.len() as u32,
                    );
                }

                while let Some(line) = context_queue.pop_front() {
                    mismatch.lines.push(DiffLine::Context(line.to_owned()));
                }

                mismatch.lines.push(DiffLine::Resulting(str.to_owned()));
                line_number_orig += 1;
                lines_since_mismatch = 0;
            }
            LineDiff::Right(str) => {
                if lines_since_mismatch >= context_size && lines_since_mismatch > 0 {
                    results.push(mismatch);
                    mismatch = Mismatch::new(
                        line_number - context_queue.len() as u32,
                        line_number_orig - context_queue.len() as u32,
                    );
                }

                while let Some(line) = context_queue.pop_front() {
                    mismatch.lines.push(DiffLine::Context(line.to_owned()));
                }

                mismatch.lines.push(DiffLine::Expected(str.to_owned()));
                line_number += 1;
                lines_since_mismatch = 0;
            }
            LineDiff::Both(str) => {
                if context_queue.len() >= context_size {
                    let _ = context_queue.pop_front();
                }

                if lines_since_mismatch < context_size {
                    mismatch.lines.push(DiffLine::Context(str.to_owned()));
                } else if context_size > 0 {
                    context_queue.push_back(str);
                }

                line_number += 1;
                line_number_orig += 1;
                lines_since_mismatch += 1;
            }
        }
    }

    results.push(mismatch);
    results.remove(0);

    results
}

pub(crate) fn print_diff<F>(diff: Vec<Mismatch>, get_section_title: F, config: &Config)
where
    F: Fn(u32) -> String,
{
    let color = config.color();
    let line_terminator = if config.verbose() == Verbosity::Verbose {
        "⏎"
    } else {
        ""
    };

    let mut writer = OutputWriter::new(color);

    for mismatch in diff {
        let title = get_section_title(mismatch.line_number_orig);
        writer.writeln(&title, None);

        for line in mismatch.lines {
            match line {
                DiffLine::Context(ref str) => {
                    writer.writeln(&format!(" {str}{line_terminator}"), None)
                }
                DiffLine::Expected(ref str) => writer.writeln(
                    &format!("+{str}{line_terminator}"),
                    Some(term::color::GREEN),
                ),
                DiffLine::Resulting(ref str) => {
                    writer.writeln(&format!("-{str}{line_terminator}"), Some(term::color::RED))
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn diff_simple() {
        let src = "one\ntwo\nthree\nfour\nfive\n";
        let dest = "one\ntwo\ntwo\nfour\n";
        let diff = make_diff(src, dest, 1);
        assert_eq!(
            diff,
            vec![
                Mismatch {
                    line_number: 2,
                    line_number_orig: 2,
                    lines: vec![
                        DiffLine::Context("two".to_owned()),
                        DiffLine::Resulting("three".to_owned()),
                        DiffLine::Expected("two".to_owned()),
                        DiffLine::Context("four".to_owned()),
                    ],
                },
                Mismatch {
                    line_number: 5,
                    line_number_orig: 5,
                    lines: vec![DiffLine::Resulting("five".to_owned())],
                },
            ]
        );
    }

    #[test]
    fn diff_trailing_newline_and_crlf() {
        assert_eq!(
            make_diff("fn f() {}", "fn f() {}\n", 3),
            vec![Mismatch {
                line_number: 1,
                line_number_orig: 1,
                lines: vec![
                    DiffLine::Context("fn f() {}".to_owned()),
                    DiffLine::Expected(String::new()),
                ],
            }]
        );
        assert_eq!(
            make_diff("fn f() {}\n", "fn f() {}", 3),
            vec![Mismatch {
                line_number: 1,
                line_number_orig: 1,
                lines: vec![
                    DiffLine::Context("fn f() {}".to_owned()),
                    DiffLine::Resulting(String::new()),
                ],
            }]
        );
        // Newline-style-only changes produce no line mismatch so `Emitter::Diff` reports them.
        assert!(make_diff("fn f() {}\r\n", "fn f() {}\n", 3).is_empty());
        assert!(make_diff("", "", 3).is_empty());
    }

    #[test]
    fn diff_empty_sides_and_zero_context() {
        assert_eq!(
            make_diff("", "a\n", 0),
            vec![Mismatch {
                line_number: 1,
                line_number_orig: 1,
                lines: vec![DiffLine::Expected("a".to_owned())],
            }]
        );
        assert_eq!(
            make_diff("a\n", "", 0),
            vec![Mismatch {
                line_number: 1,
                line_number_orig: 1,
                lines: vec![DiffLine::Resulting("a".to_owned())],
            }]
        );
        assert_eq!(
            make_diff("fn f(){}\n", "fn f() {}\n", 0),
            vec![Mismatch {
                line_number: 1,
                line_number_orig: 1,
                lines: vec![
                    DiffLine::Resulting("fn f(){}".to_owned()),
                    DiffLine::Expected("fn f() {}".to_owned()),
                ],
            }]
        );
    }
}
