// Follows `src/tools/rustfmt/src/rustfmt_diff.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

use std::collections::VecDeque;
use core::fmt;
use std::io;
use std::io::Write;

use crate::config::{Config, Verbosity};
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
                lines_removed: u32::try_from(num_removed).unwrap_or(u32::MAX),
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
    type Err = io::Error;

    fn from_str(s: &str) -> io::Result<ModifiedLines> {
        let mut chunks = vec![];

        let mut lines = s.lines().enumerate();
        while let Some((index, header)) = lines.next() {
            let invalid = |reason: &str| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("modified lines header at line {}: {reason}", index + 1),
                )
            };
            let mut header = header.split_whitespace();
            let orig = header.next().ok_or_else(|| invalid("missing line number"))?
                .parse::<u32>().map_err(|e| invalid(&format!("line number: {e}")))?;
            let rem = header.next().ok_or_else(|| invalid("missing removal count"))?
                .parse::<u32>().map_err(|e| invalid(&format!("removal count: {e}")))?;
            let new_lines = header.next().ok_or_else(|| invalid("missing addition count"))?
                .parse::<usize>().map_err(|e| invalid(&format!("addition count: {e}")))?;
            if header.next().is_some() {
                return Err(invalid("extra field"));
            }
            let lines = lines.by_ref().take(new_lines);
            let lines: Vec<_> = lines.map(|(_, line)| line.to_owned()).collect();
            if lines.len() != new_lines {
                return Err(invalid(&format!("expected {new_lines} additions, found {}", lines.len())));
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
    let mut out = Vec::with_capacity(left_lines.len().max(right_lines.len()).min(crate::MAX_INITIAL_CAPACITY));
    for op in myers::diff(&left_lines, &right_lines) {
        let selected = match op.tag {
            myers::Tag::Equal | myers::Tag::Delete => left_lines.get(op.old),
            myers::Tag::Insert => right_lines.get(op.new),
        };
        let Some(lines) = selected else {
            // Discard a partial script rather than drop any input lines.
            out.clear();
            out.extend(left_lines.iter().copied().map(LineDiff::Left));
            out.extend(right_lines.iter().copied().map(LineDiff::Right));
            break;
        };
        for &line in lines {
            out.push(match op.tag {
                myers::Tag::Equal => LineDiff::Both(line),
                myers::Tag::Delete => LineDiff::Left(line),
                myers::Tag::Insert => LineDiff::Right(line),
            });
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
    use core::hash::Hash;
    use core::ops::Range;
    use std::collections::HashSet;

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

    const fn ceil_half(len: usize) -> usize {
        (len / 2) + if len % 2 != 0 { 1 } else { 0 }
    }

    pub(super) fn diff<T: Eq + Hash>(old: &[T], new: &[T]) -> Vec<Op> {
        let mut ops = Vec::new();
        let script = old.len().checked_add(new.len()).and_then(|size| {
            let max_d = ceil_half(size) + 1;
            let mut forward = V::new(max_d)?;
            let mut backward = V::new(max_d)?;
            conquer(old, 0..old.len(), new, 0..new.len(), &mut forward, &mut backward, &mut ops)
        });
        if script.is_none() {
            // Even if no valid split was found, replacing the whole input is a valid edit.
            ops.clear();
            push(&mut ops, Tag::Delete, 0..old.len(), 0..0);
            push(&mut ops, Tag::Insert, old.len()..old.len(), 0..new.len());
        }
        ops
    }

    struct V {
        offset: usize,
        v: Vec<usize>,
    }

    impl V {
        fn new(max_d: usize) -> Option<Self> {
            let len = max_d.checked_mul(2)?;
            // Bound the frontier in bytes and leave room for signed diagonal differences.
            if core::alloc::Layout::array::<usize>(len).is_err() {
                return None;
            }
            let mut v = Vec::new();
            if v.try_reserve_exact(len).is_err() {
                return None;
            }
            v.resize(len, 0);
            Some(Self { offset: max_d, v })
        }

        fn get(&self, k: isize) -> Option<usize> {
            self.v.get(self.offset.checked_add_signed(k)?).copied()
        }

        fn set(&mut self, k: isize, x: usize) -> Option<()> {
            *self.v.get_mut(self.offset.checked_add_signed(k)?)? = x;
            Some(())
        }
    }

    fn prefix<T: PartialEq>(old: &[T], new: &[T]) -> usize {
        old.iter().zip(new).take_while(|(a, b)| a == b).count()
    }

    fn suffix<T: PartialEq>(old: &[T], new: &[T]) -> usize {
        old.iter().rev().zip(new.iter().rev()).take_while(|(a, b)| a == b).count()
    }

    fn conquer<T: Eq + Hash>(
        old: &[T],
        mut o: Range<usize>,
        new: &[T],
        mut n: Range<usize>,
        forward: &mut V,
        backward: &mut V,
        ops: &mut Vec<Op>,
    ) -> Option<()> {
        let head = prefix(old.get(o.clone())?, new.get(n.clone())?);
        push(ops, Tag::Equal, o.start..o.start + head, n.start..n.start + head);
        o.start += head;
        n.start += head;
        let tail = suffix(old.get(o.clone())?, new.get(n.clone())?);
        o.end -= tail;
        n.end -= tail;
        if o.is_empty() || n.is_empty() {
            push(ops, Tag::Delete, o.clone(), n.start..n.start);
            push(ops, Tag::Insert, o.end..o.end, n.clone());
        } else {
            match middle_snake(old, o.clone(), new, n.clone(), forward, backward)? {
                Middle::Split(x, y) => {
                    if !(o.start..=o.end).contains(&x) || !(n.start..=n.end).contains(&y)
                        || (x, y) == (o.start, n.start) || (x, y) == (o.end, n.end)
                    {
                        return None;
                    }
                    conquer(old, o.start..x, new, n.start..y, forward, backward, ops)?;
                    conquer(old, x..o.end, new, y..n.end, forward, backward, ops)?;
                }
                Middle::Aligned(matches) => {
                    for (x, y) in matches {
                        push(ops, Tag::Delete, o.start..x, n.start..n.start);
                        push(ops, Tag::Insert, x..x, n.start..y);
                        push(ops, Tag::Equal, x..x + 1, y..y + 1);
                        o.start = x + 1;
                        n.start = y + 1;
                    }
                    push(ops, Tag::Delete, o.clone(), n.start..n.start);
                    push(ops, Tag::Insert, o.end..o.end, n.clone());
                }
            }
        }
        push(ops, Tag::Equal, o.end..o.end + tail, n.end..n.end + tail);
        Some(())
    }

    enum Middle {
        Split(usize, usize),
        Aligned(Vec<(usize, usize)>),
    }

    // Lines absent from the other side must be edited. If every remaining
    // occurrence matches in order, keeping them all attains that lower bound.
    fn aligned_lines<T: Eq + Hash>(
        old: &[T],
        o: Range<usize>,
        new: &[T],
        n: Range<usize>,
    ) -> Option<Vec<(usize, usize)>> {
        let left = old.get(o.clone())?;
        let right = new.get(n.clone())?;
        let (short, long) = if o.len() <= n.len() { (left, right) } else { (right, left) };
        let lines: HashSet<&T> = short.iter().collect();
        let shared: HashSet<&T> = long.iter().filter(|&line| lines.contains(line)).collect();
        let mut matches = Vec::new();
        let mut right = right.iter().enumerate().filter(|&(_, line)| shared.contains(line));
        for (x, a) in left.iter().enumerate().filter(|&(_, line)| shared.contains(line)) {
            let (y, b) = right.next()?;
            if a != b {
                return None;
            }
            matches.push((o.start + x, n.start + y));
        }
        right.next().is_none().then_some(matches)
    }

    fn middle_snake<T: Eq + Hash>(
        old: &[T],
        o: Range<usize>,
        new: &[T],
        n: Range<usize>,
        forward: &mut V,
        backward: &mut V,
    ) -> Option<Middle> {
        let (rows, cols) = (o.len(), n.len());
        let (Ok(height), Ok(width)) = (isize::try_from(rows), isize::try_from(cols)) else {
            return None;
        };
        let delta = height - width;
        let odd = delta & 1 == 1;
        forward.set(1, 0)?;
        backward.set(1, 0)?;
        // Check once after roughly one linear pass of frontier work.
        let size = rows + cols;
        // Integer Newton steps descend from an upper bound to floor(sqrt(size)).
        let bits = usize::BITS - size.leading_zeros();
        let mut root = 1usize << ((bits + 1) / 2);
        while root != 0 {
            let next = (root + size / root) / 2;
            if next >= root {
                break;
            }
            root = next;
        }
        let (Ok(check_at), Ok(limit)) =
            (isize::try_from(root.max(32)), isize::try_from(ceil_half(size)))
        else {
            return None;
        };
        for d in 0..=limit {
            if d == check_at {
                if let Some(matches) = aligned_lines(old, o.clone(), new, n.clone()) {
                    return Some(Middle::Aligned(matches));
                }
            }
            for k in (-d..=d).rev().step_by(2) {
                let mut x = if k == -d || (k != d && forward.get(k - 1)? < forward.get(k + 1)?) {
                    forward.get(k + 1)?
                } else {
                    forward.get(k - 1)? + 1
                };
                let y = x.checked_add_signed(-k)?;
                let start = (x, y);
                if x < rows && y < cols {
                    x += prefix(old.get(o.start + x..o.end)?, new.get(n.start + y..n.end)?);
                }
                forward.set(k, x)?;
                if odd && (k - delta).abs() < d && x + backward.get(-(k - delta))? >= rows {
                    return Some(Middle::Split(o.start + start.0, n.start + start.1));
                }
            }
            for k in (-d..=d).rev().step_by(2) {
                let mut x = if k == -d || (k != d && backward.get(k - 1)? < backward.get(k + 1)?) {
                    backward.get(k + 1)?
                } else {
                    backward.get(k - 1)? + 1
                };
                let mut y = x.checked_add_signed(-k)?;
                if x < rows && y < cols {
                    let run = suffix(old.get(o.start..o.end - x)?, new.get(n.start..n.end - y)?);
                    x += run;
                    y += run;
                }
                backward.set(k, x)?;
                if !odd && (k - delta).abs() <= d && x + forward.get(-(k - delta))? >= rows {
                    return Some(Middle::Split(o.end.checked_sub(x)?, n.end.checked_sub(y)?));
                }
            }
        }
        None
    }

    fn push(ops: &mut Vec<Op>, tag: Tag, old: Range<usize>, new: Range<usize>) {
        if old.is_empty() && new.is_empty() {
            return;
        }
        if tag == Tag::Delete && ops.last().is_some_and(|last| last.tag == Tag::Insert) {
            let Some(insert) = ops.pop() else { return };
            push(ops, Tag::Delete, old.clone(), insert.new.start..insert.new.start);
            push(ops, Tag::Insert, old.end..old.end, insert.new);
            return;
        }
        if let Some(last) = ops.last_mut().filter(|last| last.tag == tag) {
            last.old.end = old.end;
            last.new.end = new.end;
            return;
        }
        ops.push(Op { tag, old, new });
    }
}

// Produces a diff between the expected output and actual output of rustfmt.
pub(crate) fn make_diff(expected: &str, actual: &str, context_size: usize) -> Vec<Mismatch> {
    if expected == actual {
        return Vec::new();
    }
    let mut line_number = 1u32;
    let mut line_number_orig = 1u32;
    let mut context_queue: VecDeque<&str> = VecDeque::new();
    let mut lines_since_mismatch = context_size.saturating_add(1);
    let mut results = Vec::new();
    let mut mismatch = Mismatch::new(0, 0);

    for result in diff_lines(expected, actual) {
        match result {
            LineDiff::Left(str) => {
                if lines_since_mismatch >= context_size && lines_since_mismatch > 0 {
                    results.push(mismatch);
                    let context = u32::try_from(context_queue.len()).unwrap_or(u32::MAX);
                    mismatch = Mismatch::new(
                        line_number.saturating_sub(context),
                        line_number_orig.saturating_sub(context),
                    );
                }

                while let Some(line) = context_queue.pop_front() {
                    mismatch.lines.push(DiffLine::Context(line.to_owned()));
                }

                mismatch.lines.push(DiffLine::Resulting(str.to_owned()));
                line_number_orig = line_number_orig.saturating_add(1);
                lines_since_mismatch = 0;
            }
            LineDiff::Right(str) => {
                if lines_since_mismatch >= context_size && lines_since_mismatch > 0 {
                    results.push(mismatch);
                    let context = u32::try_from(context_queue.len()).unwrap_or(u32::MAX);
                    mismatch = Mismatch::new(
                        line_number.saturating_sub(context),
                        line_number_orig.saturating_sub(context),
                    );
                }

                while let Some(line) = context_queue.pop_front() {
                    mismatch.lines.push(DiffLine::Context(line.to_owned()));
                }

                mismatch.lines.push(DiffLine::Expected(str.to_owned()));
                line_number = line_number.saturating_add(1);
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

                line_number = line_number.saturating_add(1);
                line_number_orig = line_number_orig.saturating_add(1);
                lines_since_mismatch = lines_since_mismatch.saturating_add(1);
            }
        }
    }

    results.push(mismatch);
    results.remove(0);

    results
}

pub(crate) fn print_diff<F>(
    output: &mut impl Write,
    diff: Vec<Mismatch>,
    get_section_title: F,
    config: &Config,
) -> io::Result<()>
where
    F: Fn(u32) -> String,
{
    let color = config.color().use_colored_tty() && term::stdout_supports_color();
    let line_terminator = if config.verbose() == Verbosity::Verbose {
        "⏎"
    } else {
        ""
    };

    let mut writer = term::terminal(output);

    for mismatch in diff {
        let title = get_section_title(mismatch.line_number_orig);
        writeln!(writer, "{title}")?;

        for line in mismatch.lines {
            let (prefix, text, fg) = match line {
                DiffLine::Context(text) => (' ', text, None),
                DiffLine::Expected(text) => ('+', text, Some(term::color::GREEN)),
                DiffLine::Resulting(text) => ('-', text, Some(term::color::RED)),
            };
            let fg = fg.filter(|_| color);
            if let Some(fg) = fg {
                writer.fg(fg)?;
            }
            writeln!(writer, "{prefix}{text}{line_terminator}")?;
            if fg.is_some() {
                writer.reset()?;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{DiffLine, LineDiff, Mismatch, ModifiedLines, diff_lines, make_diff};

    #[test]
    fn modified_lines_rejects_malformed_chunks() {
        assert!("1 0 1 extra\ntext\n".parse::<ModifiedLines>().is_err());
        assert!("1 0 2\ntext\n".parse::<ModifiedLines>().is_err());
        assert!(format!("1 0 {}\n", usize::MAX).parse::<ModifiedLines>().is_err());
        assert!("1 0 1\ntext\n".parse::<ModifiedLines>().is_ok());
    }

    #[test]
    fn diff_whole_region_replaced() {
        let left = "a\n".repeat(100);
        let right = "b\n".repeat(120);
        let diff = diff_lines(&left, &right);
        assert_eq!(diff.len(), 220);
        assert!(diff[..100].iter().all(|line| *line == LineDiff::Left("a")));
        assert!(diff[100..].iter().all(|line| *line == LineDiff::Right("b")));
    }

    #[test]
    fn diff_keeps_every_repeated_common_line() {
        let left = "head\n".to_owned() + &"a\n}\n".repeat(100) + "tail\n";
        let right = "head\n".to_owned() + &"  a\n}\n".repeat(100) + "tail\n";
        let diff = diff_lines(&left, &right);
        assert_eq!(diff.len(), 302);
        assert_eq!(diff[0], LineDiff::Both("head"));
        for chunk in diff[1..301].chunks(3) {
            assert_eq!(chunk, &[LineDiff::Left("a"), LineDiff::Right("  a"), LineDiff::Both("}")]);
        }
        assert_eq!(diff[301], LineDiff::Both("tail"));
    }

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
