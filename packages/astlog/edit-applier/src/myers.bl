//! Myers' O((N+M)D) difference algorithm in linear space ("An O(ND) Difference Algorithm and
//! Its Variations", 1986, section 4b: the middle snake, divide and conquer), and a unified-diff
//! renderer over it for text compared line by line.
//!
//! Within the work and storage budgets the edit script is minimal and
//! canonical: no two neighbouring ops share a tag, and within a run of changes the deletes come
//! before the inserts, as `diff -u` prints them.

use core::fmt::Write as _;
use core::ops::Range;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Tag {
    Equal,
    Delete,
    Insert,
}

/// One step of an edit script: `old[old]` and `new[new]` are equal (`Equal`, ranges of one
/// length), `old[old]` goes (`Delete`, `new` empty at the place), or `new[new]` comes in
/// (`Insert`, `old` empty at the place).
#[derive(Debug, PartialEq, Eq)]
struct Op {
    tag: Tag,
    old: Range<usize>,
    new: Range<usize>,
}

/// Limit auxiliary line storage separately from the (possibly much larger) input and output.
const MAX_LINES: usize = 1 << 19;

struct Search {
    forward: V,
    backward: V,
    remaining: usize,
}

impl Search {
    fn prefix(&mut self, old: &[&str], new: &[&str]) -> Option<usize> {
        self.common(old.iter().copied().zip(new.iter().copied()))
    }

    fn suffix(&mut self, old: &[&str], new: &[&str]) -> Option<usize> {
        self.common(old.iter().rev().copied().zip(new.iter().rev().copied()))
    }

    // Charge the entire comparison before reading a long common prefix. Even a
    // failed comparison may examine all but the last byte of a line.
    fn common<'a, 'b>(&mut self, pairs: impl Iterator<Item = (&'a str, &'b str)>) -> Option<usize> {
        let mut count = 0;
        for (a, b) in pairs {
            self.remaining = self.remaining.checked_sub(1 + a.len().min(b.len()))?;
            if a != b {
                break;
            }
            count += 1;
        }
        Some(count)
    }
}

/// The two searches meet by half the combined line count, rounded up.
fn meeting_depth(rows: usize, cols: usize) -> Option<usize> {
    let total = rows.checked_add(cols)?;
    Some(total / 2 + total % 2)
}

/// A minimal script, or None when the search exceeds its budget.
fn diff(old: &[&str], new: &[&str], remaining: &mut usize) -> Option<Vec<Op>> {
    let max_d = meeting_depth(old.len(), new.len())?.checked_add(1)?;
    let mut search =
        Search { forward: V::new(max_d)?, backward: V::new(max_d)?, remaining: *remaining };
    let mut ops = Vec::new();
    let result = conquer(old, 0..old.len(), new, 0..new.len(), &mut search, &mut ops, 64);
    *remaining = search.remaining;
    result?;
    Some(ops)
}

/// The diagonal-indexed furthest-reaching x of each path, `k` from `-max_d` to `max_d - 1`.
struct V {
    offset: usize,
    v: Vec<usize>,
}

impl V {
    fn new(max_d: usize) -> Option<Self> {
        // alloc: the two frontiers of one diff, linear in its input.
        let len = max_d.checked_mul(2)?;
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

    fn step(&self, k: isize, d: isize) -> Option<(usize, usize)> {
        let left = k.checked_sub(1)?;
        let right = k.checked_add(1)?;
        let x = if k == -d || (k != d && self.get(left)? < self.get(right)?) {
            self.get(right)?
        } else {
            self.get(left)?.checked_add(1)?
        };
        Some((x, x.checked_add_signed(k.checked_neg()?)?))
    }
}

fn conquer(
    old: &[&str],
    mut o: Range<usize>,
    new: &[&str],
    mut n: Range<usize>,
    search: &mut Search,
    ops: &mut Vec<Op>,
    depth: usize,
) -> Option<()> {
    let depth = depth.checked_sub(1)?;
    let head = search.prefix(old.get(o.clone())?, new.get(n.clone())?)?;
    push(ops, Tag::Equal, o.start..o.start + head, n.start..n.start + head);
    o.start += head;
    n.start += head;
    let tail = search.suffix(old.get(o.clone())?, new.get(n.clone())?)?;
    o.end -= tail;
    n.end -= tail;
    if o.is_empty() || n.is_empty() {
        push(ops, Tag::Delete, o.clone(), n.start..n.start);
        push(ops, Tag::Insert, o.end..o.end, n.clone());
    } else {
        let (x, y) = middle_snake(old, o.clone(), new, n.clone(), search)?;
        if !(o.start..=o.end).contains(&x)
            || !(n.start..=n.end).contains(&y)
            || (x, y) == (o.start, n.start)
            || (x, y) == (o.end, n.end)
        {
            return None;
        }
        conquer(old, o.start..x, new, n.start..y, search, ops, depth)?;
        conquer(old, x..o.end, new, y..n.end, search, ops, depth)?;
    }
    push(ops, Tag::Equal, o.end..o.end + tail, n.end..n.end + tail);
    Some(())
}

/// A point on an optimal path through the middle of the edit graph of `old[o]` and `new[n]`,
/// both non-empty, so that each side is a smaller problem.
fn middle_snake(
    old: &[&str],
    o: Range<usize>,
    new: &[&str],
    n: Range<usize>,
    search: &mut Search,
) -> Option<(usize, usize)> {
    let (rows, cols) = (o.len(), n.len());
    let (Ok(height), Ok(width)) = (isize::try_from(rows), isize::try_from(cols)) else {
        return None;
    };
    let delta = height - width;
    let odd = delta & 1 == 1;
    search.forward.set(1, 0)?;
    search.backward.set(1, 0)?;
    let Ok(limit) = isize::try_from(meeting_depth(rows, cols)?) else {
        return None;
    };
    for d in 0..=limit {
        // Two frontiers, each visiting d + 1 diagonals even if no lines match.
        let Ok(diagonal) = usize::try_from(d) else { return None };
        let width = diagonal.checked_add(1)?;
        search.remaining = search.remaining.checked_sub(width.checked_mul(2)?)?;
        for k in (-d..=d).rev().step_by(2) {
            let (mut x, y) = search.forward.step(k, d)?;
            let start = (x, y);
            if x < rows && y < cols {
                x += search.prefix(old.get(o.start + x..o.end)?, new.get(n.start + y..n.end)?)?;
            }
            search.forward.set(k, x)?;
            let other = delta.checked_sub(k)?;
            if odd
                && other.checked_abs()? < d
                && x.checked_add(search.backward.get(other)?)? >= rows
            {
                return Some((o.start.checked_add(start.0)?, n.start.checked_add(start.1)?));
            }
        }
        for k in (-d..=d).rev().step_by(2) {
            let (mut x, mut y) = search.backward.step(k, d)?;
            if x < rows && y < cols {
                let run =
                    search.suffix(old.get(o.start..o.end - x)?, new.get(n.start..n.end - y)?)?;
                x += run;
                y += run;
            }
            search.backward.set(k, x)?;
            let other = delta.checked_sub(k)?;
            if !odd
                && other.checked_abs()? <= d
                && x.checked_add(search.forward.get(other)?)? >= rows
            {
                return Some((o.end.checked_sub(x)?, n.end.checked_sub(y)?));
            }
        }
    }
    None
}

/// Append one op, keeping the script canonical: empty ops are dropped, neighbours of one tag
/// merged, and a delete that follows an insert moved in front of it.
fn push(ops: &mut Vec<Op>, tag: Tag, old: Range<usize>, new: Range<usize>) {
    if old.is_empty() && new.is_empty() {
        return;
    }
    if tag == Tag::Delete && ops.last().is_some_and(|last| last.tag == Tag::Insert) {
        let Some(insert) = ops.pop() else { return };
        let end = old.end;
        push(ops, Tag::Delete, old, insert.new.start..insert.new.start);
        push(ops, Tag::Insert, end..end, insert.new);
        return;
    }
    if let Some(last) = ops.last_mut().filter(|op| op.tag == tag) {
        last.old.end = old.end;
        last.new.end = new.end;
        return;
    }
    ops.push(Op { tag, old, new });
}

/// Append the unified diff of `old` against `new`, line by line with `context` lines of context
/// around each change, as `diff -u` writes it: a `--- {old_label}` and `+++ {new_label}` header
/// before the first hunk, `@@ -l,s +l,s @@` hunk headers, and `\ No newline at end of file` after
/// a last line without one. Nothing is appended when the texts are equal.
pub(crate) fn unified(
    out: &mut String,
    old: &str,
    new: &str,
    old_label: &str,
    new_label: &str,
    context: usize,
    remaining: &mut usize,
) {
    if old == new {
        return;
    }
    let checkpoint = out.len();
    let old_count = old.split_inclusive('\n').count();
    let new_count = new.split_inclusive('\n').count();
    let mut old_lines = Vec::new();
    let mut new_lines = Vec::new();
    // Budget indexing before allocating the line tables and frontiers. Even
    // a search that fails on its first comparison pays for this linear work.
    let lines = old_count.saturating_add(new_count);
    let ops = if lines <= MAX_LINES
        && lines < *remaining
        && old_lines.try_reserve_exact(old_count).is_ok()
        && new_lines.try_reserve_exact(new_count).is_ok()
    {
        *remaining -= lines;
        old_lines.extend(old.split_inclusive('\n'));
        new_lines.extend(new.split_inclusive('\n'));
        diff(&old_lines, &new_lines, remaining)
    } else {
        None
    };
    for (sign, label) in [("--- ", old_label), ("+++ ", new_label)] {
        out.push_str(sign);
        out.push_str(label);
        out.push('\n');
    }
    // Render a single exact replacement without storing a pointer per line.
    let Some(ops) = ops else {
        let old_range = HunkRange(0..old_count);
        let new_range = HunkRange(0..new_count);
        if writeln!(out, "@@ -{old_range} +{new_range} @@").is_err() {
            out.truncate(checkpoint);
            return;
        }
        for (sign, text) in [('-', old), ('+', new)] {
            for line in text.split_inclusive('\n') {
                render_line(out, sign, line);
            }
        }
        return;
    };
    for hunk in hunks(ops, context) {
        let (Some(first), Some(last)) = (hunk.first(), hunk.last()) else { continue };
        let old_range = HunkRange(first.old.start..last.old.end);
        let new_range = HunkRange(first.new.start..last.new.end);
        if writeln!(out, "@@ -{old_range} +{new_range} @@").is_err() {
            out.truncate(checkpoint);
            return;
        }
        for op in hunk {
            let (sign, lines) = match op.tag {
                Tag::Equal => (' ', old_lines.get(op.old)),
                Tag::Delete => ('-', old_lines.get(op.old)),
                Tag::Insert => ('+', new_lines.get(op.new)),
            };
            let Some(lines) = lines else {
                out.truncate(checkpoint);
                return;
            };
            for line in lines {
                render_line(out, sign, line);
            }
        }
    }
}

fn render_line(out: &mut String, sign: char, line: &str) {
    out.push(sign);
    out.push_str(line);
    if !line.ends_with('\n') {
        out.push_str("\n\\ No newline at end of file\n");
    }
}

/// The script cut into hunks: each change with up to `context` equal elements either side, and
/// two changes in one hunk when at most `2 * context` equal elements part them.
fn hunks(mut ops: Vec<Op>, context: usize) -> Vec<Vec<Op>> {
    // Context before the first change and after the last: at most `context`.
    if let Some(first) = ops.first_mut().filter(|op| op.tag == Tag::Equal) {
        let cut = first.old.len().saturating_sub(context);
        first.old.start += cut;
        first.new.start += cut;
    }
    if let Some(last) = ops.last_mut().filter(|op| op.tag == Tag::Equal) {
        let cut = last.old.len().saturating_sub(context);
        last.old.end -= cut;
        last.new.end -= cut;
    }
    // alloc: the hunks of one rendered diff.
    let mut hunks = Vec::new();
    // alloc: as above.
    let mut current = Vec::new();
    for op in ops {
        if op.tag == Tag::Equal && op.old.len() > context.saturating_mul(2) {
            // A long equal run ends this hunk and starts the next. Only one between two changes
            // is this long: the first and the last were trimmed to `context` above.
            let (o, n) = (op.old, op.new);
            current.push(Op {
                tag: Tag::Equal,
                old: o.start..o.start + context,
                new: n.start..n.start + context,
            });
            hunks.push(core::mem::take(&mut current));
            current.push(Op {
                tag: Tag::Equal,
                old: o.end - context..o.end,
                new: n.end - context..n.end,
            });
            continue;
        }
        current.push(op);
    }
    if current.iter().any(|op| op.tag != Tag::Equal) {
        hunks.push(current);
    }
    hunks
}

/// A hunk header's range: `start,len` 1-based, `start` alone for one line, and the line before
/// for an empty range.
struct HunkRange(Range<usize>);

impl core::fmt::Display for HunkRange {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let len = self.0.len();
        match len {
            1 => write!(f, "{}", self.0.start + 1),
            0 => write!(f, "{},0", self.0.start),
            _ => write!(f, "{},{len}", self.0.start + 1),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{MAX_LINES, Search, V, diff, unified};

    #[test]
    fn comparison_budget_is_shared_across_directions() {
        let mut search = Search {
            forward: V { offset: 0, v: Vec::new() },
            backward: V { offset: 0, v: Vec::new() },
            remaining: 7,
        };
        assert_eq!(search.prefix(&["abc"], &["abd"]), Some(0));
        assert_eq!(search.suffix(&["abc"], &["abc"]), None);
    }

    #[test]
    fn failed_search_spends_work_across_files() {
        let mut remaining = 4;
        assert!(diff(&["abc"], &["abd"], &mut remaining).is_none());
        assert_eq!(remaining, 0);
        let mut out = String::new();
        unified(&mut out, "a\nb\n", "a\nc\n", "a", "b", 3, &mut remaining);
        assert!(out.ends_with("-a\n-b\n+a\n+c\n"));
    }

    #[test]
    fn line_index_is_charged_before_an_unaffordable_comparison() {
        let mut remaining = 5;
        let mut out = String::new();
        unified(&mut out, "abc\nx\n", "abc\ny\n", "a", "b", 3, &mut remaining);
        assert_eq!(remaining, 1);
        assert!(out.ends_with("-abc\n-x\n+abc\n+y\n"));
        out.clear();
        unified(&mut out, "a\n", "b\n", "a", "b", 3, &mut remaining);
        assert_eq!(remaining, 1);
        assert!(out.ends_with("-a\n+b\n"));
    }

    #[test]
    fn oversized_line_index_still_renders_the_whole_change() {
        let mut out = String::new();
        unified(&mut out, &"\n".repeat(MAX_LINES), "new", "a", "b", 3, &mut (64 << 20));
        assert!(out.starts_with(&format!("--- a\n+++ b\n@@ -1,{MAX_LINES} +1 @@\n-\n")));
        assert_eq!(out.matches("-\n").count(), MAX_LINES);
        assert!(out.ends_with("+new\n\\ No newline at end of file\n"));
    }

    #[test]
    fn unified_reads_as_diff_u() {
        let mut out = String::new();
        unified(&mut out, "a\nb\nc\n", "a\nx\nc\n", "a/f", "b/f", 3, &mut (64 << 20));
        assert_eq!(out, "--- a/f\n+++ b/f\n@@ -1,3 +1,3 @@\n a\n-b\n+x\n c\n");
        let mut out = String::new();
        unified(&mut out, "old", "new\n", "a/f", "b/f", 3, &mut (64 << 20));
        assert_eq!(
            out,
            "--- a/f\n+++ b/f\n@@ -1 +1 @@\n-old\n\\ No newline at end of file\n+new\n"
        );
        let mut out = String::new();
        unified(&mut out, "same\n", "same\n", "a/f", "b/f", 3, &mut (64 << 20));
        assert_eq!(out, "");
        let line = |i: usize| match i {
            2 => "two\n".to_owned(),
            17 => "seventeen\n".to_owned(),
            _ => format!("{i}\n"),
        };
        let old: String = (0..20).map(|i| format!("{i}\n")).collect();
        let new: String = (0..20).map(line).collect();
        let mut out = String::new();
        unified(&mut out, &old, &new, "a", "b", 3, &mut (64 << 20));
        assert_eq!(
            out,
            "--- a\n+++ b\n@@ -1,6 +1,6 @@\n 0\n 1\n-2\n+two\n 3\n 4\n 5\n\
             @@ -15,6 +15,6 @@\n 14\n 15\n 16\n-17\n+seventeen\n 18\n 19\n"
        );
    }
}
