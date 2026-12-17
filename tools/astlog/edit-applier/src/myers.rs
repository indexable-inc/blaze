//! Myers' O((N+M)D) difference algorithm in linear space ("An O(ND) Difference Algorithm and
//! Its Variations", 1986, section 4b: the middle snake, divide and conquer), and a unified-diff
//! renderer over it for text compared line by line.
//!
//! The edit script is minimal (as few deleted and inserted elements as any script) and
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
#[derive(Debug, Clone, PartialEq, Eq)]
struct Op {
    tag: Tag,
    old: Range<usize>,
    new: Range<usize>,
}

/// The minimal edit script that turns `old` into `new`.
fn diff<T: PartialEq>(old: &[T], new: &[T]) -> Option<Vec<Op>> {
    let max_d = old.len().checked_add(new.len())?.div_ceil(2).checked_add(1)?;
    let mut forward = V::new(max_d)?;
    let mut backward = V::new(max_d)?;
    // alloc: the script the caller asked for.
    let mut ops = Vec::new();
    conquer(old, 0..old.len(), new, 0..new.len(), &mut forward, &mut backward, &mut ops)?;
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
        let (x, y) = middle_snake(old, o.clone(), new, n.clone(), forward, backward)?;
        if !(o.start..=o.end).contains(&x) || !(n.start..=n.end).contains(&y)
            || (x, y) == (o.start, n.start) || (x, y) == (o.end, n.end)
        {
            return None;
        }
        conquer(old, o.start..x, new, n.start..y, forward, backward, ops)?;
        conquer(old, x..o.end, new, y..n.end, forward, backward, ops)?;
    }
    push(ops, Tag::Equal, o.end..o.end + tail, n.end..n.end + tail);
    Some(())
}

/// A point on an optimal path through the middle of the edit graph of `old[o]` and `new[n]`,
/// both non-empty, so that each side is a smaller problem.
fn middle_snake<T: PartialEq>(
    old: &[T],
    o: Range<usize>,
    new: &[T],
    n: Range<usize>,
    forward: &mut V,
    backward: &mut V,
) -> Option<(usize, usize)> {
    let (rows, cols) = (o.len(), n.len());
    let (Ok(height), Ok(width)) = (isize::try_from(rows), isize::try_from(cols)) else {
        return None;
    };
    let delta = height - width;
    let odd = delta & 1 == 1;
    forward.set(1, 0)?;
    backward.set(1, 0)?;
    // Both searches meet by d = ceil((rows + cols) / 2), so the loop always returns.
    let Ok(limit) = isize::try_from(rows.checked_add(cols)?.div_ceil(2)) else {
        return None;
    };
    for d in 0..=limit {
        for k in (-d..=d).rev().step_by(2) {
            let (mut x, y) = forward.step(k, d)?;
            let start = (x, y);
            if x < rows && y < cols {
                x += prefix(old.get(o.start + x..o.end)?, new.get(n.start + y..n.end)?);
            }
            forward.set(k, x)?;
            let other = delta.checked_sub(k)?;
            if odd && other.checked_abs()? < d && x.checked_add(backward.get(other)?)? >= rows {
                return Some((o.start.checked_add(start.0)?, n.start.checked_add(start.1)?));
            }
        }
        for k in (-d..=d).rev().step_by(2) {
            let (mut x, mut y) = backward.step(k, d)?;
            if x < rows && y < cols {
                let run = suffix(old.get(o.start..o.end - x)?, new.get(n.start..n.end - y)?);
                x += run;
                y += run;
            }
            backward.set(k, x)?;
            let other = delta.checked_sub(k)?;
            if !odd && other.checked_abs()? <= d && x.checked_add(forward.get(other)?)? >= rows {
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
        push(ops, Tag::Delete, old.clone(), insert.new.start..insert.new.start);
        push(ops, Tag::Insert, old.end..old.end, insert.new);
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
) {
    if old == new {
        return;
    }
    // alloc: the lines of the two texts, for one diff.
    let old_lines: Vec<&str> = old.split_inclusive('\n').collect();
    // alloc: as above.
    let new_lines: Vec<&str> = new.split_inclusive('\n').collect();
    // If the frontier cannot be represented, a full replacement still
    // describes the exact change without requiring a shortest path.
    let ops = diff(&old_lines, &new_lines).unwrap_or_else(|| {
        let mut replacement = Vec::new();
        let end = old_lines.len();
        push(&mut replacement, Tag::Delete, 0..end, 0..0);
        push(&mut replacement, Tag::Insert, end..end, 0..new_lines.len());
        replacement
    });
    let checkpoint = out.len();
    let mut header = false;
    for hunk in hunks(&ops, context) {
        if !header {
            for (sign, label) in [("--- ", old_label), ("+++ ", new_label)] {
                out.push_str(sign);
                out.push_str(label);
                out.push('\n');
            }
            header = true;
        }
        let (Some(first), Some(last)) = (hunk.first(), hunk.last()) else { continue };
        let old_range = HunkRange(first.old.start..last.old.end);
        let new_range = HunkRange(first.new.start..last.new.end);
        if writeln!(out, "@@ -{old_range} +{new_range} @@").is_err() {
            out.truncate(checkpoint);
            return;
        }
        for op in hunk {
            let (sign, lines) = match op.tag {
                Tag::Equal => (' ', old_lines.get(op.old.clone())),
                Tag::Delete => ('-', old_lines.get(op.old.clone())),
                Tag::Insert => ('+', new_lines.get(op.new.clone())),
            };
            let Some(lines) = lines else {
                out.truncate(checkpoint);
                return;
            };
            for line in lines {
                out.push(sign);
                out.push_str(line);
                if !line.ends_with('\n') {
                    out.push_str("\n\\ No newline at end of file\n");
                }
            }
        }
    }
}

/// The script cut into hunks: each change with up to `context` equal elements either side, and
/// two changes in one hunk when at most `2 * context` equal elements part them.
fn hunks(ops: &[Op], context: usize) -> Vec<Vec<Op>> {
    // alloc: a copy of the script to trim, for one rendered diff.
    let mut ops = ops.to_vec();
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
    use super::*;

    #[test]
    fn unified_reads_as_diff_u() {
        let mut out = String::new();
        unified(&mut out, "a\nb\nc\n", "a\nx\nc\n", "a/f", "b/f", 3);
        assert_eq!(out, "--- a/f\n+++ b/f\n@@ -1,3 +1,3 @@\n a\n-b\n+x\n c\n");
        let mut out = String::new();
        unified(&mut out, "old", "new\n", "a/f", "b/f", 3);
        assert_eq!(out, "--- a/f\n+++ b/f\n@@ -1 +1 @@\n-old\n\\ No newline at end of file\n+new\n");
        let mut out = String::new();
        unified(&mut out, "same\n", "same\n", "a/f", "b/f", 3);
        assert_eq!(out, "");
        let line = |i: usize| match i {
            2 => "two\n".to_owned(),
            17 => "seventeen\n".to_owned(),
            _ => format!("{i}\n"),
        };
        let old: String = (0..20).map(|i| format!("{i}\n")).collect();
        let new: String = (0..20).map(line).collect();
        let mut out = String::new();
        unified(&mut out, &old, &new, "a", "b", 3);
        assert_eq!(
            out,
            "--- a\n+++ b\n@@ -1,6 +1,6 @@\n 0\n 1\n-2\n+two\n 3\n 4\n 5\n\
             @@ -15,6 +15,6 @@\n 14\n 15\n 16\n-17\n+seventeen\n 18\n 19\n"
        );
    }
}
