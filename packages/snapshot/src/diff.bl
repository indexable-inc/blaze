//! Myers' O((N+M)D) text diff in linear space, producing [`Chunk`] slices into the two inputs.
//!
//! Short changed regions are diffed character by character for minimal edit scripts; large
//! changed regions are aligned by line first and each bounded change hunk is refined by
//! character.

use core::ops::Range;

/// Byte-length ceiling below which a changed region is diffed character by character.
const CHAR_DIFF_LIMIT: usize = 4096;

/// One piece of a text diff: unchanged text from both inputs, text deleted from the left input,
/// or text inserted in the right input.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum Chunk<'a> {
    Equal(&'a str),
    Delete(&'a str),
    Insert(&'a str),
}

/// Computes a diff between `a` (left/expected) and `b` (right/actual).
///
/// The returned chunks are non-empty, canonical (no adjacent chunks share a variant, and deletes
/// precede inserts), and reconstruct `a` from `Equal`+`Delete` and `b` from `Equal`+`Insert`.
pub fn diff<'a>(a: &'a str, b: &'a str) -> Vec<Chunk<'a>> {
    if a == b {
        return if a.is_empty() { Vec::new() } else { vec![Chunk::Equal(a)] };
    }
    if a.is_empty() {
        return vec![Chunk::Insert(b)];
    }
    if b.is_empty() {
        return vec![Chunk::Delete(a)];
    }

    // As with edit-budget exhaustion, a failed mapping must still reconstruct
    // both inputs. Never display a partial diff or cut through a UTF-8 scalar.
    let mut ops = Vec::new();
    let chunks = diff_region(a, 0, b, 0, &mut ops).and_then(|()| {
        ops.into_iter()
            .map(|op| match op.tag {
                Tag::Equal => a.get(op.old).map(Chunk::Equal),
                Tag::Delete => a.get(op.old).map(Chunk::Delete),
                Tag::Insert => b.get(op.new).map(Chunk::Insert),
            })
            .collect::<Option<Vec<_>>>()
    });
    chunks.unwrap_or_else(|| {
        use std::io::Write;
        // A closed stderr must not prevent the caller from receiving both inputs intact.
        let _ = writeln!(std::io::stderr().lock(), "invalid diff range, showing full replacement");
        vec![Chunk::Delete(a), Chunk::Insert(b)]
    })
}

fn byte_range(pos: &[usize], range: Range<usize>) -> Option<Range<usize>> {
    Some(*pos.get(range.start)?..*pos.get(range.end)?)
}

fn diff_lines(a_mid: &str, a_off: usize, b_mid: &str, b_off: usize, ops: &mut Vec<Op>) -> Option<()> {
    let (a_lines, a_pos) = line_positions(a_mid, a_off);
    let (b_lines, b_pos) = line_positions(b_mid, b_off);
    let mut line_ops = myers(&a_lines, &b_lines)?.into_iter().peekable();
    while let Some(op) = line_ops.next() {
        let old = byte_range(&a_pos, op.old)?;
        if op.tag == Tag::Delete && line_ops.peek().is_some_and(|next| next.tag == Tag::Insert) {
            let new = byte_range(&b_pos, line_ops.next()?.new)?;
            if old.len() + new.len() <= CHAR_DIFF_LIMIT {
                diff_region(
                    a_mid.get(old.start.checked_sub(a_off)?..old.end.checked_sub(a_off)?)?,
                    old.start,
                    b_mid.get(new.start.checked_sub(b_off)?..new.end.checked_sub(b_off)?)?,
                    new.start,
                    ops,
                )?;
            } else {
                let end = old.end;
                push_op(ops, Tag::Delete, old, new.start..new.start);
                push_op(ops, Tag::Insert, end..end, new);
            }
        } else {
            push_op(ops, op.tag, old, byte_range(&b_pos, op.new)?);
        }
    }
    Some(())
}

fn diff_region(a: &str, a_off: usize, b: &str, b_off: usize, ops: &mut Vec<Op>) -> Option<()> {
    let prefix = common_prefix_bytes(a, b);
    if prefix > 0 {
        push_op(ops, Tag::Equal, a_off..a_off + prefix, b_off..b_off + prefix);
    }
    let a_rest = a.get(prefix..)?;
    let b_rest = b.get(prefix..)?;
    let suffix = common_suffix_bytes(a_rest, b_rest);
    let a_mid = a_rest.get(..a_rest.len().checked_sub(suffix)?)?;
    let b_mid = b_rest.get(..b_rest.len().checked_sub(suffix)?)?;
    let a_mid_off = a_off + prefix;
    let b_mid_off = b_off + prefix;
    if a_mid.is_empty() || b_mid.is_empty() {
        push_op(ops, Tag::Delete, a_mid_off..a_mid_off + a_mid.len(), b_mid_off..b_mid_off);
        push_op(
            ops,
            Tag::Insert,
            a_mid_off + a_mid.len()..a_mid_off + a_mid.len(),
            b_mid_off..b_mid_off + b_mid.len(),
        );
    } else if a_mid.len() + b_mid.len() > CHAR_DIFF_LIMIT {
        // Line alignment only refines hunks within the limit, so it cannot recurse again.
        diff_lines(a_mid, a_mid_off, b_mid, b_mid_off, ops)?;
    } else {
        let (a_chars, a_pos) = char_positions(a_mid, a_mid_off);
        let (b_chars, b_pos) = char_positions(b_mid, b_mid_off);
        for op in myers(&a_chars, &b_chars)? {
            push_op(ops, op.tag, byte_range(&a_pos, op.old)?, byte_range(&b_pos, op.new)?);
        }
    }
    if suffix > 0 {
        let a_tail = a_mid_off + a_mid.len();
        let b_tail = b_mid_off + b_mid.len();
        push_op(ops, Tag::Equal, a_tail..a_tail + suffix, b_tail..b_tail + suffix);
    }
    Some(())
}

fn common_prefix_bytes(a: &str, b: &str) -> usize {
    let mut len = 0;
    for (ca, cb) in a.chars().zip(b.chars()) {
        if ca != cb {
            break;
        }
        len += ca.len_utf8();
    }
    len
}

fn common_suffix_bytes(a: &str, b: &str) -> usize {
    let mut len = 0;
    for (ca, cb) in a.chars().rev().zip(b.chars().rev()) {
        if ca != cb {
            break;
        }
        len += ca.len_utf8();
    }
    len
}

fn char_positions(s: &str, base: usize) -> (Vec<char>, Vec<usize>) {
    let mut chars = Vec::new();
    let mut pos = Vec::new();
    for (byte_idx, ch) in s.char_indices() {
        chars.push(ch);
        pos.push(base + byte_idx);
    }
    pos.push(base + s.len());
    (chars, pos)
}

fn line_positions(s: &str, base: usize) -> (Vec<&str>, Vec<usize>) {
    let mut lines = Vec::new();
    let mut pos = Vec::new();
    let mut offset = base;
    for line in s.split_inclusive('\n') {
        pos.push(offset);
        lines.push(line);
        offset += line.len();
    }
    pos.push(offset);
    debug_assert_eq!(offset, base + s.len());
    (lines, pos)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Tag {
    Equal,
    Delete,
    Insert,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Op {
    tag: Tag,
    old: Range<usize>,
    new: Range<usize>,
}

fn myers<T: PartialEq>(old: &[T], new: &[T]) -> Option<Vec<Op>> {
    // Bound both diagonal storage and search on unrelated multiline snapshots.
    // Every character-level hunk still fits in the full search.
    let budget = old.len().saturating_add(new.len()).min(CHAR_DIFF_LIMIT);
    let max_d = budget / 2 + budget % 2 + 1;
    let mut forward = V::new(max_d);
    let mut backward = V::new(max_d);
    let mut ops = Vec::new();
    conquer(old, 0..old.len(), new, 0..new.len(), &mut forward, &mut backward, &mut ops)?;
    Some(ops)
}

struct V {
    offset: usize,
    v: Vec<usize>,
}

impl V {
    fn new(max_d: usize) -> Self {
        // max_d is bounded by ceil(CHAR_DIFF_LIMIT / 2) + 1.
        Self { offset: max_d, v: vec![0; 2 * max_d + 1] }
    }

    fn get(&self, k: isize) -> Option<usize> {
        self.v.get(self.offset.checked_add_signed(k)?).copied()
    }

    fn set(&mut self, k: isize, x: usize) -> Option<()> {
        *self.v.get_mut(self.offset.checked_add_signed(k)?)? = x;
        Some(())
    }

    fn advance(&self, k: isize, d: isize) -> Option<(usize, usize)> {
        let x = if k == -d || (k != d && self.get(k - 1)? < self.get(k + 1)?) {
            self.get(k + 1)?
        } else {
            self.get(k - 1)?.checked_add(1)?
        };
        Some((x, x.checked_add_signed(-k)?))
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
    push_op(ops, Tag::Equal, o.start..o.start + head, n.start..n.start + head);
    o.start += head;
    n.start += head;
    let tail = suffix(old.get(o.clone())?, new.get(n.clone())?);
    o.end -= tail;
    n.end -= tail;
    let tail_old = o.end..o.end + tail;
    let tail_new = n.end..n.end + tail;
    let split = if o.is_empty() || n.is_empty() {
        None
    } else {
        middle_snake(old, &o, new, &n, forward, backward)
    };
    if let Some((x, y)) = split {
        conquer(old, o.start..x, new, n.start..y, forward, backward, ops)?;
        conquer(old, x..o.end, new, y..n.end, forward, backward, ops)?;
    } else {
        // Above the edit budget, show the whole unmatched region as a replacement.
        let o_end = o.end;
        let n_start = n.start;
        push_op(ops, Tag::Delete, o, n_start..n_start);
        push_op(ops, Tag::Insert, o_end..o_end, n);
    }
    push_op(ops, Tag::Equal, tail_old, tail_new);
    Some(())
}

fn middle_snake<T: PartialEq>(
    old: &[T],
    o: &Range<usize>,
    new: &[T],
    n: &Range<usize>,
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
    let Ok(limit) = isize::try_from(forward.offset.checked_sub(1)?) else {
        return None;
    };
    if delta.abs() > 2 * limit {
        return None;
    }
    // Only split at a point inside the grid that shrinks both recursive problems.
    let split = |x: usize, y: usize| {
        if x > rows || y > cols || (x == 0 && y == 0) || (x == rows && y == cols) {
            return None;
        }
        Some((o.start + x, n.start + y))
    };
    for d in 0..=limit {
        for k in (-d..=d).rev().step_by(2) {
            let (mut x, y) = forward.advance(k, d)?;
            let start = (x, y);
            if x < rows && y < cols {
                x += prefix(old.get(o.start + x..o.end)?, new.get(n.start + y..n.end)?);
            }
            forward.set(k, x)?;
            if odd && (k - delta).abs() < d && backward.get(delta - k)? >= rows.saturating_sub(x) {
                return split(start.0, start.1);
            }
        }
        for k in (-d..=d).rev().step_by(2) {
            let (mut x, mut y) = backward.advance(k, d)?;
            if x < rows && y < cols {
                let run = suffix(old.get(o.start..o.end - x)?, new.get(n.start..n.end - y)?);
                x += run;
                y += run;
            }
            backward.set(k, x)?;
            if !odd && (k - delta).abs() <= d && forward.get(delta - k)? >= rows.saturating_sub(x) {
                return split(rows.checked_sub(x)?, cols.checked_sub(y)?);
            }
        }
    }
    None
}

fn push_op(ops: &mut Vec<Op>, tag: Tag, old: Range<usize>, new: Range<usize>) {
    if old.is_empty() && new.is_empty() {
        return;
    }
    if tag == Tag::Delete && ops.last().is_some_and(|last| last.tag == Tag::Insert) {
        if let Some(insert) = ops.pop() {
            let old_end = old.end;
            push_op(ops, Tag::Delete, old, insert.new.start..insert.new.start);
            push_op(ops, Tag::Insert, old_end..old_end, insert.new);
            return;
        }
    }
    if let Some(last) = ops.last_mut().filter(|last| last.tag == tag) {
        debug_assert_eq!(last.old.end, old.start);
        debug_assert_eq!(last.new.end, new.start);
        last.old.end = old.end;
        last.new.end = new.end;
        return;
    }
    ops.push(Op { tag, old, new });
}

#[cfg(test)]
mod tests {
    use blaze_sim::Config;

    use super::{CHAR_DIFF_LIMIT, Chunk, diff};

    fn lcs_chars(a: &str, b: &str) -> usize {
        let a: Vec<char> = a.chars().collect();
        let b: Vec<char> = b.chars().collect();
        let mut table = vec![vec![0usize; b.len() + 1]; a.len() + 1];
        for i in (0..a.len()).rev() {
            for j in (0..b.len()).rev() {
                table[i][j] = if a[i] == b[j] {
                    table[i + 1][j + 1] + 1
                } else {
                    table[i + 1][j].max(table[i][j + 1])
                };
            }
        }
        table[0][0]
    }

    fn verify_invariants(a: &str, b: &str, chunks: &[Chunk<'_>]) {
        let mut left = String::new();
        let mut right = String::new();
        for chunk in chunks {
            match *chunk {
                Chunk::Equal(s) => {
                    assert!(!s.is_empty(), "empty Equal chunk");
                    left.push_str(s);
                    right.push_str(s);
                }
                Chunk::Delete(s) => {
                    assert!(!s.is_empty(), "empty Delete chunk");
                    left.push_str(s);
                }
                Chunk::Insert(s) => {
                    assert!(!s.is_empty(), "empty Insert chunk");
                    right.push_str(s);
                }
            }
        }
        assert_eq!(left, a, "Equal+Delete must reconstruct left");
        assert_eq!(right, b, "Equal+Insert must reconstruct right");
        for pair in chunks.windows(2) {
            assert_ne!(
                core::mem::discriminant(&pair[0]),
                core::mem::discriminant(&pair[1]),
                "adjacent chunks must not share a variant: {chunks:?}"
            );
            assert!(
                !(matches!(pair[0], Chunk::Insert(_)) && matches!(pair[1], Chunk::Delete(_))),
                "Delete must precede Insert: {chunks:?}"
            );
        }
    }

    #[test]
    fn diff_basic_and_utf8_cases() {
        assert_eq!(diff("", ""), Vec::<Chunk<'_>>::new());
        assert_eq!(diff("same", "same"), vec![Chunk::Equal("same")]);
        assert_eq!(diff("", "added"), vec![Chunk::Insert("added")]);
        assert_eq!(diff("gone", ""), vec![Chunk::Delete("gone")]);
        assert_eq!(
            diff("hello world", "hello rust"),
            vec![
                Chunk::Equal("hello "),
                Chunk::Delete("wo"),
                Chunk::Equal("r"),
                Chunk::Delete("ld"),
                Chunk::Insert("ust"),
            ]
        );
        let a = "αβγ🦀δ";
        let b = "αβλ🦀ε";
        let chunks = diff(a, b);
        verify_invariants(a, b, &chunks);
        assert_eq!(
            chunks,
            vec![
                Chunk::Equal("αβ"),
                Chunk::Delete("γ"),
                Chunk::Insert("λ"),
                Chunk::Equal("🦀"),
                Chunk::Delete("δ"),
                Chunk::Insert("ε"),
            ]
        );
    }

    #[test]
    fn diff_large_multiline_inputs_refine_changed_hunks() {
        let mut a = String::new();
        let mut b = String::new();
        let lines = (CHAR_DIFF_LIMIT / 10) + 100;
        for i in 0..lines {
            if i == 10 {
                a.push_str("line 0010 old value\n");
                b.push_str("line 0010 new value\n");
            } else if i == lines - 10 {
                a.push_str("tail line alpha\n");
                b.push_str("tail line omega\n");
            } else {
                let line = format!("unchanged line {i:05}\n");
                a.push_str(&line);
                b.push_str(&line);
            }
        }
        let chunks = diff(&a, &b);
        verify_invariants(&a, &b, &chunks);
        assert!(chunks.contains(&Chunk::Delete("old")));
        assert!(chunks.contains(&Chunk::Insert("new")));
        assert!(chunks.contains(&Chunk::Delete("alph")));
        assert!(chunks.contains(&Chunk::Insert("omeg")));
    }

    #[test]
    fn format_diff_renders_ansi_colors() {
        let chunks = diff("foo bar", "foo baz");
        assert_eq!(
            crate::format_diff(chunks),
            "foo ba\x1b[41mr\x1b[0m\x1b[K\x1b[42mz\x1b[0m\x1b[K"
        );
    }

    #[test]
    fn diff_is_canonical_and_minimal_on_utf8_strings() {
        blaze_sim::check(Config::cases(500), |tape| {
            let a = tape.text_from("ab\nλ🦀", 0..=10, "left");
            let b = tape.text_from("ab\nλ🦀", 0..=10, "right");
            let chunks = diff(&a, &b);
            verify_invariants(&a, &b, &chunks);
            let changed: usize = chunks
                .iter()
                .map(|c| match *c {
                    Chunk::Equal(_) => 0,
                    Chunk::Delete(s) | Chunk::Insert(s) => s.chars().count(),
                })
                .sum();
            let expected = a.chars().count() + b.chars().count() - 2 * lcs_chars(&a, &b);
            assert_eq!(changed, expected, "minimal edit script for {a:?} -> {b:?}: {chunks:?}");
        });
    }
}
