//! Myers' O((N+M)D) text diff in linear space, producing [`Chunk`] slices into the two inputs.
//!
//! Short changed regions are diffed character by character for minimal edit scripts; large
//! changed regions are aligned by line first and each bounded change hunk is refined by
//! character.

use core::ops::{Index, IndexMut, Range};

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

    let mut ops = Vec::new();
    let prefix = common_prefix_bytes(a, b);
    if prefix > 0 {
        push_op(&mut ops, Tag::Equal, 0..prefix, 0..prefix);
    }
    let a_rest = &a[prefix..];
    let b_rest = &b[prefix..];
    let suffix = common_suffix_bytes(a_rest, b_rest);
    let a_mid = &a_rest[..a_rest.len() - suffix];
    let b_mid = &b_rest[..b_rest.len() - suffix];

    if a_mid.is_empty() || b_mid.is_empty() {
        push_op(&mut ops, Tag::Delete, prefix..prefix + a_mid.len(), prefix..prefix);
        push_op(
            &mut ops,
            Tag::Insert,
            prefix + a_mid.len()..prefix + a_mid.len(),
            prefix..prefix + b_mid.len(),
        );
    } else if a_mid.len() + b_mid.len() <= CHAR_DIFF_LIMIT {
        let (a_chars, a_pos) = char_positions(a_mid, prefix);
        let (b_chars, b_pos) = char_positions(b_mid, prefix);
        for op in myers(&a_chars, &b_chars) {
            push_op(
                &mut ops,
                op.tag,
                a_pos[op.old.start]..a_pos[op.old.end],
                b_pos[op.new.start]..b_pos[op.new.end],
            );
        }
    } else {
        diff_lines(a_mid, prefix, b_mid, prefix, &mut ops);
    }

    if suffix > 0 {
        let a_tail = a.len() - suffix;
        let b_tail = b.len() - suffix;
        push_op(&mut ops, Tag::Equal, a_tail..a.len(), b_tail..b.len());
    }

    ops.into_iter()
        .map(|op| match op.tag {
            Tag::Equal => Chunk::Equal(&a[op.old]),
            Tag::Delete => Chunk::Delete(&a[op.old]),
            Tag::Insert => Chunk::Insert(&b[op.new]),
        })
        .collect()
}

fn diff_lines(a_mid: &str, a_off: usize, b_mid: &str, b_off: usize, ops: &mut Vec<Op>) {
    let (a_lines, a_pos) = line_positions(a_mid, a_off);
    let (b_lines, b_pos) = line_positions(b_mid, b_off);
    let line_ops = myers(&a_lines, &b_lines);
    let mut i = 0;
    while i < line_ops.len() {
        if line_ops[i].tag == Tag::Delete
            && line_ops.get(i + 1).is_some_and(|op| op.tag == Tag::Insert)
        {
            let ins = &line_ops[i + 1];
            let del = &line_ops[i];
            let a_start = a_pos[del.old.start];
            let a_end = a_pos[del.old.end];
            let b_start = b_pos[ins.new.start];
            let b_end = b_pos[ins.new.end];
            if (a_end - a_start) + (b_end - b_start) <= CHAR_DIFF_LIMIT {
                diff_chars(
                    &a_mid[a_start - a_off..a_end - a_off],
                    a_start,
                    &b_mid[b_start - b_off..b_end - b_off],
                    b_start,
                    ops,
                );
            } else {
                push_op(ops, Tag::Delete, a_start..a_end, b_start..b_start);
                push_op(ops, Tag::Insert, a_end..a_end, b_start..b_end);
            }
            i += 2;
        } else {
            let op = &line_ops[i];
            push_op(
                ops,
                op.tag,
                a_pos[op.old.start]..a_pos[op.old.end],
                b_pos[op.new.start]..b_pos[op.new.end],
            );
            i += 1;
        }
    }
}

fn diff_chars(a: &str, a_off: usize, b: &str, b_off: usize, ops: &mut Vec<Op>) {
    let prefix = common_prefix_bytes(a, b);
    if prefix > 0 {
        push_op(ops, Tag::Equal, a_off..a_off + prefix, b_off..b_off + prefix);
    }
    let a_rest = &a[prefix..];
    let b_rest = &b[prefix..];
    let suffix = common_suffix_bytes(a_rest, b_rest);
    let a_mid = &a_rest[..a_rest.len() - suffix];
    let b_mid = &b_rest[..b_rest.len() - suffix];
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
    } else {
        let (a_chars, a_pos) = char_positions(a_mid, a_mid_off);
        let (b_chars, b_pos) = char_positions(b_mid, b_mid_off);
        for op in myers(&a_chars, &b_chars) {
            push_op(
                ops,
                op.tag,
                a_pos[op.old.start]..a_pos[op.old.end],
                b_pos[op.new.start]..b_pos[op.new.end],
            );
        }
    }
    if suffix > 0 {
        let a_tail = a_mid_off + a_mid.len();
        let b_tail = b_mid_off + b_mid.len();
        push_op(ops, Tag::Equal, a_tail..a_tail + suffix, b_tail..b_tail + suffix);
    }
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

fn myers<T: PartialEq>(old: &[T], new: &[T]) -> Vec<Op> {
    // Bound both diagonal storage and search on unrelated multiline snapshots.
    // Every character-level hunk still fits in the full search.
    let max_d = (old.len() + new.len()).min(CHAR_DIFF_LIMIT).div_ceil(2) + 1;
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
        Self { offset: max_d as isize, v: vec![0; 2 * max_d + 1] }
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
    let head = prefix(&old[o.start..o.end], &new[n.start..n.end]);
    push_op(ops, Tag::Equal, o.start..o.start + head, n.start..n.start + head);
    o.start += head;
    n.start += head;
    let tail = suffix(&old[o.start..o.end], &new[n.start..n.end]);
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
        conquer(old, o.start..x, new, n.start..y, forward, backward, ops);
        conquer(old, x..o.end, new, y..n.end, forward, backward, ops);
    } else {
        // Above the edit budget, show the whole unmatched region as a replacement.
        let o_end = o.end;
        let n_start = n.start;
        push_op(ops, Tag::Delete, o, n_start..n_start);
        push_op(ops, Tag::Insert, o_end..o_end, n);
    }
    push_op(ops, Tag::Equal, tail_old, tail_new);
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
    let delta = rows as isize - cols as isize;
    let odd = delta & 1 == 1;
    forward[1] = 0;
    backward[1] = 0;
    let limit = forward.offset - 1;
    if delta.abs() > 2 * limit {
        return None;
    }
    for d in 0..=limit {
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
                return Some((o.start + start.0, n.start + start.1));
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
                return Some((o.end - x, n.end - y));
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
        let Some(insert) = ops.pop() else { return };
        let old_end = old.end;
        push_op(ops, Tag::Delete, old, insert.new.start..insert.new.start);
        push_op(ops, Tag::Insert, old_end..old_end, insert.new);
        return;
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
