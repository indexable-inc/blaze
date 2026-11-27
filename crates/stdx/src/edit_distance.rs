//! rustc's edit distance (`compiler/rustc_span/src/edit_distance.rs`, MIT or Apache-2.0) and
//! cargo's case-blind variant and suggestion ([`cargo`]). Diagnostics must suggest what cargo
//! suggests, so every rule, default and tie-break here is theirs.
//!
//! Its only callers are the old layer's cargo reader (blaze-manifest's `cargo` feature) and
//! blaze-resolve, which leave the workspace together (D172), so it goes with them, unconverted.
//! rustc's own suggestion (`find_best_match_for_name` and the substring score) had no caller and
//! is deleted.

use std::cmp;

/// rustc's restricted Damerau-Levenshtein distance (optimal string alignment) between `a` and
/// `b`, counted in code points, or `None` if it is over `limit`.
pub fn edit_distance(a: &str, b: &str, limit: usize) -> Option<usize> {
    if a.is_ascii() && b.is_ascii() {
        return distance(a.as_bytes(), b.as_bytes(), limit);
    }
    // alloc: code points of a non-ASCII name, on a suggestion's (error) path.
    let a: Vec<char> = a.chars().collect();
    // alloc: as above.
    let b: Vec<char> = b.chars().collect();
    distance(&a, &b, limit)
}

/// The distance over code units: bytes when both sides are ASCII (where bytes are code points),
/// else `char`s.
fn distance<T: PartialEq>(a: &[T], b: &[T], limit: usize) -> Option<usize> {
    let (mut a, mut b) = if a.len() < b.len() { (b, a) } else { (a, b) };
    let min_dist = a.len() - b.len();
    if min_dist > limit {
        return None;
    }
    while let (Some((a_first, a_rest)), Some((b_first, b_rest))) =
        (a.split_first(), b.split_first())
        && a_first == b_first
    {
        a = a_rest;
        b = b_rest;
    }
    while let (Some((a_last, a_rest)), Some((b_last, b_rest))) = (a.split_last(), b.split_last())
        && a_last == b_last
    {
        a = a_rest;
        b = b_rest;
    }
    if b.is_empty() {
        return Some(min_dist);
    }
    let width = b.len() + 1;
    // alloc: the table's three rows, one buffer, on a suggestion's (error) path.
    let mut rows = vec![usize::MAX; 3 * width];
    let (mut prev_prev, mut prev, mut current) = (0, width, 2 * width);
    for (j, cell) in rows[prev..prev + width].iter_mut().enumerate() {
        *cell = j;
    }
    for i in 1..=a.len() {
        rows[current] = i;
        for j in 1..=b.len() {
            let substitution_cost = usize::from(a[i - 1] != b[j - 1]);
            let mut cell = cmp::min(
                rows[prev + j] + 1,
                cmp::min(rows[current + j - 1] + 1, rows[prev + j - 1] + substitution_cost),
            );
            // `prev_prev` holds a real row whenever `i > 1`: row 0 after the first rotation.
            if i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                cell = cmp::min(cell, rows[prev_prev + j - 2] + 1);
            }
            rows[current + j] = cell;
        }
        (prev_prev, prev, current) = (prev, current, prev_prev);
    }
    let distance = rows[prev + b.len()];
    (distance <= limit).then_some(distance)
}

/// cargo's "a ... with a similar name exists" suggestions (`src/util/edit_distance.rs` of cargo
/// 1.99.0, 5f94df4789): rustc's distance on lowercased strings, the nearest within 3.
pub mod cargo {
    /// cargo's `edit_distance`: [`super::edit_distance`] of `a` and `b` lowercased.
    pub fn edit_distance(a: &str, b: &str, limit: usize) -> Option<usize> {
        if a.is_ascii()
            && b.is_ascii()
            && !a.bytes().chain(b.bytes()).any(|it| it.is_ascii_uppercase())
        {
            return super::edit_distance(a, b, limit);
        }
        // alloc: cargo lowercases both sides, on an error message's path.
        super::edit_distance(&a.to_lowercase(), &b.to_lowercase(), limit)
    }

    /// cargo's `closest`: the element of `iter` nearest to `choice` within a distance of 3, the
    /// first of the nearest.
    pub fn closest<'a, T>(
        choice: &str,
        iter: impl Iterator<Item = T>,
        key: impl Fn(&T) -> &'a str,
    ) -> Option<T> {
        iter.filter_map(|e| Some((edit_distance(choice, key(&e), 3)?, e)))
            .min_by_key(|t| t.0)
            .map(|t| t.1)
    }

    /// cargo's `closest_msg`: `\n\nhelp: a {kind} with a similar name exists: `x`` or nothing.
    pub fn closest_msg<'a, T>(
        choice: &str,
        iter: impl Iterator<Item = T>,
        key: impl Fn(&T) -> &'a str,
        kind: &str,
    ) -> String {
        match closest(choice, iter, &key) {
            // alloc: cargo's error message, at the edge.
            Some(e) => format!("\n\nhelp: a {kind} with a similar name exists: `{}`", key(&e)),
            // alloc: empty, allocates nothing.
            None => String::new(),
        }
    }
}

#[cfg(test)]
mod tests;
