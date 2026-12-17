//! How far apart two names are, for "did you mean": [`osa_distance_in`], rustc's restricted
//! Damerau-Levenshtein distance (optimal string alignment: insert, delete, substitute, and swap two
//! neighbours, each 1, no substring edited twice) counted in code points, and [`cargo_distance_in`],
//! cargo's, which is the same over both names lowercased. A suggestion must be the one rustc or
//! cargo gives, so the rules and the tie-breaks are theirs (matched against `stdx::edit_distance`,
//! the copy the old layer used, and rustc's own form in the tests).
//!
//! The names are not called Levenshtein's: a swap of neighbours costs 1 here, 2 under Levenshtein.
//!
//! Cost: after trimming common ends, each row visits at most `min(len(b), 2 * limit + 1)` cells
//! over three rows of `len(shorter) + 1` counts, in the allocator the caller hands, plus the code
//! points of both names when either is not ASCII (or, for cargo's, has an upper-case letter). A
//! refused allocation is the caller's [`AllocFailure`], never a guess.

use core::alloc::Allocator;
use core::cmp;

use blaze_own::{AllocFailure, BrandedAlloc, LinearGuard, cap::BrandedVec};

/// rustc's distance between `a` and `b` in code points, `None` when it is over `limit` (which
/// also ends the work early when the lengths alone differ by more). See the module for the cost.
pub fn osa_distance_in<A: Allocator + Clone>(a: &str, b: &str, limit: usize, alloc: A) -> Result<Option<usize>, AllocFailure> {
    if a.is_ascii() && b.is_ascii() {
        return BrandedAlloc::scope(alloc, |cx| distance_in(a.as_bytes(), b.as_bytes(), limit, cx));
    }
    distance_chars_in(a, b, limit, Lower::AsWritten, alloc)
}

/// cargo's distance (`src/util/edit_distance.rs` of cargo 1.99.0): [`osa_distance_in`] of `a` and
/// `b` lowercased as `str::to_lowercase` does, `None` over `limit`. cargo's `closest` asks it with
/// a limit of 3 and keeps the first of the nearest.
///
/// Lowercasing is core's `char::to_lowercase` plus std's one context rule, a capital sigma at the
/// end of a word as `ς`. std decides "end of a word" by Unicode's Cased and Case_Ignorable
/// properties, which core does not expose; here a cased letter is one core calls lower- or
/// upper-case, and a case-ignorable one is the ASCII five (`'` `.` `:` `^` `` ` ``) or a combining
/// mark of U+0300..U+036F. So the one divergence from cargo is a capital sigma next to a titlecase
/// letter or another case-ignorable character, which no crate or feature name has been seen to
/// hold.
pub fn cargo_distance_in<A: Allocator + Clone>(a: &str, b: &str, limit: usize, alloc: A) -> Result<Option<usize>, AllocFailure> {
    let plain = |text: &str| text.is_ascii() && !text.bytes().any(|byte| byte.is_ascii_uppercase());
    if plain(a) && plain(b) {
        return BrandedAlloc::scope(alloc, |cx| distance_in(a.as_bytes(), b.as_bytes(), limit, cx));
    }
    distance_chars_in(a, b, limit, Lower::Lowered, alloc)
}

/// Whether [`distance_chars_in`] lowercases.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Lower {
    AsWritten,
    Lowered,
}

fn distance_chars_in<A: Allocator>(
    a: &str, b: &str, limit: usize, lower: Lower, alloc: A,
) -> Result<Option<usize>, AllocFailure> {
    BrandedAlloc::scope(alloc, |cx| {
        let chars = |text: &str| {
            let buf = BrandedVec::try_with_capacity_in(cx, text.len())?;
            let mut out = LinearGuard::new(buf, |v| v.free(cx));
            for (at, ch) in text.char_indices() {
                if lower == Lower::AsWritten {
                    out.try_push(cx, ch).map_err(|e| e.why)?;
                } else if ch == 'Σ' {
                    let sigma = if word_final(text, at) { 'ς' } else { 'σ' };
                    out.try_push(cx, sigma).map_err(|e| e.why)?;
                } else {
                    for lowered in ch.to_lowercase() {
                        out.try_push(cx, lowered).map_err(|e| e.why)?;
                    }
                }
            }
            Ok::<_, AllocFailure>(out)
        };
        let a = chars(a)?;
        let b = chars(b)?;
        distance_in(a.as_slice(), b.as_slice(), limit, cx)
    })
}

/// std's `map_uppercase_sigma` test, with the properties core lacks approximated (the doc of
/// [`cargo_distance_in`]): a cased letter before `at` and none after the sigma, skipping
/// case-ignorable characters on each side.
fn word_final(text: &str, at: usize) -> bool {
    let after = at + 'Σ'.len_utf8();
    cased_first(text[..at].chars().rev()) && !cased_first(text[after..].chars())
}

fn cased_first(chars: impl Iterator<Item = char>) -> bool {
    let ignorable = |ch: char| matches!(ch, '\'' | '.' | ':' | '^' | '`' | '\u{300}'..='\u{36f}');
    matches!(chars.skip_while(|&ch| ignorable(ch)).next(), Some(ch) if ch.is_lowercase() || ch.is_uppercase())
}

/// The distance over code units (bytes when both are ASCII, else `char`s): stdx's
/// `edit_distance::distance`, three rows in one buffer.
fn distance_in<T: PartialEq, A: Allocator>(
    a: &[T], b: &[T], limit: usize, cx: &BrandedAlloc<'_, A>,
) -> Result<Option<usize>, AllocFailure> {
    let (mut a, mut b) = if a.len() < b.len() { (b, a) } else { (a, b) };
    let min_dist = a.len() - b.len();
    if min_dist > limit {
        return Ok(None);
    }
    while let (Some((a_first, a_rest)), Some((b_first, b_rest))) = (a.split_first(), b.split_first()) {
        if a_first != b_first {
            break;
        }
        a = a_rest;
        b = b_rest;
    }
    while let (Some((a_last, a_rest)), Some((b_last, b_rest))) = (a.split_last(), b.split_last()) {
        if a_last != b_last {
            break;
        }
        a = a_rest;
        b = b_rest;
    }
    if b.is_empty() {
        return Ok(Some(min_dist));
    }
    let width = b.len() + 1;
    let cells = width.checked_mul(3).ok_or(AllocFailure::CapacityOverflow {
        what: "blaze_text::edit rows",
        len: 0,
        additional: usize::MAX,
    })?;
    let buf = BrandedVec::try_from_elem_in(cx, usize::MAX, cells)?;
    let mut guard = LinearGuard::new(buf, |v| v.free(cx));
    let rows = guard.as_mut_slice();
    let (mut prev_prev, mut prev, mut current) = (0, width, 2 * width);
    for (j, cell) in rows[prev..prev + width].iter_mut().enumerate() {
        *cell = j;
    }
    // Every path through (i, j) costs at least |i - j|. A transposition
    // moves diagonally by two, so its predecessor stays inside the band.
    // Poison both edges on each rotation to prevent reading stale cells.
    let outside = a.len() + 1;
    for i in 1..=a.len() {
        let start = i.saturating_sub(limit).max(1);
        let end = i.saturating_add(limit).min(b.len());
        rows[current + start - 1] = if start == 1 { i } else { outside };
        if end < b.len() {
            rows[current + end + 1] = outside;
        }
        for j in start..=end {
            let substitution_cost = usize::from(a[i - 1] != b[j - 1]);
            let mut cell = cmp::min(rows[prev + j] + 1, cmp::min(rows[current + j - 1] + 1, rows[prev + j - 1] + substitution_cost));
            // `prev_prev` holds a real row whenever `i > 1`: row 0 after the first rotation.
            if i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                cell = cmp::min(cell, rows[prev_prev + j - 2] + 1);
            }
            rows[current + j] = cell;
        }
        (prev_prev, prev, current) = (prev, current, prev_prev);
    }
    let distance = rows[prev + b.len()];
    Ok((distance <= limit).then_some(distance))
}

#[cfg(test)]
mod tests {
    use alloc::{string::String as StdString, vec::Vec as StdVec};

    use blaze_own::Alloc;
    use blaze_sim::{Config, Tape};

    use super::{cargo_distance_in, osa_distance_in};

    fn heap() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    fn osa(a: &str, b: &str, limit: usize) -> Option<usize> {
        osa_distance_in(a, b, limit, heap()).ok().expect("the test heap grants")
    }

    fn cargo(a: &str, b: &str, limit: usize) -> Option<usize> {
        cargo_distance_in(a, b, limit, heap()).ok().expect("the test heap grants")
    }

    /// rustc's `edit_distance` as `rustc_span` writes it, the oracle (stdx's tests' copy).
    fn rustc(a: &str, b: &str, limit: usize) -> Option<usize> {
        let a: StdVec<char> = a.chars().collect();
        let b: StdVec<char> = b.chars().collect();
        let (mut a, mut b) = (&a[..], &b[..]);
        if a.len() < b.len() {
            core::mem::swap(&mut a, &mut b);
        }
        let min_dist = a.len() - b.len();
        if min_dist > limit {
            return None;
        }
        while let Some(((b_char, b_rest), (a_char, a_rest))) = b.split_first().zip(a.split_first()) {
            if a_char != b_char {
                break;
            }
            a = a_rest;
            b = b_rest;
        }
        while let Some(((b_char, b_rest), (a_char, a_rest))) = b.split_last().zip(a.split_last()) {
            if a_char != b_char {
                break;
            }
            a = a_rest;
            b = b_rest;
        }
        if b.is_empty() {
            return Some(min_dist);
        }
        let mut prev_prev = alloc::vec![usize::MAX; b.len() + 1];
        let mut prev: StdVec<usize> = (0..=b.len()).collect();
        let mut current = alloc::vec![0; b.len() + 1];
        for i in 1..=a.len() {
            current[0] = i;
            for j in 1..=b.len() {
                let substitution_cost = usize::from(a[i - 1] != b[j - 1]);
                current[j] = core::cmp::min(prev[j] + 1, core::cmp::min(current[j - 1] + 1, prev[j - 1] + substitution_cost));
                if i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                    current[j] = core::cmp::min(current[j], prev_prev[j - 2] + 1);
                }
            }
            [prev_prev, prev, current] = [prev, current, prev_prev];
        }
        let distance = prev[b.len()];
        (distance <= limit).then_some(distance)
    }

    /// The known answers stdx's tests hold, from rustc, cargo and the old layer's linters.
    #[test]
    fn distances_as_rustc_and_cargo_count_them() {
        assert_eq!(osa("kitten", "sitting", usize::MAX), Some(3));
        assert_eq!(osa("ab", "ba", usize::MAX), Some(1));
        assert_eq!(osa("abc", "xyz", 2), None);
        assert_eq!(osa("", "abc", usize::MAX), Some(3));
        assert_eq!(osa("FOO", "FO0", 1), Some(1));
        assert_eq!(osa("kitten", "sitting", 2), None);
        assert_eq!(osa("a", "abcde", 2), None);
        let a = "\nMäry häd ä little lämb\n\nLittle lämb\n";
        let b = "\nMary häd ä little lämb\n\nLittle lämb\n";
        let c = "Mary häd ä little lämb\n\nLittle lämb\n";
        assert_eq!(cargo(a, b, usize::MAX), Some(1));
        assert_eq!(cargo(a, c, usize::MAX), Some(2));
        assert_eq!(cargo(c, b, usize::MAX), Some(1));
        assert_eq!(cargo("CHECK", "check", 0), Some(0));
        assert_eq!(cargo("abcdefgh", "x", 3), None);
        // A capital sigma at a word's end lowercases as std's does.
        assert_eq!(cargo("ΑΣ", "ας", 0), Some(0));
        assert_eq!(cargo("ΣΑ", "σα", 0), Some(0));
    }

    /// A refused allocation is the caller's error, not a distance.
    #[test]
    fn a_refused_table_is_an_error() {
        let refusing = blaze_own::testing::FailAt::at(blaze_own::testing::heap().alloc(), 0);
        assert!(osa_distance_in("kitten", "sitting", usize::MAX, &refusing).is_err());
    }

    /// Names from a small alphabet (near-misses and swaps common), with upper case, a non-ASCII
    /// letter and a capital sigma to reach every path.
    fn name(tape: &Tape) -> StdString {
        tape.text_from("abAB_éΣ", 0..=9, "name")
    }

    #[test]
    fn osa_is_rustcs_and_cargo_is_rustcs_lowercased() {
        blaze_sim::check(Config::DEFAULT, |tape| {
            let (a, b) = (name(tape), name(tape));
            let limit = match tape.below(2, "unlimited") {
                0 => tape.int_in(0..=5usize, "limit"),
                _ => usize::MAX,
            };
            assert_eq!(osa(&a, &b, limit), rustc(&a, &b, limit));
            assert_eq!(cargo(&a, &b, limit), rustc(&a.to_lowercase(), &b.to_lowercase(), limit));
        });
    }
}
