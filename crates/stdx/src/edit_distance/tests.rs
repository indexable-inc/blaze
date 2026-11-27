use blaze_sim::{Config, Tape};

use super::*;

/// rustc's `edit_distance` as `rustc_span` writes it: the reference the shared implementation is
/// checked against.
mod rustc {
    use std::{cmp, mem};

    pub(super) fn edit_distance(a: &str, b: &str, limit: usize) -> Option<usize> {
        let a: Vec<char> = a.chars().collect();
        let b: Vec<char> = b.chars().collect();
        let (mut a, mut b) = (&a[..], &b[..]);
        if a.len() < b.len() {
            mem::swap(&mut a, &mut b);
        }
        let min_dist = a.len() - b.len();
        if min_dist > limit {
            return None;
        }
        while let Some(((b_char, b_rest), (a_char, a_rest))) = b.split_first().zip(a.split_first())
            && a_char == b_char
        {
            a = a_rest;
            b = b_rest;
        }
        while let Some(((b_char, b_rest), (a_char, a_rest))) = b.split_last().zip(a.split_last())
            && a_char == b_char
        {
            a = a_rest;
            b = b_rest;
        }
        if b.is_empty() {
            return Some(min_dist);
        }
        let mut prev_prev = vec![usize::MAX; b.len() + 1];
        let mut prev: Vec<usize> = (0..=b.len()).collect();
        let mut current = vec![0; b.len() + 1];
        for i in 1..=a.len() {
            current[0] = i;
            let a_idx = i - 1;
            for j in 1..=b.len() {
                let b_idx = j - 1;
                let substitution_cost = usize::from(a[a_idx] != b[b_idx]);
                current[j] = cmp::min(
                    prev[j] + 1,
                    cmp::min(current[j - 1] + 1, prev[j - 1] + substitution_cost),
                );
                if i > 1 && j > 1 && a[a_idx] == b[b_idx - 1] && a[a_idx - 1] == b[b_idx] {
                    current[j] = cmp::min(current[j], prev_prev[j - 2] + 1);
                }
            }
            [prev_prev, prev, current] = [prev, current, prev_prev];
        }
        let distance = prev[b.len()];
        (distance <= limit).then_some(distance)
    }
}

// From `blaze-diagnostics/src/lints/edit_distance.rs`.
#[test]
fn distances_as_rustc_counts_them() {
    assert_eq!(edit_distance("kitten", "sitting", usize::MAX), Some(3));
    assert_eq!(edit_distance("ab", "ba", usize::MAX), Some(1));
    assert_eq!(edit_distance("abc", "xyz", 2), None);
    assert_eq!(edit_distance("", "abc", usize::MAX), Some(3));
}

// From `hir-ty-matchck/src/distance.rs`.
#[test]
fn distances_are_rustcs() {
    assert_eq!(edit_distance("FOO", "FOO", 1), Some(0));
    assert_eq!(edit_distance("FOO", "FO0", 1), Some(1));
    assert_eq!(edit_distance("ab", "ba", 1), Some(1));
    assert_eq!(edit_distance("kitten", "sitting", 3), Some(3));
    assert_eq!(edit_distance("kitten", "sitting", 2), None);
    assert_eq!(edit_distance("a", "abcde", 2), None);
}

// From cargo's `test_edit_distance` (`blaze-resolve/src/edit_distance.rs`).
#[test]
fn cargo_distances() {
    let a = "\nMäry häd ä little lämb\n\nLittle lämb\n";
    let b = "\nMary häd ä little lämb\n\nLittle lämb\n";
    let c = "Mary häd ä little lämb\n\nLittle lämb\n";
    assert_eq!(cargo::edit_distance(a, b, usize::MAX), Some(1));
    assert_eq!(cargo::edit_distance(b, a, usize::MAX), Some(1));
    assert_eq!(cargo::edit_distance(a, c, usize::MAX), Some(2));
    assert_eq!(cargo::edit_distance(c, a, usize::MAX), Some(2));
    assert_eq!(cargo::edit_distance(b, c, usize::MAX), Some(1));
    assert_eq!(cargo::edit_distance(c, b, usize::MAX), Some(1));
    assert_eq!(cargo::edit_distance("ab", "ba", usize::MAX), Some(1));
    assert_eq!(cargo::edit_distance("CHECK", "check", 0), Some(0));
    assert_eq!(cargo::edit_distance("abcdefgh", "x", 3), None);
}

// From `blaze-resolve/src/edit_distance.rs`.
#[test]
fn cargo_suggestion() {
    let names = ["default", "std", "serde"];
    assert_eq!(
        cargo::closest_msg("serd", names.iter(), |n| n, "feature"),
        "\n\nhelp: a feature with a similar name exists: `serde`"
    );
    assert_eq!(cargo::closest_msg("tokio-full", names.iter(), |n| n, "feature"), "");
}

/// Names from a small alphabet (so that near-misses and transpositions are common), with upper
/// case and a non-ASCII letter to reach both paths.
fn name(tape: &Tape) -> String {
    tape.text_from("abAB_éΣ", 0..=9, "name")
}

#[test]
fn distance_is_rustcs() {
    blaze_sim::check(Config::DEFAULT, |tape| {
        let a = name(tape);
        let b = name(tape);
        let limit = match tape.below(2, "unlimited") {
            0 => tape.int_in(0..=5usize, "limit"),
            _ => usize::MAX,
        };
        assert_eq!(edit_distance(&a, &b, limit), rustc::edit_distance(&a, &b, limit));
    });
}

#[test]
fn cargo_distance_is_rustcs_lowercased() {
    blaze_sim::check(Config::DEFAULT, |tape| {
        let a = name(tape);
        let b = name(tape);
        let limit = tape.int_in(0..=5usize, "limit");
        assert_eq!(
            cargo::edit_distance(&a, &b, limit),
            rustc::edit_distance(&a.to_lowercase(), &b.to_lowercase(), limit)
        );
    });
}
