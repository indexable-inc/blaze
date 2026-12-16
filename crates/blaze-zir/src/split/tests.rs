//! `resplit` and `join` against `split_top_level`: random files of top-level snippets (braces
//! in strings, comments, raw strings, nested groups), random edits, and random chunk starts.
//! The oracle must also catch the planted resplit bug.

use core::fmt::Write;

use blaze_own::{Alloc, cap::{String, Vec}, testing::heap};
use blaze_sim::{Broke, Config, Tape};

use super::{Part, Plant, join, part_digest, resplit_in, speculate, split_top_level};
use crate::chunk_split::{SplitConfig, split_source_chunks_with};
use crate::scratch::{Guarded, string, vector};

#[test]
fn both_scanners_keep_continuations_and_cut_after_complete_items() {
    let alloc = heap().alloc();
    let cfg = SplitConfig { threshold_bytes: 0, target_chunk_bytes: 1 };
    for text in [
        "fn f<T>() -> ty!{} where T: Copy {} fn next() {}",
        "fn f() -> ty! /* gap */ {} using alloc: Alloc<'_> {} fn next() {}",
        "const C: u8 = if true { 1 } else { 2 }; fn next() {}",
        "fn diverge() -> ! { loop {} } fn next() {}",
        "/// doc\n#[cfg(x)] m::emit!{} fn next() {}",
    ] {
        let parts = with alloc = alloc { split_top_level(text) };
        assert_eq!(parts.len(), 2, "{text}");
        assert_eq!(&text[parts[1].to_usize()], " fn next() {}", "{text}");
        let plan = with alloc = alloc { split_source_chunks_with(text, cfg) };
        let Ok(plan) = plan else { panic!("small valid fixture: {text}") };
        assert!(!plan.is_fast_path());
        assert_eq!(plan.chunks(), &parts[..], "{text}");
    }
}

#[test]
fn raw_identifier_macro_between_functions_has_both_cuts() {
    let text = "fn a() {}\nr#m!{}\nfn next() {}";
    let alloc = heap().alloc();
    let parts = with alloc = alloc { split_top_level(text) };
    assert_eq!(parts.len(), 3);
    assert_eq!(&text[parts[0].to_usize()], "fn a() {}");
    assert_eq!(&text[parts[1].to_usize()], "\nr#m!{}");
    assert_eq!(&text[parts[2].to_usize()], "\nfn next() {}");

    let cfg = SplitConfig { threshold_bytes: 0, target_chunk_bytes: 1 };
    let plan = with alloc = alloc { split_source_chunks_with(text, cfg) };
    let Ok(plan) = plan else { panic!("valid raw identifier macro") };
    assert_eq!(plan.chunks(), &parts[..]);
}

#[test]
fn inner_docs_and_attributes_preserve_standalone_macro_cuts() {
    for text in [
        "//! docs\nm!{}\nn!{}\nfn next() {}",
        "/*! docs */\nm!{}\nn!{}\nfn next() {}",
        "#![cfg(all(x, y))]\nm!{}\nn!{}\nfn next() {}",
    ] {
        let parts = with alloc = heap().alloc() { split_top_level(text) };
        assert_eq!(parts.len(), 3, "{text}");
        assert_eq!(&text[parts[1].to_usize()], "\nn!{}", "{text}");
        assert_eq!(&text[parts[2].to_usize()], "\nfn next() {}", "{text}");
    }
}

const SNIPPETS: [&str; 18] = [
    "fn a() { let s = \"}\"; }\n",
    "struct S { a: u8 }\n",
    "impl S { fn f(&self) -> u8 { /* } */ 1 } }\n",
    "mod m { fn g() {} }\n",
    "const C: u8 = { 1 };\n",
    "// a comment with { a brace\n",
    "#[cfg(x)]\nfn b() {}\n",
    "/// doc\nenum E { A, B }\n",
    "macro_rules! m { () => { } }\n",
    "static T: &str = \"{\";\n",
    "use a::b;\n",
    "fn r() -> &'static str { r#\"}\"# }\n",
    "type U = [u8; { 2 }];\n",
    "m! { x }\n",
    "fn c() { 'a: loop { break 'a; } }\n",
    "fn d() -> char { '{' }\n",
    "fn \u{e9}() { \"\u{e9}\" }\n",
    "struct P(u8);\n",
];

const FRAGMENTS: [&str; 14] = [
    "}",
    "{",
    "\"",
    "/*",
    "*/",
    "fn z() {}\n",
    ";",
    "// c\n",
    "x",
    "#",
    "!",
    "\n",
    "'",
    "struct Q;\n",
];

fn file<'a>(tape: &Tape) -> Guarded<'a, String> using alloc: Alloc<'a> {
    let mut text = string(alloc);
    for snippet in
        tape.vec(0..=12, "snippets", |tape| *tape.pick(&SNIPPETS, "snippet").expect("snippets"))
    {
        text.push_str(snippet);
    }
    text
}

/// A char boundary of `text` at or after `at`.
fn boundary(text: &str, mut at: usize) -> usize {
    at = at.min(text.len());
    while !text.is_char_boundary(at) {
        at += 1;
    }
    at
}

/// Where an edit goes: anywhere, at a cut, inside a string, or inside a comment.
fn place(tape: &Tape, text: &str) -> usize using alloc: Alloc<'_> {
    let kind = tape.below(5, "where");
    if kind == 4 {
        return boundary(text, tape.index(text.len() + 1, "anywhere"));
    }
    let mut choices = vector::<usize>(alloc);
    if kind == 0 {
        super::serial_ranges(text, |range| with alloc = alloc {
            choices.push(usize::try_from(range.start).expect("small"));
        });
    } else {
        let needle = ["\"", "/*", "//"][usize::try_from(kind - 1).expect("below 4")];
        choices.extend_from_iter(text.match_indices(needle).map(|(at, _)| at + needle.len()));
    }
    let at = match tape.pick(&choices, "at") {
        Some(&at) => at,
        None => tape.index(text.len() + 1, "anywhere"),
    };
    boundary(text, at)
}

fn edit<'a>(tape: &Tape, text: &str) -> Guarded<'a, String> using alloc: Alloc<'a> {
    let at = place(tape, text);
    let fragment = *tape.pick(&FRAGMENTS, "fragment").expect("fragments");
    let cut_to = boundary(text, at + tape.index(8, "length"));
    let mut out = string(alloc);
    let kind = tape.below(3, "edit");
    out.push_str(&text[..at]);
    if kind != 1 {
        out.push_str(fragment);
    }
    let suffix = if kind == 0 { at } else { cut_to };
    out.push_str(&text[suffix..]);
    out
}

fn parts<'a>(text: &str) -> Guarded<'a, Vec<Part>> using alloc: Alloc<'a> {
    let mut parts = vector::<Part>(alloc);
    super::serial_ranges(text, |range| with alloc = alloc {
        parts.push(Part {
            range,
            digest: part_digest(&text.as_bytes()[range.to_usize()]),
        });
    });
    parts
}

fn resplit_equals_split(tape: &Tape, plant: Plant) -> Result<(), Broke> {
    with alloc = heap().alloc() { check_resplit(tape, plant) }
}

fn check_resplit(tape: &Tape, plant: Plant) -> Result<(), Broke> using alloc: Alloc<'_> {
    let before = file(tape);
    let mut after = edit(tape, &before);
    if tape.coin("two edits") {
        after = edit(tape, &after);
    }
    let prev = parts(&before);
    let made = resplit_in(&before, &prev, &after, plant);
    let want = parts(&after);
    if made.parts[..] != want[..] {
        let mut why = string(alloc);
        write!(
            why,
            "resplit differs from split_top_level:\nbefore {:?}\nafter {:?}\nresplit {:?}\nsplit {:?}",
            &before[..],
            &after[..],
            &made.parts[..],
            &want[..]
        ).expect("format resplit mismatch");
        return Err(Broke::oracle(&why[..]));
    }
    Ok(())
}

/// The invariant: a resplit after any edit is the split of the new text, digests and all.
#[test]
fn resplit_equals_split_after_random_edits() {
    blaze_sim::check(Config::cases(2000), |tape| resplit_equals_split(tape, Plant::Clean));
}

/// A resplit that keeps the old parts after the edit when its scan met no old cut (an unclosed
/// brace moved every later cut) is wrong; the oracle must say so.
#[test]
fn the_oracle_catches_a_suffix_kept_unsynced() {
    blaze_sim::control(
        Config::cases(2000),
        Plant::Clean,
        Plant::KeepSuffixUnsynced,
        "resplit differs",
        resplit_equals_split,
    );
}

/// `join` of speculative scans from any starts (char boundaries, mid-token too) is the split.
fn joined_equals_split(text: &str, starts: &[u32]) -> Result<(), Broke> using alloc: Alloc<'_> {
    let len = u32::try_from(text.len()).expect("small");
    let mut chunks = vector::<super::Speculated<'_>>(alloc);
    chunks.reserve(starts.len());
    for (at, &start) in starts.iter().enumerate() {
        chunks.push(speculate(text, start, starts.get(at + 1).copied().unwrap_or(len)));
    }
    let (joined, _) = join(text, &chunks);
    let want = split_top_level(text);
    if joined[..] != want[..] {
        let mut why = string(alloc);
        write!(
            why,
            "join differs from split_top_level at starts {starts:?}:\n{text:?}\n{:?}\n{:?}",
            &joined[..],
            &want[..]
        ).expect("format join mismatch");
        return Err(Broke::oracle(&why[..]));
    }
    Ok(())
}

#[test]
fn join_equals_split_from_any_starts() {
    let alloc = heap().alloc();
    blaze_sim::check(Config::cases(2000), |tape| with alloc = alloc {
        let text = file(tape);
        let mut starts = vector::<u32>(alloc);
        starts.push(0u32);
        for _ in 0..tape.below(6, "chunks") {
            starts.push(
                u32::try_from(boundary(&text, tape.index(text.len() + 1, "start"))).expect("small"),
            );
        }
        starts.sort_unstable();
        let mut kept = 1;
        for i in 1..starts.len() {
            let start = starts[i];
            if start != starts[kept - 1] {
                starts[kept] = start;
                kept += 1;
            }
        }
        starts.truncate(kept);
        joined_equals_split(&text, &starts)
    });
}
