//! `resplit` and `join` against `split_top_level`: random files of top-level snippets (braces
//! in strings, comments, raw strings, nested groups), random edits, and random chunk starts.
//! The oracle must also catch the planted resplit bug.

use core::fmt::Write;

use blaze_lex::{SkipOptions, Token, TokenKind};
use blaze_own::{Alloc, cap::{String, Vec}, testing::heap};
use blaze_sim::{Broke, Config, Tape};

use super::{
    Part, Plant, join, join_with, part_digest, resplit_in, resplit_with, speculate, speculate_with,
    split_top_level, split_top_level_with,
};
use crate::chunk_split::{SplitConfig, split_source_chunks_with};
use crate::scratch::{Guarded, string, vector};

#[test]
fn literal_rules_apply_in_brace_groups_and_at_top_level() {
    let alloc = heap().alloc();
    for (text, options) in [
        (r#"m!(c"}"); fn b() {}"#, SkipOptions::RUST_2015),
        (r#"m!(cr"}"); fn b() {}"#, SkipOptions::RUST_2015),
        (r#"m!(cr#"}"); fn b() {}"#, SkipOptions::RUST_2015),
        (r#"fn a() { m!(cr#"}"); } fn b() {}"#, SkipOptions::RUST_2015),
        (r##"m!(f"{k#re#"x"}"#}"); fn b() {}"##, SkipOptions::CURRENT),
        ("m!('r#a); fn b() {}", SkipOptions::RUST_2015),
        (r##"m!(re#"}"#); fn b() {}"##, SkipOptions::RUST_2021),
        (r##"m!(re#"}"#); fn b() {}"##, SkipOptions::CURRENT),
        (r##"m!(re#"["}]"#); fn b() {}"##, SkipOptions::CURRENT),
        (r#"fn a() { f"{f"{ "{" }"}" } fn b() {}"#, SkipOptions::RUST_2021),
        (r#"const C: T = f"{f"{ "{" }"}"; fn b() {}"#, SkipOptions::RUST_2021),
        (r#"m!(f"{f"{ "{" }"}"); fn b() {}"#, SkipOptions::CURRENT),
    ] {
        let ranges = with alloc = alloc { split_top_level_with(text, options) };
        assert_eq!(ranges.len(), 2, "{text}");
        assert_eq!(&text[ranges[1].to_usize()], " fn b() {}", "{text}");
    }
}

#[test]
fn prefix_recovery_preserves_item_boundaries_by_edition() {
    let forced = r##"m!(k#r#"a" ); fn fake() {} "#); fn b() {}"##;
    let guarded = r#"m!(#"{"); fn b() {}"#;
    with alloc = heap().alloc() {
        for options in [SkipOptions::RUST_2015, SkipOptions::RUST_2021, SkipOptions::CURRENT] {
            let parts = split_top_level_with(forced, options);
            assert_eq!(parts.len(), 2);
            assert_eq!(&forced[parts[1].to_usize()], " fn b() {}");
        }
        assert_eq!(split_top_level_with(guarded, SkipOptions::RUST_2021).len(), 2);
        assert_eq!(split_top_level_with(guarded, SkipOptions::CURRENT).len(), 1);
    }
}

#[test]
fn expression_prefixes_follow_edition_rules() {
    for prefix in ["##", "#\""] {
        assert_eq!(
            crate::opaque::token(prefix, SkipOptions::RUST_2021),
            Some(Token { kind: TokenKind::Pound, len: 1 }),
        );
        assert_eq!(
            crate::opaque::token(prefix, SkipOptions::CURRENT),
            Some(Token { kind: TokenKind::GuardedStrPrefix, len: 2 }),
        );
    }
    assert_eq!(
        crate::opaque::token("k#r", SkipOptions::CURRENT),
        Some(Token { kind: TokenKind::Ident, len: 1 }),
    );
    assert_eq!(
        crate::opaque::token("'r#a", SkipOptions::RUST_2015),
        Some(Token { kind: TokenKind::Lifetime { starts_with_number: false }, len: 2 }),
    );
    assert_eq!(
        crate::opaque::token("'r#a", SkipOptions::RUST_2021),
        Some(Token { kind: TokenKind::RawLifetime, len: 4 }),
    );
}

#[test]
fn appending_to_a_token_can_invalidate_the_preceding_cut() {
    with alloc = heap().alloc() {
        for (old, new) in [
            ("fn a() {} f", r#"fn a() {} f"x""#),
            ("fn a() {} re", r##"fn a() {} re#"}"#"##),
            ("fn a() {} els", "fn a() {} else"),
        ] {
            let prev = parts(old);
            assert_eq!(prev.len(), 2, "{old}");
            let edited = resplit_with(old, &prev, new, SkipOptions::CURRENT);
            let want = parts(new);
            assert_eq!(want.len(), 1, "{new}");
            assert_eq!(&edited.parts[..], &want[..], "{new}");
        }
    }
}

#[test]
fn missing_raw_terminator_is_edition_specific() {
    for (text, old, new) in [
        (r#"m!(cr#"}"); fn b() {}"#, SkipOptions::RUST_2015, SkipOptions::RUST_2021),
        (r#"m!(re#"}"); fn b() {}"#, SkipOptions::RUST_2021, SkipOptions::CURRENT),
        (r#"fn a() { re#"}" } fn b() {}"#, SkipOptions::RUST_2021, SkipOptions::CURRENT),
    ] {
        let alloc = heap().alloc();
        let ordinary = with alloc = alloc { split_top_level_with(text, old) };
        let raw = with alloc = alloc { split_top_level_with(text, new) };
        assert_eq!(ordinary.len(), 2, "{text}");
        assert_eq!(raw.len(), 1, "{text}");
    }
}

#[test]
fn incremental_and_speculative_rescans_keep_legacy_rules() -> Result<(), &'static str> {
    let text = r#"fn a() {} m!(cr#"}"); fn b() {}"#;
    let options = SkipOptions::RUST_2015;
    with alloc = heap().alloc() {
        let want = split_top_level_with(text, options);
        assert_eq!(want.len(), 3);
        let prev = parts("fn a() {} fn b() {}");
        let edited = resplit_with("fn a() {} fn b() {}", &prev, text, options);
        assert!(edited.parts.iter().map(|part| part.range).eq(want.iter().copied()));

        let end = u32::try_from(text.len()).map_err(|_| "fixture exceeds u32")?;
        // A guess inside the macro forces the true scan to resume after a().
        let guess = u32::try_from(text.find("cr#").ok_or("missing legacy prefix")?)
            .map_err(|_| "fixture exceeds u32")?;
        let chunks = [
            speculate_with(text, 0, 1, options),
            speculate_with(text, guess, end, options),
        ];
        let (joined, again) = join_with(text, &chunks, options);
        assert!(again > 0);
        assert_eq!(&joined[..], &want[..]);
    }
    Ok(())
}

#[test]
fn both_scanners_keep_continuations_and_cut_after_complete_items() {
    let alloc = heap().alloc();
    let cfg = SplitConfig { threshold_bytes: 0, target_chunk_bytes: 1 };
    for text in [
        "fn f<T>() -> ty!{} where T: Copy {} fn next() {}",
        "fn f() -> ty! /* gap */ {} using alloc: Alloc<'_> {} fn next() {}",
        "fn f() / {panic} using (a: A) {} fn next() {}",
        "fn f() / {panic} requires(true) {} fn next() {}",
        "fn f() / {panic} requires !flag {} fn next() {}",
        "fn f() using {} / {panic} ensures(true) {} fn next() {}",
        "fn f() / {panic} using {} recommends(true) {} fn next() {}",
        "fn f() -> T using {} decreases(1) {} fn next() {}",
        "fn f<T, requires>(flag: bool) using {} requires !flag {} fn next() {}",
        "comptime fn f(flag: bool) -> type using {} requires !flag { u32 } fn next() {}",
        "fn using() -> using { value } fn next() {}",
        "fn f() -> &'a using { value } fn next() {}",
        "fn f() -> impl using { value } fn next() {}",
        "fn f<T>() where T: Copy, requires!{}: Clone {} fn next() {}",
        "fn f<T>() where T: Copy, recommends!{}: Clone using {} requires !flag {} fn next() {}",
        "fn f<T>() where T: Copy, ensures /* gap */ !(T): Clone using {} {} fn next() {}",
        "fn f<T>() where T: Copy, decreases![T]: Clone using {} {} fn next() {}",
        "fn f<T>(using: bool) where T: Copy, requires !(true) && using {} fn next() {}",
        "fn f() -> u32 is using { 1 } fn next() {}",
        "fn f() -> bool is true using {} { true } fn next() {}",
        "fn f() -> bool is false using {} requires !flag { false } fn next() {}",
        "union using { value: u32 } fn next() {}",
        "using!{} fn next() {}",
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
fn contextual_macros_between_functions_have_both_cuts() -> Result<(), &'static str> {
    let cfg = SplitConfig { threshold_bytes: 0, target_chunk_bytes: 1 };
    for (text, invocation) in [
        ("fn a() {} using!{} fn next() {}", " using!{}"),
        ("fn a() {} requires /* gap */ !{} fn next() {}", " requires /* gap */ !{}"),
        ("fn a() {} recommends!{} fn next() {}", " recommends!{}"),
        ("fn a() {} ensures!{} fn next() {}", " ensures!{}"),
        ("fn a() {} decreases!{} fn next() {}", " decreases!{}"),
    ] {
        with alloc = heap().alloc() {
            let parts = split_top_level(text);
            let expected = [Some("fn a() {}"), Some(invocation), Some(" fn next() {}")];
            assert!(parts.iter().map(|part| text.get(part.to_usize())).eq(expected), "{text}");
            let plan = split_source_chunks_with(text, cfg).map_err(|_| "valid contextual macro")?;
            assert_eq!(plan.chunks(), parts.as_slice(), "{text}");
        }
    }
    Ok(())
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

fn file<'a>(tape: &Tape) -> Result<Guarded<'a, String>, Broke> using alloc: Alloc<'a> {
    let mut text = string(alloc);
    for snippet in
        tape.vec(0..=12, "snippets", |tape| tape.pick(&SNIPPETS, "snippet").copied())
    {
        text.push_str(snippet.ok_or_else(|| Broke::oracle("missing snippet"))?);
    }
    Ok(text)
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
    let kind = tape.index(5, "where");
    if kind == 4 {
        return boundary(text, tape.index(text.len() + 1, "anywhere"));
    }
    let mut choices = vector::<usize>(alloc);
    if kind == 0 {
        super::serial_ranges(text, SkipOptions::CURRENT, |range| with alloc = alloc {
            choices.push(range.to_usize().start);
        });
    } else {
        let needle = ["\"", "/*", "//"][kind - 1];
        choices.extend_from_iter(text.match_indices(needle).map(|(at, _)| at + needle.len()));
    }
    let at = match tape.pick(&choices, "at") {
        Some(&at) => at,
        None => tape.index(text.len() + 1, "anywhere"),
    };
    boundary(text, at)
}

fn edit<'a>(tape: &Tape, text: &str) -> Result<Guarded<'a, String>, Broke> using alloc: Alloc<'a> {
    let at = place(tape, text);
    let fragment = *tape.pick(&FRAGMENTS, "fragment").ok_or_else(|| Broke::oracle("missing fragment"))?;
    let cut_to = boundary(text, at + tape.index(8, "length"));
    let mut out = string(alloc);
    let kind = tape.below(3, "edit");
    out.push_str(&text[..at]);
    if kind != 1 {
        out.push_str(fragment);
    }
    let suffix = if kind == 0 { at } else { cut_to };
    out.push_str(&text[suffix..]);
    Ok(out)
}

fn parts<'a>(text: &str) -> Guarded<'a, Vec<Part>> using alloc: Alloc<'a> {
    let mut parts = vector::<Part>(alloc);
    super::serial_ranges(text, SkipOptions::CURRENT, |range| with alloc = alloc {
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
    let before = file(tape)?;
    let mut after = edit(tape, &before)?;
    if tape.coin("two edits") {
        after = edit(tape, &after)?;
    }
    let prev = parts(&before);
    let made = resplit_in(&before, &prev, &after, SkipOptions::CURRENT, plant);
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
        ).map_err(|_| Broke::oracle("could not format resplit mismatch"))?;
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
    let len = u32::try_from(text.len()).map_err(|_| Broke::oracle("source exceeds u32"))?;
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
        ).map_err(|_| Broke::oracle("could not format join mismatch"))?;
        return Err(Broke::oracle(&why[..]));
    }
    Ok(())
}

#[test]
fn join_counts_rescans_across_seams_and_the_tail() {
    let text = "a; b; c;";
    with alloc = heap().alloc() {
        let chunks = [
            speculate(text, 0, 2),
            speculate(text, 2, 5),
            speculate(text, 5, 8),
        ];
        let (joined, again) = join(text, &chunks);
        assert_eq!(&joined[..], &split_top_level(text)[..]);
        // The scan resumes at 2, syncs at 5, then scans the remaining tail.
        assert_eq!(again, 6);
    }
}

#[test]
fn join_equals_split_from_any_starts() {
    let alloc = heap().alloc();
    blaze_sim::check(Config::cases(2000), |tape| with alloc = alloc {
        let text = file(tape)?;
        let mut starts = vector::<u32>(alloc);
        starts.push(0u32);
        for _ in 0..tape.below(6, "chunks") {
            starts.push(
                u32::try_from(boundary(&text, tape.index(text.len() + 1, "start")))
                    .map_err(|_| Broke::oracle("source exceeds u32"))?,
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
