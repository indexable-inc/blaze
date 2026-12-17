//! A space of real shape: three targets, two features with an implication, a switch; what it
//! allows, how a witness reads, the printed form, and that two builders agree.

use core::fmt::Write;

use blaze_own::{Arena, FixedString};

use super::output;
use crate::cfg;
use crate::isop::Cover;
use crate::portable::{export, import};
use crate::{Atom, Bdd, Cond, CondError, ImportError, Limits, ParseError, Space, SpaceBuilder, Var, VarKey};

#[test]
fn cubes_intern_only_their_distinct_suffixes() {
    let arena = blaze_own::testing::arena();
    let mut bdd = Bdd::new_in(arena, 3, Limits { nodes: 4, cache_bits: 0 }).unwrap();
    let vars = [Var::new(0), Var::new(1), Var::new(0), Var::new(2)];
    let cube = bdd.cube(arena, &vars).unwrap();
    assert_eq!(bdd.nodes(), 4);
    assert_eq!(bdd.models(arena, cube), Ok(1));
    assert!(bdd.eval(cube, |_| true));
    assert_eq!(Cover::new().compute(arena, &mut bdd, Cond::TRUE, Cond::FALSE, u32::MAX),
        Err(CondError::CoverCap { most: u32::MAX }));
    let x = bdd.var(arena, Var::new(2)).unwrap();
    let mut cover = Cover::new();
    // The high branch has produced the empty cube before its prefix is attached.
    assert_eq!(cover.compute(arena, &mut bdd, x, x, 3), Err(CondError::CoverCap { most: 3 }));
    assert!(cover.is_empty());
    assert_eq!(cover.compute(arena, &mut bdd, x, x, 4), Ok(x));
    assert_eq!(cover.cube(0).next(), Some((Var::new(2), true)));
}

#[test]
fn a_space_cannot_intern_an_out_of_domain_variable() {
    let arena = blaze_own::testing::arena();
    let mut builder = SpaceBuilder::new();
    builder.target(arena, "host", &[Atom::flag("unix")]).unwrap();
    let space = builder.build(arena).unwrap();
    let mut empty = Bdd::new_in(arena, 0, Limits::SHIPPED).unwrap();
    let error = CondError::UnknownVar { var: 0, vars: 0 };
    assert_eq!(space.valid_in(arena, &mut empty), Err(error));
    let mut bdd = Bdd::new_in(arena, 1, Limits::SHIPPED).unwrap();
    let unix = space.valid_in(arena, &mut bdd).unwrap();
    let alloc = arena.alloc();
    let mut bytes = output::<u8>(alloc);
    with alloc = alloc { export(arena, &mut bdd, &space, unix, &mut bytes).unwrap() };
    assert_eq!(import(arena, &mut empty, &space, &bytes), Err(ImportError::Cond(error)));
    assert_eq!(empty.nodes(), 1);
    assert_eq!(space.target_of(&[(Var::new(0), true), (Var::new(0), true)]), Some("host"));
    assert_eq!(space.target_of(&[(Var::new(0), false), (Var::new(0), true)]), None);
    assert_eq!(space.target_of(&[(Var::new(0), true), (Var::new(1), false)]), None);
    assert!(space.describe(&[(Var::new(1), true)], &mut FixedString::<2048>::new()).is_err());
}

const LINUX: &[Atom<'static>] = &[
    Atom::flag("unix"),
    Atom::pair("target_family", "unix"),
    Atom::pair("target_os", "linux"),
    Atom::pair("target_arch", "x86_64"),
];
const MAC: &[Atom<'static>] = &[
    Atom::flag("unix"),
    Atom::pair("target_family", "unix"),
    Atom::pair("target_os", "macos"),
    Atom::pair("target_arch", "aarch64"),
];
const WINDOWS: &[Atom<'static>] = &[
    Atom::flag("windows"),
    Atom::pair("target_family", "windows"),
    Atom::pair("target_os", "windows"),
    Atom::pair("target_arch", "x86_64"),
];

fn space(arena: Arena<'static>, reversed: bool) -> Space<'static> {
    let mut b = SpaceBuilder::new();
    if reversed {
        b.switch(arena, Atom::flag("test")).unwrap();
        b.implies(arena, ("tokio", "full"), ("tokio", "rt")).unwrap();
        b.target(arena, "x86_64-pc-windows-msvc", WINDOWS).unwrap();
        b.target(arena, "aarch64-apple-darwin", MAC).unwrap();
        b.target(arena, "x86_64-unknown-linux-gnu", LINUX).unwrap();
    } else {
        b.target(arena, "x86_64-unknown-linux-gnu", LINUX).unwrap();
        b.target(arena, "aarch64-apple-darwin", MAC).unwrap();
        b.target(arena, "x86_64-pc-windows-msvc", WINDOWS).unwrap();
        b.feature(arena, "tokio", "rt").unwrap();
        b.implies(arena, ("tokio", "full"), ("tokio", "rt")).unwrap();
        b.switch(arena, Atom::flag("test")).unwrap();
    }
    b.build(arena).unwrap()
}

fn lower(arena: Arena<'static>, text: &str, space: &Space<'_>, bdd: &mut Bdd<'static>) -> Cond {
    let local = blaze_mem::Frame::new(blaze_mem::Tag::Other).unwrap();
    let expr = cfg::parse_cfg(local.arena(), text).unwrap_or_else(|e| panic!("`{text}`: {e}"));
    let alloc = local.arena().alloc();
    let mut absent = output::<VarKey>(alloc);
    with alloc = alloc { cfg::lower(arena, &expr, space, "tokio", bdd, &mut absent).unwrap() }
}

#[test]
fn valid_is_one_target_and_closed_features() {
    let arena = blaze_own::testing::arena();
    let space = space(arena, false);
    let mut bdd = Bdd::new_in(arena, space.len(), Limits::SHIPPED).unwrap();
    let valid = space.valid_in(arena, &mut bdd).unwrap();
    // Three targets, {}, {rt}, {rt, full}, test on or off.
    assert_eq!(bdd.sat_count(arena, Cond::TRUE, valid).unwrap(), 18);
    let impossible = lower(arena, r#"all(feature = "full", not(feature = "rt"))"#, &space, &mut bdd);
    assert_eq!(bdd.sat_count(arena, impossible, valid).unwrap(), 0);
    let two_oses = lower(arena, r#"all(target_os = "linux", target_os = "macos")"#, &space, &mut bdd);
    assert!(bdd.and(arena, two_oses, valid).unwrap().is_false());
    // An atom no target sets is false.
    let haiku = lower(arena, r#"target_os = "haiku""#, &space, &mut bdd);
    assert!(haiku.is_false());
}

#[test]
fn a_witness_reads_as_a_configuration() {
    let arena = blaze_own::testing::arena();
    let space = space(arena, false);
    let mut bdd = Bdd::new_in(arena, space.len(), Limits::SHIPPED).unwrap();
    let valid = space.valid_in(arena, &mut bdd).unwrap();
    let f = lower(arena, r#"all(windows, feature = "full", not(test))"#, &space, &mut bdd);
    let alloc = arena.alloc();
    let mut witness = output::<(crate::Var, bool)>(alloc);
    let found = with alloc = alloc { bdd.any_sat(arena, f, valid, &mut witness).unwrap() };
    assert!(found);
    let mut text = FixedString::<2048>::new();
    space.describe(&witness, &mut text).unwrap();
    assert_eq!(text.as_str(), "`test` off, feature `tokio/full` on, feature `tokio/rt` on, target x86_64-pc-windows-msvc");
}

#[test]
fn the_printed_form_says_the_same_within_valid() {
    let arena = blaze_own::testing::arena();
    let space = space(arena, false);
    let mut bdd = Bdd::new_in(arena, space.len(), Limits::SHIPPED).unwrap();
    let valid = space.valid_in(arena, &mut bdd).unwrap();
    let mut cover = Cover::new();
    for text in [
        r#"any(target_os = "linux", target_os = "macos")"#,
        r#"all(unix, any(feature = "full", all(feature = "rt", test)))"#,
        r#"not(any(windows, target_arch = "aarch64"))"#,
        "true",
        "false",
    ] {
        let f = lower(arena, text, &space, &mut bdd);
        let lo = bdd.and(arena, f, valid).unwrap();
        let hi = bdd.or(arena, f, valid.not()).unwrap();
        cover.compute(arena, &mut bdd, lo, hi, 1 << 16).unwrap();
        let mut printed = FixedString::<2048>::new();
        cover.write_cfg(&space, "tokio", &mut printed).unwrap();
        let back = lower(arena, &printed, &space, &mut bdd);
        let back_valid = bdd.and(arena, back, valid).unwrap();
        assert_eq!(back_valid, lo, "`{text}` printed as `{printed}`");
        // Exact: the cover of f alone, when f is small.
        cover.compute(arena, &mut bdd, f, f, 1 << 16).unwrap();
        let mut exact = FixedString::<2048>::new();
        cover.write_cfg(&space, "tokio", &mut exact).unwrap();
        assert_eq!(lower(arena, &exact, &space, &mut bdd), f, "`{text}` printed exactly as `{exact}`");
    }
    let unix = lower(arena, r#"any(target_os = "linux", target_os = "macos")"#, &space, &mut bdd);
    let lo = bdd.and(arena, unix, valid).unwrap();
    let hi = bdd.or(arena, unix, valid.not()).unwrap();
    cover.compute(arena, &mut bdd, lo, hi, 1 << 16).unwrap();
    assert_eq!(cover.len(), 1, "within valid, two oses that are all the unix targets are one cube");
}

#[test]
fn two_builders_in_two_orders_write_equal_bytes() {
    let arena = blaze_own::testing::arena();
    let (a, b) = (space(arena, false), space(arena, true));
    assert_eq!(a.len(), b.len());
    let mut bdd_a = Bdd::new_in(arena, a.len(), Limits::SHIPPED).unwrap();
    let mut bdd_b = Bdd::new_in(arena, b.len(), Limits::SHIPPED).unwrap();
    let text = r#"any(all(unix, feature = "rt"), all(windows, not(test)))"#;
    let fa = lower(arena, text, &a, &mut bdd_a);
    let fb = lower(arena, text, &b, &mut bdd_b);
    let alloc = arena.alloc();
    let (mut x, mut y) = (output::<u8>(alloc), output::<u8>(alloc));
    with alloc = alloc {
        export(arena, &mut bdd_a, &a, fa, &mut x).unwrap();
        export(arena, &mut bdd_b, &b, fb, &mut y).unwrap();
    };
    assert_eq!(x.as_slice(), y.as_slice());
    let unix = a.atom("tokio", Atom::flag("unix")).unwrap();
    assert_eq!(a.key(unix), VarKey::of(b"cfg:unix"));
    assert_eq!(a.by_key(VarKey::of(b"feature:tokio/rt")), a.feature("tokio", "rt"));
}

#[test]
fn malformed_predicates_are_refused_by_place() {
    let arena = blaze_own::testing::arena();
    let err = |text: &'static str| cfg::parse(arena, text).err();
    assert_eq!(err("all(unix"), Some(ParseError::End { at: 8 }));
    assert_eq!(err("foo(unix)"), Some(ParseError::UnknownFunction { at: 0 }));
    assert_eq!(err("not(a, b)"), Some(ParseError::NotArity { at: 0 }));
    assert_eq!(err("not()"), Some(ParseError::NotArity { at: 0 }));
    assert_eq!(err("a = b"), Some(ParseError::Unexpected { at: 4 }));
    assert_eq!(err(r#"feature = "x" junk"#), Some(ParseError::Unexpected { at: 14 }));
    assert_eq!(err("all(a, any(), all(),)"), None);
    let (expr, end) = cfg::parse_prefix(arena, r#"unix, derive(Debug)"#).unwrap();
    assert_eq!((expr.ops.len(), end), (1, 4));
    let mut debug = FixedString::<256>::new();
    write!(debug, "{:?}", expr.ops).unwrap();
    assert!(!debug.is_empty());
    // The allocation-free readers refuse at the same places, and read a lone atom.
    for text in ["all(unix", "foo(unix)", "not(a, b)", "not()", "a = b", r#"feature = "x" junk"#] {
        assert_eq!(cfg::holds(text, |_| true).err(), err(text), "`{text}`");
        assert_eq!(cfg::lone_atom(text).err(), err(text), "`{text}`");
    }
    assert_eq!(cfg::lone_atom(r#"feature = "x y""#), Ok(Some(Atom::pair("feature", "x y"))));
    assert_eq!(cfg::lone_atom("all(a)"), Ok(None));
    assert_eq!(cfg::lone_atom("true"), Ok(None));
    assert_eq!(cfg::holds("all(a, any(), all(),)", |_| true), Ok(false));
    assert_eq!(cfg::holds("all(a, not(b), all())", |atom| atom.name == "a"), Ok(true));
    for text in ["_", "1bad", "all(💥)", "bad\u{200b}name", "bad-name", "a\u{a0}b"] {
        assert!(err(text).is_some(), "{text}");
        assert_eq!(cfg::holds(text, |_| true).err(), err(text));
        assert_eq!(cfg::lone_atom(text).err(), err(text));
    }
    assert_eq!(cfg::lone_atom("_α2"), Ok(Some(Atom::flag("_α2"))));
    assert_eq!(cfg::holds("all(α, α, not(α))", |_| true), Ok(false));
    let nested = |n: usize| {
        let mut text = FixedString::<{ 5 * (cfg::MOST_DEPTH + 1) + 4 }>::new();
        for _ in 0..n {
            text.write_str("not(").unwrap();
        }
        text.write_str("true").unwrap();
        for _ in 0..n {
            text.write_char(')').unwrap();
        }
        text
    };
    assert_eq!(cfg::holds(&nested(cfg::MOST_DEPTH), |_| false), Ok(true));
    assert_eq!(cfg::holds(&nested(cfg::MOST_DEPTH + 1), |_| false),
        Err(ParseError::TooDeep { at: cfg::MOST_DEPTH * 4 }));
}

#[test]
fn cfg_strings_decode_before_lookup() {
    let arena = blaze_own::testing::arena();
    for (source, value) in [
        (r#"x = "\"\'\\\n\r\t\0\x27\x00\x7F""#, "\"'\\\n\r\t\0'\0\x7f"),
        (r#"x = "\u{0}\u{1__F980_}\u{10FFFF}""#, "\0\u{1f980}\u{10ffff}"),
        ("x = \"a\\\n \t\n b\\\r\n\tc\r\nd\"", "abc\nd"),
        ("x = \"a\\\n \u{a0}b\"", "a\u{a0}b"),
        ("x = \"\\\n  \"", ""),
        (r#"x = r"\n\xff""#, "\\n\\xff"),
        ("x = r#\"a\r\nb\"#", "a\nb"),
        (r###"x = r##"a"#b\"##"###, "a\"#b\\"),
    ] {
        let atom = Atom::pair("x", value);
        let expr = cfg::parse_cfg(arena, source).unwrap();
        assert_eq!(expr.ops, &[cfg::Op::Atom(atom)]);
        assert_eq!(cfg::holds(source, |a| a == atom), Ok(true));
    }
    let text = r#"all(feature = "\x72\u{74}", unix), derive(Debug)"#;
    let (_, end) = cfg::parse_prefix(arena, text).unwrap();
    assert_eq!(&text[end..], ", derive(Debug)");
    let space = space(arena, false);
    let mut bdd = Bdd::new_in(arena, space.len(), Limits::SHIPPED).unwrap();
    assert_eq!(
        lower(arena, &text[..end], &space, &mut bdd),
        lower(arena, r#"all(feature = "rt", unix)"#, &space, &mut bdd),
    );
}

#[test]
fn cfg_string_errors_name_the_source_byte() {
    let arena = blaze_own::testing::arena();
    for body in [
        r"\q", r"\x", r"\x1", r"\xg0", r"\x80", r"\xff", r"\u", r"\u12",
        r"\u{}", r"\u{_1}", r"\u{1234567}", r"\u{D800}", r"\u{dfff}",
        r"\u{110000}", r"\u{1", r"\u{G}", r"\π",
    ] {
        let mut text = FixedString::<64>::new();
        write!(text, "x=\"α{body}\"").unwrap();
        let error = ParseError::InvalidEscape { at: 5 };
        assert_eq!(cfg::parse_cfg(arena, &text).err(), Some(error), "{text}");
        assert_eq!(cfg::holds(&text, |_| true), Err(error));
    }
    for (text, error) in [
        ("x=\"\\", ParseError::InvalidEscape { at: 3 }),
        ("x=\"a\r\"", ParseError::BareCarriageReturn { at: 4 }),
        ("x=\"\\\n \r\"", ParseError::BareCarriageReturn { at: 6 }),
        ("x=r\"a\r\"", ParseError::BareCarriageReturn { at: 5 }),
        ("x=\"a\\\"", ParseError::UnterminatedString { at: 2 }),
        ("x=r##\"a\"#", ParseError::UnterminatedString { at: 2 }),
        ("x=r#bad", ParseError::InvalidDelimiter { at: 2 }),
    ] {
        assert_eq!(cfg::parse_cfg(arena, text).err(), Some(error));
    }
    let mut text = FixedString::<520>::new();
    write!(text, "x=r{0:#<256}\"abc\"{0:#<256}", "").unwrap();
    assert_eq!(cfg::parse_cfg(arena, &text).err(), Some(ParseError::InvalidDelimiter { at: 2 }));
}

#[test]
fn printed_cfg_values_round_trip_even_without_a_raw_delimiter() {
    let arena = blaze_own::testing::arena();
    let mut long = FixedString::<256>::new();
    write!(long, "\"{:#<255}", "").unwrap();
    for (value, borrowable) in [
        ("", true),
        ("a\tb\nc", true),
        ("#\"\\\"##\t\n", true),
        ("\r", false),
        ("\n\r\n\t\0\u{1b}\u{7f}\u{85}α", false),
        (long.as_str(), false),
    ] {
        let mut builder = SpaceBuilder::new();
        let atom = Atom::pair("path", value);
        builder.switch(arena, atom).unwrap();
        let space = builder.build(arena).unwrap();
        let mut printed = FixedString::<2048>::new();
        crate::isop::write_atom(&space, Var::new(0), "pkg", &mut printed).unwrap();
        assert_eq!(cfg::parse_cfg(arena, &printed).unwrap().ops, &[cfg::Op::Atom(atom)]);
        if borrowable {
            assert_eq!(cfg::parse(arena, &printed).unwrap().ops, &[cfg::Op::Atom(atom)]);
            assert_eq!(cfg::lone_atom(&printed), Ok(Some(atom)));
        }
    }
}

#[test]
fn lone_atom_needs_no_storage_for_compound_operands() {
    assert_eq!(cfg::lone_atom(r#"all(x="\x61")"#), Ok(None));
    assert_eq!(cfg::lone_atom(r#"any(not(x="\x61"), y)"#), Ok(None));
    assert_eq!(cfg::lone_atom(r#"not(x="\x61", y)"#), Err(ParseError::NotArity { at: 0 }));
}

#[test]
fn transformed_values_require_storage_for_their_entire_lifetime() {
    let arena = blaze_own::testing::arena();
    let source = r#"x="\x61""#;
    let needs_arena = ParseError::NeedsArena { at: 2 };
    assert_eq!(cfg::lone_atom(source), Err(needs_arena));
    assert_eq!(cfg::parse(arena, source).err(), Some(needs_arena));
    assert_eq!(cfg::parse_cfg(arena, source).unwrap().ops, &[cfg::Op::Atom(Atom::pair("x", "a"))]);
    const N: usize = 16 * 1024;
    let mut source = FixedString::<{ N + 6 }>::new();
    write!(source, r#"x="{:a<N$}\n""#, "").unwrap();
    assert_eq!(cfg::holds(&source, |_| true), Err(needs_arena));
    let mut expected = FixedString::<{ N + 1 }>::new();
    writeln!(expected, "{:a<N$}", "").unwrap();
    assert_eq!(cfg::parse_cfg(arena, &source).unwrap().ops, &[cfg::Op::Atom(Atom::pair("x", &expected))]);
}
