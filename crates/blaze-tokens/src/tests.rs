//! The record's promises, each on bytes a builder wrote: every column round-trips, two builders
//! write equal bytes, `open` refuses a broken buffer by the column and entry, the digest is a
//! function of the tokens alone, and `shown` is for a person and keeps an integer apart from
//! a `.`. Each passing test prints its one line `test tests::<name> ... ok`.

use blaze_format_core::{FormatError, open_as};
use blaze_id::{ContentId, CrateItemKey, ItemKey};
use blaze_own::{Arena, Erased, Inline, testing};
use blaze_surface::{DefSite, Edition, Transparency};
use bstd::test::{List, Text};
use parser::SyntaxKind;

use crate::form::TokensRoot;
use crate::{
    Column, Ctx, CtxNode, Mark, MarkOf, NewToken, OpenError, Origin, TOKENS_SCHEMA, TokenRange,
    Tokens, TokensBuilder,
};

const ED: parser::Edition = parser::Edition::Edition2021;

fn plain(kind: SyntaxKind) -> u32 {
    parser::word(kind, SyntaxKind::EOF, ED)
}

fn ident() -> u32 {
    parser::word(SyntaxKind::IDENT, SyntaxKind::IDENT, ED)
}

fn site(module: bool) -> DefSite {
    DefSite {
        krate: CrateItemKey(ContentId([7; 32])),
        module: module.then_some(ItemKey(ContentId([8; 32]))),
    }
}

fn node(parent: Ctx, of: MarkOf, transparency: Transparency, edition: Edition, module: bool) -> CtxNode {
    CtxNode { parent, mark: Mark { of, transparency, edition, site: site(module), local_inner: false } }
}

/// One token of the round trip: its word, its lexeme, joined, which context (0 the root, 1 and
/// 2 the two nodes), its origin.
struct Want {
    word: u32,
    lexeme: Option<&'static str>,
    joined: bool,
    ctx: usize,
    origin: Origin,
}

/// 75 tokens, across two joined words, of every lexeme kind with lexemes repeated, every
/// origin kind and all three contexts.
fn wanted() -> List<Want> {
    let shapes: [(u32, Option<&'static str>); 9] = [
        (ident(), Some("a")),
        (parser::word(SyntaxKind::DOT, SyntaxKind::EOF, parser::Edition::Edition2018), None),
        (parser::word(SyntaxKind::IDENT, SyntaxKind::EOF, parser::Edition::Edition2024), Some("r#fn")),
        (parser::word(SyntaxKind::LIFETIME_IDENT, SyntaxKind::EOF, ED), Some("'a")),
        (parser::word(SyntaxKind::L_PAREN, SyntaxKind::EOF, parser::Edition::Edition2018), None),
        (parser::word(SyntaxKind::INT_NUMBER, SyntaxKind::EOF, parser::Edition::Edition2024), Some("1u8")),
        (parser::word(SyntaxKind::FLOAT_NUMBER, SyntaxKind::EOF, ED) | parser::JOINT, Some("1.5")),
        (parser::word(SyntaxKind::R_PAREN, SyntaxKind::EOF, parser::Edition::Edition2018), None),
        (parser::word(SyntaxKind::IDENT, SyntaxKind::IDENT, parser::Edition::Edition2024), Some("a")),
    ];
    (0..75u32)
        .map(|i| {
            let (mut word, lexeme) = shapes[usize::try_from(i).unwrap() % shapes.len()];
            if GROUPS.iter().any(|group| group.start == i) {
                word |= parser::FRAGMENT;
            }
            Want {
                word,
                lexeme,
                joined: i % 3 == 0 || i == 74,
                ctx: usize::try_from(i % 3).unwrap(),
                origin: match i % 5 {
                    0 => Origin::Input(i),
                    1 => Origin::AttrArgs(i + 1),
                    2 => Origin::Def(i * 2),
                    3 => Origin::Params(7),
                    _ => Origin::Made(Transparency::Opaque),
                },
            }
        })
        .collect()
}

const GROUPS: [TokenRange; 3] =
    [TokenRange::new(2, 10), TokenRange::new(2, 4), TokenRange::new(20, 75)];

/// The round trip's record, and its three contexts in [`Want::ctx`] order.
fn round_trip_record(arena: Arena<'_>) -> (&mut [u8], [Ctx; 3]) {
    let (b, ctxs) = round_trip_builder(arena);
    (b.finish(arena).unwrap(), ctxs)
}

/// The round trip's builder before its `finish`, and its three contexts.
fn round_trip_builder(arena: Arena<'_>) -> (TokensBuilder<'_>, [Ctx; 3]) {
    let mut b = TokensBuilder::new();
    let root = Ctx::root(Edition::E2021);
    let first = b
        .context(arena, node(root, MarkOf::This, Transparency::SemiOpaque, Edition::E2018, false))
        .unwrap();
    let again = b
        .context(arena, node(root, MarkOf::This, Transparency::SemiOpaque, Edition::E2018, false))
        .unwrap();
    assert_eq!(first, again, "an equal node is the context made before");
    let outer = MarkOf::Outer(ContentId([9; 32]));
    let second =
        b.context(arena, node(first, outer, Transparency::Opaque, Edition::E2024, true)).unwrap();
    let ctxs = [root, first, second];
    for want in wanted() {
        b.push(
            arena,
            NewToken {
                word: want.word,
                lexeme: want.lexeme,
                joined: want.joined,
                ctx: ctxs[want.ctx],
                origin: want.origin,
            },
        )
        .unwrap();
    }
    for group in GROUPS {
        b.group(arena, group).unwrap();
    }
    (b, ctxs)
}

/// The builder's columns and lexeme table grow in the arena and never call it back: no
/// deallocate, grow or shrink while every token, context and group goes in, counted by
/// `testing::CountingBump` (the record's bytes, written by `Writer`, whose buffer grows through
/// the arena's `Bump` handle, are left out of the count). Prints
/// `test tests::the_builder_never_frees_in_its_arena ... ok`.
#[test]
fn the_builder_never_frees_in_its_arena() {
    let inline = Inline::<{ 1 << 16 }>::new();
    let counted = Erased::new(testing::CountingBump::new(&inline));
    let (b, _) = round_trip_builder(counted.arena());
    counted.inner().assert_never_freed();
    assert_eq!((counted.inner().grows(), counted.inner().shrinks()), (0, 0));
    drop(b);
    counted.inner().assert_never_freed();
}

#[test]
fn rejected_context_does_not_intern_a_lexeme() {
    let arena = testing::arena();
    let mut builder = TokensBuilder::new();
    let mut token = NewToken {
        word: ident(),
        lexeme: Some("rejected"),
        joined: false,
        ctx: Ctx::of_node(0),
        origin: Origin::Input(0),
    };
    assert_eq!(builder.push(arena, token), Err(crate::BuildError::Context { token: 0 }));
    token.ctx = Ctx::root(Edition::E2021);
    token.lexeme = Some("accepted");
    assert_eq!(builder.push(arena, token), Ok(0));
    let record = builder.finish(arena).unwrap();
    let tokens = Tokens::open(record).unwrap();
    assert_eq!(tokens.lexeme_count(), 1);
    assert_eq!(tokens.lexeme(0), Some("accepted"));
}

#[test]
fn columns_can_grow_in_a_different_live_arena() {
    let left = Inline::<{ 1 << 16 }>::new();
    let right = Inline::<{ 1 << 16 }>::new();
    let a = Erased::new(testing::CountingBump::new(&left));
    let b = Erased::new(testing::CountingBump::new(&right));
    let output = testing::TestArena::new(testing::TestArenaOpts { .. });
    let mut builder = TokensBuilder::new();
    // Doubling crosses alternately at indices congruent to 1 and 2 modulo 3.
    for i in 0..260 {
        let arena = if i % 3 == 1 { a.arena() } else { b.arena() };
        let token = NewToken {
            word: ident(),
            lexeme: Some("key"),
            joined: i % 2 == 0,
            ctx: Ctx::root(Edition::E2021),
            origin: Origin::Input(i),
        };
        assert_eq!(builder.push(arena, token).unwrap(), i);
    }
    let record = builder.finish(output.arena()).unwrap();
    let tokens = Tokens::open(record).unwrap();
    assert_eq!(tokens.len(), 260);
    for i in 0..tokens.len() {
        assert_eq!(tokens.origin(i), Origin::Input(u32::try_from(i).unwrap()));
        assert_eq!(tokens.is_joined(i), i % 2 == 0);
        assert_eq!(tokens.lexeme(i), Some("key"));
    }
    a.inner().assert_never_freed();
    b.inner().assert_never_freed();
}

/// Every column of every token reads back as it was pushed: word, kind, joined, lexeme (and
/// its first-seen number), text, context, mark, edition and origin, the groups, and a slice's
/// view of all of them. Prints `test tests::every_column_round_trips ... ok`.
#[test]
fn every_column_round_trips() {
    let (bytes, ctxs) = round_trip_record(testing::arena());
    let t = Tokens::open(&bytes).unwrap();
    let wanted = wanted();
    assert_eq!(t.len(), wanted.len());
    assert_eq!(t.lexeme_count(), 5, "a, r#fn, 'a, 1u8, 1.5: each once");
    let mut first_seen: List<&str> = List::new();
    for (i, want) in wanted.iter().enumerate() {
        assert_eq!(t.word(i), want.word, "token {i}'s word");
        assert_eq!(t.kind(i), parser::word_kind(want.word), "token {i}'s kind");
        assert_eq!(t.is_joined(i), want.joined, "token {i}'s joined bit");
        assert_eq!(t.lexeme(i), want.lexeme, "token {i}'s lexeme");
        if let Some(text) = want.lexeme {
            if !first_seen.contains(&text) {
                first_seen.push(text);
            }
            let number = first_seen.iter().position(|seen| *seen == text).unwrap();
            assert_eq!(t.lexeme_of(i).unwrap().index(), u32::try_from(number).unwrap());
        }
        let text = want.lexeme.unwrap_or_else(|| parser::word_kind(want.word).fixed_text().unwrap());
        assert_eq!(t.text(i), text, "token {i}'s text");
        assert_eq!(t.ctx(i), ctxs[want.ctx], "token {i}'s context");
        assert_eq!(t.origin(i), want.origin, "token {i}'s origin");
        let (mark, edition) = match want.ctx {
            0 => (None, Edition::E2021),
            1 => (Some(Transparency::SemiOpaque), Edition::E2018),
            _ => (Some(Transparency::Opaque), Edition::E2024),
        };
        assert_eq!(t.mark(i).map(|mark| mark.transparency), mark, "token {i}'s mark");
        assert_eq!(t.edition(i), edition, "token {i}'s edition");
    }
    let node = t.node(ctxs[2]).unwrap();
    assert_eq!(node.parent, ctxs[1]);
    assert_eq!(node.mark.of, MarkOf::Outer(ContentId([9; 32])));
    assert_eq!(node.mark.site, site(true));
    assert_eq!(t.node(ctxs[1]).unwrap().mark.site, site(false));
    assert_eq!(t.nodes().count(), 2);
    assert_eq!(t.groups().collect::<List<_>>(), GROUPS);
    assert_eq!(t.words(t.all()).unwrap().len(), 75);
    assert!(t.parser_tokens().is_some());

    let view = t.slice(TokenRange::new(2, 70)).unwrap();
    for bad in [TokenRange { start: 2, end: 1 }, TokenRange::new(0, 69)] {
        assert_eq!(view.slice(bad).unwrap_err(), bad);
        assert_eq!(view.words(bad), Err(bad));
    }
    assert!(view.slice(TokenRange::new(68, 68)).unwrap().is_empty());
    assert_eq!(view.offset(), 2);
    assert_eq!(view.len(), 68);
    let mut debug = Text::new();
    core::fmt::write(&mut debug, format_args!("{view:?}")).unwrap();
    assert_eq!(debug, "Tokens { offset: 2, len: 68 }");
    for i in 0..view.len() {
        assert_eq!(view.word(i), t.word(i + 2));
        assert_eq!(view.is_joined(i), t.is_joined(i + 2), "the view's joined bit {i}");
        assert_eq!(view.lexeme(i), t.lexeme(i + 2));
        assert_eq!(view.ctx(i), t.ctx(i + 2));
        assert_eq!(view.origin(i), t.origin(i + 2));
    }
    assert_eq!(view.lexeme_count(), t.lexeme_count(), "a view shares the lexeme table");
    assert_eq!(
        view.groups().collect::<List<_>>(),
        [TokenRange::new(0, 8), TokenRange::new(0, 2)],
        "the groups inside the view, as its own ranges"
    );
    assert!(view.parser_tokens().is_none(), "a view ending before its record has no pad");
    assert!(t.slice(TokenRange::new(70, 75)).unwrap().parser_tokens().is_some());
    assert_eq!(t.digest(TokenRange::new(2, 70)), view.digest(view.all()));
}

/// Two builders handed the same tokens write equal bytes (rule 25). Prints
/// `test tests::two_builders_write_equal_bytes ... ok`.
#[test]
fn two_builders_write_equal_bytes() {
    let (one, _) = round_trip_record(testing::arena());
    let (two, _) = round_trip_record(testing::arena());
    assert_eq!(&one[..], &two[..]);
}

/// The byte offset in `bytes` of entry `row` of a column's slice.
fn offset_in<T>(bytes: &[u8], column: &[T], row: usize) -> usize {
    let entry = column[row..].as_ptr().cast::<u8>();
    bytes.partition_point(|byte| core::ptr::from_ref(byte) < entry)
}

#[test]
fn word_and_context_must_agree_on_edition() {
    let arena = testing::arena();
    let mut builder = TokensBuilder::new();
    let ctx = builder.context(arena, node(
        Ctx::root(Edition::E2021), MarkOf::This, Transparency::Transparent, Edition::E2015, false,
    )).unwrap();
    let mut token = NewToken {
        word: ident(), lexeme: Some("async"), joined: false, ctx, origin: Origin::Input(0),
    };
    assert!(matches!(builder.push(arena, token), Err(crate::BuildError::Word { token: 0, .. })));
    token.word = parser::word(SyntaxKind::IDENT, SyntaxKind::IDENT, parser::Edition::Edition2015);
    builder.push(arena, token).unwrap();
    let bytes = builder.finish(arena).unwrap();
    assert_eq!(Tokens::open(bytes).unwrap().edition(0), Edition::E2015);
    let root = open_as::<TokensRoot>(bytes, TOKENS_SCHEMA).unwrap();
    let at = offset_in(bytes, root.words.follow(bytes).unwrap(), 0);
    bytes[at..at + 4].copy_from_slice(&ident().to_le_bytes());
    assert!(matches!(Tokens::open(bytes), Err(OpenError::Invalid { column: Column::Words, row: 0, .. })));
}

#[test]
fn expansion_words_must_be_raw_parser_input() {
    let arena = testing::arena();
    let mut builder = TokensBuilder::new();
    let mut token = NewToken {
        word: plain(SyntaxKind::R_ANGLE), lexeme: None, joined: false,
        ctx: Ctx::root(Edition::E2021), origin: Origin::Input(0),
    };
    for kind in [SyntaxKind::SHR, SyntaxKind::DOT2EQ, SyntaxKind::NEWLINE, SyntaxKind::GEN_KW] {
        token.word = plain(kind);
        assert!(matches!(builder.push(arena, token), Err(crate::BuildError::Word { token: 0, .. })));
    }
    token.word = plain(SyntaxKind::R_ANGLE);
    builder.push(arena, token).unwrap();
    token.lexeme = Some("dyn");
    token.word = parser::word(SyntaxKind::IDENT, SyntaxKind::DYN_KW, ED);
    assert!(matches!(builder.push(arena, token), Err(crate::BuildError::Word { token: 1, .. })));
    token.ctx = Ctx::root(Edition::E2015);
    token.word = parser::word(SyntaxKind::IDENT, SyntaxKind::DYN_KW, parser::Edition::Edition2015);
    builder.push(arena, token).unwrap();
    let bytes = builder.finish(arena).unwrap();
    assert_eq!(Tokens::open(bytes).unwrap().text(1), "dyn");
    let root = open_as::<TokensRoot>(bytes, TOKENS_SCHEMA).unwrap();
    let at = offset_in(bytes, root.words.follow(bytes).unwrap(), 0);
    bytes[at..at + 4].copy_from_slice(&plain(SyntaxKind::SHR).to_le_bytes());
    assert!(matches!(Tokens::open(bytes), Err(OpenError::Invalid { column: Column::Words, row: 0, .. })));
}

#[test]
fn delimiter_depth_includes_the_last_stack_slot() {
    let mut words = [plain(SyntaxKind::L_PAREN); 2048];
    words[1024..].fill(plain(SyntaxKind::R_PAREN));
    assert_eq!(crate::form::check_delimiters(&words, &[]), Ok(()));
    words[1024] = plain(SyntaxKind::L_BRACK);
    assert!(matches!(crate::form::check_delimiters(&words, &[]), Err((1024, _))));
}

#[test]
fn open_refuses_a_lexeme_split_inside_utf8() {
    let bytes = idents(testing::arena(), &[("é", false), ("x", false)], Transparency::Opaque);
    let root = open_as::<TokensRoot>(bytes, TOKENS_SCHEMA).unwrap();
    let at = offset_in(bytes, root.lexeme_ends.follow(bytes).unwrap(), 0);
    bytes[at..at + 4].copy_from_slice(&1u32.to_le_bytes());
    assert!(matches!(Tokens::open(bytes), Err(OpenError::Invalid { column: Column::LexemeEnds, row: 0, .. })));
}

#[test]
fn invisible_groups_must_balance_visible_pairs() {
    let arena = testing::arena();
    let mut empty = TokensBuilder::new();
    empty.group(arena, TokenRange::new(0, 0)).unwrap();
    let stream = Tokens::open(empty.finish(arena).unwrap()).unwrap();
    assert!(stream.is_empty());
    assert_eq!(stream.groups().collect::<List<_>>(), [TokenRange::new(0, 0)]);
    // A group cutting across "()()" can have equal depth at both ends.
    for range in [TokenRange::new(0, 1), TokenRange::new(1, 3), TokenRange::new(1, 4)] {
        let mut builder = TokensBuilder::new();
        for i in 0..4 {
            let kind = if i % 2 == 0 { SyntaxKind::L_PAREN } else { SyntaxKind::R_PAREN };
            builder.push(arena, NewToken {
                word: plain(kind) | if i == range.start { parser::FRAGMENT } else { 0 },
                lexeme: None, joined: false, ctx: Ctx::root(Edition::E2021), origin: Origin::Input(i),
            }).unwrap();
        }
        builder.group(arena, range).unwrap();
        assert!(matches!(builder.finish(arena), Err(crate::BuildError::Group { row: 0, .. })));
    }
    let (bytes, _) = round_trip_record(arena);
    let root = open_as::<TokensRoot>(bytes, TOKENS_SCHEMA).unwrap();
    let at = offset_in(bytes, root.groups.follow(bytes).unwrap(), 1) + 4;
    // Move the end past the opening paren at token 4.
    bytes[at..at + 4].copy_from_slice(&5u32.to_le_bytes());
    assert!(matches!(Tokens::open(bytes), Err(OpenError::Invalid { column: Column::Groups, row: 1, .. })));
}

#[test]
fn all_extension_masks_survive_both_parser_views() {
    let arena = testing::arena();
    let mut source = parser::Input::with_capacity(128);
    for bits in 0..=127u8 {
        source.push_ident(SyntaxKind::IDENT, ED);
        source.mark_extensions(usize::from(bits), parser::Extensions::from_bits(bits).unwrap());
    }
    let words = source.words();
    let mut builder = TokensBuilder::new();
    for &word in &words[..128] {
        builder.push(arena, NewToken {
            word, lexeme: Some("é"), joined: false, ctx: Ctx::root(Edition::E2021), origin: Origin::Input(0),
        }).unwrap();
    }
    let tokens = Tokens::open(builder.finish(arena).unwrap()).unwrap();
    assert_eq!(tokens.words(tokens.all()).unwrap(), &words[..128]);
    assert_eq!(tokens.parser_tokens().unwrap().marked(), parser::Extensions::ALL_BLAZE);
    let mut copied = parser::Input::with_capacity(1);
    for bits in 0..=127u8 {
        let i = u32::from(bits);
        copied.clear();
        tokens.slice(TokenRange::new(i, i + 1)).unwrap().copy_words_into(&mut copied).unwrap();
        assert_eq!(copied.tokens().marked().bits(), bits);
    }
}

#[test]
fn fragment_bits_match_invisible_openers_even_for_empty_groups() {
    let arena = testing::arena();
    for marked in [false, true] {
        let mut builder = TokensBuilder::new();
        builder.push(arena, NewToken {
            word: ident() | if marked { parser::FRAGMENT } else { 0 },
            lexeme: Some("x"), joined: false, ctx: Ctx::root(Edition::E2021), origin: Origin::Input(0),
        }).unwrap();
        builder.group(arena, TokenRange::new(0, 0)).unwrap();
        if marked {
            let bytes = builder.finish(arena).unwrap();
            let root = open_as::<TokensRoot>(bytes, TOKENS_SCHEMA).unwrap();
            let at = offset_in(bytes, root.words.follow(bytes).unwrap(), 0);
            bytes[at..at + 4].copy_from_slice(&ident().to_le_bytes());
            assert!(matches!(Tokens::open(bytes), Err(OpenError::Invalid { column: Column::Words, row: 0, .. })));
        } else {
            assert!(matches!(builder.finish(arena), Err(crate::BuildError::Word { token: 0, .. })));
        }
    }
}

fn two_idents(arena: Arena<'_>) -> &mut [u8] {
    let mut b = TokensBuilder::new();
    for (text, at) in [("a", 0), ("b", 1)] {
        b.push(
            arena,
            NewToken {
                word: ident() | if at == 0 { parser::FRAGMENT } else { 0 },
                lexeme: Some(text),
                joined: false,
                ctx: Ctx::root(Edition::E2021),
                origin: Origin::Input(at),
            },
        )
        .unwrap();
    }
    b.group(arena, TokenRange::new(0, 2)).unwrap();
    b.finish(arena).unwrap()
}

/// A buffer cut short is refused by blaze-format's header check. Prints
/// `test tests::open_refuses_a_short_payload ... ok`.
#[test]
fn open_refuses_a_short_payload() {
    let bytes = two_idents(testing::arena());
    let short = &bytes[..bytes.len() - 16];
    assert!(
        matches!(Tokens::open(short), Err(OpenError::Format(FormatError::Header(_)))),
        "{:?}",
        Tokens::open(short)
    );
}

/// A lexeme number past the table is refused as that, naming the token, the number and the
/// table's size. Prints `test tests::open_refuses_a_lexeme_out_of_range ... ok`.
#[test]
fn open_refuses_a_lexeme_out_of_range() {
    let bytes = two_idents(testing::arena());
    let at = {
        let root = open_as::<TokensRoot>(bytes, TOKENS_SCHEMA).unwrap();
        offset_in(bytes, root.lexeme_of.follow(bytes).unwrap(), 1)
    };
    bytes[at..at + 4].copy_from_slice(&5u32.to_le_bytes());
    assert_eq!(
        Tokens::open(&bytes).unwrap_err(),
        OpenError::LexemeOutOfRange { token: 1, index: 5, lexemes: 2 }
    );
}

/// A group ending past the last token is refused as that, naming the column and the row.
/// Prints `test tests::open_refuses_a_range_past_the_end ... ok`.
#[test]
fn open_refuses_a_range_past_the_end() {
    let bytes = two_idents(testing::arena());
    let at = {
        let root = open_as::<TokensRoot>(bytes, TOKENS_SCHEMA).unwrap();
        offset_in(bytes, root.groups.follow(bytes).unwrap(), 0) + 4
    };
    bytes[at..at + 4].copy_from_slice(&9u32.to_le_bytes());
    assert_eq!(
        Tokens::open(&bytes).unwrap_err(),
        OpenError::RangePastEnd { column: Column::Groups, row: 0, end: 9, tokens: 2 }
    );
    // Moving the entire group past EOF also leaves a stale fragment bit at token 0.
    // The malformed range must still be reported at its own row.
    bytes[at - 4..at].copy_from_slice(&8u32.to_le_bytes());
    assert_eq!(
        Tokens::open(bytes).unwrap_err(),
        OpenError::RangePastEnd { column: Column::Groups, row: 0, end: 9, tokens: 2 }
    );
}

/// A record of identifiers `(text, joined)`, each in one context of `transparency`.
fn idents<'a>(arena: Arena<'a>, tokens: &[(&str, bool)], transparency: Transparency) -> &'a mut [u8] {
    let mut b = TokensBuilder::new();
    let root = Ctx::root(Edition::E2021);
    let ctx = b.context(arena, node(root, MarkOf::This, transparency, Edition::E2021, false)).unwrap();
    for (at, &(text, joined)) in tokens.iter().enumerate() {
        b.push(
            arena,
            NewToken { word: ident(), lexeme: Some(text), joined, ctx, origin: Origin::Input(u32::try_from(at).unwrap()) },
        )
        .unwrap();
    }
    b.finish(arena).unwrap()
}

/// `x y x` digests alike whether it is a whole record (lexemes numbered x=0, y=1) or tokens
/// 1..4 of `y x y x` (y=0, x=1), whose last token is joined to one outside the range; one
/// joined flag, one mark or one lexeme changed changes it. Prints
/// `test tests::digest_is_of_the_tokens_alone ... ok`.
#[test]
fn digest_is_of_the_tokens_alone() {
    let arena = testing::arena();
    let semi = Transparency::SemiOpaque;
    let a_bytes = idents(arena, &[("x", true), ("y", false), ("x", false)], semi);
    let b_bytes = idents(arena, &[("y", false), ("x", true), ("y", false), ("x", true)], semi);
    let a = Tokens::open(&a_bytes).unwrap();
    let b = Tokens::open(&b_bytes).unwrap();
    assert_ne!(a.lexeme_of(0), b.lexeme_of(1), "the two tables number x differently");
    let digest = a.digest(a.all());
    assert_eq!(digest, b.digest(TokenRange::new(1, 4)));

    let joined = idents(arena, &[("x", false), ("y", false), ("x", false)], semi);
    let marked = idents(arena, &[("x", true), ("y", false), ("x", false)], Transparency::Opaque);
    let lexeme = idents(arena, &[("x", true), ("z", false), ("x", false)], semi);
    for (what, bytes) in [("a joined flag", &joined), ("a mark", &marked), ("a lexeme", &lexeme)] {
        let other = Tokens::open(bytes).unwrap();
        assert_ne!(other.digest(other.all()), digest, "{what} changed and the digest did not");
    }

    // `local_inner` round-trips in `NodeRow` and changes the token digest.
    let mut b = TokensBuilder::new();
    let root = Ctx::root(Edition::E2021);
    let mut li_node = node(root, MarkOf::This, semi, Edition::E2021, false);
    li_node.mark.local_inner = true;
    let li_ctx = b.context(arena, li_node).unwrap();
    for (at, &(text, joined)) in [("x", true), ("y", false), ("x", false)].iter().enumerate() {
        b.push(
            arena,
            NewToken {
                word: ident(),
                lexeme: Some(text),
                joined,
                ctx: li_ctx,
                origin: Origin::Input(u32::try_from(at).unwrap()),
            },
        )
        .unwrap();
    }
    let li_bytes = b.finish(arena).unwrap();
    let li = Tokens::open(&li_bytes).unwrap();
    assert_eq!(li.mark(0).map(|m| m.local_inner), Some(true), "local_inner round-trips");
    assert_ne!(li.digest(li.all()), digest, "local_inner changed and the digest did not");
}

#[test]
fn pipe_spacing_survives_token_storage() {
    let arena = testing::arena();
    for (joint, expected) in [(true, "|>"), (false, "| >")] {
        let mut builder = TokensBuilder::new();
        let pipe = plain(SyntaxKind::PIPE) | if joint { parser::JOINT } else { 0 };
        let gt = plain(SyntaxKind::R_ANGLE);
        for (i, word, joined) in [(0, pipe, joint), (1, gt, false)] {
            builder
                .push(
                    arena,
                    NewToken {
                        word,
                        lexeme: None,
                        joined,
                        ctx: Ctx::root(Edition::E2021),
                        origin: Origin::Input(i),
                    },
                )
                .unwrap();
        }
        let tokens = Tokens::open(builder.finish(arena).unwrap()).unwrap();
        assert_eq!(tokens.words(tokens.all()).unwrap(), &[pipe, gt]);
        let mut text = Text::new();
        tokens.shown(tokens.all(), &mut text).unwrap();
        assert_eq!(text, expected);
    }
}

/// `999` `.` `try_into` `(` `)` stays five words, and `shown` never prints the float `999.`:
/// `999 .try_into()` with the `.` joined, `999 . try_into()` without. Prints
/// `test tests::an_integer_and_a_dot_stay_two_tokens ... ok`.
#[test]
fn an_integer_and_a_dot_stay_two_tokens() {
    let arena = testing::arena();
    for (dot_joined, wanted) in [(true, "999 .try_into()"), (false, "999 . try_into()")] {
        let mut b = TokensBuilder::new();
        let tokens: [(u32, Option<&str>, bool); 5] = [
            (parser::word(SyntaxKind::INT_NUMBER, SyntaxKind::EOF, ED), Some("999"), true),
            (plain(SyntaxKind::DOT), None, dot_joined),
            (ident(), Some("try_into"), true),
            (plain(SyntaxKind::L_PAREN), Some("("), true),
            (plain(SyntaxKind::R_PAREN), None, false),
        ];
        for (at, (word, lexeme, joined)) in tokens.into_iter().enumerate() {
            b.push(
                arena,
                NewToken {
                    word,
                    lexeme,
                    joined,
                    ctx: Ctx::root(Edition::E2021),
                    origin: Origin::Input(u32::try_from(at).unwrap()),
                },
            )
            .unwrap();
        }
        let bytes = b.finish(arena).unwrap();
        let t = Tokens::open(&bytes).unwrap();
        let kinds: List<SyntaxKind> =
            t.words(t.all()).unwrap().iter().map(|&word| parser::word_kind(word)).collect();
        assert_eq!(
            kinds,
            [
                SyntaxKind::INT_NUMBER,
                SyntaxKind::DOT,
                SyntaxKind::IDENT,
                SyntaxKind::L_PAREN,
                SyntaxKind::R_PAREN
            ]
        );
        let mut shown = Text::new();
        t.shown(t.all(), &mut shown).unwrap();
        assert_eq!(shown, wanted);
        assert!(!shown.contains("999."), "a float in {shown:?}");
    }
}
