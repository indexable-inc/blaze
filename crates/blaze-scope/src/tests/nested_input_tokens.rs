//! E3 (D122, "An expansion is its token record"): a call written inside an expansion takes its
//! input as a token sub-range of that expansion's sealed stream (crate::nested_input), never its
//! rendered text lexed again, so `$crate` and definition-site marks survive at any depth and the
//! call's key holds them.
//!
//! The shape: objc2's `extern_class!`-style chain (tempo census, 2026-11-17: objc2_foundation's
//! `NSString`/`NSMutableString` NotFound in 858 + 254 + 84 fns). `a!` passes `$crate::inner` to
//! `b!`, which calls it. Lexing `b!`'s input from `a!`'s rendered text gave each token the root
//! context: `$crate` was rendered `crate` with no mark, so `crate::inner!` was looked up in the
//! calling crate, where there is no `inner`, and `S` was never declared.

use blaze_expand::{
    Call, CallSite, Ctx, DefAt, DefSite, Delim, Edition, ExpandCx, Expanded, Export, HostAsk, HostError, HostWhy,
    IncludeAs, Included, LitKind, LocalInner, MacroDefinition, MarkOf, Place, PlaceOf, ProcCall, Produced, Raw,
    Spacing, TokenKind, TokenStream, call_key, expand, lex, lex_inside,
};
use blaze_id::{ContentId, CrateItemKey};
use crate::guarded::{GuardedString, GuardedVec};
use blaze_own::Alloc;
use core::fmt::Write;
use blaze_surface::{ItemIndex, Namespace, PathKind};
use blaze_zir::file_items::{Outline, outline, outline_tokens};

use super::entry::{Texts, input, resolved};
use crate::names::Written;
use crate::nested_input::{ExpansionTokens, InputCut};
use crate::resolve::{TokenRecorder, render_with};

fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

/// The objc2 shape: `a!` hands `$crate::inner` to `b!` as a `path`, `b!` calls it.
const OBJC2_DEP: &str = "#![no_core]
#[macro_export]
macro_rules! a { () => { $crate::b!{ ($crate::inner) } } }
#[macro_export]
macro_rules! b { (($m:path)) => { $m!{} } }
#[macro_export]
macro_rules! inner { () => { pub struct S; } }
";

const OBJC2_USER: &str = "#![no_core]
dep::a!();
";

static OBJC2: Texts = Texts(&[&[("/user/lib.rs", OBJC2_USER)], &[("/dep/lib.rs", OBJC2_DEP)]]);

/// Three levels: `$crate` passed down as a `tt` (`a!` to `b!`), then as a `path` (`b!` to `c!`),
/// and called by `c!`.
const DEEP_DEP: &str = "#![no_core]
#[macro_export]
macro_rules! a { () => { $crate::b!{ $crate } } }
#[macro_export]
macro_rules! b { ($k:tt) => { $k::c!{ ($k::inner) } } }
#[macro_export]
macro_rules! c { (($m:path)) => { $m!{} } }
#[macro_export]
macro_rules! inner { () => { pub struct T; } }
";

const DEEP_USER: &str = "#![no_core]
dep::a!();
";

static DEEP: Texts = Texts(&[&[("/user/lib.rs", DEEP_USER)], &[("/dep/lib.rs", DEEP_DEP)]]);

/// Where `name` written in the user crate's root resolves: the defining crate's index.
fn declared_in(texts: &'static Texts, name: &'static str) -> Result<usize, GuardedString<'static>> {
    let crates = [input("user", "/user/lib.rs", &[("dep", 1)]), input("dep", "/dep/lib.rs", &[])];
    let names = resolved(&crates, texts);
    let segments = &[name];
    let alloc = heap();
    names
        .item_at(names.root(0), Namespace::Types, Written { kind: PathKind::Plain, segments }, alloc)
        .map(|at| at.krate)
        .map_err(|e| {
            let mut message = GuardedString::new_in(alloc);
            write!(message, "{e:?}; notes {:?}", names.notes(0)).expect("format name lookup failure");
            message
        })
}

/// Rule: `b!`, called in `a!`'s expansion, takes `($crate::inner)` as `a!`'s tokens, the
/// `$crate` keeping the dependency's mark, so `$m!{}` calls the dependency's `inner!` and `S`
/// is declared in the user crate (index 0), where the call stands.
///
/// Expected: passes. Control: before E3 the input was lexed from the rendered text and the
/// lookup failed: `crate::inner` resolved in the user crate, which has no `inner` (a NotFound
/// macro error), so `S` was not declared and `item_at` answered an error.
#[test]
fn objc2_shape_a_crate_path_passed_to_a_nested_call_keeps_its_crate() {
    let at = declared_in(&OBJC2, "S");
    assert_eq!(at, Ok(0), "`S` is declared in the user crate by the dependency's `inner!`");
}

/// Rule: three levels deep, `$crate` passed as a `tt` and then as a `path`, keeps the
/// dependency's mark; `T` is declared in the user crate.
#[test]
fn three_levels_pass_crate_as_tt_and_as_path() {
    let at = declared_in(&DEEP, "T");
    assert_eq!(at, Ok(0), "`T` is declared in the user crate by the dependency's `inner!`");
}

/// No host: the definitions here read nothing outside.
struct NoHost;

impl ExpandCx for NoHost {
    fn env(&self, _: &str) -> Result<Option<&str>, HostError> {
        Err(HostError { ask: HostAsk::Env, why: HostWhy::Refused })
    }

    fn cfg(&self, _: &TokenStream<'_>) -> Result<bool, HostError> {
        Err(HostError { ask: HostAsk::Cfg, why: HostWhy::Refused })
    }

    fn include(&self, _: &str, _: IncludeAs) -> Result<Included<'_>, HostError> {
        Ok(Included::Missing)
    }

    fn place(&self, _: PlaceOf) -> Result<Place<'_>, HostError> {
        Ok(Place::Number(1))
    }

    fn run_proc_macro<'a>(&self, _: &MacroDefinition<'_>, _: ProcCall<'_>, _: Alloc<'a>) -> Result<Produced<'a>, HostError> {
        Err(HostError { ask: HostAsk::ProcMacro, why: HostWhy::Refused })
    }
}

const DEP_KEY: CrateItemKey = CrateItemKey(ContentId([3; 32]));
const USER_KEY: CrateItemKey = CrateItemKey(ContentId([4; 32]));

fn site() -> CallSite {
    CallSite { edition: Edition::E2021, panic_edition: Edition::E2021, ctx: Ctx::root(Edition::E2021) }
}

fn token_place(start: usize, end: usize, token: usize) -> (u32, u32, u32) {
    (
        u32::try_from(start).expect("token start"),
        u32::try_from(end).expect("token end"),
        u32::try_from(token).expect("token index"),
    )
}

/// `m!()` of `macro_rules! m { () => { b!{ (Hidden) } } }` defined in [`DEP_KEY`]: its
/// expansion rendered as `expand_decls` renders it, its tokens sealed with the call's key, and
/// the nested call's input as [`ExpansionTokens::input`] cuts it (with that key and the
/// text between the nested call's braces).
fn nested_input_of_def_site_name() -> (TokenStream<'static>, ContentId, GuardedString<'static>, GuardedVec<'static, Option<u32>>) {
    let alloc = heap();
    let body = lex("() => { b!{ (Hidden) } };", Edition::E2021, alloc).expect("the body lexes");
    let at = DefAt { site: DefSite { krate: DEP_KEY, module: None }, edition: Edition::E2021, export: Export::Exported, local_inner: LocalInner::No, transparency: None };
    let def = MacroDefinition::rules(body, at);
    let input = lex_inside("", Edition::E2021, alloc).expect("the input lexes");
    let call = Call::fn_like(&input, site());
    let expansion = match expand(&def, &call, &NoHost, alloc).expect("the call expands") {
        Expanded::Expansion(expansion) => expansion,
        Expanded::NeedsExpanded(_) => panic!("the call is not eager"),
    };
    let mut places: GuardedVec<'static, (u32, u32, u32)> = GuardedVec::new_in(alloc);
    let mut words: GuardedVec<'static, Option<u32>> = GuardedVec::new_in(alloc);
    let text = render_with(
        &expansion.tokens,
        Some(USER_KEY),
        |at| expansion.hygiene(at).mark.map(|mark| mark.site.krate),
        &mut |token, start, end, _| places.push(token_place(start, end, token)),
        Some(&mut words),
        None,
        alloc,
    )
    .expect("the expansion renders");
    let key = call_key(&def, &call).0;
    let mut sealed = expansion.tokens.clone();
    sealed.seal(key);
    let tokens = ExpansionTokens { stream: &sealed, text: &text, places: &places, words: &words };
    let (open, close) = (text.find('{').expect("the nested call's brace"), text.rfind('}').expect("its close"));
    let inside = &text[open + 1..close];
    let nested = tokens.input(inside, InputCut::Inside).expect("the nested input is a range of the expansion's tokens");
    let written = nested.written(alloc);
    (nested.copy_in(alloc).expect("the range copies"), key, GuardedString::from_str_in(inside, alloc), written)
}

/// Rule: a definition-site name (`Hidden`, written in `m!`'s body) passed through the nested
/// call `b!{ (Hidden) }` keeps its hygiene: the copied token's mark is the definition's
/// (`DEP_KEY`), sealed as `Outer(m!'s key)`. Its indexes as written are the words the renderer
/// placed (`(`, `Hidden`, `)`: 0, 1, 2). Control: the same text lexed (what `expand_decls` did
/// before E3) has no mark at all.
#[test]
fn a_def_site_name_through_a_nested_call_keeps_its_hygiene() {
    let (copy, key, inside, written) = nested_input_of_def_site_name();
    let at = (0..copy.len()).find(|&i| copy.text_at(i) == "Hidden").expect("the input holds `Hidden`");
    let mark = copy.hygiene(copy.tokens()[at].ctx).mark.expect("`Hidden` keeps the definition's mark");
    assert_eq!(mark.site.krate, DEP_KEY, "the mark is the definition's");
    assert_eq!(mark.of, MarkOf::Outer(key), "the outer expansion's own mark is sealed with its call's key");
    assert_eq!(written.as_slice(), &[Some(0), Some(1), Some(2)], "the input's tokens indexed as written");
    let lexed = lex_inside(&inside, Edition::E2021, heap()).expect("the text lexes");
    let again = (0..lexed.len()).find(|&i| lexed.text_at(i) == "Hidden").expect("the text holds `Hidden`");
    assert!(lexed.hygiene(lexed.tokens()[again].ctx).mark.is_none(), "control: the lexed text has lost the mark");
}

/// Rule 21: two calls of one definition whose inputs have equal text and different contexts
/// (the nested input's marked tokens, and the same text lexed at the root) get different keys.
/// Control: the lexed input called twice is one key.
#[test]
fn equal_input_text_with_different_contexts_is_two_keys() {
    let (copy, _, inside, _) = nested_input_of_def_site_name();
    let lexed = lex_inside(&inside, Edition::E2021, heap()).expect("the text lexes");
    assert!((0..copy.len()).map(|i| copy.text_at(i)).eq((0..lexed.len()).map(|i| lexed.text_at(i))),
        "the two inputs have equal text");
    let body = lex("($($t:tt)*) => {};", Edition::E2021, heap()).expect("the body lexes");
    let at = DefAt { site: DefSite { krate: USER_KEY, module: None }, edition: Edition::E2021, export: Export::Local, local_inner: LocalInner::No, transparency: None };
    let def = MacroDefinition::rules(body, at);
    let marked = call_key(&def, &Call::fn_like(&copy, site()));
    let plain = call_key(&def, &Call::fn_like(&lexed, site()));
    assert_ne!(marked, plain, "the key covers the input's contexts");
    assert_eq!(plain, call_key(&def, &Call::fn_like(&lexed, site())), "control: one input, one key");
}

// ---------------------------------------------------------------------------------------------
// Differential oracle tests: `TokenRecorder` + `outline_tokens` vs `outline`.

const ALL_EDITIONS: [Edition; 4] = [Edition::E2015, Edition::E2018, Edition::E2021, Edition::E2024];

/// Asserts that `from_tokens` (`outline_tokens`) equals `from_text` (`outline`) in every `Item`,
/// `range`, `hash`, `signature_hash`, `names_digest`, `flags`, `attrs`, `surface`, and `errors`.
fn assert_outlines_identical(from_tokens: &Outline<'_>, from_text: &Outline<'_>, ctx: &str) {
    assert_eq!(from_tokens.items(), from_text.items(), "{ctx}: items");
    for (idx, (a, b)) in from_tokens.items().iter().zip(from_text.items()).enumerate() {
        assert_eq!(a.range, b.range, "{ctx}: item {idx} range");
        assert_eq!(a.hash, b.hash, "{ctx}: item {idx} hash");
        assert_eq!(a.signature_hash, b.signature_hash, "{ctx}: item {idx} signature_hash");
        assert_eq!(a.flags, b.flags, "{ctx}: item {idx} flags");
        assert_eq!(from_tokens.attrs(a), from_text.attrs(b), "{ctx}: item {idx} attrs");
        let item_idx = ItemIndex(u32::try_from(idx).expect("small test outline"));
        assert_eq!(
            from_tokens.names_digest(item_idx),
            from_text.names_digest(item_idx),
            "{ctx}: item {idx} names_digest"
        );
    }
    assert_eq!(from_tokens.file_attrs(), from_text.file_attrs(), "{ctx}: file_attrs");
    assert_eq!(
        (from_tokens.flags(), from_tokens.own_flags()),
        (from_text.flags(), from_text.own_flags()),
        "{ctx}: flags"
    );
    assert_eq!(from_tokens.surface(), from_text.surface(), "{ctx}: surface");
    assert_eq!(from_tokens.errors(), from_text.errors(), "{ctx}: errors");
    for (ea, eb) in from_tokens.errors().iter().zip(from_text.errors()) {
        assert_eq!(from_tokens.message(ea), from_text.message(eb), "{ctx}: error message");
    }
    assert_eq!(from_tokens, from_text, "{ctx}: full Outline equality");
}

/// Renders `stream` with [`TokenRecorder`], verifies `expect_recorded`, and when recorded asserts
/// `outline_tokens(rendered, cols, edition, alloc) == outline(rendered, edition, alloc)`.
fn check_recorded_oracle(stream: &TokenStream<'_>, edition: Edition, expect_recorded: bool, ctx: &str) {
    let alloc = heap();
    let mut rec = TokenRecorder::with_capacity_in(stream.len(), edition, alloc);
    let rendered = render_with(
        stream,
        Some(USER_KEY),
        |_| Some(DEP_KEY),
        &mut |_, _, _, _| {},
        Option::<&mut GuardedVec<'_, Option<u32>>>::None,
        Some(&mut rec),
        alloc,
    )
    .expect("render succeeds");
    let cols = rec.finish(rendered.as_str());
    assert_eq!(
        cols.is_some(),
        expect_recorded,
        "{ctx} ({edition:?}): expected recorded={expect_recorded}, rendered={rendered:?}"
    );
    if let Some(cols) = cols {
        let from_tokens = outline_tokens(rendered.as_str(), &cols, edition, alloc)
            .unwrap_or_else(|e| panic!("{ctx} ({edition:?}): outline_tokens refused: {e}"));
        let from_text = outline(rendered.as_str(), edition, alloc);
        assert_outlines_identical(&from_tokens, &from_text, ctx);
    }
}

#[test]
fn nested_input_indexes_follow_the_rendered_negative_literal_and_dollar_punctuation() {
    let alloc = heap();
    let edition = Edition::E2021;
    let root = Ctx::root(edition);
    let mut stream = TokenStream::new_in(alloc);
    stream.open(Delim::Paren, root).unwrap();
    stream.literal(LitKind::Integer, "-1i32", 3, root).unwrap();
    stream.punct(',', Spacing::Alone, root).unwrap();
    stream.punct('$', Spacing::Alone, root).unwrap();
    stream.literal(LitKind::Str, "crate", 0, root).unwrap();
    stream.close(Delim::Paren, root).unwrap();
    let mut places = GuardedVec::new_in(alloc);
    let mut words = GuardedVec::new_in(alloc);
    let text = render_with(
        &stream, Some(USER_KEY), |_| Some(DEP_KEY),
        &mut |at, start, end, krate| {
            assert!(krate.is_none());
            places.push(token_place(start, end, at));
        },
        Some(&mut words), None, alloc,
    ).expect("the stream renders");
    let tokens = ExpansionTokens { stream: &stream, text: &text, places: &places, words: &words };
    let inside = &text[1..text.len() - 1];
    let input = tokens.input(inside, InputCut::Inside).expect("the parentheses delimit the input");
    assert_eq!(input.written(alloc).as_slice(), &[Some(0), Some(2), Some(3), Some(4)]);
    let written = lex_inside(inside, edition, alloc).expect("the rendered input lexes");
    assert!((0..written.len()).map(|at| written.text_at(at)).eq(["", "1i32", "", "", "crate"]));
    assert!(matches!(written.tokens()[3].kind, TokenKind::Punct { char: '$', .. }));
    assert!(matches!(written.tokens()[4].kind, TokenKind::Literal { kind: LitKind::Str, .. }));
}

/// Expands `macro_rules! m { $body }` with `input` in `edition`, returning the expanded stream.
fn expand_rules(body: &str, input: &str, edition: Edition) -> TokenStream<'static> {
    let alloc = heap();
    let body = lex(body, edition, alloc).expect("macro body lexes");
    let at = DefAt {
        site: DefSite { krate: DEP_KEY, module: None },
        edition,
        export: Export::Exported,
        local_inner: LocalInner::No,
        transparency: None,
    };
    let def = MacroDefinition::rules(body, at);
    let input = lex_inside(input, edition, alloc).expect("macro input lexes");
    let call_site = CallSite { edition, panic_edition: edition, ctx: Ctx::root(edition) };
    let call = Call::fn_like(&input, call_site);
    match expand(&def, &call, &NoHost, alloc).expect("macro expands") {
        Expanded::Expansion(exp) => exp.tokens,
        Expanded::NeedsExpanded(_) => panic!("unexpected eager macro"),
    }
}

/// Differential oracle across all editions (2015, 2018, 2021, 2024): edition-sensitive keywords
/// (`async`, `await`, `try`, `dyn`, `gen`, `raw`, `safe`), raw identifiers (`r#async`, `r#union`,
/// `r#match`, `r#gen`), contextual keywords (`union`, `default`, `macro_rules`, `auto`), `_`,
/// attributes, doc comments, and complex items.
#[test]
fn outline_tokens_matches_outline_across_all_editions_and_keywords() {
    let cases = [
        (
            "edition_keywords_and_raw_idents",
            "#![warn(dead_code)]
            /// outer doc
            #[cfg(all())]
            pub(crate) struct S<'a> { pub f: &'a u8, pub r#match: u32, pub r#union: u32, pub r#async: u32 }
            pub union U { a: u32, b: f32 }
            pub auto trait Marker {}
            impl Marker for S<'static> { default fn m(&self) {} }
            extern \"C\" { pub safe fn s_fn(); pub unsafe fn u_fn(); }
            const _: () = ();
            extern crate core as _;
            macro_rules! local_m { ($x:ident) => { struct $x; }; }
            fn use_kw(x: &dyn Marker, a: &raw const u8) { let _ = (x, a); }
            async fn af() { let _ = async { 1 }.await; }
            fn try_and_gen(try_v: u8, gen: u8) -> u8 { try_v + gen }",
        ),
        (
            "edition_2015_kw_as_ident",
            "fn async(await: u8, dyn: u8, try: u8, gen: u8, raw: u8, safe: u8) -> u8 { await + dyn + try + gen + raw + safe }",
        ),
        (
            "raw_and_contextual_items",
            "pub struct r#gen;
            pub fn r#try() {}
            pub fn r#raw() {}
            pub fn r#safe() {}
            pub trait T = Copy + Send;
            pub enum E { #[cfg(a)] A = 1, B(u8), C { x: u8 } }",
        ),
    ];
    for (name, src) in cases {
        for edition in ALL_EDITIONS {
            // Lex in E2015 for snippets that use later keywords as identifiers cleanly, or in the target edition.
            let stream = lex(src, edition, heap()).expect("test snippet lexes");
            check_recorded_oracle(&stream, edition, true, name);
        }
    }
}

/// Differential oracle for `$crate` inside and outside `macro_rules!` / `macro`, and for
/// lifetimes `'a`, `'static`, `'_`, single-token `Ident("'a")`, and raw lifetimes `'r#async`
/// (recorded in E2021+/E2024; `needs_lex` in E2015/E2018 where the lexer splits `'r#async`).
#[test]
fn outline_tokens_matches_outline_for_dollar_crate_and_lifetimes() {
    for edition in ALL_EDITIONS {
        // `$crate` outside a macro definition (rendered `crate`) and inside `macro_rules!` (rendered `$crate`).
        let expanded = expand_rules(
            "() => {
                pub use $crate::foo::Bar;
                pub fn f<'a, 'b: 'a>(x: &'a str, y: &'static str, z: &'_ u8) -> &'a str { let _ = (y, z); x }
                macro_rules! inner { () => { $crate::helper!(); }; }
            };",
            "",
            edition,
        );
        check_recorded_oracle(&expanded, edition, true, "dollar_crate_and_lifetimes");

        // Raw lifetime `'r#async`: Punct('\'', Joint) + Ident(Raw::Yes, "async") AND Ident(Raw::No, "r#async").
        let ctx = Ctx::root(edition);
        for (label, raw, name) in [
            ("raw_lifetime_raw_yes", Raw::Yes, "async"),
            ("raw_lifetime_raw_no_prefix", Raw::No, "r#async"),
        ] {
            let mut s = TokenStream::new_in(heap());
            s.ident("pub", ctx).unwrap();
            s.ident("struct", ctx).unwrap();
            s.ident("L", ctx).unwrap();
            s.punct('<', Spacing::Alone, ctx).unwrap();
            s.punct('\'', Spacing::Joint, ctx).unwrap();
            s.push(TokenKind::Ident { raw, spacing: Spacing::Alone }, name, ctx).unwrap();
            s.punct('>', Spacing::Alone, ctx).unwrap();
            s.open(Delim::Paren, ctx).unwrap();
            s.punct('&', Spacing::Alone, ctx).unwrap();
            s.punct('\'', Spacing::Joint, ctx).unwrap();
            s.push(TokenKind::Ident { raw, spacing: Spacing::Alone }, name, ctx).unwrap();
            s.ident("u8", ctx).unwrap();
            s.close(Delim::Paren, ctx).unwrap();
            s.punct(';', Spacing::Alone, ctx).unwrap();
            let expect_recorded = matches!(edition, Edition::E2021 | Edition::E2024);
            check_recorded_oracle(&s, edition, expect_recorded, label);
        }

        // Single-token Ident starting with `'` (e.g. `"'a"`).
        let mut s = TokenStream::new_in(heap());
        s.ident("pub", ctx).unwrap();
        s.ident("struct", ctx).unwrap();
        s.ident("Single", ctx).unwrap();
        s.punct('<', Spacing::Alone, ctx).unwrap();
        s.push(TokenKind::Ident { raw: Raw::No, spacing: Spacing::Alone }, "'a", ctx).unwrap();
        s.punct('>', Spacing::Alone, ctx).unwrap();
        s.open(Delim::Paren, ctx).unwrap();
        s.punct('&', Spacing::Alone, ctx).unwrap();
        s.push(TokenKind::Ident { raw: Raw::No, spacing: Spacing::Alone }, "'a", ctx).unwrap();
        s.ident("u8", ctx).unwrap();
        s.close(Delim::Paren, ctx).unwrap();
        s.punct(';', Spacing::Alone, ctx).unwrap();
        check_recorded_oracle(&s, edition, true, "single_ident_lifetime");
    }
}

/// Differential oracle for negative proc-macro literals (`-1i32`, `-3.14f64`), raw/byte/C-strings,
/// escaped doc strings, `cfg_if!`-style and `libc::s!`-style expansions.
#[test]
fn outline_tokens_matches_outline_for_literals_and_macro_idioms() {
    // Negative proc-macro literals (`-1i32`, `-3.14f64`) across all editions.
    for edition in ALL_EDITIONS {
        let ctx = Ctx::root(edition);
        let mut s = TokenStream::new_in(heap());
        s.ident("pub", ctx).unwrap();
        s.ident("const", ctx).unwrap();
        s.ident("NEG_I", ctx).unwrap();
        s.punct(':', Spacing::Alone, ctx).unwrap();
        s.ident("i32", ctx).unwrap();
        s.punct('=', Spacing::Alone, ctx).unwrap();
        s.literal(LitKind::Integer, "-1i32", 3, ctx).unwrap();
        s.punct(';', Spacing::Alone, ctx).unwrap();
        s.ident("pub", ctx).unwrap();
        s.ident("const", ctx).unwrap();
        s.ident("NEG_F", ctx).unwrap();
        s.punct(':', Spacing::Alone, ctx).unwrap();
        s.ident("f64", ctx).unwrap();
        s.punct('=', Spacing::Alone, ctx).unwrap();
        s.literal(LitKind::Float, "-3.14f64", 3, ctx).unwrap();
        s.punct(';', Spacing::Alone, ctx).unwrap();
        check_recorded_oracle(&s, edition, true, "negative_proc_macro_literals");
    }

    // Raw strings, byte strings, escaped strings, chars, bytes across all editions.
    let strings_src = r####"
        #[doc = "line 1\n\"quoted\"\t\\slash\\\ncont\x41"]
        pub const S1: &str = r"plain";
        pub const S2: &str = r#"has "quotes" inside"#;
        pub const S3: &str = r##"has "# inside"##;
        pub const B1: &[u8] = b"bytes\n\0\xff";
        pub const B2: &[u8] = br#"raw bytes"#;
        pub const C1: char = 'a';
        pub const C2: char = '\n';
        pub const C3: char = '\'';
        pub const BY1: u8 = b'x';
        pub const BY2: u8 = b'\0';
        pub const N1: usize = 0xff_usize;
        pub const N2: f64 = 1. + 2.5e-3f64;
    "####;
    for edition in ALL_EDITIONS {
        let stream = lex(strings_src, edition, heap()).expect("strings lex");
        check_recorded_oracle(&stream, edition, true, "strings_and_numbers");
    }

    // C-strings: recorded in E2021+/E2024; `needs_lex` in E2015/E2018 (where the prefix splits from the string).
    let cstr_stream = lex("pub const C1: &core::ffi::CStr = c\"hello\\x41\"; pub const C2: &core::ffi::CStr = cr#\"raw c\"#;", Edition::E2021, heap())
        .expect("cstr lexes in E2021");
    for edition in ALL_EDITIONS {
        let expect_recorded = matches!(edition, Edition::E2021 | Edition::E2024);
        check_recorded_oracle(&cstr_stream, edition, expect_recorded, "c_strings");
    }

    // `cfg_if!`-style and `libc::s!`-style macro expansions.
    let cfg_if_exp = expand_rules(
        "(if #[cfg($($m:meta),*)] { $($it:item)* } else { $($else:item)* }) => { $($it)* };",
        "if #[cfg(unix)] { pub type c_int = i32; pub fn open(p: *const i8) -> c_int { let _ = p; 0 } } else { pub type c_int = i64; }",
        Edition::E2021,
    );
    check_recorded_oracle(&cfg_if_exp, Edition::E2021, true, "cfg_if_idiom");

    let libc_s_exp = expand_rules(
        "($($(#[$attr:meta])* pub struct $i:ident { $($f:ident: $t:ty,)* })*) => {
            $(
                $(#[$attr])*
                #[repr(C)]
                #[derive(Copy)]
                pub struct $i { $(pub $f: $t,)* }
                impl Clone for $i { fn clone(&self) -> $i { *self } }
            )*
        };",
        "pub struct stat { st_dev: u64, st_ino: u64, }",
        Edition::E2021,
    );
    check_recorded_oracle(&libc_s_exp, Edition::E2021, true, "libc_s_idiom");
}

/// Verifies that exotic glued token boundaries, `LitKind::Err`, orphan `'`, invalid raw idents,
/// guarded `#"`/`##`, and leading shebang/frontmatter are classified as `needs_lex` (`None`),
/// while normal leading `#![no_std]` inner attributes stay on the recorded `outline_tokens` path.
#[test]
fn token_recorder_classifies_glued_and_error_tokens_as_needs_lex() {
    let ed = Edition::E2024;
    let ctx = Ctx::root(ed);

    // 1. Glued `//` and `/*` comments.
    for second in ['/', '*'] {
        let mut s = TokenStream::new_in(heap());
        s.punct('/', Spacing::Joint, ctx).unwrap();
        s.punct(second, Spacing::Alone, ctx).unwrap();
        s.ident("fn", ctx).unwrap();
        s.ident("f", ctx).unwrap();
        s.open(Delim::Paren, ctx).unwrap();
        s.close(Delim::Paren, ctx).unwrap();
        s.open(Delim::Brace, ctx).unwrap();
        s.close(Delim::Brace, ctx).unwrap();
        check_recorded_oracle(&s, ed, false, "glued_comment");
    }

    // 2. `LitKind::Err`.
    {
        let mut s = TokenStream::new_in(heap());
        s.ident("const", ctx).unwrap();
        s.ident("X", ctx).unwrap();
        s.punct(':', Spacing::Alone, ctx).unwrap();
        s.ident("u8", ctx).unwrap();
        s.punct('=', Spacing::Alone, ctx).unwrap();
        s.literal(LitKind::Err, "0b", 0, ctx).unwrap();
        s.punct(';', Spacing::Alone, ctx).unwrap();
        check_recorded_oracle(&s, ed, false, "lit_kind_err");
    }

    // 3. Orphan `'` (spaced, followed by punct, trailing).
    {
        let mut s = TokenStream::new_in(heap());
        s.punct('\'', Spacing::Alone, ctx).unwrap();
        s.ident("a", ctx).unwrap();
        check_recorded_oracle(&s, ed, false, "orphan_quote_spaced");

        let mut s2 = TokenStream::new_in(heap());
        s2.punct('\'', Spacing::Joint, ctx).unwrap();
        s2.punct('+', Spacing::Alone, ctx).unwrap();
        check_recorded_oracle(&s2, ed, false, "orphan_quote_before_punct");

        let mut s3 = TokenStream::new_in(heap());
        s3.punct('\'', Spacing::Joint, ctx).unwrap();
        check_recorded_oracle(&s3, ed, false, "orphan_quote_trailing");
    }

    // 4. Invalid raw identifiers (`r#crate`, `r#self`, `r#super`, `r#Self`, `r#_`).
    for bad in ["crate", "self", "super", "Self", "_"] {
        let mut s = TokenStream::new_in(heap());
        s.ident("struct", ctx).unwrap();
        s.push(TokenKind::Ident { raw: Raw::Yes, spacing: Spacing::Alone }, bad, ctx).unwrap();
        s.punct(';', Spacing::Alone, ctx).unwrap();
        check_recorded_oracle(&s, ed, false, "invalid_raw_ident");
    }

    // 5. Guarded `##` and `#"`.
    {
        let mut s = TokenStream::new_in(heap());
        s.punct('#', Spacing::Joint, ctx).unwrap();
        s.punct('#', Spacing::Alone, ctx).unwrap();
        check_recorded_oracle(&s, ed, false, "guarded_double_pound");

        let mut s2 = TokenStream::new_in(heap());
        s2.punct('#', Spacing::Joint, ctx).unwrap();
        s2.literal(LitKind::Str, "hi", 0, ctx).unwrap();
        check_recorded_oracle(&s2, ed, false, "guarded_pound_quote");
    }

    // 6. Glued ident + literal / `#`, float + `.`, joint `.` + int.
    {
        let mut s = TokenStream::new_in(heap());
        s.push(TokenKind::Ident { raw: Raw::No, spacing: Spacing::JointHidden }, "b", ctx).unwrap();
        s.literal(LitKind::Char, "a", 0, ctx).unwrap();
        check_recorded_oracle(&s, ed, false, "glued_ident_char");

        let mut s2 = TokenStream::new_in(heap());
        s2.push(TokenKind::Ident { raw: Raw::No, spacing: Spacing::JointHidden }, "r", ctx).unwrap();
        s2.punct('#', Spacing::Alone, ctx).unwrap();
        check_recorded_oracle(&s2, ed, false, "glued_ident_pound");

        let mut s3 = TokenStream::new_in(heap());
        s3.push(TokenKind::Literal { kind: LitKind::Float, suffix_len: 0, spacing: Spacing::JointHidden }, "1.", ctx)
            .unwrap();
        s3.punct('.', Spacing::Alone, ctx).unwrap();
        check_recorded_oracle(&s3, ed, false, "glued_float_dot");

        let mut s4 = TokenStream::new_in(heap());
        s4.punct('.', Spacing::Joint, ctx).unwrap();
        s4.literal(LitKind::Integer, "0", 0, ctx).unwrap();
        check_recorded_oracle(&s4, ed, false, "glued_joint_dot_int");
    }

    // 7. Leading shebang and frontmatter vs normal leading `#![no_std]`.
    {
        let mut shebang = TokenStream::new_in(heap());
        shebang.punct('#', Spacing::Joint, ctx).unwrap();
        shebang.punct('!', Spacing::Alone, ctx).unwrap();
        shebang.ident("foo", ctx).unwrap();
        check_recorded_oracle(&shebang, ed, false, "leading_shebang");

        let mut frontmatter = TokenStream::new_in(heap());
        frontmatter.punct('-', Spacing::Joint, ctx).unwrap();
        frontmatter.punct('-', Spacing::Joint, ctx).unwrap();
        frontmatter.punct('-', Spacing::Alone, ctx).unwrap();
        check_recorded_oracle(&frontmatter, ed, false, "leading_frontmatter");

        let inner_attr = lex("#![no_std] pub struct Ok;", ed, heap()).expect("inner attr lexes");
        check_recorded_oracle(&inner_attr, ed, true, "leading_inner_attr");
    }
}
