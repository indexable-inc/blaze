//! Exercise dispatch and forwarding against the position-set matcher and its token-at-a-time
//! transcriber. Each test owns its program, so no process-wide oracle flags need changing.

use super::{Def, Engine, First, Program, Style, compile, input, linear};
use crate::expand::Out;
use crate::frame::{Tag, task};
use crate::{
    Call, CallSite, Ctx, CtxNode, DefAt, DefSite, Delim, Diagnostic, Edition, Expansion, Export,
    LocalInner, MacroDefinition, Mark, MarkOf, Raw, Spacing, TokenKind, TokenOrigin, TokenStream,
    Transparency, lex,
};
use blaze_id::{ContentId, CrateItemKey};
use blaze_own::Alloc;
use crate::literal::Buf;
use core::fmt::Write;

const ED: Edition = Edition::E2021;
const ROOT: Ctx = Ctx::root(ED);
const SITE: CallSite = CallSite::root(ED);
const IDENT: TokenKind = TokenKind::Ident { raw: Raw::No, spacing: Spacing::Alone };
const FORWARD: &str = "($($t:tt)*) => { $($t)* }";

fn alloc() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

fn tokens(text: &str) -> TokenStream<'static> {
    crate::ok(lex(text, ED, alloc()))
}

fn definition(body: TokenStream<'static>) -> MacroDefinition<'static> {
    MacroDefinition::rules(
        body,
        DefAt {
            site: DefSite { krate: CrateItemKey(ContentId([7; 32])), module: None },
            edition: ED,
            export: Export::Local,
            local_inner: LocalInner::No,
            transparency: None,
        },
    )
}

fn run(
    program: &Program<'_>,
    def: &MacroDefinition<'_>,
    call: &Call<'_>,
    style: Style,
) -> (Expansion<'static>, u64) {
    let mut out = Out { exp: Expansion::new_in(alloc()), def, call, alloc: alloc() };
    let steps = task(Tag::Expand, |frame| {
        let mut engine = Engine::new_in(program, Def::of(def), frame);
        let view = crate::ok(input::View::new_in(call, frame));
        // A successful expansion alone cannot detect skipped shadowed candidates or
        // spurious admissions. Check the full sequence before matching mutates the view.
        assert_eq!(program.dispatch.has(style), program.arms.iter().any(|arm| arm.style == style));
        if program.dispatch.has(style) {
            let mut candidates =
                program.dispatch.candidates(engine.def, &program.arms, style, &view);
            for (idx, arm) in program.arms.iter().enumerate() {
                if arm.style == style && view.admits(engine.def, arm.first) {
                    assert_eq!(candidates.next(), Some(idx));
                }
            }
            assert_eq!(candidates.next(), None);
        }
        crate::ok(crate::ok(engine.run(style, &mut out, view)));
        engine.budget.steps
    });
    (out.exp, steps)
}

fn compare(
    def: &MacroDefinition<'_>,
    call: &Call<'_>,
    style: Style,
    arm: Option<u32>,
) -> (Expansion<'static>, u64) {
    let mut program = crate::ok(compile(def));
    assert_eq!(program.error, None);
    let (got, steps) = run(&program, def, call, style);
    // One posting list containing every arm, with no admission filtering. The duplicate-name
    // route selects the exact matcher without changing a single matcher or template operation.
    for rule in program.columns.0.arms.iter_mut() {
        rule.first = First::Any;
    }
    program.dispatch.build(Def::of(def), &program.columns.0.arms);
    linear::force_exact(&mut program);
    let (expected, _) = run(&program, def, call, style);
    // Expansion equality includes token kinds and spacing, text bytes, the ordered context
    // table, every origin, the chosen arm and the complete diagnostics and notes.
    assert_eq!(got, expected);
    assert_eq!(got.arm, arm);
    assert_eq!(got.diagnostics.is_empty(), arm.is_some());
    (got, steps)
}

pub(super) fn check(body: &str, input: &TokenStream<'_>, arm: Option<u32>) -> Expansion<'static> {
    compare(&definition(tokens(body)), &Call::fn_like(input, SITE), Style::FnLike, arm).0
}

#[test]
fn an_earlier_wildcard_shadows_a_more_specific_arm() {
    let mixed = "()=>{zero}; (r#type)=>{raw}; (type)=>{keyword}; (42)=>{number}; \
        (=>)=>{arrow}; ([x])=>{square}; ((x))=>{round}; ({x})=>{brace}; ($t:tt)=>{$t}";
    for (arm, input) in
        ["", "r#type", "type", "42", "=>", "[x]", "(x)", "{x}", "r#match"].iter().enumerate()
    {
        check(mixed, &tokens(input), Some(crate::tokens::index(arm)));
    }
    for (body, input) in [
        ("($x:ident)=>{$x}; (match)=>{later}", "match"),
        ("($x:expr)=>{$x}; (42)=>{later}", "42"),
        ("($x:tt)=>{$x}; ([x])=>{later}", "[x]"),
        ("($($t:tt)*)=>{$($t)*}; ()=>{later}", ""),
    ] {
        check(body, &tokens(input), Some(0));
    }
    check("(one two)=>{}; ($i:ident)=>{$i}; (one)=>{later}", &tokens("one"), Some(1));
}

#[test]
fn canonical_names_match_without_rewriting_tokens_or_literal_bodies() {
    let body = "(é)=>{a}; (r#é)=>{b}; (e\u{301})=>{c}; (K)=>{d}; ($t:tt)=>{fallback}";
    check(body, &tokens("e\u{301}"), Some(0));
    check(body, &tokens("r#e\u{301}"), Some(1));
    check(body, &tokens("\u{212a}"), Some(3));
    let output = check("(a e\u{301} $é:ident)=>{$e\u{301}}", &tokens("a é e\u{301}"), Some(0));
    assert_eq!(output.tokens.text_at(0), "e\u{301}");
    check("($($x:ident)é*)=>{ok}", &tokens("x e\u{301} y"), Some(0));
    check("(1xé)=>{ok}", &tokens("1xe\u{301}"), Some(0));
    check("(\"é\")=>{a}; ($t:tt)=>{b}", &tokens("\"e\u{301}\""), Some(1));
    let a = tokens("a::é");
    let b = tokens("a::r#e\u{301}");
    assert!(crate::attr_path::same_path(&a, 0..a.len(), &b, 0..b.len()));
}

#[test]
fn concat_normalizes_the_whole_new_name_but_preserves_forwarded_spelling() {
    let out = check(
        "($x:ident)=>{ $x ${concat($x, _suffix)} ${concat(\u{1100}, \u{1161}, \u{11a8})} }",
        &tokens("cafe\u{301}"),
        Some(0),
    );
    assert_eq!(out.tokens.text_at(0), "cafe\u{301}");
    assert_eq!(out.tokens.text_at(1), "café_suffix");
    assert_eq!(out.tokens.text_at(2), "각");
}

#[test]
fn literal_patterns_and_separators_distinguish_the_suffix_boundary() {
    for (body, matched, rejected) in [
        (r#"("ab") => { 1 }; ($t:tt) => { 2 }"#, r#""ab""#, r#""a"b"#),
        (r#"($($i:ident)"ab"*) => { 1 }; ($($t:tt)*) => { 2 }"#, r#"x "ab" y"#, r#"x "a"b y"#),
    ] {
        assert_eq!(check(body, &tokens(matched), Some(0)).tokens.text_at(0), "1");
        assert_eq!(check(body, &tokens(rejected), Some(1)).tokens.text_at(0), "2");
    }
}

#[test]
fn local_ambiguity_preempts_later_matching_arms() {
    for (body, input, at) in [
        ("($($a:ident)* $b:ident)=>{}; (x)=>{fallback}", "x", TokenOrigin::Input(0)),
        ("(head $($t:tt)* tail)=>{}; (head tail)=>{fallback}", "head tail", TokenOrigin::Input(1)),
        ("($(x)? $(x)?)=>{}; (x)=>{fallback}", "x", TokenOrigin::Made(Transparency::Transparent)),
    ] {
        let out = check(body, &tokens(input), None);
        assert!(out.tokens.is_empty());
        let [Diagnostic::Binding { message, at: Some(origin) }] = &out.diagnostics[..] else {
            panic!("expected ambiguity, got {:?}", out.diagnostics)
        };
        assert_eq!(*origin, at);
        assert!(out.note_text(*message).contains("local ambiguity"));
    }
    // Two paths consuming the same fixed token can still be resolved later.
    check("($(x)? x)=>{first}; (x)=>{fallback}", &tokens("x"), Some(0));
}

#[test]
fn a_matching_arm_commits_even_when_transcription_fails() {
    for body in [
        "($($a:ident)*) => { $a }; ($x:ident) => { 2 }",
        "($($a:ident)*) => { prefix $a }; ($x:ident) => { 2 }",
    ] {
        let out = check(body, &tokens("x"), None);
        assert!(out.tokens.is_empty());
        let [Diagnostic::Binding { message, .. }] = &out.diagnostics[..] else {
            panic!("wrong failure: {:?}", out.diagnostics)
        };
        assert_eq!(out.note_text(*message), "expected simple binding, found nested binding `a`");
    }
}

#[test]
fn a_rejection_uses_the_first_of_tied_furthest_arms() {
    let out = check("((x y))=>{}; ((x z))=>{}; (z)=>{}", &tokens("(x)"), None);
    let [
        Diagnostic::NoRuleMatched {
            rules: 3,
            closest: Some(0),
            token: Some(token),
            at: Some(TokenOrigin::Input(2)),
            ..
        },
    ] = &out.diagnostics[..]
    else {
        panic!("wrong failure: {:?}", out.diagnostics)
    };
    assert_eq!(out.note_text(*token), "`)`");
    check("(a $x:ident)=>{}; (b $y:expr)=>{}", &tokens("b struct"), None);
}

fn marked(stream: &mut TokenStream<'_>, id: u32, transparency: Transparency) -> Ctx {
    let mut bytes = [0; 32];
    bytes[..4].copy_from_slice(&id.to_le_bytes());
    crate::ok(stream.context(CtxNode {
        parent: ROOT,
        mark: Mark {
            of: MarkOf::Outer(ContentId(bytes)),
            transparency,
            edition: ED,
            site: DefSite { krate: CrateItemKey(ContentId([3; 32])), module: None },
            local_inner: false,
        },
    }))
}

#[test]
fn malformed_matchers_fail_at_definition_time() {
    for (body, message) in [
        ("($x:ident $($x:tt)*) => {}", "duplicate matcher binding"),
        ("($x:unknown) => {}", "invalid fragment specifier"),
    ] {
        let def = definition(tokens(body));
        let program = crate::ok(compile(&def));
        assert_eq!(program.error, Some(super::DefError::Message(message)));
    }
}

#[test]
fn binder_names_ignore_only_transparent_marks() {
    let source = tokens("($x:ident $x:ident)=>{$x $x}");
    let mut body = TokenStream::new_in(alloc());
    let opaque = marked(&mut body, 1, Transparency::Opaque);
    let transparent = marked(&mut body, 2, Transparency::Transparent);
    let mut contexts = [ROOT, opaque, opaque, transparent].into_iter();
    for token in source.tokens() {
        let text = source.text_of(token);
        let ctx = if text == "x" { crate::some(contexts.next()) } else { ROOT };
        crate::ok(body.push(token.kind, text, ctx));
    }
    let input = tokens("left right");
    let (out, _) = compare(&definition(body), &Call::fn_like(&input, SITE), Style::FnLike, Some(0));
    assert_eq!(out.origins[..], [TokenOrigin::Input(1), TokenOrigin::Input(0)]);
}

#[test]
fn crate_raw_and_invisible_tokens_keep_their_hygiene() {
    let mut input = TokenStream::new_in(alloc());
    let ctx = marked(&mut input, 1, Transparency::Opaque);
    crate::ok(input.push(IDENT, "$crate", ctx));
    check("(crate)=>{wrong}; ($crate)=>{$crate}; ($x:tt)=>{$x}", &input, Some(1));
    crate::ok(input.push(TokenKind::Open(Delim::Invisible), "", ctx));
    crate::ok(input.push(TokenKind::Ident { raw: Raw::Yes, spacing: Spacing::Alone }, "match", ctx));
    crate::ok(input.push(TokenKind::Close(Delim::Invisible), "", ctx));
    let group = crate::ok(input.copy_in(1..4, alloc()));
    check("(r#match)=>{}; ($x:tt)=>{$x}", &group, Some(1));
    let out = check(FORWARD, &input, Some(0));
    assert_eq!(out.tokens, input);
    assert_eq!(out.origins[3], TokenOrigin::Input(3));
}

#[test]
fn only_joint_apostrophes_form_lifetimes() {
    let body = "($l:lifetime)=>{life}; ($q:tt $i:ident)=>{separate}";
    check(body, &tokens("'a"), Some(0));
    for spacing in [Spacing::Alone, Spacing::JointHidden] {
        let mut input = TokenStream::new_in(alloc());
        crate::ok(input.punct('\'', spacing, ROOT));
        crate::ok(input.ident("a", ROOT));
        check(body, &input, Some(1));
    }
}

#[test]
fn direct_runs_count_trees_and_preserve_punctuation_boundaries() {
    let input = tokens("'a :: -> ..= (a [b {c}]) r#match");
    let def = definition(tokens(FORWARD));
    let call = Call::fn_like(&input, SITE);
    let program = crate::ok(compile(&def));
    task(Tag::Expand, |frame| {
        let mut engine = Engine::new_in(&program, Def::of(&def), frame);
        let mut view = crate::ok(input::View::new_in(&call, frame));
        let mut matcher = linear::Linear::new_in(&program, frame);
        assert_eq!(
            crate::ok(linear::match_(&mut engine, 0, &mut view, &mut matcher)),
            linear::Outcome::Matched
        );
        let (span, count) = crate::some(matcher.0.flat.run(0));
        assert_eq!((span.at, span.end, count), (0, view.len(), 6));
    });
    let (_, steps) = compare(&def, &call, Style::FnLike, Some(0));
    // Match the repetition and EOF, charge one per tree, then two transcription steps
    // per iteration, two to size the body, plus the repeat and top-level end.
    assert_eq!(steps, 2 + 6 + 2 * (6 + 1) + 2);
    for text in ["", "'static", "x::y->z..=w", "::: ->> ..== +=&", "({a}) []", "a (b+) +! c"] {
        check(FORWARD, &tokens(text), Some(0));
    }
    check("($($t:tt)+)=>{prefix[$($t)+]suffix}", &input, Some(0));
    check("($($t:tt)*)=>{$($t)* ${count($t)}}", &input, Some(0));
    check("(($($t:tt)*))=>{$($t)*}", &tokens("(a::b -> 'c)"), Some(0));
    check("($($t:tt)+)=>{$($t)+}", &tokens(""), None);
}

#[test]
fn packed_definition_indices_reserve_the_stream_bit_and_sentinel() {
    use crate::{ExpandError, Stream, StreamError, Table};

    for (source, limit) in [(Stream::Def, 1usize << 31), (Stream::Params, (1usize << 31) - 1)] {
        assert_eq!(super::check_def_len(source, limit), Ok(()));
        assert_eq!(
            super::check_def_len(source, limit + 1),
            Err(ExpandError::Stream {
                stream: Some(source),
                error: StreamError::TooLarge { table: Table::Tokens },
            })
        );
    }
}

#[test]
fn out_of_range_index_depth_is_zero() {
    for body in ["()=>{${index(4294967295)}}", "()=>{${index(4294967296)}}"] {
        let out = check(body, &tokens(""), Some(0));
        assert_eq!(out.tokens.text_at(0), "0");
    }
}

#[test]
fn repetitions_require_equal_lengths_at_each_level() {
    let zip = "($($a:ident),*; $($b:ident),*) => { prefix $( $a $b )* }; ($($t:tt)*) => { later }";
    let nested = "($( ($($a:ident)*; $($b:ident)*) )*) => { $( $( $a ${ignore($b)} )* )* }";
    let optional = "($($a:ident)?; $($b:ident)?) => { $( $a $b )? }";
    for (body, input) in [
        (zip, "a,b; c"), (zip, "; c"), (zip, "a;"), (optional, "; b"),
        (nested, "(a;b) (c d;e)"), (nested, "(a;b) (;e)"),
    ] {
        let out = check(body, &tokens(input), None);
        assert!(out.tokens.is_empty());
        let [Diagnostic::Binding { message, .. }] = &out.diagnostics[..] else {
            panic!("expected a repetition mismatch");
        };
        assert!(out.note_text(*message).contains("repeats"));
    }
    check(zip, &tokens(";"), Some(0));
    check(optional, &tokens(";"), Some(0));
    check(optional, &tokens("a;b"), Some(0));
    check("($($t:tt)*) => { $($t)? }", &tokens("x y"), None);
    check("($($t:tt)*) => { $($t)+ }", &tokens(""), None);
    check("($a:ident) => { $($a)* }", &tokens("a"), None);
}

#[test]
fn count_requires_an_unconsumed_repetition_at_the_requested_depth() {
    for (body, input) in [
        ("($a:ident) => { ${count($a)} }", "x"),
        ("($($a:ident)*) => { $( $a ${count($a)} )* }", "x"),
        ("($($a:ident)*) => { ${count($a, 1)} }", ""),
        ("($($a:ident)*) => { ${count($a, 1)} }", "x y"),
    ] {
        let out = check(body, &tokens(input), None);
        assert!(out.tokens.is_empty());
        let [Diagnostic::Binding { message, at: Some(TokenOrigin::Def(_)) }] = &out.diagnostics[..] else {
            panic!("expected a count depth error");
        };
        assert!(out.note_text(*message).contains("${count}"));
    }
    let body = "($( ($($a:ident)*) )*) => { ${count($a, 1)} $( ${count($a)} )* }";
    let empty = check(body, &tokens(""), Some(0));
    assert_eq!(empty.tokens.len(), 1);
    assert_eq!(empty.tokens.text_at(0), "0");
    let mixed = check(body, &tokens("() (x y) (z)"), Some(0));
    assert_eq!(mixed.tokens.len(), 4);
    for (i, text) in ["3", "0", "2", "1"].iter().enumerate() {
        assert_eq!(mixed.tokens.text_at(i), *text);
    }
}

#[test]
fn malformed_repetition_lengths_are_definition_errors() {
    for body in [
        r#"($($t:tt)*) => { $( ${len("1")} $t )* }"#,
        "($($t:tt)*) => { $( ${len(0) extra} $t )* }",
        "($($t:tt)*) => { $( ${len(0 1)} $t )* }",
    ] {
        let def = definition(tokens(body));
        let program = crate::ok(compile(&def));
        assert_eq!(program.error, Some(super::DefError::Message("invalid metavariable expression")));
    }
}

#[test]
fn repetition_lengths_are_known_before_the_first_capture() {
    let body = "($s:ident $( ($($x:ident)*) )*) => { $( ${len()} $( ${len(1)} ${len()} $s $x )* )* }";
    let out = check(body, &tokens("s (a b) () (c)"), Some(0));
    let expected = ["3", "3", "2", "s", "a", "3", "2", "s", "b", "3", "3", "3", "1", "s", "c"];
    assert_eq!(out.tokens.len(), expected.len());
    for (i, text) in expected.iter().enumerate() {
        assert_eq!(out.tokens.text_at(i), *text);
    }
    check("($($t:tt)*) => { $( ${len(1)} $t )* }", &tokens("x"), None);
}

#[test]
fn matcher_refuses_growth_without_publishing_a_position() {
    use blaze_own::{Erased, testing::FailAt};
    use crate::{StreamError, Table};

    let refusing = FailAt::at(alloc(), 0);
    let storage = Erased::new(&refusing);
    let mut rows = super::guard(super::CapVec::new(), storage.handle());
    with alloc = storage.handle() {
        assert_eq!(
            super::push_match(&mut rows.0, 7u32),
            Err(super::Bound::Stream(StreamError::TooLarge { table: Table::Tokens }))
        );
        assert!(rows.0.is_empty());
        assert_eq!(super::push_match(&mut rows.0, 8u32), Ok(()));
        assert_eq!(rows.0.as_slice(), &[8u32]);
    }
}

#[test]
fn forwarding_checks_group_depth_before_copying() {
    use crate::{ExpandError, RulesLimit};

    let def = definition(tokens(FORWARD));
    let program = crate::ok(compile(&def));
    for depth in [super::DEPTH_BOUND, super::DEPTH_BOUND + 1] {
        let mut input = TokenStream::new_in(alloc());
        for _ in 0..depth {
            crate::ok(input.push(TokenKind::Open(Delim::Paren), "", ROOT));
        }
        for _ in 0..depth {
            crate::ok(input.push(TokenKind::Close(Delim::Paren), "", ROOT));
        }
        let call = Call::fn_like(&input, SITE);
        let mut out = Out { exp: Expansion::new_in(alloc()), def: &def, call: &call, alloc: alloc() };
        let result = super::expand(&program, &mut out);
        if depth == super::DEPTH_BOUND {
            assert_eq!(result, Ok(()));
            assert_eq!(out.exp.tokens.len(), input.len());
        } else {
            assert!(matches!(result, Err(ExpandError::RulesBound { bound: RulesLimit::Depth, .. })));
            assert!(out.exp.tokens.is_empty());
        }
    }
}

#[test]
fn repetition_limit_is_in_iterations() {
    let mut input = TokenStream::new_in(alloc());
    for _ in 0..65535 {
        crate::ok(input.push(IDENT, "a", ROOT));
    }
    assert_eq!(check(FORWARD, &input, Some(0)).tokens.len(), 65535);
    crate::ok(input.push(IDENT, "a", ROOT));
    assert_eq!(check(FORWARD, &input, None).diagnostics[..], [Diagnostic::LimitExceeded]);
}

#[test]
fn empty_and_mixed_style_tables_keep_source_arm_numbers() {
    let item = tokens("struct S;");
    let call = Call::derive(&item, crate::DeriveFacts::PLAIN, SITE);
    for body in ["", "(struct S;)=>{}; attr()(struct S;)=>{}"] {
        compare(&definition(tokens(body)), &call, Style::Derive, None);
    }
    let body = "(struct S;)=>{}; attr()(struct S;)=>{}; derive()(struct S;)=>{ok}";
    compare(&definition(tokens(body)), &call, Style::Derive, Some(2));
}

#[test]
fn virtual_attribute_groups_distinguish_args_from_item() {
    let args = tokens("a::b");
    let item = tokens("struct S;");
    let call = Call::attr(Some(&args), &item, SITE);
    let def = definition(tokens("($($t:tt)*)=>{}; attr($($a:tt)*)($($i:tt)*)=>{$($a)* $($i)*}"));
    let (out, _) = compare(&def, &call, Style::Attr, Some(1));
    assert_eq!(out.origins[0], TokenOrigin::AttrArgs(0));
    assert_eq!(out.origins[args.len()], TokenOrigin::Input(0));
}

#[test]
fn many_distinct_first_tokens_visit_only_the_requested_posting() {
    let mut body = Buf::new_in(alloc());
    for i in 0..4096 {
        crate::ok(write!(body, "(word{i})=>{{{i}}};"));
    }
    let def = definition(tokens(body.as_str()));
    let input = tokens("word4095");
    let call = Call::fn_like(&input, SITE);
    let program = crate::ok(compile(&def));
    task(Tag::Expand, |frame| {
        let view = crate::ok(input::View::new_in(&call, frame));
        let mut postings =
            program.dispatch.candidates(Def::of(&def), &program.arms, Style::FnLike, &view);
        assert_eq!(postings.next(), Some(4095));
        assert_eq!(postings.next(), None);
    });
    let (out, _) = compare(&def, &call, Style::FnLike, Some(4095));
    assert_eq!(out.tokens.text_at(0), "4095");
}

#[test]
fn many_binders_and_concats_resolve_in_reverse_order() {
    let mut body = Buf::new_in(alloc());
    body.push_char('(');
    let mut text = Buf::new_in(alloc());
    let mut input = TokenStream::new_in(alloc());
    for i in 0..1024 {
        crate::ok(write!(body, "$x{i}:ident "));
        let ctx = marked(&mut input, i, Transparency::Opaque);
        text.clear();
        crate::ok(write!(text, "arg{i}"));
        crate::ok(input.push(IDENT, text.as_str(), ctx));
    }
    body.push_str(")=>{");
    for i in (0..1024).rev() {
        crate::ok(write!(body, "$x{i} ${{concat($x{i}, _suffix)}} "));
    }
    body.push_char('}');
    let out = check(body.as_str(), &input, Some(0));
    assert_eq!(out.tokens.len(), 2048);
    for i in 0..1024 {
        let at = 1023 - i;
        assert_eq!(out.origins[2 * i], TokenOrigin::Input(crate::tokens::index(at)));
        text.clear();
        crate::ok(write!(text, "arg{at}_suffix"));
        assert_eq!(out.tokens.text_at(2 * i + 1), text.as_str());
    }
}
