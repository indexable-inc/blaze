use super::{
    CompletedMarker, Marker, Parser, Sink, TokenSet, abi, depth_limit_error, error_block,
    expressions, generic_params, items, lifetime, name, name_ref, opt_ret_type, params, paths, uniq,
};
use crate::SyntaxKind::{
    self, AMP, ARRAY_TYPE, BANG, BUILTIN_KW, BYTE, CHAR, COLON, COMMA, COMPTIME_KW, CONST_ARG, CONST_KW,
    CRATE_KW, DOT, DOT2, DOT2EQ, DYN_KW, DYN_TRAIT_TYPE, EFFECT_ROW, EOF, EQ, ERROR, EXTERN_KW,
    FALSE_KW, FN_KW, FN_PTR_TYPE, FOR_BINDER, FOR_KW, FOR_TYPE, IDENT, IMPL_KW, IMPL_TRAIT_TYPE,
    INFER_TYPE, INT_NUMBER, IN_KW, IN_REGION_TYPE, IS_KW, LIFETIME_IDENT, L_ANGLE, L_BRACK, L_CURLY,
    L_PAREN, MACRO_CALL, MACRO_TYPE, MINUS, MOVE_KW, MUT_KW, NAME_REF, NEQ, NEVER_TYPE, OUT_KW, PAREN_EXPR,
    PAREN_TYPE, PATH, PATH_EXPR, PATH_SEGMENT, PATH_TYPE, PATTERN_TYPE, PATTERN_TYPE_KW, PIPE,
    PIPE2, PIPEEQ, PIPE_GT, PLUS, POUND, PTR_TYPE, PUB_KW, PURE_KW, QUESTION,
    RECORD_FIELD, RECORD_FIELD_LIST, RECORD_TYPE, REFINED_TYPE, REF_EXPR, REF_TYPE, R_ANGLE,
    R_BRACK, R_CURLY, R_PAREN, SELF_KW, SELF_TYPE_KW, SEMICOLON, SLASH, SLASHEQ, SLICE_TYPE, STAR,
    STRING, SUPER_KW, TRUE_KW, TUPLE_TYPE, TYPE_BOUND, TYPE_KW, UNDERSCORE, UNION_TYPE,
    UNSAFE_BINDER_TYPE, UNSAFE_KW, WHERE_KW,
};

pub(super) const TYPE_FIRST: TokenSet = paths::PATH_FIRST.union(TokenSet::new(&[
    L_PAREN,
    L_BRACK,
    L_ANGLE,
    BANG,
    STAR,
    AMP,
    UNDERSCORE,
    FN_KW,
    MOVE_KW,
    TYPE_KW,
    UNSAFE_KW,
    EXTERN_KW,
    FOR_KW,
    IMPL_KW,
    DYN_KW,
    SELF_TYPE_KW,
    LIFETIME_IDENT,
]));

pub(super) const TYPE_RECOVERY_SET: TokenSet = TokenSet::new(&[
    R_PAREN,
    // test_err type_in_array_recover
    // const _: [&];
    R_BRACK,
    R_CURLY,
    R_ANGLE,
    COMMA,
    // test_err struct_field_recover
    // struct S { f pub g: () }
    // struct S { f: pub g: () }
    PUB_KW,
]);

pub(crate) fn type_<S: Sink>(p: &mut Parser<'_, S>) {
    let _ = type_or_union(p, true);
}

/// Parses a type and reports whether it completed a single root syntax node.
///
/// Top-level `TopEntryPoint::Type` uses this so malformed prefixes that abandon an inner
/// marker after consuming tokens (`unsafe`, `extern "C"`) are still wrapped in a single
/// root `ERROR` node instead of producing a rootless tree.
pub(crate) fn type_checked<S: Sink>(p: &mut Parser<'_, S>) -> bool {
    type_or_union(p, true)
}

pub(super) fn type_no_bounds<S: Sink>(p: &mut Parser<'_, S>) {
    let _ = type_or_union(p, false);
}

/// Parses a type optionally followed by an inline refinement predicate (`T where <expr>`)
/// in unambiguous delimited positions (struct/tuple fields, parenthesized/tuple types).
pub(super) fn type_maybe_refined<S: Sink>(p: &mut Parser<'_, S>) {
    let m = p.start();
    type_(p);
    if p.at(WHERE_KW) {
        p.bump(WHERE_KW);
        p.in_full(expressions::expr_no_struct);
        m.complete(p, REFINED_TYPE);
    } else {
        m.abandon(p);
    }
}

/// Keep `pure` and `comptime` as ordinary type names unless a function pointer follows.
pub(super) fn fn_ptr_modifier<S: Sink>(p: &Parser<'_, S>) -> Option<SyntaxKind> {
    let (modifier, _) = p.contextual_fn_modifier(0)?;
    if !matches!(modifier, PURE_KW | COMPTIME_KW) {
        return None;
    }
    let before_fn = p.nth(1) == FN_KW
        || (p.nth(1) == UNSAFE_KW && matches!(p.nth(2), FN_KW | EXTERN_KW))
        || (p.nth(1) == EXTERN_KW
            && (p.nth(2) == FN_KW || (p.nth(2) == STRING && p.nth(3) == FN_KW)));
    before_fn.then_some(modifier)
}

/// In bounds and closures without a return type, leave `!` to macro recovery or negation.
pub(super) fn opt_slash_effect_row<S: Sink>(p: &mut Parser<'_, S>) -> bool {
    p.at(SLASH) && opt_effect_row(p)
}

/// Signatures accept both `/ {diverge, ..e}` and `! {Alloc | E}`, or a bare row variable.
pub(super) fn opt_effect_row<S: Sink>(p: &mut Parser<'_, S>) -> bool {
    let prefix = p.current();
    if !((prefix == SLASH && !p.in_cast() && !p.at(SLASHEQ)) || (prefix == BANG && !p.at(NEQ)))
        || !matches!(p.nth(1), L_CURLY | IDENT)
    {
        return false;
    }
    let m = p.start();
    p.bump(prefix);
    p.in_full(|p| {
        let open = p.token_index();
        if p.eat(L_CURLY) {
            while !p.at(EOF) && !p.at(R_CURLY) {
                if p.eat(PIPE) || p.eat(DOT2) {
                    if p.at(IDENT) {
                        name_ref(p);
                    } else {
                        p.error("expected effect row variable");
                    }
                    let _ = p.eat(COMMA);
                    if !p.at(R_CURLY) && p.curly_closes(open) {
                        while !p.at(R_CURLY) && !p.at(EOF) {
                            p.err_and_bump("effect row variable must be last");
                        }
                    }
                    break;
                }
                if p.at(IDENT) {
                    name_ref(p);
                } else {
                    p.err_and_bump("expected effect name");
                    continue;
                }
                if !p.at(R_CURLY) && !p.at(PIPE) && !p.expect_token(COMMA) {
                    break;
                }
            }
            p.expect_token(R_CURLY);
        } else if p.at(IDENT) {
            name_ref(p);
        }
    });
    m.complete(p, EFFECT_ROW);
    true
}

/// A type, or under `#![blaze::error_unions]` an error union `A | B | C`.
/// Without the extension, or where Rust lets a `|` follow a type (a closure's parameters, after
/// `as`: [`Parser::with_unions`]), this is the type alone and the parse is Rust's.
fn type_or_union<S: Sink>(p: &mut Parser<'_, S>, allow_bounds: bool) -> bool {
    if !p.unions() {
        return type_with_bounds_cond(p, allow_bounds);
    }
    let m = p.start();
    let parsed = union_member(p, allow_bounds);
    if at_union_bar(p, 0) {
        union_members(p, allow_bounds);
        m.complete(p, UNION_TYPE);
        return true;
    }
    m.abandon(p);
    parsed
}

/// Whether the parser is at a literal singleton type (`"GET"`, `200`, `-1`, `true`, `false`)
/// inside a Blaze union type (`#![blaze::error_unions]`).
pub(super) fn at_literal_union_member<S: Sink>(p: &Parser<'_, S>) -> bool {
    if !p.union_bar_gate(0) {
        return false;
    }
    matches!(p.current(), INT_NUMBER | CHAR | BYTE | TRUE_KW | FALSE_KW)
        || (p.at(STRING) && !p.at_regex_string())
        || (p.at(MINUS) && p.nth(1) == INT_NUMBER)
}

/// A bare literal generic argument remains a const unless a union follows.
pub(super) fn at_literal_union_arg<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.unions() && at_literal_union_member(p) && at_union_bar(p, 1 + usize::from(p.at(MINUS)))
}

/// Parses one union member: a literal singleton (`"GET"`, `200`, `-1`, `true`, `false`) under
/// `#![blaze::error_unions]`, or an ordinary non-union type.
fn union_member<S: Sink>(p: &mut Parser<'_, S>, allow_bounds: bool) -> bool {
    if at_literal_union_member(p) {
        // A singleton is a pattern type with an implicit base. Keep it visible
        // to UnionType::types() and reuse negative-literal pattern lowering.
        let m = p.start();
        super::patterns::literal_pat(p);
        m.complete(p, PATTERN_TYPE);
        return true;
    }
    let mut parsed = false;
    p.with_union_member(|p| parsed = type_with_bounds_cond(p, allow_bounds));
    parsed
}

/// The `| B | C` of a union (`io::Error | ParseIntError`, `"GET" | "POST"`, `200 | 404`),
/// each member a non-union type or literal singleton.
fn union_members<S: Sink>(p: &mut Parser<'_, S>, allow_bounds: bool) {
    // blaze, under `#![blaze::error_unions]`: `type E = io::Error | ParseIntError;`
    // or literal singleton union: `type Method = "GET" | "POST" | "DELETE";`
    while at_union_bar(p, 0) {
        p.bump(PIPE);
        union_member(p, allow_bounds);
    }
}

/// A union bar is a lone `|` from a crate with the extension. Leave composite operators intact.
fn at_union_bar<S: Sink>(p: &Parser<'_, S>, offset: usize) -> bool {
    p.nth_at(offset, PIPE) && !p.nth_at(offset, PIPE2) && !p.nth_at(offset, PIPEEQ)
        && !p.nth_at(offset, PIPE_GT) && p.union_bar_gate(offset)
}

fn at_in_region<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at(IN_KW) && p.nth_at(1, IDENT)
}

fn in_region_type<S: Sink>(p: &mut Parser<'_, S>, base: Marker) -> CompletedMarker {
    p.bump(IN_KW);
    name(p);
    base.complete(p, IN_REGION_TYPE)
}

fn type_with_bounds_cond<S: Sink>(p: &mut Parser<'_, S>, allow_bounds: bool) -> bool {
    match p.with_depth(|p| {
        let m = p.start();
        let parsed = type_with_bounds_cond_here(p, allow_bounds);
        if at_in_region(p) {
            in_region_type(p, m);
            true
        } else {
            m.abandon(p);
            parsed
        }
    }) {
        Some(parsed) => parsed,
        None => {
            depth_limit_error(p);
            false
        }
    }
}

fn type_with_bounds_cond_here<S: Sink>(p: &mut Parser<'_, S>, allow_bounds: bool) -> bool {
    let kind = p.current();
    if kind == L_PAREN {
        paren_or_tuple_type(p);
    } else if kind == BANG {
        never_type(p);
    } else if kind == STAR {
        ptr_type(p);
    } else if kind == L_BRACK {
        p.without_cast_type(array_or_slice_type);
    } else if kind == AMP {
        ref_type(p);
    } else if kind == UNDERSCORE {
        infer_type(p);
    } else if kind == TYPE_KW {
        // The comptime metatype is a single name. Remap only here so name readers see
        // an ordinary identifier while item headers retain their TYPE_KW.
        let name = p.start();
        p.bump_remap(IDENT);
        let segment = name.complete(p, NAME_REF).precede(p).complete(p, PATH_SEGMENT);
        let path = segment.precede(p).complete(p, PATH);
        let ty = path.precede(p).complete(p, PATH_TYPE);
        path_with_bounds(p, ty, allow_bounds);
    } else if kind == UNSAFE_KW && p.nth_at(1, L_ANGLE) {
        unsafe_binder_type(p);
    } else if matches!(kind, FN_KW | UNSAFE_KW | EXTERN_KW)
        || (kind == MOVE_KW && p.blaze_enabled_at(0))
        || (kind == IDENT && fn_ptr_modifier(p).is_some())
    {
        return fn_ptr_type(p);
    } else if kind == FOR_KW {
        for_type(p, allow_bounds);
    } else if kind == IMPL_KW {
        impl_trait_type(p);
    } else if kind == DYN_KW {
        dyn_trait_type(p);
    } else if kind == L_ANGLE {
        path_type_bounds(p, allow_bounds);
    } else if kind == IDENT && !p.current_edition().at_least_2018() && is_dyn_weak(p) {
        dyn_trait_type_weak(p);
    } else if paths::is_path_start(p) {
        path_or_macro_type(p, allow_bounds);
    } else if kind == LIFETIME_IDENT && p.nth_at(1, PLUS) {
        bare_dyn_trait_type(p);
    } else if kind == L_CURLY && p.records_gate() {
        p.with_unions(true, record_type);
    } else if kind == L_CURLY {
        return !p.err_recover("expected type, found `{`", TYPE_RECOVERY_SET);
    } else {
        return !p.err_recover("expected type", TYPE_RECOVERY_SET);
    }
    true
}

/// blaze, under `#![blaze::records]`: `fn open(opts: { create: bool = false, mode: u32 }) {}`
/// and structural spread `type Actor = { ..Transform, hp: u32 = 100 };`.
///
/// A record type: a field list where a type is expected, which is nowhere a type of Rust's
/// (the arm after this one is its error). The list and its fields are a struct's nodes, and a
/// record's field is one of:
/// - a spread (`..Type`, a `RECORD_FIELD` with `DOT2` and a type, no `NAME`),
/// - a field omission (`-field`, a `RECORD_FIELD` with `MINUS` and `NAME`, no type), or
/// - a named field (`name: Type` with optional `= expr` default);
/// nothing else: a visibility, an attribute or `unsafe` is an error here.
fn record_type<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(L_CURLY));
    let m = p.start();
    let list = p.start();
    p.bump(L_CURLY);
    while !p.at(R_CURLY) && !p.at(EOF) {
        if p.at(L_CURLY) {
            error_block(p, "expected a record field: a name, `:` and a type");
            continue;
        }
        if p.at(DOT2) && !p.at(DOT2EQ) {
            let field = p.start();
            p.bump(DOT2);
            type_(p);
            field.complete(p, RECORD_FIELD);
        } else if p.at(MINUS) {
            let field = p.start();
            p.bump(MINUS);
            if p.at(IDENT) {
                name(p);
            } else {
                p.error("expected a field name after `-` in record type");
            }
            field.complete(p, RECORD_FIELD);
        } else if p.at(IDENT) {
            let field = p.start();
            name(p);
            p.expect_token(COLON);
            type_(p);
            if p.eat(EQ) {
                let default = p.start();
                expressions::expr(p);
                default.complete(p, CONST_ARG);
            }
            field.complete(p, RECORD_FIELD);
        } else {
            p.err_and_bump("expected a record field: a name, `:` and a type");
            continue;
        }
        if !p.at(R_CURLY) {
            p.expect_token(COMMA);
        }
    }
    p.expect_token(R_CURLY);
    list.complete(p, RECORD_FIELD_LIST);
    m.complete(p, RECORD_TYPE);
}

/// Whether the parser is at a record type (`#![blaze::records]`) where only a type can be,
/// which [`TYPE_FIRST`] cannot say: a `{` starts a type only under the extension.
pub(super) fn at_record_type<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at(L_CURLY) && p.records_gate()
}

/// Whether the parser is at a record type that is a generic argument (`Vec<{ a: u8 }>`,
/// `Vec<{ ..Base, -b, a: u8 }>`, `#![blaze::records]`): a `{`, then either an identifier, a `:`
/// and a token that is not a second `:`, a `..` spread (not `..=`), or `-ident,`. Any other `{`
/// in a generic argument list is Rust's const block (`Foo<{ N + 1 }>`, `Foo<{ -N }>`, `Foo<{}>`),
/// which never starts so; the empty record there is written `({})`. Four tokens, jointness
/// unread, the bound of [`super::expressions::at_record_value`].
pub(super) fn at_record_type_arg<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at(L_CURLY)
        && p.records_gate()
        && ((p.nth(1) == IDENT && p.nth(2) == COLON && p.nth(3) != COLON)
            || (p.nth_at(1, DOT2) && !p.nth_at(1, DOT2EQ))
            || (p.nth(1) == MINUS && p.nth(2) == IDENT && p.nth(3) == COMMA))
}

pub(crate) fn is_dyn_weak<S: Sink>(p: &Parser<'_, S>) -> bool {
    const WEAK_DYN_PATH_FIRST: TokenSet = TokenSet::new(&[
        IDENT,
        SELF_KW,
        SUPER_KW,
        CRATE_KW,
        SELF_TYPE_KW,
        LIFETIME_IDENT,
        QUESTION,
        FOR_KW,
        L_PAREN,
    ]);

    p.at_contextual_kw(DYN_KW) && {
        let la = p.nth(1);
        WEAK_DYN_PATH_FIRST.contains(la) && (la != COLON || la != L_ANGLE)
    }
}

pub(super) fn ascription<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(COLON));
    p.bump(COLON);
    if p.at(EQ) {
        // recover from `let x: = expr;`, `const X: = expr;` and similar
        // hopefully no type starts with `=`
        p.error("missing type");
        return;
    }
    type_(p);
}

fn paren_or_tuple_type<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(L_PAREN));
    let m = p.start();
    p.bump(L_PAREN);
    let has_type = !p.at(EOF) && !p.at(R_PAREN);
    let mut has_comma = false;
    p.with_unions(true, |p| {
        while !p.at(EOF) && !p.at(R_PAREN) {
            type_maybe_refined(p);
            if !p.eat(COMMA) {
                break;
            }
            has_comma = true;
        }
    });
    p.expect_token(R_PAREN);

    let kind = if has_type && !has_comma {
        // test paren_type
        // type T = (i32);
        PAREN_TYPE
    } else {
        // test unit_type
        // type T = ();

        // test singleton_tuple_type
        // type T = (i32,);
        TUPLE_TYPE
    };
    let base = m.complete(p, kind);
    opt_pattern_type(p, base);
}

// test never_type
// type Never = !;
fn never_type<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(BANG));
    let m = p.start();
    p.bump(BANG);
    m.complete(p, NEVER_TYPE);
}

fn ptr_type<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(STAR));
    let m = p.start();
    p.bump(STAR);

    // test pointer_type_mut
    // type M = *mut ();
    // type C = *mut ();
    if matches!(p.current(), MUT_KW | CONST_KW) {
        p.bump_any();
    } else {
        // test_err pointer_type_no_mutability
        // type T = *();
        p.error(
            "expected mut or const in raw pointer type \
             (use `*mut T` or `*const T` as appropriate)",
        );
    }

    p.with_pattern_base(type_no_bounds);
    let base = m.complete(p, PTR_TYPE);
    opt_pattern_type(p, base);
}

fn array_or_slice_type<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(L_BRACK));
    let m = p.start();
    p.bump(L_BRACK);

    p.with_unions(true, type_);
    // test slice_type
    // type T = [()];
    let kind = if p.eat(R_BRACK) {
        SLICE_TYPE
    } else if p.eat(SEMICOLON) {
        // test array_type
        // type T = [(); 92];
        let m = p.start();
        expressions::expr(p);
        m.complete(p, CONST_ARG);
        p.expect_token(R_BRACK);
        ARRAY_TYPE
    } else {
        // test_err array_type_missing_semi
        // type T = [() 92];
        p.error("expected `;` or `]`");
        SLICE_TYPE
    };
    m.complete(p, kind);
}

fn at_out_type<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at_contextual_kw(OUT_KW)
        && !matches!(p.nth(1), L_ANGLE | COLON | BANG | LIFETIME_IDENT)
        && (TYPE_FIRST.contains(p.nth(1)) || (p.nth(1) == L_CURLY && p.records_gate()))
}

// test reference_type
// type A = &();
// type B = &'static ();
// type C = &mut ();
fn ref_type<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(AMP));
    let m = p.start();
    p.bump(AMP);
    if p.at(LIFETIME_IDENT) {
        lifetime(p);
    }
    if !p.eat(MUT_KW) {
        if uniq::at_type(p) {
            // `&uniq T`, `&'a uniq T` (`#![blaze::uniq]`): the `mut` of `&mut T`, spelled `uniq`.
            p.bump_remap(MUT_KW);
        } else if at_out_type(p) {
            // `&out T`, `&'a out T`, `&out [T]`: write-only definite-init output reference.
            p.bump_remap(OUT_KW);
        }
    }
    if params::at_prefix_view_type(p) {
        params::field_view_braces(p);
    }
    type_no_bounds(p);
    if p.at(DOT) && p.nth_at(1, L_CURLY) {
        params::field_view(p);
    }
    m.complete(p, REF_TYPE);
}

// test placeholder_type
// type Placeholder = _;
fn infer_type<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(UNDERSCORE));
    let m = p.start();
    p.bump(UNDERSCORE);
    m.complete(p, INFER_TYPE);
}

// test fn_pointer_type
// type A = fn();
// type B = unsafe fn();
// type C = unsafe extern "C" fn();
// type D = extern "C" fn ( u8 , ... ) -> u8;
fn fn_ptr_type<S: Sink>(p: &mut Parser<'_, S>) -> bool {
    let m = p.start();
    // Prefix `move fn` is unambiguous. Borrow captures live inside brackets
    // so `&fn` and `&mut fn` still produce a REF_TYPE around a function pointer.
    let moved = p.eat(MOVE_KW);
    if let Some(modifier) = fn_ptr_modifier(p) {
        p.bump_remap(modifier);
    }
    p.eat(UNSAFE_KW);
    if let Some(modifier) = fn_ptr_modifier(p) {
        p.bump_remap(modifier);
    }
    if p.at(EXTERN_KW) {
        abi(p);
    }
    // test_err fn_pointer_type_missing_fn
    // type F = unsafe ();
    if !p.eat(FN_KW) {
        m.abandon(p);
        p.error("expected `fn`");
        return false;
    }
    if p.at(L_BRACK) && p.blaze_enabled_at(0) {
        p.bump(L_BRACK);
        if moved {
            p.error("duplicate callable capture mode");
        }
        if p.eat(AMP) {
            p.eat(MUT_KW);
        } else if !p.eat(MOVE_KW) {
            p.error("expected `&`, `&mut` or `move` in callable capture");
        }
        p.expect_token(R_BRACK);
    }
    if p.at(L_PAREN) {
        params::param_list_fn_ptr(p);
    } else {
        p.error("expected parameters");
    }
    // test fn_pointer_type_with_ret
    // type F = fn() -> ();
    opt_ret_type(p);
    opt_effect_row(p);
    m.complete(p, FN_PTR_TYPE);
    true
}

pub(super) fn for_binder<S: Sink>(p: &mut Parser<'_, S>) {
    let m = p.start();
    p.bump(FOR_KW);
    if p.at(L_ANGLE) {
        if p.nth_at(1, IDENT) && p.nth_at(2, IN_KW) {
            p.bump(L_ANGLE);
            name(p);
            p.bump(IN_KW);
            if p.eat(IDENT) {
                if p.eat(L_PAREN) {
                    p.without_cast_type(type_);
                    if !p.eat(R_PAREN) {
                        p.error("expected `)`");
                    }
                } else {
                    p.error("expected `(`");
                }
            } else {
                p.error("expected `fields`");
            }
            if !p.eat(R_ANGLE) {
                p.error("expected `>`");
            }
        } else {
            p.without_cast_type(generic_params::generic_param_list);
        }
    } else {
        p.error("expected `<`");
    }
    m.complete(p, FOR_BINDER);
}

// test for_type
// type A = for<'a> fn() -> ();
// type B = for<'a> unsafe extern "C" fn(&'a ()) -> ();
// type Obj = for<'a> PartialEq<&'a i32>;
pub(super) fn for_type<S: Sink>(p: &mut Parser<'_, S>, allow_bounds: bool) {
    assert!(p.at(FOR_KW));
    let m = p.start();
    for_binder(p);
    // test_err for_type_unsafe_binder
    // type A = for<'a> unsafe<'b> &'a &'b ();
    if (p.at(UNSAFE_KW) && p.nth_at(1, L_ANGLE))
        || !(matches!(p.current(), FN_KW | UNSAFE_KW | EXTERN_KW)
            || (p.at(MOVE_KW) && p.blaze_enabled_at(0))
            || paths::is_use_path_start(p))
    {
        p.error("expected a function pointer or path");
    }
    type_no_bounds(p);
    let completed = m.complete(p, FOR_TYPE);

    // test no_dyn_trait_leading_for
    // type A = for<'a> Test<'a> + Send;
    if allow_bounds {
        opt_type_bounds_as_dyn_trait_type(p, completed);
    }
}

// test unsafe_binder_type
// type A = unsafe<'a> &'a ();
// type B = unsafe<'a, 'b> &'a &'b ();
// type C = unsafe<> u8;
fn unsafe_binder_type<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(UNSAFE_KW) && p.nth_at(1, L_ANGLE));
    let m = p.start();
    p.bump(UNSAFE_KW);
    p.without_cast_type(generic_params::generic_param_list);
    type_(p);
    m.complete(p, UNSAFE_BINDER_TYPE);
}

// test impl_trait_type
// type A = impl Iterator<Item=Foo<'a>> + 'a;
fn impl_trait_type<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(IMPL_KW));
    let m = p.start();
    p.bump(IMPL_KW);
    generic_params::bounds_without_colon(p);
    m.complete(p, IMPL_TRAIT_TYPE);
}

// test dyn_trait_type
// type A = dyn Iterator<Item=Foo<'a>> + 'a;
fn dyn_trait_type<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(DYN_KW));
    let m = p.start();
    p.bump(DYN_KW);
    generic_params::bounds_without_colon(p);
    m.complete(p, DYN_TRAIT_TYPE);
}

// test dyn_trait_type_weak 2015
// type DynPlain = dyn Path;
// type DynRef = &dyn Path;
// type DynLt = dyn 'a + Path;
// type DynQuestion = dyn ?Path;
// type DynFor = dyn for<'a> Path;
// type DynParen = dyn(Path);
// type Path = dyn::Path;
// type Generic = dyn<Path>;
fn dyn_trait_type_weak<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at_contextual_kw(DYN_KW));
    let m = p.start();
    p.bump_remap(DYN_KW);
    generic_params::bounds_without_colon(p);
    m.complete(p, DYN_TRAIT_TYPE);
}

// test bare_dyn_types_with_leading_lifetime
// type A = 'static + Trait;
// type B = S<'static + Trait>;
fn bare_dyn_trait_type<S: Sink>(p: &mut Parser<'_, S>) {
    let m = p.start();
    generic_params::bounds_without_colon(p);
    m.complete(p, DYN_TRAIT_TYPE);
}

// test macro_call_type
// type A = foo!();
// type B = crate::foo!();
fn path_or_macro_type<S: Sink>(p: &mut Parser<'_, S>, allow_bounds: bool) {
    assert!(paths::is_path_start(p));
    if p.at_contextual_kw(BUILTIN_KW) && p.nth_at(1, POUND) {
        p.without_cast_type(pattern_type);
        return;
    }
    let r = p.start();
    let m = p.start();

    paths::type_path(p);

    let kind = if p.at(BANG) && !p.at(NEQ) && !p.at_ret_effect_bang() {
        items::macro_call_after_excl(p);
        m.complete(p, MACRO_CALL);
        MACRO_TYPE
    } else {
        m.abandon(p);
        PATH_TYPE
    };

    let path = r.complete(p, kind);
    path_with_bounds(p, path, allow_bounds);
}

/// Parse the bare `is PAT`, `is in CONST_EXPR` or `is where EXPR` suffix.
fn opt_pattern_type<S: Sink>(
    p: &mut Parser<'_, S>,
    base: CompletedMarker,
) -> CompletedMarker {
    // test bare_pattern_type
    // type A = E is E::A(..) | E::B;
    // type B = SemVer is in VERSIONS;
    if !matches!(base.kind(), PATH_TYPE | PAREN_TYPE | PTR_TYPE)
        || !p.bare_pattern_types()
        || !p.at_contextual_kw(IS_KW)
    {
        return base;
    }
    let m = base.precede(p);
    p.bump_remap(IS_KW);
    p.without_cast_type(|p| {
        if p.eat(IN_KW) {
            const_set_arg(p);
        } else if p.eat(WHERE_KW) {
            p.in_full(expressions::refinement_expr);
        } else {
            super::patterns::type_pattern(p);
        }
    });
    m.complete(p, PATTERN_TYPE)
}

fn path_with_bounds<S: Sink>(
    p: &mut Parser<'_, S>,
    path: CompletedMarker,
    allow_bounds: bool,
) -> CompletedMarker {
    let ty = opt_pattern_type(p, path);
    if allow_bounds && ty.kind() != PATTERN_TYPE {
        opt_type_bounds_as_dyn_trait_type(p, ty)
    } else {
        ty
    }
}

/// A generic argument parsed while looking for an associated binding bypasses
/// `type_or_union`. Finish the first member before looking for a union bar.
pub(super) fn finish_path_type<S: Sink>(
    p: &mut Parser<'_, S>,
    path: CompletedMarker,
) -> CompletedMarker {
    let mut first = path_with_bounds(p, path, true);
    if at_in_region(p) {
        let m = first.precede(p);
        first = in_region_type(p, m);
    }
    if p.unions() && at_union_bar(p, 0) {
        let m = first.precede(p);
        union_members(p, true);
        m.complete(p, UNION_TYPE)
    } else {
        first
    }
}

// test path_type
// type A = Foo;
// type B = ::Foo;
// type C = self::Foo;
// type D = super::Foo;
pub(super) fn path_type_bounds<S: Sink>(p: &mut Parser<'_, S>, allow_bounds: bool) {
    assert!(paths::is_path_start(p));
    let m = p.start();
    paths::type_path(p);

    // test path_type_with_bounds
    // fn foo() -> Box<T + 'f> {}
    // fn foo() -> Box<dyn T + 'f> {}
    let path = m.complete(p, PATH_TYPE);
    if allow_bounds {
        opt_type_bounds_as_dyn_trait_type(p, path);
    }
}

/// This turns a parsed PATH_TYPE or FOR_TYPE optionally into a DYN_TRAIT_TYPE
/// with a TYPE_BOUND_LIST
fn opt_type_bounds_as_dyn_trait_type<S: Sink>(
    p: &mut Parser<'_, S>,
    type_marker: CompletedMarker,
) -> CompletedMarker {
    assert!(matches!(type_marker.kind(), PATH_TYPE | FOR_TYPE | MACRO_TYPE));
    if !p.at(PLUS) {
        return type_marker;
    }

    // test_err macro_as_type_bound
    // fn main() { let x: foo!() + bar!() + baz!(); }

    // `foo!() + ...` is invalid syntax for type bounds,
    // gracefully exit and let the caller handle the error
    if type_marker.kind() == MACRO_TYPE {
        return type_marker;
    }

    // First create a TYPE_BOUND from the completed PATH_TYPE
    let m = type_marker.precede(p).complete(p, TYPE_BOUND);

    // Next setup a marker for the TYPE_BOUND_LIST
    let m = m.precede(p);

    // This gets consumed here so it gets properly set
    // in the TYPE_BOUND_LIST
    p.eat(PLUS);

    // Parse rest of the bounds into the TYPE_BOUND_LIST
    let m = generic_params::bounds_without_colon_m(p, m);

    // Finally precede everything with DYN_TRAIT_TYPE
    m.precede(p).complete(p, DYN_TRAIT_TYPE)
}

// test pattern_type
// type T = builtin#pattern_type (u8 is 0..10);

// test pattern_type_base
// type P = builtin#pattern_type (*const u8 is !null);
fn pattern_type<S: Sink>(p: &mut Parser<'_, S>) {
    let m = p.start();
    p.bump_remap(BUILTIN_KW);
    p.bump(POUND);
    if p.eat_contextual_kw(PATTERN_TYPE_KW) {
        p.expect_token(L_PAREN);
        // The `is` after the base is this builtin's: a path at the end of the base (`u8`, the
        // `T` of `*const T`) must not take it as a bare pattern type
        // (`#![blaze::pattern_types]`), or every pattern type of core (`NonNull`'s pointer,
        // `NonZero`'s inner integers) parses with no pattern and lowers to the error type.
        p.with_pattern_base(type_);
        if !p.eat_contextual_kw(IS_KW) {
            p.error("expected `is`")
        }
        if p.eat(IN_KW) {
            const_set_arg(p);
        } else if p.eat(WHERE_KW) {
            p.in_full(expressions::expr_no_struct);
        } else {
            super::patterns::type_pattern(p);
        }
        p.expect_token(R_PAREN);
        m.complete(p, PATTERN_TYPE);
    } else {
        p.error("expected `pattern_type`");
        m.complete(p, ERROR);
    }
}

/// Parses the const slice/array expression in `T is in CONST_EXPR` wrapped in `CONST_ARG`.
///
/// Parses primary/unary const-set forms (`VERSIONS`, `[V1, V2, V3]`, `&[V1, V2]`, `const { .. }`,
/// `{ .. }`, `(expr)`) without consuming enclosing type delimiters such as `=` (in `let x: T is in
/// VERSIONS = y;`), `{` (in `fn f() -> T is in VERSIONS { .. }`), `>`, or `|`.
fn const_set_arg<S: Sink>(p: &mut Parser<'_, S>) {
    let c = p.start();
    if p.at(AMP) {
        crate::scratch::with_u32s(|refs| {
            while p.at(AMP) {
                refs.push(p.start().into_raw());
                p.bump(AMP);
            }
            const_set_expr(p);
            while let Some(raw) = refs.pop() {
                Marker::from_raw(raw).complete(p, REF_EXPR);
            }
        });
    } else {
        const_set_expr(p);
    }
    c.complete(p, CONST_ARG);
}

fn const_set_expr<S: Sink>(p: &mut Parser<'_, S>) {
    if p.at(L_BRACK) {
        expressions::array_expr(p);
    } else if p.at(CONST_KW) && p.nth_at(1, L_CURLY) {
        expressions::const_block(p);
    } else if p.at(L_CURLY) {
        expressions::block_expr(p);
    } else if p.at(L_PAREN) {
        let m = p.start();
        p.bump(L_PAREN);
        expressions::expr(p);
        p.expect_token(R_PAREN);
        m.complete(p, PAREN_EXPR);
    } else if paths::is_path_start(p) {
        let m = p.start();
        paths::expr_path(p);
        m.complete(p, PATH_EXPR);
    } else {
        expressions::expr_no_struct(p);
    }
}
