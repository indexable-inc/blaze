use crate::grammar::entry::prefix::pat_top;

use super::*;

pub(super) const TYPE_FIRST: TokenSet = paths::PATH_FIRST.union(TokenSet::new(&[
    T!['('],
    T!['['],
    T![<],
    T![!],
    T![*],
    T![&],
    T![_],
    T![fn],
    T![unsafe],
    T![extern],
    T![for],
    T![impl],
    T![dyn],
    T![Self],
    LIFETIME_IDENT,
]));

pub(super) const TYPE_RECOVERY_SET: TokenSet = TokenSet::new(&[
    T![')'],
    // test_err type_in_array_recover
    // const _: [&];
    T![']'],
    T!['}'],
    T![>],
    T![,],
    // test_err struct_field_recover
    // struct S { f pub g: () }
    // struct S { f: pub g: () }
    T![pub],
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
    if p.at(T![where]) {
        p.bump(T![where]);
        p.in_full(expressions::expr_no_struct);
        m.complete(p, REFINED_TYPE);
    } else {
        m.abandon(p);
    }
}

/// Whether a contextual `pure` token starts a `pure fn(...)` pointer type.
fn is_fn_ptr_after_pure<S: Sink>(p: &Parser<'_, S>) -> bool {
    match p.nth(1) {
        T![fn] => true,
        T![unsafe] => matches!(p.nth(2), T![fn] | T![extern]),
        T![extern] => p.nth(2) == T![fn] || (p.nth(2) == STRING && p.nth(3) == T![fn]),
        _ => false,
    }
}

/// Optional Blaze 2040 effect row (`! {Alloc, Fs, Net, Panic}`, `! {Alloc | E}`, `! {}`, or `! E`)
/// on a `fn` item or `fn(...)` pointer type.
pub(super) fn opt_effect_row<S: Sink>(p: &mut Parser<'_, S>) -> bool {
    if !p.at(T![!]) || p.at(T![!=]) || !(p.nth_at(1, T!['{']) || p.nth_at(1, IDENT)) {
        return false;
    }
    let m = p.start();
    p.bump(T![!]);
    p.in_full(|p| {
        if p.eat(T!['{']) {
            while !p.at(EOF) && !p.at(T!['}']) {
                if p.eat(T![|]) || p.eat(T![..]) {
                    if p.at(IDENT) {
                        name_ref(p);
                    } else {
                        p.error("expected effect row variable");
                    }
                    let _ = p.eat(T![,]);
                    continue;
                }
                if p.at(IDENT) {
                    name_ref(p);
                } else {
                    p.err_and_bump("expected effect name");
                    continue;
                }
                if !p.at(T!['}']) && !p.at(T![|]) && !p.expect(T![,]) {
                    break;
                }
            }
            p.expect(T!['}']);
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
    if at_union_bar(p) {
        union_members(p, allow_bounds);
        m.complete(p, UNION_TYPE);
        return true;
    }
    m.abandon(p);
    parsed
}

/// Whether the parser is at a literal singleton type (`"GET"`, `200`, `-1`, `true`, `false`)
/// inside a Blaze union type (`#![blaze::error_unions]`).
fn at_literal_union_member<S: Sink>(p: &Parser<'_, S>) -> bool {
    if !p.union_bar_gate() {
        return false;
    }
    match p.current() {
        STRING if !p.at_regex_string() => true,
        INT_NUMBER | T![true] | T![false] => true,
        T![-] => p.nth(1) == INT_NUMBER,
        _ => false,
    }
}

/// Parses one union member: a literal singleton (`"GET"`, `200`, `-1`, `true`, `false`) under
/// `#![blaze::error_unions]`, or an ordinary non-union type.
fn union_member<S: Sink>(p: &mut Parser<'_, S>, allow_bounds: bool) -> bool {
    if at_literal_union_member(p) {
        if p.at(T![-]) {
            let lm = p.start();
            p.bump(T![-]);
            expressions::literal(p);
            lm.complete(p, PREFIX_EXPR);
        } else {
            expressions::literal(p);
        }
        return true;
    }
    let mut parsed = false;
    p.with_unions(false, |p| parsed = type_with_bounds_cond(p, allow_bounds));
    parsed
}

/// The `| B | C` of a union (`io::Error | ParseIntError`, `"GET" | "POST"`, `200 | 404`),
/// each member a non-union type or literal singleton.
fn union_members<S: Sink>(p: &mut Parser<'_, S>, allow_bounds: bool) {
    // blaze, under `#![blaze::error_unions]`: `type E = io::Error | ParseIntError;`
    // or literal singleton union: `type Method = "GET" | "POST" | "DELETE";`
    while at_union_bar(p) {
        p.bump(T![|]);
        union_member(p, allow_bounds);
    }
}

/// Whether the parser is at the `|` between two members of an error union: a lone `|`, not
/// the first of `||` or `|=`, that a crate with the extension wrote.
fn at_union_bar<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at(T![|]) && !p.at(T![||]) && !p.at(T![|=]) && p.union_bar_gate()
}

fn type_with_bounds_cond<S: Sink>(p: &mut Parser<'_, S>, allow_bounds: bool) -> bool {
    match p.with_depth(|p| {
        let m = p.start();
        let parsed = type_with_bounds_cond_here(p, allow_bounds);
        if p.at(T![in]) && p.nth_at(1, IDENT) {
            p.bump(T![in]);
            name(p);
            m.complete(p, IN_REGION_TYPE);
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
    match p.current() {
        T!['('] => {
            paren_or_tuple_type(p);
            true
        }
        T![!] => {
            never_type(p);
            true
        }
        T![*] => {
            ptr_type(p);
            true
        }
        T!['['] => {
            array_or_slice_type(p);
            true
        }
        T![&] => {
            ref_type(p);
            true
        }
        T![_] => {
            infer_type(p);
            true
        }
        T![unsafe] if p.nth_at(1, T![<]) => {
            unsafe_binder_type(p);
            true
        }
        T![fn] | T![unsafe] | T![extern] => fn_ptr_type(p),
        IDENT if p.at_contextual_kw(T![pure]) && is_fn_ptr_after_pure(p) => fn_ptr_type(p),
        T![for] => {
            for_type(p, allow_bounds);
            true
        }
        T![impl] => {
            impl_trait_type(p);
            true
        }
        T![dyn] => {
            dyn_trait_type(p);
            true
        }
        // Some path types are not allowed to have bounds (no plus)
        T![<] => {
            path_type_bounds(p, allow_bounds);
            true
        }
        T![ident] if !p.current_edition().at_least_2018() && is_dyn_weak(p) => {
            dyn_trait_type_weak(p);
            true
        }
        _ if paths::is_path_start(p) => {
            path_or_macro_type(p, allow_bounds);
            true
        }
        LIFETIME_IDENT if p.nth_at(1, T![+]) => {
            bare_dyn_trait_type(p);
            true
        }
        T!['{'] if p.records_gate() => {
            p.with_generic_closer(false, record_type);
            true
        }
        T!['{'] => !p.err_recover("expected type, found `{`", TYPE_RECOVERY_SET),
        _ => !p.err_recover("expected type", TYPE_RECOVERY_SET),
    }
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
    assert!(p.at(T!['{']));
    let m = p.start();
    let list = p.start();
    p.bump(T!['{']);
    while !p.at(T!['}']) && !p.at(EOF) {
        if p.at(T!['{']) {
            error_block(p, "expected a record field: a name, `:` and a type");
            continue;
        }
        if p.at(T![..]) && !p.at(T![..=]) {
            let field = p.start();
            p.bump(T![..]);
            type_(p);
            field.complete(p, RECORD_FIELD);
        } else if p.at(T![-]) {
            let field = p.start();
            p.bump(T![-]);
            if p.at(IDENT) {
                name(p);
            } else {
                p.error("expected a field name after `-` in record type");
            }
            field.complete(p, RECORD_FIELD);
        } else if p.at(IDENT) {
            let field = p.start();
            name(p);
            p.expect(T![:]);
            type_(p);
            if p.eat(T![=]) {
                let default = p.start();
                expressions::expr(p);
                default.complete(p, CONST_ARG);
            }
            field.complete(p, RECORD_FIELD);
        } else {
            p.err_and_bump("expected a record field: a name, `:` and a type");
            continue;
        }
        if !p.at(T!['}']) {
            p.expect(T![,]);
        }
    }
    p.expect(T!['}']);
    list.complete(p, RECORD_FIELD_LIST);
    m.complete(p, RECORD_TYPE);
}

/// Whether the parser is at a record type (`#![blaze::records]`) where only a type can be,
/// which [`TYPE_FIRST`] cannot say: a `{` starts a type only under the extension.
pub(super) fn at_record_type<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at(T!['{']) && p.records_gate()
}

/// Whether the parser is at a record type that is a generic argument (`Vec<{ a: u8 }>`,
/// `Vec<{ ..Base, -b, a: u8 }>`, `#![blaze::records]`): a `{`, then either an identifier, a `:`
/// and a token that is not a second `:`, a `..` spread (not `..=`), or `-ident,`. Any other `{`
/// in a generic argument list is Rust's const block (`Foo<{ N + 1 }>`, `Foo<{ -N }>`, `Foo<{}>`),
/// which never starts so; the empty record there is written `({})`. Four tokens, jointness
/// unread, the bound of [`super::expressions::at_record_value`].
pub(super) fn at_record_type_arg<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at(T!['{'])
        && p.records_gate()
        && ((p.nth(1) == IDENT && p.nth(2) == T![:] && p.nth(3) != T![:])
            || (p.nth_at(1, T![..]) && !p.nth_at(1, T![..=]))
            || (p.nth(1) == T![-] && p.nth(2) == IDENT && p.nth(3) == T![,]))
}

pub(crate) fn is_dyn_weak<S: Sink>(p: &Parser<'_, S>) -> bool {
    const WEAK_DYN_PATH_FIRST: TokenSet = TokenSet::new(&[
        IDENT,
        T![self],
        T![super],
        T![crate],
        T![Self],
        T![lifetime_ident],
        T![?],
        T![for],
        T!['('],
    ]);

    p.at_contextual_kw(T![dyn]) && {
        let la = p.nth(1);
        WEAK_DYN_PATH_FIRST.contains(la) && (la != T![:] || la != T![<])
    }
}

pub(super) fn ascription<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(T![:]));
    p.bump(T![:]);
    if p.at(T![=]) {
        // recover from `let x: = expr;`, `const X: = expr;` and similar
        // hopefully no type starts with `=`
        p.error("missing type");
        return;
    }
    type_(p);
}

fn paren_or_tuple_type<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(T!['(']));
    let m = p.start();
    p.bump(T!['(']);
    let mut n_types: u32 = 0;
    let mut trailing_comma: bool = false;
    p.with_unions(true, |p| {
        while !p.at(EOF) && !p.at(T![')']) {
            n_types += 1;
            type_maybe_refined(p);
            if p.eat(T![,]) {
                trailing_comma = true;
            } else {
                trailing_comma = false;
                break;
            }
        }
    });
    p.expect(T![')']);

    let kind = if n_types == 1 && !trailing_comma {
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
    m.complete(p, kind);
}

// test never_type
// type Never = !;
fn never_type<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(T![!]));
    let m = p.start();
    p.bump(T![!]);
    m.complete(p, NEVER_TYPE);
}

fn ptr_type<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(T![*]));
    let m = p.start();
    p.bump(T![*]);

    match p.current() {
        // test pointer_type_mut
        // type M = *mut ();
        // type C = *mut ();
        T![mut] | T![const] => p.bump_any(),
        _ => {
            // test_err pointer_type_no_mutability
            // type T = *();
            p.error(
                "expected mut or const in raw pointer type \
                 (use `*mut T` or `*const T` as appropriate)",
            );
        }
    };

    type_no_bounds(p);
    m.complete(p, PTR_TYPE);
}

fn array_or_slice_type<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(T!['[']));
    let m = p.start();
    p.bump(T!['[']);

    p.with_unions(true, type_);
    let kind = match p.current() {
        // test slice_type
        // type T = [()];
        T![']'] => {
            p.bump(T![']']);
            SLICE_TYPE
        }

        // test array_type
        // type T = [(); 92];
        T![;] => {
            p.bump(T![;]);
            let m = p.start();
            expressions::expr(p);
            m.complete(p, CONST_ARG);
            p.expect(T![']']);
            ARRAY_TYPE
        }
        // test_err array_type_missing_semi
        // type T = [() 92];
        _ => {
            p.error("expected `;` or `]`");
            SLICE_TYPE
        }
    };
    m.complete(p, kind);
}

fn at_out_type<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at_contextual_kw(T![out])
        && !matches!(p.nth(1), T![<] | T![:] | T![!] | LIFETIME_IDENT)
        && (TYPE_FIRST.contains(p.nth(1)) || (p.nth(1) == T!['{'] && p.records_gate()))
}

// test reference_type
// type A = &();
// type B = &'static ();
// type C = &mut ();
fn ref_type<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(T![&]));
    let m = p.start();
    p.bump(T![&]);
    if p.at(LIFETIME_IDENT) {
        lifetime(p);
    }
    if !p.eat(T![mut]) {
        if uniq::at_type(p) {
            // `&uniq T`, `&'a uniq T` (`#![blaze::uniq]`): the `mut` of `&mut T`, spelled `uniq`.
            p.bump_remap(T![mut]);
        } else if at_out_type(p) {
            // `&out T`, `&'a out T`, `&out [T]`: write-only definite-init output reference.
            p.bump_remap(T![out]);
        }
    }
    if params::at_prefix_view_type(p) {
        params::field_view_braces(p);
    }
    type_no_bounds(p);
    if p.at(T![.]) && p.nth_at(1, T!['{']) {
        params::field_view(p);
    }
    m.complete(p, REF_TYPE);
}

// test placeholder_type
// type Placeholder = _;
fn infer_type<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(T![_]));
    let m = p.start();
    p.bump(T![_]);
    m.complete(p, INFER_TYPE);
}

// test fn_pointer_type
// type A = fn();
// type B = unsafe fn();
// type C = unsafe extern "C" fn();
// type D = extern "C" fn ( u8 , ... ) -> u8;
fn fn_ptr_type<S: Sink>(p: &mut Parser<'_, S>) -> bool {
    let m = p.start();
    if p.at_contextual_kw(T![pure]) && is_fn_ptr_after_pure(p) {
        p.bump_remap(T![pure]);
    }
    p.eat(T![unsafe]);
    if p.at_contextual_kw(T![pure]) && is_fn_ptr_after_pure(p) {
        p.bump_remap(T![pure]);
    }
    if p.at(T![extern]) {
        abi(p);
    }
    // test_err fn_pointer_type_missing_fn
    // type F = unsafe ();
    if !p.eat(T![fn]) {
        m.abandon(p);
        p.error("expected `fn`");
        return false;
    }
    if p.at(T!['(']) {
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
    p.bump(T![for]);
    if p.at(T![<]) {
        if p.nth_at(1, IDENT) && p.nth_at(2, T![in]) {
            p.bump(T![<]);
            name(p);
            p.bump(T![in]);
            if p.eat(IDENT) {
                if p.eat(T!['(']) {
                    type_(p);
                    if !p.eat(T![')']) {
                        p.error("expected `)`");
                    }
                } else {
                    p.error("expected `(`");
                }
            } else {
                p.error("expected `fields`");
            }
            if !p.eat(T![>]) {
                p.error("expected `>`");
            }
        } else {
            generic_params::generic_param_list(p);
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
    assert!(p.at(T![for]));
    let m = p.start();
    for_binder(p);
    match p.current() {
        // test_err for_type_unsafe_binder
        // type A = for<'a> unsafe<'b> &'a &'b ();
        T![unsafe] if p.nth_at(1, T![<]) => {
            p.error("expected a function pointer or path");
        }
        T![fn] | T![unsafe] | T![extern] => {}
        IDENT if p.at_contextual_kw(T![pure]) && is_fn_ptr_after_pure(p) => {}
        // OK: legacy trait object format
        _ if paths::is_use_path_start(p) => {}
        _ => {
            p.error("expected a function pointer or path");
        }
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
    assert!(p.at(T![unsafe]) && p.nth_at(1, T![<]));
    let m = p.start();
    p.bump(T![unsafe]);
    generic_params::generic_param_list(p);
    type_(p);
    m.complete(p, UNSAFE_BINDER_TYPE);
}

// test impl_trait_type
// type A = impl Iterator<Item=Foo<'a>> + 'a;
fn impl_trait_type<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(T![impl]));
    let m = p.start();
    p.bump(T![impl]);
    generic_params::bounds_without_colon(p);
    m.complete(p, IMPL_TRAIT_TYPE);
}

// test dyn_trait_type
// type A = dyn Iterator<Item=Foo<'a>> + 'a;
fn dyn_trait_type<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(T![dyn]));
    let m = p.start();
    p.bump(T![dyn]);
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
    assert!(p.at_contextual_kw(T![dyn]));
    let m = p.start();
    p.bump_remap(T![dyn]);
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
    if p.at_contextual_kw(T![builtin]) && p.nth_at(1, T![#]) {
        pattern_type(p);
        return;
    }
    let r = p.start();
    let m = p.start();

    paths::type_path(p);

    let kind = if p.at(T![!]) && !p.at(T![!=]) && !p.at_ret_effect_bang() {
        items::macro_call_after_excl(p);
        m.complete(p, MACRO_CALL);
        MACRO_TYPE
    } else {
        m.abandon(p);
        PATH_TYPE
    };

    let path = r.complete(p, kind);
    finish_path_type(p, path, allow_bounds);
}

/// Finish a path or macro type, including one parsed while looking for an associated binding.
pub(super) fn finish_path_type<S: Sink>(
    p: &mut Parser<'_, S>,
    path: CompletedMarker,
    allow_bounds: bool,
) -> CompletedMarker {
    // test bare_pattern_type
    // type A = E is E::A(..) | E::B;
    // type B = SemVer is in VERSIONS;
    let first = if path.kind() == PATH_TYPE && p.bare_pattern_types() && p.at_contextual_kw(T![is]) {
        // `#![blaze::pattern_types]`'s `T is PAT`, `T is in CONST_EXPR`, and `T is where EXPR`:
        // the feature gate refuses it in a crate without the gate, and before the gate `T is` was
        // never a valid type.
        let m = path.precede(p);
        p.bump_remap(T![is]);
        if p.eat(T![in]) {
            const_set_arg(p);
        } else if p.eat(T![where]) {
            p.in_full(expressions::refinement_expr);
        } else {
            pat_top(p);
        }
        m.complete(p, PATTERN_TYPE)
    } else if allow_bounds {
        opt_type_bounds_as_dyn_trait_type(p, path)
    } else {
        path
    };

    // Ordinary types already have an enclosing union parser, which disables unions here.
    if p.unions() && at_union_bar(p) {
        let m = first.precede(p);
        union_members(p, allow_bounds);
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
    if !p.at(T![+]) {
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
    p.eat(T![+]);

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
    p.bump_remap(T![builtin]);
    p.bump(T![#]);
    if p.eat_contextual_kw(T![pattern_type]) {
        p.expect(T!['(']);
        // The `is` after the base is this builtin's: a path at the end of the base (`u8`, the
        // `T` of `*const T`) must not take it as a bare pattern type
        // (`#![blaze::pattern_types]`), or every pattern type of core (`NonNull`'s pointer,
        // `NonZero`'s inner integers) parses with no pattern and lowers to the error type.
        p.with_pattern_base(type_);
        if !p.eat_contextual_kw(T![is]) {
            p.error("expected `is`")
        }
        if p.eat(T![in]) {
            const_set_arg(p);
        } else if p.eat(T![where]) {
            p.in_full(expressions::expr_no_struct);
        } else {
            pat_top(p);
        }
        p.expect(T![')']);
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
    if p.at(T![&]) {
        crate::scratch::with_u32s(|refs| {
            while p.at(T![&]) {
                refs.push(p.start().into_raw());
                p.bump(T![&]);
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
    match p.current() {
        T!['['] => {
            let m = p.start();
            let mut n_exprs = 0u32;
            let mut has_semi = false;
            p.bump(T!['[']);
            while !p.at(EOF) && !p.at(T![']']) {
                n_exprs += 1;
                if expressions::expr(p).is_none() {
                    break;
                }
                if n_exprs == 1 && p.eat(T![;]) {
                    has_semi = true;
                    continue;
                }
                if has_semi || (!p.at(T![']']) && !p.expect(T![,])) {
                    break;
                }
            }
            p.expect(T![']']);
            m.complete(p, ARRAY_EXPR);
        }
        T![const] if p.nth_at(1, T!['{']) => {
            expressions::const_block(p);
        }
        T!['{'] => {
            expressions::block_expr(p);
        }
        T!['('] => {
            let m = p.start();
            p.bump(T!['(']);
            expressions::expr(p);
            p.expect(T![')']);
            m.complete(p, PAREN_EXPR);
        }
        _ if paths::is_path_start(p) => {
            let m = p.start();
            paths::expr_path(p);
            m.complete(p, PATH_EXPR);
        }
        _ => {
            expressions::expr_no_struct(p);
        }
    }
}
