use super::*;

pub(super) const PATTERN_FIRST: TokenSet =
    expressions::LITERAL_FIRST.union(paths::PATH_FIRST).union(TokenSet::new(&[
        T![box],
        T![ref],
        T![mut],
        T![const],
        T!['('],
        T!['['],
        T![&],
        T![_],
        T![-],
        T![.],
        T![!],
    ]));

const PAT_TOP_FIRST: TokenSet = PATTERN_FIRST.union(TokenSet::new(&[T![|]]));

/// Whether the parser is at a record pattern `{ a, b: x, .. }` (`#![blaze::records]`), which
/// [`PATTERN_FIRST`] cannot say: a `{` starts a pattern only under the extension.
pub(super) fn at_record_pat<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at(T!['{']) && p.records_gate()
}

/// Set of possible tokens at the start of a range pattern's end bound.
const RANGE_PAT_END_FIRST: TokenSet =
    expressions::LITERAL_FIRST.union(paths::PATH_FIRST).union(TokenSet::new(&[T![-], T![const]]));

/// Parses a pattern list separated by pipes `|`.
pub(crate) fn pattern<S: Sink>(p: &mut Parser<'_, S>) {
    pattern_r(p, PAT_RECOVERY_SET);
}

pub(crate) fn pattern_single<S: Sink>(p: &mut Parser<'_, S>) {
    pattern_single_r(p, PAT_RECOVERY_SET);
}

/// Parses a pattern list separated by pipes `|`
/// using the given `recovery_set`.
pub(super) fn pattern_top_r<S: Sink>(p: &mut Parser<'_, S>, recovery_set: TokenSet) {
    pattern_r(p, recovery_set);
}

// test guard_pat
// fn main() {
//     let (a if a, [b | c if true]) = ();
//     let S(d if d, E { f: g if g }) = ();
// }
/// Parses a pattern list separated by pipes `|` that may end in a guard, `pat if cond`
/// (`guard_patterns`): rustc's `parse_pat_allow_top_guard`, for the elements of tuple, slice and
/// tuple struct patterns, a struct pattern's field after its `:`, `builtin#deref` and a `for`
/// loop's pattern. A match arm's guard is the arm's, not its pattern's.
pub(crate) fn pattern_top_guard<S: Sink>(p: &mut Parser<'_, S>) {
    let pat = pattern_r(p, PAT_RECOVERY_SET);
    if p.at(T![if]) {
        let m = match pat {
            Some(pat) => pat.precede(p),
            None => p.start(),
        };
        let guard = p.start();
        p.bump(T![if]);
        expressions::expr(p);
        guard.complete(p, MATCH_GUARD);
        m.complete(p, GUARD_PAT);
    }
}

// test or_pattern
// fn main() {
//     match () {
//         (_ | _) => (),
//         &(_ | _) => (),
//         (_ | _,) => (),
//         [_ | _,] => (),
//     }
// }
/// Parses a pattern list separated by pipes `|`, with no leading `|`,using the
/// given `recovery_set`.
fn pattern_r<S: Sink>(p: &mut Parser<'_, S>, recovery_set: TokenSet) -> Option<CompletedMarker> {
    let m = p.start();
    let has_leading_pipe = p.eat(T![|]);

    let (first, _) = pattern_single_r(p, recovery_set);

    if !p.at(T![|]) && !has_leading_pipe {
        m.abandon(p);
        return first;
    }
    while p.eat(T![|]) {
        pattern_single_r(p, recovery_set);
    }
    Some(m.complete(p, OR_PAT))
}

/// A pattern without a top-level `|`, and the operator of the range pattern it is, if it is
/// one.
fn pattern_single_r<S: Sink>(
    p: &mut Parser<'_, S>,
    recovery_set: TokenSet,
) -> (Option<CompletedMarker>, Option<SyntaxKind>) {
    match p.with_depth(|p| pattern_single_r_here(p, recovery_set)) {
        Some(res) => res,
        None => {
            depth_limit_error(p);
            (None, None)
        }
    }
}

fn pattern_single_r_here<S: Sink>(
    p: &mut Parser<'_, S>,
    recovery_set: TokenSet,
) -> (Option<CompletedMarker>, Option<SyntaxKind>) {
    // test range_pat
    // fn main() {
    //     match () {
    //         (..1) => (),
    //         (..=3) => (),
    //         (..2 | 4) => (),
    //     }
    //
    //     match 92 {
    //         0 ... 100 => (),
    //         101 ..= 200 => (),
    //         200 .. 301 => (),
    //         302 .. => (),
    //         ..= 303 => (),
    //     }
    //
    //     match Some(10 as u8) {
    //         Some(0) | None => (),
    //         Some(1..) => (),
    //         Some(..=2) => (),
    //     }
    //
    //     match () {
    //         S { a: 0 } => (),
    //         S { a: 1.. } => (),
    //         S { a: ..=2 } => (),
    //     }
    //
    //     match () {
    //         [0] => (),
    //         [1..] => (),
    //         [..=2] => (),
    //     }
    //
    //     match (10 as u8, 5 as u8) {
    //         (0, _) => (),
    //         (1.., _) => (),
    //         (..=2, _) => (),
    //     }
    //
    // }

    if p.at(T![..=]) {
        let m = p.start();
        p.bump(T![..=]);
        atom_pat(p, recovery_set);
        return (Some(m.complete(p, RANGE_PAT)), Some(T![..=]));
    }

    // test exclusive_range_pat
    // fn main() {
    //     match 42 {
    //         ..0 => {}
    //         1..2 => {}
    //     }
    // }

    // test dot_dot_pat
    // fn main() {
    //     let .. = ();
    //     //
    //     // Tuples
    //     //
    //     let (a, ..) = ();
    //     let (a, ..,) = ();
    //     let Tuple(a, ..) = ();
    //     let Tuple(a, ..,) = ();
    //     let (.., ..) = ();
    //     let Tuple(.., ..) = ();
    //     let (.., a, ..) = ();
    //     let Tuple(.., a, ..) = ();
    //     //
    //     // Slices
    //     //
    //     let [..] = ();
    //     let [head, ..] = ();
    //     let [head, tail @ ..] = ();
    //     let [head, .., cons] = ();
    //     let [head, mid @ .., cons] = ();
    //     let [head, .., .., cons] = ();
    //     let [head, .., mid, tail @ ..] = ();
    //     let [head, .., mid, .., cons] = ();
    // }
    if p.at(T![..]) {
        let m = p.start();
        p.bump(T![..]);
        if p.at_ts(RANGE_PAT_END_FIRST) {
            atom_pat(p, recovery_set);
            return (Some(m.complete(p, RANGE_PAT)), Some(T![..]));
        }
        return (Some(m.complete(p, REST_PAT)), None);
    }

    let Some(lhs) = atom_pat(p, recovery_set) else { return (None, None) };
    for range_op in [T![...], T![..=], T![..]] {
        if p.at(range_op) {
            let m = lhs.precede(p);
            p.bump(range_op);

            // testing if we're at one of the following positions:
            // `0 .. =>`
            //       ^
            // `let 0 .. =`
            //           ^
            // `let 0..: _ =`
            //         ^
            // (1.., _)
            //     ^
            // `Some(0 .. )`
            //            ^
            // `S { t: 0.. }`
            //             ^
            // `[0..]`
            //      ^
            // `0 .. if`
            //       ^
            // `0 .. | _`
            //       ^
            // A `::` starts the path the range ends at, where a `:` ends the pattern.
            if !p.at(T![::])
                && matches!(
                    p.current(),
                    T![=] | T![,] | T![:] | T![')'] | T!['}'] | T![']'] | T![if] | T![|] | EOF
                )
            {
                // test half_open_range_pat
                // fn f() {
                //     let 0 .. = 1u32;
                //     let 0..: _ = 1u32;
                //
                //     match 42 {
                //         0 .. if true => (),
                //         _ => (),
                //     }
                //
                //     let &(0.. | _) = &0_i32;
                // }

                // test range_pat_to_global_path
                // fn f() {
                //     if let 0..=::m::MAX = 1 {}
                // }
            } else {
                atom_pat(p, recovery_set);
            }
            return (Some(m.complete(p, RANGE_PAT)), Some(range_op));
        }
    }
    (Some(lhs), None)
}

/// rustc's `ban_pat_range_if_ambiguous`, after `&` or `box`: a range pattern but one written
/// with `...` needs parentheses. The error is at the end of the range pattern.
fn ban_pat_range_if_ambiguous<S: Sink>(p: &mut Parser<'_, S>, range_op: Option<SyntaxKind>) {
    if matches!(range_op, Some(T![..=] | T![..])) {
        p.error("the range pattern here has ambiguous interpretation");
    }
}

fn builtin_pat<S: Sink>(p: &mut Parser<'_, S>) -> Option<CompletedMarker> {
    let m = p.start();
    p.bump_remap(T![builtin]);
    p.bump(T![#]);
    if p.eat_contextual_kw(T![deref]) {
        // test deref_pat
        // fn foo() { let builtin # deref(_) = 1; }
        p.expect(T!['(']);
        pattern_top_guard(p);
        p.expect(T![')']);
        Some(m.complete(p, DEREF_PAT))
    } else if p.eat_contextual_kw(T![cfg]) {
        // test cfg_pred_pat
        // fn foo() { let builtin # cfg(any(true, x = "y")) = true; }
        p.expect(T!['(']);
        attributes::cfg_predicate(p);
        p.eat(T![,]);
        p.expect(T![')']);
        Some(m.complete(p, CFG_PRED_PAT))
    } else {
        // Even a truncated `builtin #` must own its tokens when parsed as a root pattern.
        p.error("expected `deref` or `cfg`");
        m.complete(p, ERROR);
        None
    }
}

const PAT_RECOVERY_SET: TokenSet = TokenSet::new(&[
    T![let],
    T![if],
    T![while],
    T![loop],
    T![match],
    T![')'],
    T![']'],
    T!['}'],
    T![,],
    T![=],
    T![&],
]);

fn atom_pat<S: Sink>(p: &mut Parser<'_, S>, recovery_set: TokenSet) -> Option<CompletedMarker> {
    if p.at_contextual_kw(T![builtin]) && p.nth_at(1, T![#]) {
        return builtin_pat(p);
    }

    let m = match p.current() {
        T![box] => box_pat(p),
        T![ref] | T![mut] => ident_pat(p, true),
        T![const] => const_block_pat(p),
        IDENT => match p.nth(1) {
            // Checks the token after an IDENT to see if a pattern is a path (Struct { .. }) or macro
            // (T![x]).
            T!['('] | T!['{'] | T![!] => path_or_macro_pat(p),
            T![:] if p.nth_at(1, T![::]) => path_or_macro_pat(p),
            _ => ident_pat(p, true),
        },

        // test type_path_in_pattern
        // fn main() { let <_>::Foo = (); }
        _ if paths::is_path_start(p) => path_or_macro_pat(p),
        STRING if p.at_regex_string() => regex_pat(p),
        _ if is_literal_pat_start(p) => literal_pat(p),

        T![_] => wildcard_pat(p),
        T![&] => ref_pat(p),
        // blaze, under `#![blaze::records]`: `fn f() { let { a, b: x, .. } = r; }`
        //
        // A record pattern: a struct pattern's field list with no path before it. No pattern of
        // Rust's starts with a `{`.
        T!['{'] if p.records_gate() => {
            let m = p.start();
            record_pat_field_list(p);
            m.complete(p, RECORD_PAT)
        }
        // blaze, under `edition = "blaze-2026.11"` / `#![blaze::enum_literals]`:
        // `.Variant`, `.Variant(a, b)`, `.Variant { x, .. }`.
        // Leading `..` and `..=` are handled in `pattern_single_r_here` before `atom_pat`.
        T![.] if p.nth(1) == IDENT && p.enum_literals_gate() => inferred_variant_pat(p),
        T!['('] => tuple_pat(p),
        T!['['] => slice_pat(p),
        T![!] => not_null_pat(p),

        _ => {
            p.err_recover("expected pattern", recovery_set);
            return None;
        }
    };

    Some(m)
}

fn is_literal_pat_start<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at(T![-]) && (p.nth(1) == INT_NUMBER || p.nth(1) == FLOAT_NUMBER)
        || p.at_ts(expressions::LITERAL_FIRST)
}

// test literal_pattern
// fn main() {
//     match () {
//         -1 => (),
//         92 => (),
//         'c' => (),
//         "hello" => (),
//     }
// }
fn literal_pat<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(is_literal_pat_start(p));
    let m = p.start();
    p.eat(T![-]);
    if p.at_f_string() {
        p.error("interpolated string literals (`f\"...\"`) are not valid in pattern position");
    }
    expressions::literal(p);
    m.complete(p, LITERAL_PAT)
}

/// Blaze 2040 raw-by-default regex pattern (`re"..."` / `re#"..."#`), gated on Blaze editions.
fn regex_pat<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at_regex_string());
    let m = p.start();
    if !p.regex_pat_gate() {
        p.error("regex pattern literals (`re\"...\"`) require a Blaze edition");
    }
    p.bump_remap(REGEX_STRING);
    m.complete(p, REGEX_PAT)
}

// test path_part
// fn foo() {
//     let foo::Bar = ();
//     let ::Bar = ();
//     let Bar { .. } = ();
//     let Bar(..) = ();
// }
fn inferred_variant_pat<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at(T![.]) && p.nth(1) == IDENT);
    let m = p.start();
    p.bump(T![.]);
    name_ref(p);
    let kind = match p.current() {
        T!['('] => {
            tuple_pat_fields(p);
            TUPLE_STRUCT_PAT
        }
        T!['{'] => {
            record_pat_field_list(p);
            RECORD_PAT
        }
        _ => PATH_PAT,
    };
    m.complete(p, kind)
}

fn path_or_macro_pat<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(paths::is_path_start(p));
    let m = p.start();
    paths::expr_path(p);
    let kind = match p.current() {
        T!['('] => {
            tuple_pat_fields(p);
            TUPLE_STRUCT_PAT
        }
        T!['{'] => {
            record_pat_field_list(p);
            RECORD_PAT
        }
        // test marco_pat
        // fn main() {
        //     let m!(x) = 0;
        // }
        T![!] => {
            items::macro_call_after_excl(p);
            return m.complete(p, MACRO_CALL).precede(p).complete(p, MACRO_PAT);
        }
        _ => PATH_PAT,
    };
    m.complete(p, kind)
}

// test tuple_pat_fields
// fn foo() {
//     let S() = ();
//     let S(_) = ();
//     let S(_,) = ();
//     let S(_, .. , x) = ();
//     let S(| a) = ();
// }
fn tuple_pat_fields<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(T!['(']));
    p.bump(T!['(']);
    pat_list(p, T![')']);
    p.expect(T![')']);
}

// test record_pat_field
// fn foo() {
//     let S { 0: 1 } = ();
//     let S { x: 1 } = ();
//     let S { #[cfg(any())] x: 1 } = ();
// }
fn record_pat_field<S: Sink>(p: &mut Parser<'_, S>) {
    match p.current() {
        IDENT | INT_NUMBER if p.nth(1) == T![:] => {
            name_ref_or_index(p);
            p.bump(T![:]);
            // test record_field_pat_leading_or
            // fn foo() { let R { a: | 1 | 2 } = 0; }
            pattern_top_guard(p);
        }
        // test_err record_pat_field_eq_recovery
        // fn main() {
        //     let S { field = foo };
        // }
        IDENT | INT_NUMBER if p.nth(1) == T![=] => {
            name_ref_or_index(p);
            p.err_and_bump("expected `:`");
            pattern(p);
        }
        T![box] => {
            // FIXME: not all box patterns should be allowed
            box_pat(p);
        }
        T![ref] | T![mut] | IDENT => {
            ident_pat(p, false);
        }
        T!['}'] => p.error("expected identifier"),
        _ => {
            p.err_and_bump("expected identifier");
        }
    }
}

// test record_pat_field_list
// fn foo() {
//     let S {} = ();
//     let S { f, ref mut g } = ();
//     let S { h: _, ..} = ();
//     let S { h: _, } = ();
//     let S { #[cfg(any())] .. } = ();
// }
fn record_pat_field_list<S: Sink>(p: &mut Parser<'_, S>) {
    assert!(p.at(T!['{']));
    let m = p.start();
    p.bump(T!['{']);
    while !p.at(EOF) && !p.at(T!['}']) {
        let m = p.start();
        attributes::outer_attrs(p);

        match p.current() {
            // A trailing `..` is *not* treated as a REST_PAT.
            T![.] if p.at(T![..]) => {
                p.bump(T![..]);
                m.complete(p, REST_PAT);
            }
            T!['{'] => {
                error_block(p, "expected ident");
                m.abandon(p);
            }
            _ => {
                record_pat_field(p);
                m.complete(p, RECORD_PAT_FIELD);
            }
        }
        if !p.at(T!['}']) {
            p.expect(T![,]);
        }
    }
    p.expect(T!['}']);
    m.complete(p, RECORD_PAT_FIELD_LIST);
}

// test placeholder_pat
// fn main() { let _ = (); }
fn wildcard_pat<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at(T![_]));
    let m = p.start();
    p.bump(T![_]);
    if p.typed_pat_gate() && p.at(T![:]) && !p.at(T![::]) {
        p.with_unions(false, |p| types::ascription(p));
    }
    m.complete(p, WILDCARD_PAT)
}

// test ref_pat
// fn main() {
//     let &a = ();
//     let &mut b = ();
// }

// test ref_pat_pin
// fn main() {
//     let &pin mut a = ();
//     let &pin const b = ();
//     let &pin = ();
// }

// test_err ambiguous_range_pat
// fn main() {
//     let &0..=1 = ();
//     let box ..2 = ();
//     let &mut 0.. = ();
//     let &0 ... 1 = ();
//     let &(0..=1) = ();
// }
/// `&pat`, `&mut pat`, `&pin const pat` and `&pin mut pat` (rustc's `parse_pat_deref`, with
/// `parse_pin_and_mut`), and under `#![blaze::uniq]` `&uniq pat`.
fn ref_pat<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at(T![&]));
    let m = p.start();
    p.bump(T![&]);
    if p.at_contextual_kw(T![pin]) && matches!(p.nth(1), T![mut] | T![const]) {
        p.bump_remap(T![pin]);
        if !p.eat(T![mut]) {
            p.bump(T![const]);
        }
    } else if !p.eat(T![mut]) && uniq::at_ref_pat(p) {
        // `&uniq pat` (`#![blaze::uniq]`): the `mut` of `&mut pat`, spelled `uniq`.
        p.bump_remap(T![mut]);
    }
    let (_, range_op) = pattern_single_r(p, PAT_RECOVERY_SET);
    ban_pat_range_if_ambiguous(p, range_op);
    m.complete(p, REF_PAT)
}

// test not_null_pat
// fn main() {
//     let (!a | !&0) = ();
// }
fn not_null_pat<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at(T![!]));
    let m = p.start();
    p.bump(T![!]);
    pattern_single(p);
    m.complete(p, NOT_NULL)
}

// test tuple_pat
// fn main() {
//     let (a, b, ..) = ();
//     let (a,) = ();
//     let (..) = ();
//     let () = ();
//     let (| a | a, | b) = ((),());
// }
fn tuple_pat<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at(T!['(']));
    let m = p.start();
    p.bump(T!['(']);
    let mut has_comma = false;
    let mut has_pat = false;
    let mut has_rest = false;

    // test_err tuple_pat_leading_comma
    // fn foo() {
    //     let (,);
    // }
    if p.eat(T![,]) {
        p.error("expected pattern");
        has_comma = true;
    }

    while !p.at(EOF) && !p.at(T![')']) {
        has_pat = true;
        if !p.at_ts(PAT_TOP_FIRST) && !at_record_pat(p) {
            p.error("expected a pattern");
            break;
        }
        has_rest |= !p.at(T![..=]) && p.at(T![..]) && !RANGE_PAT_END_FIRST.contains(p.nth(2));
        p.with_typed_pats(true, pattern_top_guard);
        if !p.at(T![')']) {
            has_comma = true;
            p.expect(T![,]);
        }
    }
    p.expect(T![')']);

    m.complete(p, if !has_comma && !has_rest && has_pat { PAREN_PAT } else { TUPLE_PAT })
}

// test slice_pat
// fn main() {
//     let [a, b, ..] = [];
//     let [| a, ..] = [];
// }
fn slice_pat<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at(T!['[']));
    let m = p.start();
    p.bump(T!['[']);
    pat_list(p, T![']']);
    p.expect(T![']']);
    m.complete(p, SLICE_PAT)
}

fn pat_list<S: Sink>(p: &mut Parser<'_, S>, ket: SyntaxKind) {
    while !p.at(EOF) && !p.at(ket) {
        p.with_typed_pats(true, pattern_top_guard);
        if !p.eat(T![,]) {
            if p.at_ts(PAT_TOP_FIRST) || at_record_pat(p) {
                // alloc: error path only, the message names the token found
                p.error(format!("expected {:?}, got {:?}", T![,], p.current()));
            } else {
                break;
            }
        }
    }
}

// test bind_pat
// fn main() {
//     let a = ();
//     let mut b = ();
//     let ref c = ();
//     let ref mut d = ();
//     let e @ _ = ();
//     let ref mut f @ g @ _ = ();
// }
fn ident_pat<S: Sink>(p: &mut Parser<'_, S>, with_at: bool) -> CompletedMarker {
    assert!(matches!(p.current(), T![ref] | T![mut] | IDENT));
    let m = p.start();
    if p.eat(T![ref]) && !p.eat(T![mut]) && uniq::at_ref_binding(p) {
        // `ref uniq x` (`#![blaze::uniq]`): the `mut` of `ref mut x`, spelled `uniq`.
        p.bump_remap(T![mut]);
    } else {
        p.eat(T![mut]);
    }
    name_r(p, PAT_RECOVERY_SET);
    if with_at && p.eat(T![@]) {
        pattern_single(p);
    } else if p.typed_pat_gate() && p.at(T![:]) && !p.at(T![::]) {
        p.with_unions(false, |p| types::ascription(p));
    }
    m.complete(p, IDENT_PAT)
}

// test box_pat
// fn main() {
//     let box i = ();
//     let box Outer { box i, j: box Inner(box &x) } = ();
//     let box ref mut i = ();
// }
fn box_pat<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at(T![box]));
    let m = p.start();
    p.bump(T![box]);
    let (_, range_op) = pattern_single_r(p, PAT_RECOVERY_SET);
    ban_pat_range_if_ambiguous(p, range_op);
    m.complete(p, BOX_PAT)
}

// test const_block_pat
// fn main() {
//     let const { 15 } = ();
//     let const { foo(); bar() } = ();
//
//     match 42 {
//         const { 0 } .. const { 1 } => (),
//         .. const { 0 } => (),
//         const { 2 } .. => (),
//     }
//
//     let (const { () },) = ();
// }
fn const_block_pat<S: Sink>(p: &mut Parser<'_, S>) -> CompletedMarker {
    assert!(p.at(T![const]));
    let m = p.start();
    p.bump(T![const]);
    expressions::block_expr(p);
    m.complete(p, CONST_BLOCK_PAT)
}
