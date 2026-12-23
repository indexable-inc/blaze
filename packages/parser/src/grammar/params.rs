use crate::grammar::attributes::OUTER_ATTR_FIRST;
use crate::parser::TraitParamScan;

use super::{
    Marker, Parser, Sink, TokenSet, attributes, expressions, lifetime, patterns, types, uniq, verify,
};
use crate::SyntaxKind::{
    AMP, AMP2, BANG, COLON, COLON2, COMMA, COMPTIME_KW, DOT, DOT2, DOT3, EOF, EQ, FLOAT_NUMBER, IDENT, INT_NUMBER,
    LIFETIME_IDENT, L_ANGLE, L_CURLY, L_PAREN, MINUS, MUT_KW, NAME, NAME_REF, PARAM, PARAM_LIST,
    PIPE, R_CURLY, R_PAREN, SELF_KW, SELF_PARAM, UNDERSCORE, UNIQ_KW,
};

// test param_list
// fn a() {}
// fn b(x: i32) {}
// fn c(x: i32, ) {}
// fn d(x: i32, y: ()) {}

// test_err empty_param_slot
// fn f(y: i32, ,t: i32) {}
pub(super) fn param_list_fn_def<S: Sink>(p: &mut Parser<'_, S>, is_in_trait: bool) {
    // Before the 2018 edition a method of a trait may leave its parameters unnamed, as
    // rustc's `parse_trait_item` passes `|edition| edition >= Edition::Edition2018` for
    // `req_name`.
    let unnamed = is_in_trait && !p.current_edition().at_least_2018();
    list_(p, if unnamed { Flavor::TraitFn2015 } else { Flavor::FnDef });
}

pub(super) fn param_list_fn_ptr<S: Sink>(p: &mut Parser<'_, S>) {
    list_(p, Flavor::FnPointer);
}

pub(super) fn param_list_closure<S: Sink>(p: &mut Parser<'_, S>) {
    list_(p, Flavor::Closure);
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Flavor {
    FnDef,
    /// A method of a trait before the 2018 edition, whose parameters may be types alone.
    TraitFn2015,
    FnPointer,
    Closure,
}

fn list_<S: Sink>(p: &mut Parser<'_, S>, flavor: Flavor) {
    // blaze: a closure's parameters end at a `|`, so no type in them is an error union
    // (`#![blaze::error_unions]`) unless parenthesized; the others are delimited.
    p.with_unions(flavor != Flavor::Closure, |p| list_in(p, flavor));
}

fn list_in<S: Sink>(p: &mut Parser<'_, S>, flavor: Flavor) {
    use Flavor::{Closure, FnDef, FnPointer, TraitFn2015};

    let (bra, ket) = match flavor {
        Closure => (PIPE, PIPE),
        FnDef | TraitFn2015 | FnPointer => (L_PAREN, R_PAREN),
    };

    let list_marker = p.start();
    p.bump(bra);

    let mut param_marker = None;
    if let FnDef | TraitFn2015 | FnPointer = flavor {
        // test self_param_outer_attr
        // fn f(#[must_use] self) {}

        // test fn_pointer_self_param
        // type A = fn(&self);
        // type B = fn(mut self: u8, u8);
        let m = p.start();
        attributes::outer_attrs(p);
        match opt_self_param(p, m) {
            Ok(()) => {}
            Err(m) => param_marker = Some(m),
        }
    }

    // Missing commas can leave many parameter starts before the same delimiter.
    let mut scan = TraitParamScan::default();
    while !p.at(EOF) && !p.at(ket) {
        // test param_outer_arg
        // fn f(#[attr1] pat: Type) {}
        let m = match param_marker.take() {
            Some(m) => m,
            None => {
                let m = p.start();
                attributes::outer_attrs(p);
                m
            }
        };

        if !at_param_first(p) {
            p.error("expected value parameter");
            m.abandon(p);
            if p.eat(COMMA) {
                continue;
            }
            break;
        }
        param(p, m, flavor, &mut scan);
        if !p.eat(COMMA) {
            if at_param_first(p) {
                p.error("expected `,`");
            } else {
                break;
            }
        }
    }

    if let Some(m) = param_marker {
        m.abandon(p);
    }

    p.expect_token(ket);
    list_marker.complete(p, PARAM_LIST);
}

const PARAM_FIRST: TokenSet = patterns::PATTERN_FIRST.union(types::TYPE_FIRST);

/// Whether a parameter may start here: [`PARAM_FIRST`], an attribute, or under
/// `#![blaze::records]` the `{` of a record pattern (`|{ a, b }| a + b`) or of a record type
/// (`fn({ a: u8 })`).
fn at_param_first<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at_ts(PARAM_FIRST.union(OUTER_ATTR_FIRST)) || patterns::at_record_pat(p)
}

fn param<S: Sink>(p: &mut Parser<'_, S>, m: Marker, flavor: Flavor, scan: &mut TraitParamScan) {
    match flavor {
        // test param_list_vararg
        // extern "C" { fn printf(format: *const i8, ..., _: u8) -> i32; }
        Flavor::FnDef | Flavor::TraitFn2015 | Flavor::FnPointer if p.eat(DOT3) => {}

        // test trait_fn_unnamed_params 2015
        // trait T { fn f(&self, *const u8, Option<&u8>, x: u8, _: &u8, &u8) -> u8; }
        Flavor::TraitFn2015
            if !is_named_param(p)
                && !is_ref_mut_named_param(p)
                && !p.trait2015_param_is_pattern(scan) =>
        {
            types::type_(p)
        }

        // test fn_def_param
        // fn foo(..., (x, y): (i32, i32)) {}
        Flavor::FnDef | Flavor::TraitFn2015 => {
            if at_comptime_param(p) {
                p.bump_remap(COMPTIME_KW);
            }
            opt_prefix_view_param(p);
            let named = patterns::pattern(p) == crate::SyntaxKind::IDENT_PAT;
            if !variadic_param(p) {
                if p.at(COLON) {
                    types::ascription(p);
                    verify::opt_refinement_clause(p);
                    if p.blaze_enabled_at(0) && p.eat(EQ) {
                        if !named {
                            p.error("a default requires a named parameter");
                        }
                        if p.at_ts(expressions::EXPR_FIRST) {
                            // Defaults belong to the signature, including nested block contents.
                            p.in_full(|p| {
                                expressions::expr(p);
                            });
                        } else {
                            p.error("expected expression after `=` in parameter default");
                        }
                    }
                } else {
                    // test_err missing_fn_param_type
                    // fn f(x y: i32, z, t: i32) {}
                    p.error("missing type for function parameter");
                }
            }
        }
        // test fn_pointer_param_ident_path
        // type Foo = fn(Bar::Baz);
        // type Qux = fn(baz: Bar::Baz);

        // test fn_pointer_unnamed_arg
        // type Foo = fn(_: bar);

        // test fn_pointer_param_pat
        // type A = fn(mut a: u8, &b: u8, &&c: u8, r#ref: u8);

        // test_err fn_pointer_param_ref_mut_pat
        // type A = fn(&mut a: u8);
        Flavor::FnPointer => {
            let has_comptime = at_comptime_param(p) && is_name_before_colon(p, 1);
            if has_comptime {
                p.bump_remap(COMPTIME_KW);
            }
            let ref_mut = !is_named_param(p) && is_ref_mut_named_param(p);
            if has_comptime || ref_mut || is_named_param(p) {
                patterns::pattern_single(p);
                if ref_mut {
                    // rustc's `recover_arg_parse` (E0642), which reads the pattern only after
                    // `&mut a` failed as a type.
                    p.error("patterns aren't allowed in function pointer types");
                }
                if !variadic_param(p) {
                    if p.at(COLON) {
                        types::ascription(p);
                        verify::opt_refinement_clause(p);
                    } else {
                        p.error("missing type for function parameter");
                    }
                }
            } else {
                types::type_(p);
            }
        }
        // test closure_params
        // fn main() {
        //    let foo = |bar, baz: Baz, qux: Qux::Quux| ();
        // }
        Flavor::Closure => {
            if at_comptime_param(p) {
                p.bump_remap(COMPTIME_KW);
            }
            patterns::pattern_single(p);
            if p.at(COLON) && !p.at(COLON2) {
                types::ascription(p);
                verify::opt_refinement_clause(p);
            }
        }
    }
    m.complete(p, PARAM);
}

/// rustc's `Parser::is_named_param`, asked of a parameter that may be a type alone: whether it
/// starts `x:`, `&x:`, `&&x:` or `mut x:`, where `x` is any identifier, keywords and `_`
/// included.
fn is_named_param<S: Sink>(p: &Parser<'_, S>) -> bool {
    let offset = if p.at(AMP2) {
        2
    } else if p.at(AMP) || p.at(MUT_KW) {
        1
    } else {
        0
    };
    is_name_before_colon(p, offset)
}

/// Whether a parameter starts `&mut x:`, which rustc's `is_named_param` misses: it parses `&mut x`
/// as a type, fails at the `:` and reads it again as a pattern.
fn is_ref_mut_named_param<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at(AMP) && p.nth_at(1, MUT_KW) && is_name_before_colon(p, 2)
}

fn is_name_before_colon<S: Sink>(p: &Parser<'_, S>, n: usize) -> bool {
    let name = p.nth(n);
    (name.is_any_identifier() || name == UNDERSCORE)
        && p.nth_at(n + 1, COLON)
        && !p.nth_at(n + 1, COLON2)
}

fn variadic_param<S: Sink>(p: &mut Parser<'_, S>) -> bool {
    if p.at(COLON) && p.nth_at(1, DOT3) {
        p.bump(COLON);
        p.bump(DOT3);
        true
    } else {
        false
    }
}

// test self_param
// impl S {
//     fn a(self) {}
//     fn b(&self,) {}
//     fn c(&'a self,) {}
//     fn d(&'a mut self, x: i32) {}
//     fn e(mut self) {}
// }
fn opt_self_param<S: Sink>(p: &mut Parser<'_, S>, m: Marker) -> Result<(), Marker> {
    let is_isolated_self = |p: &mut Parser<'_, S>, n| {
        // test non_isolated_self
        // fn f(self::S: S) {}
        // fn g(&self::S: &S) {}
        // fn h(&mut self::S: &mut S) {}

        // test_err non_isolated_self_err
        // fn f(mut self::S: S) {}
        // fn g(&'l self::S: &S) {}
        // fn h(&'l mut self::S: &mut S) {}
        p.nth_at(n, SELF_KW) && !p.nth_at(n + 1, COLON2)
    };
    let mut self_pos = 0;
    if p.at(MUT_KW) {
        self_pos += 1;
    }
    if is_isolated_self(p, self_pos) {
        p.eat(MUT_KW);
        self_as_name(p);
        // test arb_self_types
        // impl S {
        //     fn a(self: &Self) {}
        //     fn b(mut self: Box<Self>) {}
        // }
        if p.at(COLON) {
            types::ascription(p);
        }
    } else {
        if !p.at(AMP) {
            return Err(m);
        }
        let mut self_pos = 1;
        if p.nth_at(self_pos, LIFETIME_IDENT) {
            self_pos += 1;
        }
        // `&uniq self`, `&'a uniq self` (`#![blaze::uniq]`): `uniq` where `mut` would be.
        let uniq = uniq::nth_at_receiver(p, self_pos);
        if p.nth_at(self_pos, MUT_KW) || uniq {
            self_pos += 1;
        }
        // Prefix partial-struct view borrow on `self`: `&{vel} self`, `&'a mut {pos, vel} self`.
        let mut has_prefix_view = false;
        if let Some(after_view) = p.prefix_view_end(self_pos) {
            self_pos = after_view;
            has_prefix_view = true;
        }
        if !p.is_isolated_self_at(self_pos) {
            return Err(m);
        }

        p.bump(AMP);
        if p.at(LIFETIME_IDENT) {
            lifetime(p);
        }
        if !p.eat(MUT_KW) && uniq {
            p.bump_remap(MUT_KW);
        }
        if has_prefix_view {
            field_view_braces(p);
        }
        self_as_name(p);
        if p.at(DOT) && p.nth_at(1, L_CURLY) {
            if has_prefix_view {
                p.error("a receiver may have only one field view");
            }
            field_view(p);
        }
    }
    m.complete(p, SELF_PARAM);
    if !p.at(R_PAREN) {
        p.expect_token(COMMA);
    }
    Ok(())
}

/// Whether the parser is at a `comptime` parameter qualifier (`comptime T: Type`,
/// `comptime mut n: usize`), never consuming a plain parameter named `comptime: u32`.
fn at_comptime_param<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.at_contextual_kw(COMPTIME_KW)
        && !matches!(p.nth(1), COLON | COLON2 | COMMA | R_PAREN | PIPE | L_ANGLE | BANG | EOF)
}

/// Whether the parser is at a prefix view list `{fields}` immediately followed by a type
/// inside a reference type (`&{vel} Body`, `&'a mut {pos} Body`).
pub(super) fn at_prefix_view_type<S: Sink>(p: &Parser<'_, S>) -> bool {
    p.prefix_view_end(0).map_or(false, |after| types::TYPE_FIRST.contains(p.peek_kind(after)))
}

/// Parses an optional prefix partial-struct view qualifier on a named parameter
/// (`&{vel} other: &Body`, `&'a mut {pos, vel} other: &mut Body`).
fn opt_prefix_view_param<S: Sink>(p: &mut Parser<'_, S>) {
    if !p.at(AMP) {
        return;
    }
    let mut pos = 1;
    if p.nth_at(pos, LIFETIME_IDENT) {
        pos += 1;
    }
    let uniq = uniq::nth_at_receiver(p, pos);
    if p.nth_at(pos, MUT_KW) || uniq {
        pos += 1;
    }
    let Some(after) = p.prefix_view_end(pos) else {
        return;
    };
    if !p.is_name_before_colon_at(after) {
        return;
    }
    p.bump(AMP);
    if p.at(LIFETIME_IDENT) {
        lifetime(p);
    }
    if !p.eat(MUT_KW) && uniq {
        p.bump_remap(MUT_KW);
    }
    field_view_braces(p);
}

/// `#![blaze::views]`'s field view clause on a receiver (`&self.{a, mut b}`, `&self.{.. - b}`)
/// or arbitrary reference type (`&T.{a, mut b}`, `&mut T.{a, b}`, `&T.{.. - b}`, `&T.{}`):
/// the `.`, braces, optional `..`, `-`, `mut`/`uniq`, and `NAME_REF` per field are direct
/// children of the enclosing `SELF_PARAM` or `REF_TYPE`. Parsed in every crate: no Rust program
/// has `.{` after a `self` parameter or reference type, so every Rust program parses unchanged.
pub(super) fn field_view<S: Sink>(p: &mut Parser<'_, S>) {
    p.bump(DOT);
    field_view_braces(p);
}

/// Parses the `{a, mut b}` / `{.. - b}` / `{}` field-view list shared by postfix (`.{...}`)
/// and prefix (`&{pos} self`, `&mut {pos} Body`) view syntax.
pub(super) fn field_view_braces<S: Sink>(p: &mut Parser<'_, S>) {
    const MISSING_EXCLUSION: &str = "expected a field name after `-` in view type";
    p.bump(L_CURLY);
    while !p.at(EOF) && !p.at(R_CURLY) {
        if p.at(DOT2) {
            p.bump(DOT2);
            // Support `&self.{.. - b}` and chained `&self.{.. - a - b}`.
            while p.eat(MINUS) {
                bump_view_field_name(p, MISSING_EXCLUSION);
            }
        } else if p.eat(MINUS) {
            // Support comma-separated exclusions `&self.{.. - a, - b}`.
            bump_view_field_name(p, MISSING_EXCLUSION);
        } else {
            // Support per-field `mut` (or `uniq` under `#![blaze::uniq]`): `&self.{a, mut b}`.
            if !p.eat(MUT_KW)
                && p.at_contextual_kw(UNIQ_KW)
                && p.uniq_gate(0)
                && at_view_component(p, 1)
            {
                p.bump_remap(MUT_KW);
            }
            bump_view_field_name(p, "expected a field name in view type");
        }
        if !p.at(R_CURLY) && !p.expect_token(COMMA) {
            break;
        }
    }
    p.expect_token(R_CURLY);
}

fn at_view_component<S: Sink>(p: &Parser<'_, S>, offset: usize) -> bool {
    matches!(p.nth(offset), IDENT | INT_NUMBER)
        || (p.nth_at(offset, FLOAT_NUMBER) && p.blaze_enabled_at(offset))
}

fn bump_view_field_name<S: Sink>(p: &mut Parser<'_, S>, message: &'static str) {
    if at_view_component(p, 0) {
        let m = p.start();
        // Like offset_of, keep `0.1` in the name for the reader to split.
        // split_float emits FIELD_EXPR nodes, but this whole path is one NAME_REF.
        loop {
            let trailing_dot = p.float_ends_in_dot();
            p.bump_any();
            if !(trailing_dot || (p.blaze_enabled_at(0) && p.eat(DOT))) {
                break;
            }
            if !at_view_component(p, 0) {
                p.error("expected a field name after `.` in view type");
                break;
            }
        }
        m.complete(p, NAME_REF);
    } else if matches!(p.current(), R_CURLY | COMMA | EOF) {
        // Leave separators and the closer to the field list, even after a modifier.
        p.error(message);
    } else {
        p.err_and_bump(message);
    }
}

fn self_as_name<S: Sink>(p: &mut Parser<'_, S>) {
    let m = p.start();
    p.bump(SELF_KW);
    m.complete(p, NAME);
}
