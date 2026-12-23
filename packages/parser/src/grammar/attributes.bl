use super::{Marker, Parser, Sink, TokenSet, expressions, items, paths};
use crate::SyntaxKind::{
    ATTR, BANG, CFG_ATOM, CFG_ATTR_KW, CFG_ATTR_META, CFG_COMPOSITE, CFG_KW, CFG_META, COMMA,
    DOC_COMMENT, EOF, EQ, EQ2, ERROR, FALSE_KW, FAT_ARROW, IDENT, INNER_DOC_COMMENT, KEY_VALUE_META,
    L_BRACK, L_CURLY, L_PAREN, OUTER_DOC_COMMENT, PATH_META, POUND, R_BRACK, R_PAREN, STRING,
    TOKEN_TREE_META, TRUE_KW, UNSAFE_KW, UNSAFE_META,
};

pub(super) const OUTER_ATTR_FIRST: TokenSet = TokenSet::new(&[POUND, OUTER_DOC_COMMENT]);

pub(super) fn inner_attrs<S: Sink>(p: &mut Parser<'_, S>) {
    while p.at(INNER_DOC_COMMENT) || (p.at(POUND) && p.nth_at(1, BANG)) {
        attr(p, true);
    }
}

pub(super) fn outer_attrs<S: Sink>(p: &mut Parser<'_, S>) {
    while p.at_ts(OUTER_ATTR_FIRST) {
        attr(p, false);
    }
}

fn attr<S: Sink>(p: &mut Parser<'_, S>, inner: bool) {
    if (inner && p.at(INNER_DOC_COMMENT)) || (!inner && p.at(OUTER_DOC_COMMENT)) {
        let m = p.start();
        p.bump_any();
        m.complete(p, DOC_COMMENT);
        return;
    }

    let attr = p.start();

    p.bump(POUND);

    if inner {
        p.bump(BANG);
    }

    if p.expect_token(L_BRACK) {
        meta(p);
        p.unwind_closer(R_BRACK);
    }

    attr.complete(p, ATTR);
}

// test_err meta_recovery
// #![]
// #![p = ]
// #![p::]
// #![p:: =]
// #![unsafe]
// #![unsafe =]

const CFG_PREDICATE_FIRST_SET: TokenSet =
    expressions::LITERAL_FIRST.union(TokenSet::new(&[IDENT]));

fn next_cfg_predicate_arg<S: Sink>(p: &mut Parser<'_, S>) -> bool {
    while !p.at(R_PAREN) && !p.at(EOF) {
        if p.at(COMMA) {
            let m = p.start();
            p.error("expected a cfg predicate");
            p.bump(COMMA);
            m.complete(p, ERROR);
            continue;
        }
        return p.at_ts(CFG_PREDICATE_FIRST_SET);
    }
    false
}

pub(super) fn cfg_predicate<S: Sink>(p: &mut Parser<'_, S>) {
    crate::scratch::with_u32s(|stack| {
        let mut close_first = false;
        'parse: loop {
            let m = p.start();
            if p.eat(TRUE_KW) || p.eat(FALSE_KW) {
                // test cfg_true_false_pred
                // #![cfg(true)]
                // #![cfg(false)]
                m.complete(p, CFG_ATOM);
            } else if p.at_ts(expressions::LITERAL_FIRST) {
                // rustc's `parse_cfg_entry` takes any literal here and refuses all but `version`'s
                // argument after parsing, so the error is the attribute checks', not the parser's.

                // test cfg_literal_pred
                // #![cfg(version("1.42"))]
                // #![cfg(any(1, "a", b'c'))]
                expressions::literal(p);
                m.complete(p, CFG_ATOM);
            } else {
                p.expect_token(IDENT);
                if p.eat(EQ) {
                    if p.at(IDENT) {
                        // This is required for completion, that inserts an identifier, to work in cases like
                        // `#[cfg(key = $0)]`, and also makes sense on itself.

                        // test_err key_ident_cfg_predicate
                        // #![cfg(key = value)]
                        p.err_and_bump("expected a string literal");
                    } else {
                        // test cfg_key_value_pred
                        // #![cfg(key = "value")]
                        p.expect_token(STRING);
                    }
                    m.complete(p, CFG_ATOM);
                } else if p.at(L_PAREN) {
                    // test cfg_composite_pred
                    // #![cfg(any(a, all(b = "c", d)))]
                    p.bump(L_PAREN);
                    stack.push(m.into_raw());
                    if next_cfg_predicate_arg(p) {
                        continue 'parse;
                    }
                    close_first = true;
                } else {
                    m.complete(p, CFG_ATOM);
                }
            }

            while let Some(raw) = stack.pop() {
                if close_first {
                    close_first = false;
                } else {
                    let mut more = true;
                    if !p.eat(COMMA) {
                        if p.at_ts(CFG_PREDICATE_FIRST_SET) {
                            p.error("expected COMMA");
                        } else {
                            more = false;
                        }
                    }
                    if more && next_cfg_predicate_arg(p) {
                        stack.push(raw);
                        continue 'parse;
                    }
                }
                p.unwind_closer(R_PAREN);
                Marker::from_raw(raw).complete(p, CFG_COMPOSITE);
            }
            return;
        }
    });
}

fn cfg_meta<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    // test cfg_meta
    // #![cfg(foo)]
    // #![cfg(foo = "bar",)]
    p.eat_contextual_kw(CFG_KW);
    p.bump(L_PAREN);
    cfg_predicate(p);
    p.eat(COMMA);
    p.unwind_closer(R_PAREN);
    m.complete(p, CFG_META);
}

fn finish_attr_meta<S: Sink>(p: &mut Parser<'_, S>, m: Marker) {
    paths::attr_path(p);

    if p.at(EQ) && !p.at(FAT_ARROW) && !p.at(EQ2) {
        p.bump(EQ);
        if expressions::expr(p).is_none() {
            p.error("expected expression");
        }
        m.complete(p, KEY_VALUE_META);
    } else if matches!(p.current(), L_PAREN | L_BRACK | L_CURLY) {
        items::token_tree(p);
        m.complete(p, TOKEN_TREE_META);
    } else {
        m.complete(p, PATH_META);
    }
}

const META_UNSAFE: u32 = 0;
const META_CFG_ATTR: u32 = 1;

// test metas
// #![simple_ident]
// #![simple::path]
// #![simple_ident_expr = ""]
// #![simple::path::Expr = ""]
// #![simple_ident_tt(a b c)]
// #![simple_ident_tt[a b c]]
// #![simple_ident_tt{a b c}]
// #![simple::path::tt(a b c)]
// #![simple::path::tt[a b c]]
// #![simple::path::tt{a b c}]
// #![unsafe(simple_ident)]
// #![unsafe(simple::path)]
// #![unsafe(simple_ident_expr = "")]
// #![unsafe(simple::path::Expr = "")]
// #![unsafe(simple_ident_tt(a b c))]
// #![unsafe(simple_ident_tt[a b c])]
// #![unsafe(simple_ident_tt{a b c})]
// #![unsafe(simple::path::tt(a b c))]
// #![unsafe(simple::path::tt[a b c])]
// #![unsafe(simple::path::tt{a b c})]
pub(super) fn meta<S: Sink>(p: &mut Parser<'_, S>) {
    // Fast path for non-nested meta items so `KEY_VALUE_META` expressions do not hold a scratch
    // buffer across arbitrary nested attributes.
    if !p.at(UNSAFE_KW) && !(p.nth_at(1, L_PAREN) && p.at_contextual_kw(CFG_ATTR_KW)) {
        let m = p.start();
        if p.nth_at(1, L_PAREN) && p.at_contextual_kw(CFG_KW) {
            cfg_meta(p, m);
        } else {
            finish_attr_meta(p, m);
        }
        return;
    }

    crate::scratch::with_u32s(|stack| {
        let mut close_first = false;
        'parse: loop {
            let m = p.start();
            if p.eat(UNSAFE_KW) {
                p.expect_token(L_PAREN);
                stack.push(m.into_raw());
                stack.push(META_UNSAFE);
                continue 'parse;
            }

            if p.nth_at(1, L_PAREN) {
                if p.at_contextual_kw(CFG_ATTR_KW) {
                    // test cfg_attr
                    // #![cfg_attr(not(foo), unsafe(bar()), cfg_attr(all(true, foo = "bar"), baz = "baz"))]
                    p.eat_contextual_kw(CFG_ATTR_KW);
                    p.bump(L_PAREN);
                    cfg_predicate(p);
                    p.expect_token(COMMA);
                    stack.push(m.into_raw());
                    stack.push(META_CFG_ATTR);
                    if !p.at(R_PAREN) && !p.at(EOF) {
                        continue 'parse;
                    }
                    close_first = true;
                } else if p.at_contextual_kw(CFG_KW) {
                    cfg_meta(p, m);
                } else {
                    finish_attr_meta(p, m);
                }
            } else {
                finish_attr_meta(p, m);
            }

            while let (Some(tag), Some(raw)) = (stack.pop(), stack.pop()) {
                if close_first {
                    close_first = false;
                } else if tag == META_CFG_ATTR
                    && p.eat(COMMA)
                    && !p.at(R_PAREN)
                    && !p.at(EOF)
                {
                    stack.push(raw);
                    stack.push(META_CFG_ATTR);
                    continue 'parse;
                }
                p.unwind_closer(R_PAREN);
                let kind = if tag == META_UNSAFE { UNSAFE_META } else { CFG_ATTR_META };
                Marker::from_raw(raw).complete(p, kind);
            }
            return;
        }
    });
}
