use crate::{Rule, Template, TestBits, rules::{Kind, Module, Sink, View}};

pub(crate) const RULE: Module = Module {
    rule: Rule::BlazeEditionAsCast,
    template: Template::BlazeEditionAsCast,
    name: "blaze-edition-as-cast",
    lint: "blaze_edition_as_cast",
    version: 13,
    exempt: TestBits::NONE,
    kinds: &[
        Kind {
            name: "blaze-edition-as-cast",
            message: "Blaze editions forbid silent numeric `as` casts; use `T::from`, `T::try_from`, or explicit bit/truncation conversions.",
        },
        Kind {
            name: "blaze-edition-as-cast",
            message: "Blaze editions forbid raw-pointer `as` casts; use `.cast()` or explicit pointer provenance methods.",
        },
    ],
};

const NUMERIC_TARGETS: &[&str] = &[
    "u8", "u16", "u32", "u64", "u128", "usize",
    "i8", "i16", "i32", "i64", "i128", "isize",
    "f32", "f64", "char",
];

pub(crate) fn check_at(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize, in_use: bool) {
    if !view.scope.blaze_edition || in_use {
        return;
    }
    let Some(tok) = view.tok(i) else { return };
    if tok.after_dot() || tok.after_colons() {
        return;
    }
    if i >= 3 && view.is_ident(i - 3, "extern") && view.is_ident(i - 2, "crate") {
        return;
    }
    // Unwrap any outer parenthesized cast target: `x as (u32)`, `p as (*const u8)`.
    let mut at = i + 1;
    let mut span_end = None;
    // Each parenthesis is visited once and has an indexed closing token.
    while view.punct(at, b'(') {
        let Some(close) = view.closing(at) else { return };
        if span_end.is_none() {
            span_end = Some(close);
        }
        at += 1;
    }

    // Raw-pointer cast: `expr as *const T` / `expr as *mut T`.
    if view.punct(at, b'*') && matches!(view.ident(at + 1), Some("const" | "mut")) {
        sink.report(view.span(i, span_end.unwrap_or(at + 1)), 1);
        return;
    }

    // Qualified primitive cast: `expr as [::](core|std)::primitive::u32`.
    let qual_start = if view.colons(at) { at + 2 } else { at };
    if matches!(view.path_ident(qual_start), Some("core" | "std"))
        && view.colons(qual_start + 1)
        && view.path_ident(qual_start + 3) == Some("primitive")
        && view.colons(qual_start + 4)
        && view.path_ident(qual_start + 6).is_some_and(|target| NUMERIC_TARGETS.contains(&target))
        && !view.colons(qual_start + 7)
    {
        sink.report(view.span(i, span_end.unwrap_or(qual_start + 6)), 0);
        return;
    }

    // Bare numeric / char primitive cast: `expr as u32`, `expr as f64`, `expr as char`, etc.
    if view.path_ident(at).is_some_and(|target| NUMERIC_TARGETS.contains(&target)) && !view.colons(at + 1) {
        sink.report(view.span(i, span_end.unwrap_or(at)), 0);
    }
}

#[cfg(test)]
#[test]
fn casts_skip_quoted_tokens_but_check_evaluated_arguments() {
    use super::tests::{FILE, found};

    let src = "fn f() { stringify!(x as u32); dbg!(x as u8); }";
    assert_eq!(
        found(Rule::BlazeEditionAsCast, src, FILE.in_blaze_edition()),
        [("blaze-edition-as-cast", "as u8")],
    );
    let src = "fn f() { x |> normalize() as (((((((((((((((((u32))))))))))))))))) }";
    assert_eq!(
        found(Rule::BlazeEditionAsCast, src, FILE.in_blaze_edition()),
        [("blaze-edition-as-cast", "as (((((((((((((((((u32)))))))))))))))))")],
    );
    assert!(found(Rule::BlazeEditionAsCast, "use m::N as u32;", FILE.in_blaze_edition()).is_empty());
    let raw = "fn f() { x as r#u32; y as ::r#core::r#primitive::r#i64; }";
    assert_eq!(found(Rule::BlazeEditionAsCast, raw, FILE.in_blaze_edition()).len(), 2);
}
