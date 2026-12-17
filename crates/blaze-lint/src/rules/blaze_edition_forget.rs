use crate::{Rule, Template, TestBits, rules::{Kind, Module, Sink, View}};

pub(crate) const RULE: Module = Module {
    rule: Rule::BlazeEditionForget,
    template: Template::BlazeEditionForget,
    name: "blaze-edition-forget",
    lint: "blaze_edition_forget",
    version: 11,
    exempt: TestBits::NONE,
    kinds: &[Kind {
        name: "blaze-edition-forget",
        message: "Blaze editions forbid `mem::forget` because it bypasses explicit consumption.",
    }],
};

pub(crate) fn check_at(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize, in_use: bool) {
    if !view.scope.blaze_edition {
        return;
    }
    if !view.colons(i + 1) {
        return;
    }
    let qualified = view.has_path_prefix(i);
    if !in_use && qualified
        && (!matches!(view.path_ident(i - 3), Some("std" | "core")) || view.has_path_prefix(i - 3))
    {
        return;
    }
    let next = i + 3;
    if view.path_ident(next) == Some("forget") {
        let start = if !in_use && qualified { i - 3 } else { i };
        sink.report(view.span(start, next), 0);
    } else if in_use && view.punct(next, b'{') {
        if let Some(end) = view.closing(next) {
            check_group(view, sink, next, end);
        }
    }
}

/// Finds leaves of the `mem` import tree, including redundant grouping braces. Qualified
/// siblings can import their own `forget`; skip those subtrees here.
fn check_group(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, open: usize, end: usize) {
    let mut at = open + 1;
    while at < end {
        let entry = view.punct(at - 1, b'{') || view.punct(at - 1, b',');
        if entry && view.path_ident(at) == Some("forget") && !view.colons(at + 1) {
            sink.report(view.span(at, at), 0);
        }
        if !entry && view.punct(at, b'{') {
            if let Some(close) = view.closing(at) {
                at = close;
            }
        }
        at += 1;
    }
}
