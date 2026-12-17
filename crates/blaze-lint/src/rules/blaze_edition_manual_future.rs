use crate::{
    Rule, Template, TestBits,
    rules::{Kind, Module, Sink, View, path_end, scope_track::matching_angle_close},
};

pub(crate) const RULE: Module = Module {
    rule: Rule::BlazeEditionManualFuture,
    template: Template::BlazeEditionManualFuture,
    name: "blaze-edition-manual-future",
    lint: "blaze_edition_manual_future",
    version: 11,
    exempt: TestBits::NONE,
    kinds: &[Kind {
        name: "blaze-edition-manual-future",
        message: "Blaze editions forbid manual future, pinning and polling machinery.",
    }],
};

pub(crate) fn check_impl(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize, trait_name: usize) {
    if !view.scope.blaze_edition {
        return;
    }
    if matches!(view.path_ident(trait_name), Some("Future" | "IntoFuture" | "Unpin")) {
        sink.report(view.span(i, trait_name), 0);
    }
}

pub(crate) fn check_at(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) {
    if !view.scope.blaze_edition {
        return;
    }
    if view.path_ident(i) == Some("Pin") {
        if !view.colons(i + 1) {
            return;
        }
        let Some((name, _)) = path_end(view, i) else { return };
        if view.path_ident(name) == Some("new_unchecked") {
            sink.report(view.span(i, name), 0);
        }
    } else if view.is_ident(i, "fn") && view.path_ident(i + 1) == Some("poll") {
        let mut at = i + 2;
        if view.punct(at, b'<') {
            let Some(close) = matching_angle_close(view, at) else { return };
            at = close + 1;
        }
        if !view.punct(at, b'(') {
            return;
        }
        at += 1;
        if view.is_ident(at, "mut") {
            at += 1;
        }
        if !view.is_ident(at, "self") || !view.punct(at + 1, b':') {
            return;
        }
        let Some((name, end)) = path_end(view, at + 2) else { return };
        if view.path_ident(name) == Some("Pin") && view.punct(name + 1, b'<') {
            sink.report(view.span(i, end - 1), 0);
        }
    }
}
