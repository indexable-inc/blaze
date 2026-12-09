use crate::{Rule, Template, TestBits, rules::{Kind, Module, Sink, View}};

pub(crate) const RULE: Module = Module {
    rule: Rule::BlazeEditionDerefImpl,
    template: Template::BlazeEditionDerefImpl,
    name: "blaze-edition-deref-impl",
    lint: "blaze_edition_deref_impl",
    version: 1,
    exempt: TestBits::NONE,
    kinds: &[Kind {
        name: "blaze-edition-deref-impl",
        message: "Blaze editions forbid user implementations of `Deref` and `DerefMut`.",
    }],
};

pub(crate) fn check_at(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize, trait_name: usize) {
    if !view.scope.blaze_edition {
        return;
    }
    if matches!(view.path_ident(trait_name), Some("Deref" | "DerefMut")) {
        sink.report(view.span(i, trait_name), 0);
    }
}
