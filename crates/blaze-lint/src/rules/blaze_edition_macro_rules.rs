use crate::{Rule, Template, TestBits, engine::K, rules::{Kind, Module, Sink, View}};

pub(crate) const RULE: Module = Module {
    rule: Rule::BlazeEditionMacroRules,
    template: Template::BlazeEditionMacroRules,
    name: "blaze-edition-macro-rules",
    lint: "blaze_edition_macro_rules",
    version: 1,
    exempt: TestBits::NONE,
    kinds: &[Kind {
        name: "blaze-edition-macro-rules",
        message: "Blaze editions forbid defining `macro_rules!` macros.",
    }],
};

pub(crate) fn check_at(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) {
    if !view.scope.blaze_edition {
        return;
    }
    if view.is_ident(i, "macro_rules") && view.punct(i + 1, b'!')
        && view.path_ident(i + 2).is_some()
        && matches!(view.kind(i + 3), Some(K::P(b'{' | b'(' | b'[')))
    {
        sink.report(view.span(i, i + 2), 0);
    }
}
