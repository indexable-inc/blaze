use crate::{Rule, Template, TestBits, engine::K, rules::{Kind, Module, Sink, View}};

pub(crate) const RULE: Module = Module {
    rule: Rule::BlazeEditionMacroRules,
    template: Template::BlazeEditionMacroRules,
    name: "blaze-edition-macro-rules",
    lint: "blaze_edition_macro_rules",
    version: 11,
    exempt: TestBits::NONE,
    kinds: &[Kind {
        name: "blaze-edition-macro-rules",
        message: "Blaze editions forbid defining `macro_rules!` macros. Use a typed function, or `#[blaze::reflect]` and `inline for` for field traversal.",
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

#[cfg(test)]
mod tests {
    use crate::Rule;
    use crate::rules::tests::{FILE, found};

    #[test]
    fn reflection_is_not_a_macro_definition_or_an_exemption() {
        let scope = FILE.in_blaze_edition();
        let rule = Rule::BlazeEditionMacroRules;
        assert!(found(rule, "#[blaze::reflect] struct Row { id: u32 }", scope).is_empty());
        assert!(found(rule, "#[metadata(macro_rules! example {})] struct Row;", scope).is_empty());
        assert_eq!(
            found(rule, "#[blaze::reflect] struct Row; macro_rules! visit { () => {} }", scope),
            [("blaze-edition-macro-rules", "macro_rules! visit")]
        );
    }
}
