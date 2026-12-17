use crate::{Rule, Template, TestBits, rules::{Kind, Module, Sink, View}};

pub(crate) const RULE: Module = Module {
    rule: Rule::BlazeEditionDerefImpl,
    template: Template::BlazeEditionDerefImpl,
    name: "blaze-edition-deref-impl",
    lint: "blaze_edition_deref_impl",
    version: 11,
    exempt: TestBits::NONE,
    kinds: &[Kind {
        name: "blaze-edition-deref-impl",
        message: "Blaze editions forbid user implementations of `Deref` and `DerefMut`. Expose the inner value through an explicit borrowing accessor.",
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

#[cfg(test)]
mod tests {
    use crate::Rule;
    use crate::rules::tests::{FILE, found};

    #[test]
    fn only_the_implemented_trait_is_checked() {
        let scope = FILE.in_blaze_edition();
        let rule = Rule::BlazeEditionDerefImpl;
        let drop = "impl<'a, T: Deref> DropWith<Alloc<'a>> for Wrapper<T> {}";
        assert!(found(rule, drop, scope).is_empty());
        let deref = "impl<'a, T: DropWith<Alloc<'a>>> core::ops::Deref for Wrapper<T> {}";
        assert_eq!(
            found(rule, deref, scope),
            [("blaze-edition-deref-impl", "impl<'a, T: DropWith<Alloc<'a>>> core::ops::Deref")]
        );
    }
}
