use crate::{Rule, Template, TestBits, rules::{Kind, Module, Sink, View}};

pub(crate) const RULE: Module = Module {
    rule: Rule::BlazeEditionProcMacro,
    template: Template::BlazeEditionProcMacro,
    name: "blaze-edition-proc-macro",
    lint: "blaze_edition_proc_macro",
    version: 11,
    exempt: TestBits::NONE,
    kinds: &[Kind {
        name: "blaze-edition-proc-macro",
        message: "Blaze editions forbid defining or using procedural macros through the `proc_macro` crate.",
    }],
};

pub(crate) fn check_at(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) {
    if !view.scope.blaze_edition {
        return;
    }
    if view.punct(i, b'#') {
        let open = if view.punct(i + 1, b'!') { i + 2 } else { i + 1 };
        if view.punct(open, b'[') {
            if let Some(close) = view.closing(open) {
                check_attr(view, sink, open + 1, close, i);
            }
        }
    } else if i >= 2 && view.is_ident(i - 2, "extern") && view.is_ident(i - 1, "crate") {
        sink.report(view.span(i - 2, i), 0);
    } else if view.colons(i + 1) && !view.has_path_prefix(i) {
        sink.report(view.span(i, i), 0);
    } else if i > 0 && view.is_ident(i - 1, "use") {
        sink.report(view.span(i, i), 0);
    }
}

/// Finds direct attribute heads and attributes introduced by `cfg_attr`.
fn check_attr(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, mut at: usize, end: usize, hash: usize) {
    let mut head = true;
    while at < end {
        if head {
            match view.path_ident(at) {
                Some("proc_macro" | "proc_macro_derive" | "proc_macro_attribute") if !view.colons(at + 1) => {
                    sink.report(view.span(hash, end), 0);
                    return;
                }
                Some("cfg_attr") if view.punct(at + 1, b'(') => {
                    // Skip the condition. Its identifiers and nested terms are not attributes.
                    at += 2;
                    while at < end && !view.punct(at, b',') && !view.punct(at, b')') {
                        at = view.closing(at).unwrap_or(at) + 1;
                    }
                    head = view.punct(at, b',');
                    at += 1;
                    continue;
                }
                Some(_) | None => {}
            }
        }
        head = view.punct(at, b',');
        at = view.closing(at).unwrap_or(at) + 1;
    }
}

/// Keep function-like definitions distinct from the derive lint in the
/// legacy pass. The Blaze policy below owns all three forms when active.
pub(crate) const FN_LIKE: Module = Module {
    rule: Rule::ProcMacroFnLike,
    template: Template::ProcMacroFnLike,
    name: "proc-macro-fn-like",
    lint: "proc_macro_fn_like",
    version: 11,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "proc-macro-fn-like",
        message: "Use a comptime function for function-like procedural macros.",
    }],
};

pub(crate) const NO_MACROS: Module = Module {
    rule: Rule::NoMacrosInBlazeEdition,
    template: Template::NoMacrosInBlazeEdition,
    name: "no-macros-in-blaze-edition",
    lint: "no_macros_in_blaze_edition",
    version: 12,
    exempt: TestBits::NONE,
    kinds: &[Kind {
        name: "no-macros-in-blaze-edition",
        message: "Blaze editions deny macro definitions. Use `#[blaze::reflect]`, `inline for` and `comptime` instead.",
    }],
};

#[cfg(test)]
mod tests {
    use crate::Rule;
    use crate::rules::tests::{FILE, found};

    #[test]
    fn definitions_in_comptime_and_reflection_attributes() {
        let rule = Rule::NoMacrosInBlazeEdition;
        let scope = FILE.in_blaze_edition();
        let text = "comptime fn f() -> type { macro_rules! m { () => {} } T }
            fn g() { comptime { macro build(x) { macro_rules! nested {} } } }";
        assert_eq!(found(rule, text, scope).len(), 2);
        let attrs = "#[derive(Clone)] #[blaze::reflect] #[blaze::linear] #[blaze::soa] struct S;
            #[blaze::pure] comptime fn ty() -> type { T }";
        assert!(found(rule, attrs, scope).is_empty());
        let local = r#"#[proc_macro_attribute] #[expect(blaze::no_macros_in_blaze_edition, reason = "migration")]
            pub fn a() {} #[blaze::reflect] #[proc_macro_derive(B)] pub fn b() {}"#;
        assert_eq!(found(rule, local, scope).len(), 1);
        let sibling = r#"#[expect(blaze::no_macros_in_blaze_edition, reason = "migration")]
            macro build(x) { x } macro other(x) { x }"#;
        assert_eq!(found(rule, sibling, scope), [(rule.name(), "macro other")]);
    }
}
