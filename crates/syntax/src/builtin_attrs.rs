//! The built-in attributes: the one table of their names and input templates, and the lookup
//! of a name in it. An attribute of one of these names (or of any `rustc_` name) is never a
//! macro: name resolution, the item splitter and diagnostics all read this table.
//!
//! The rows were copied from rustc's `compiler/rustc_feature/src/builtin_attrs.rs`, last
//! synchronized with upstream commit c3def263a44e07e09ae6d57abfc8650227fb4972.
//! Only names and input templates are needed here. Keep the rows in upstream order.
//!
//! Cost: [`find`] is one hash of the name, two loads and one compare (`blaze_phf`), no
//! allocation; the table is built when this crate compiles.

pub struct BuiltinAttribute {
    pub name: &'static str,
    pub template: AttributeTemplate,
}

/// A template that the attribute input must match.
/// Only top-level shape (`#[attr]` vs `#[attr(...)]` vs `#[attr = ...]`) is considered now.
#[derive(Clone, Copy)]
pub struct AttributeTemplate {
    pub word: bool,
    pub list: Option<&'static str>,
    pub name_value_str: Option<&'static str>,
}

/// The index in [`INERT_ATTRIBUTES`] of the attribute named `name`.
#[inline]
pub fn find(name: &str) -> Option<usize> {
    BY_NAME.get(name)
}

/// Whether `word`, an attribute's whole path, names an attribute that is never a macro: one
/// word, built in or one of rustc's own (rustc keeps every name that starts with `rustc_` to
/// itself, and gives the standard library new ones faster than a list of them keeps up with).
pub fn is_built_in(word: &str) -> bool {
    find(word).is_some()
        || (word.starts_with("rustc_")
            && word.bytes().all(|byte| byte.is_ascii_alphanumeric() || byte == b'_'))
}

const fn attr(name: &'static str) -> BuiltinAttribute {
    BuiltinAttribute {
        name,
        template: AttributeTemplate { word: false, list: None, name_value_str: None },
    }
}

impl BuiltinAttribute {
    const fn word(mut self) -> Self {
        self.template.word = true;
        self
    }

    const fn list(mut self, description: &'static str) -> Self {
        self.template.list = Some(description);
        self
    }

    const fn name_value_str(mut self, description: &'static str) -> Self {
        self.template.name_value_str = Some(description);
        self
    }
}

/// Attributes that have a special meaning to rustc or rustdoc.
#[rustfmt::skip]
pub const INERT_ATTRIBUTES: &[BuiltinAttribute] = &[
    // ==========================================================================
    // Stable attributes:
    // ==========================================================================

    // Conditional compilation:
    attr("cfg").list("predicate"),
    attr("cfg_attr").list("predicate, attr1, attr2, ..."),

    // Testing:
    attr("ignore").word().name_value_str("reason"),
    attr("should_panic").word().list(r#"expected = "reason""#).name_value_str("reason"),

    // Macros:
    attr("automatically_derived").word(),
    attr("macro_use").word().list("name1, name2, ..."),
    attr("macro_escape").word(), // Deprecated synonym for `macro_use`.
    attr("macro_export").word().list("local_inner_macros"),
    attr("proc_macro").word(),
    attr("proc_macro_derive").list("TraitName, /*opt*/ attributes(name1, name2, ...)"),
    attr("proc_macro_attribute").word(),

    // Lints:
    attr("warn").list(r#"lint1, lint2, ..., /*opt*/ reason = "...""#),
    attr("allow").list(r#"lint1, lint2, ..., /*opt*/ reason = "...""#),
    attr("expect").list(r#"lint1, lint2, ..., /*opt*/ reason = "...""#),
    attr("forbid").list(r#"lint1, lint2, ..., /*opt*/ reason = "...""#),
    attr("deny").list(r#"lint1, lint2, ..., /*opt*/ reason = "...""#),
    attr("must_use").word().name_value_str("reason"),
    attr("must_not_suspend").word().name_value_str("reason"),
    attr("deprecated").word().list(r#"/*opt*/ since = "version", /*opt*/ note = "reason""#).name_value_str("reason"),

    // Crate properties:
    attr("crate_name").name_value_str("name"),
    attr("crate_type").name_value_str("bin|lib|..."),
    // crate_id is deprecated
    attr("crate_id").name_value_str("ignored"),

    // ABI, linking, symbols, and FFI
    attr("link").list(r#"name = "...", /*opt*/ kind = "dylib|static|...", /*opt*/ wasm_import_module = "...", /*opt*/ import_name_type = "decorated|noprefix|undecorated""#),
    attr("link_name").name_value_str("name"),
    attr("no_link").word(),
    attr("repr").list("C"),
    attr("export_name").name_value_str("name"),
    attr("link_section").name_value_str("name"),
    attr("no_mangle").word(),
    attr("used").word().list("compiler|linker"),
    attr("link_ordinal").list("ordinal"),

    // Limits:
    attr("recursion_limit").name_value_str("N"),
    attr("type_length_limit").name_value_str("N"),
    attr("move_size_limit").name_value_str("N"),

    // Entry point:
    attr("start").word(),
    attr("no_start").word(),
    attr("no_main").word(),

    // Modules, prelude, and resolution:
    attr("path").name_value_str("file"),
    attr("no_std").word(),
    attr("no_implicit_prelude").word(),
    attr("non_exhaustive").word(),

    // Runtime
    attr("windows_subsystem").name_value_str("windows|console"),
    attr("panic_handler").word(), // RFC 2070

    // Code generation:
    attr("inline").word().list("always|never"),
    attr("cold").word(),
    attr("no_builtins").word(),
    attr("target_feature").list(r#"enable = "name""#),
    attr("track_caller").word(),
    attr("instruction_set").list("set"),
    attr("sanitize").list(r#"address = "on|off", kernel_address = "on|off", cfi = "on|off", hwaddress = "on|off", kernel_hwaddress = "on|off", kcfi = "on|off", memory = "on|off", memtag = "on|off", safestack = "on|off", shadow_call_stack = "on|off", thread = "on|off", realtime = "nonblocking|blocking|caller""#),
    attr("coverage").word().list("on|off"),

    attr("doc").list("hidden|inline|...").name_value_str("string"),

    // Debugging
    attr("debugger_visualizer").list(r#"natvis_file = "...", gdb_script_file = "...""#),

    // ==========================================================================
    // Unstable attributes:
    // ==========================================================================

    // Linking:
    attr("naked").word(),

    // Testing:
    attr("test_runner").list("path"),

    attr("reexport_test_harness_main").name_value_str("name"),

    // RFC #1268
    attr("marker").word(),
    attr("thread_local").word(),
    attr("no_core").word(),
    // RFC 2412
    attr("optimize").list("size|speed|none"),

    attr("ffi_pure").word(),
    attr("ffi_const").word(),
    attr("register_tool").list("tool1, tool2, ..."),

    attr("cmse_nonsecure_entry").word(),
    // RFC 2632
    attr("const_trait").word(),
    // lang-team MCP 147
    attr("deprecated_safe").list(r#"since = "version", note = "...""#),

    // `#[collapse_debuginfo]`
    attr("collapse_debuginfo").word(),

    // RFC 2397
    attr("do_not_recommend").word(),

    // `#[cfi_encoding = ""]`
    attr("cfi_encoding").name_value_str("encoding"),

    // ==========================================================================
    // Internal attributes: Stability, deprecation, and unsafe:
    // ==========================================================================

    attr("feature").list("name1, name2, ..."),
    // DuplicatesOk since it has its own validation
    attr("stable").list(r#"feature = "name", since = "version""#),
    attr("unstable").list(r#"feature = "name", reason = "...", issue = "N""#),
    attr("unstable_feature_bound").word().list("feat1, feat2, ..."),
    attr("rustc_const_unstable").list(r#"feature = "name""#),
    attr("rustc_const_stable").list(r#"feature = "name""#),
    attr("rustc_default_body_unstable").list(r#"feature = "name", reason = "...", issue = "N""#),
    attr("allow_internal_unstable").word().list("feat1, feat2, ..."),
    attr("rustc_allow_const_fn_unstable").word().list("feat1, feat2, ..."),
    attr("allow_internal_unsafe").word(),
    attr("rustc_allowed_through_unstable_modules").word(),

    // ==========================================================================
    // Internal attributes: Type system related:
    // ==========================================================================

    attr("fundamental").word(),
    attr("may_dangle").word(),

    // ==========================================================================
    // Internal attributes: Runtime related:
    // ==========================================================================

    attr("rustc_allocator").word(),
    attr("rustc_nounwind").word(),
    attr("rustc_reallocator").word(),
    attr("rustc_deallocator").word(),
    attr("rustc_allocator_zeroed").word(),
    attr("default_lib_allocator").word(),
    attr("needs_allocator").word(),
    attr("panic_runtime").word(),
    attr("needs_panic_runtime").word(),
    attr("compiler_builtins").word(),
    attr("profiler_runtime").word(),

    // ==========================================================================
    // Internal attributes, Linkage:
    // ==========================================================================

    attr("linkage").name_value_str("external|internal|..."),
    attr("rustc_std_internal_symbol").word(),

    // ==========================================================================
    // Internal attributes, Macro related:
    // ==========================================================================

    attr("rustc_builtin_macro").word().list("name, /*opt*/ attributes(name1, name2, ...)"),
    attr("rustc_proc_macro_decls").word(),
    attr("rustc_macro_transparency").name_value_str("transparent|semiopaque|opaque"),

    // ==========================================================================
    // Internal attributes, Diagnostics related:
    // ==========================================================================

    attr("rustc_on_unimplemented").list(r#"/*opt*/ message = "...", /*opt*/ label = "...", /*opt*/ note = "...""#).name_value_str("message"),
    attr("rustc_confusables").list(r#""name1", "name2", ..."#),
    // Enumerates "identity-like" conversion methods to suggest on type mismatch.
    attr("rustc_conversion_suggestion").word(),
    // Prevents field reads in the marked trait or method to be considered
    // during dead code analysis.
    attr("rustc_trivial_field_reads").word(),
    // Used by the `rustc::potential_query_instability` lint to warn methods which
    // might not be stable during incremental compilation.
    attr("rustc_lint_query_instability").word(),
    // Used by the `rustc::untracked_query_information` lint to warn methods which
    // might break incremental compilation.
    attr("rustc_lint_untracked_query_information").word(),
    // Used by the `rustc::bad_opt_access` lint to identify `DebuggingOptions` and `CodegenOptions`
    // types (as well as any others in future).
    attr("rustc_lint_opt_ty").word(),
    // Used by the `rustc::bad_opt_access` lint on fields
    // types (as well as any others in future).
    attr("rustc_lint_opt_deny_field_access").list("message"),

    // ==========================================================================
    // Internal attributes, Const related:
    // ==========================================================================

    attr("rustc_promotable").word(),
    attr("rustc_legacy_const_generics").list("N"),
    // Do not const-check this function's body. It will always get replaced during CTFE via `hook_special_const_fn`.
    attr("rustc_do_not_const_check").word(),
    // Ensure the argument to this function is &&str during const-check.
    attr("rustc_const_panic_str").word(),

    // ==========================================================================
    // Internal attributes, Layout related:
    // ==========================================================================

    attr("rustc_layout_scalar_valid_range_start").list("value"),
    attr("rustc_layout_scalar_valid_range_end").list("value"),
    attr("rustc_nonnull_optimization_guaranteed").word(),

    // ==========================================================================
    // Internal attributes, Misc:
    // ==========================================================================
    attr("lang").name_value_str("name"),
    attr("rustc_pass_by_value").word(),
    attr("rustc_never_returns_null_ptr").word(),
    attr("rustc_coherence_is_core").word(),
    attr("rustc_coinductive").word(),
    attr("rustc_allow_incoherent_impl").word(),
    attr("rustc_deny_explicit_impl").list("implement_via_object = (true|false)"),
    attr("rustc_has_incoherent_inherent_impls").word(),
    attr("rustc_box").word(),

    attr("rustc_diagnostic_item").name_value_str("name"),
    attr("prelude_import").word(),
    attr("rustc_paren_sugar").word(),
    attr("rustc_inherit_overflow_checks").word(),
    attr("rustc_reservation_impl").name_value_str("reservation message"),
    attr("rustc_test_marker").name_value_str("name"),
    attr("rustc_unsafe_specialization_marker").word(),
    attr("rustc_specialization_trait").word(),
    attr("rustc_main").word(),
    attr("rustc_skip_array_during_method_dispatch").word(),
    attr("rustc_must_implement_one_of").list("function1, function2, ..."),
    attr("rustc_doc_primitive").name_value_str("primitive name"),
    attr("rustc_safe_intrinsic").word(),
    attr("rustc_intrinsic").word(),
    attr("rustc_no_mir_inline").word(),
    attr("rustc_intrinsic_must_be_overridden").word(),

    attr("rustc_deprecated_safe_2024").word(),

    // ==========================================================================
    // Internal attributes, Testing:
    // ==========================================================================

    attr("rustc_effective_visibility").word(),
    attr("rustc_outlives").word(),
    attr("rustc_capture_analysis").word(),
    attr("rustc_insignificant_dtor").word(),
    attr("rustc_strict_coherence").word(),
    attr("rustc_variance").word(),
    attr("rustc_variance_of_opaques").word(),
    attr("rustc_hidden_type_of_opaques").word(),
    attr("rustc_layout").list("field1, field2, ..."),
    attr("rustc_abi").list("field1, field2, ..."),
    attr("rustc_regions").word(),
    attr("rustc_dump_user_args").word(),
    attr("rustc_evaluate_where_clauses").word(),
    attr("rustc_if_this_changed").word().list("DepNode"),
    attr("rustc_then_this_would_need").list("DepNode"),
    attr("rustc_clean").list(r#"cfg = "...", /*opt*/ label = "...", /*opt*/ except = "...""#),
    attr("rustc_partition_reused").list(r#"cfg = "...", module = "...""#),
    attr("rustc_partition_codegened").list(r#"cfg = "...", module = "...""#),
    attr("rustc_expected_cgu_reuse").list(r#"cfg = "...", module = "...", kind = "...""#),
    attr("rustc_symbol_name").word(),
    attr("rustc_def_path").word(),
    attr("rustc_mir").list("arg1, arg2, ..."),
    attr("custom_mir").list(r#"dialect = "...", phase = "...""#),
    attr("rustc_dump_program_clauses").word(),
    attr("rustc_dump_env_program_clauses").word(),
    attr("rustc_object_lifetime_default").word(),
    attr("rustc_dyn_incompatible_trait").word(),
    attr("rustc_dump_vtable").word(),
    attr("rustc_dummy").word(),
    attr("omit_gdb_pretty_printer_section").word(),
];

/// Each attribute's name, at its index in [`INERT_ATTRIBUTES`]: the keys of [`BY_NAME`].
const NAMES: [&str; INERT_ATTRIBUTES.len()] = {
    let mut names = [""; INERT_ATTRIBUTES.len()];
    let mut at = 0;
    while at < names.len() {
        names[at] = INERT_ATTRIBUTES[at].name;
        at += 1;
    }
    names
};

blaze_phf::phf_table! {
    /// The index in [`INERT_ATTRIBUTES`] of each name: a perfect hash built when this crate
    /// compiles. A name written twice in the table fails the build.
    static BY_NAME = &NAMES;
}

#[cfg(test)]
mod tests {
    use super::{INERT_ATTRIBUTES, find, is_built_in};

    /// Invariant: the lookup finds each name of the table at its row, and nothing else.
    #[test]
    fn every_name_is_found_at_its_row() {
        for (at, attr) in INERT_ATTRIBUTES.iter().enumerate() {
            let name = attr.name;
            assert_eq!(find(name), Some(at), "{name}");
            assert!(is_built_in(name), "{name}");
            for near in [
                format!("{name}_"),
                format!("r#{name}"),
                name.to_uppercase(),
                name[..name.len() - 1].to_owned(),
                name[1..].to_owned(),
            ] {
                let by_text = INERT_ATTRIBUTES.iter().position(|it| it.name == near);
                assert_eq!(find(&near), by_text, "{near}");
            }
        }
        for other in ["", "derive", "macro_rules", "not_an_attribute", "test", "rustfmt"] {
            assert_eq!(find(other), None, "{other}");
            assert!(!is_built_in(other), "{other}");
        }
    }

    /// rustc's own names are built in whether or not the table has them; a path is not.
    #[test]
    fn a_rustc_name_is_built_in() {
        assert!(is_built_in("rustc_"));
        assert!(is_built_in("rustc_some_attribute_added_after_the_table"));
        assert!(!is_built_in("rustc_a::b"));
        assert!(!is_built_in("rustc"));
        assert!(is_built_in("cfg_attr") && is_built_in("cfg") && is_built_in("doc"));
    }

    /// As rustc's `builtin_attrs.rs` and `SanitizeParser` at the pinned nightly: `sanitize` is
    /// a list attribute, and `no_sanitize`, removed in 1.91, is not an attribute.
    #[test]
    fn sanitize_replaced_no_sanitize() {
        let Some(sanitize) = find("sanitize").and_then(|at| INERT_ATTRIBUTES.get(at)) else {
            panic!("missing builtin attribute `sanitize`");
        };
        assert_eq!(sanitize.name, "sanitize");
        assert!(!sanitize.template.word && sanitize.template.name_value_str.is_none());
        assert!(sanitize.template.list.is_some_and(|it| it.contains(r#"address = "on|off""#)));
        assert_eq!(find("no_sanitize"), None);
    }
}
