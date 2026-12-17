use alloc::{
    borrow::ToOwned,
    collections::BTreeSet,
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};

use edition::Edition;

use super::{
    ALL, BLAZE_TOOL, Checked, Group, KNOWN_TOOLS, Level, Lint, LintId, LintOptions, LintSet, Named,
    OptionsError, PREDEFINED_TOOLS, Reason, Store, all, blaze_lints, clippy_lints, declared, group,
    groups, index, internal_group, internal_lints, lint, lints, named, names, ready, removed, renamed,
    renamed_to, renaming, unregistered,
};

#[test]
fn lint_ids_are_dense_and_round_trip() {
    let all = lints()
        .iter()
        .chain(blaze_lints())
        .chain(clippy_lints())
        .chain(internal_lints())
        .chain(unregistered());
    let mut count = 0;
    let mut registered = LintSet::EMPTY;
    for (at, lint) in all.enumerate() {
        let id = LintId::of(lint);
        assert_eq!(index::LINTS_BY_NAME.get(lint.name), Some(at), "{}", lint.name);
        assert!(registered.insert(id), "{}", lint.name);
        assert_eq!(usize::from(id.0), at, "{}", lint.name);
        assert_eq!(id.index(), at, "{}", lint.name);
        assert_eq!(LintId::from_bit(at), Some(id), "{}", lint.name);
        assert_eq!(lint.id(), id, "{}", lint.name);
        assert!(core::ptr::eq(id.lint(), lint), "{}", lint.name);
        assert!(core::ptr::eq(id.alone()[0], lint), "{}", lint.name);
        assert_eq!(id.alone().len(), 1);
        // A copy of a lint keeps its id.
        let copy = *lint;
        assert_eq!(LintId::of(&copy), id, "{}", lint.name);
        count += 1;
    }
    assert_eq!(count, index::LINT_COUNT);
    assert!(registered.iter().eq(ALL.iter().map(Lint::id)));
    // The tables are the declared ones, in their order: only the ids were added.
    let declared =
        [lints::BUILTIN, lints::BLAZE, lints::CLIPPY, lints::INTERNAL, lints::UNREGISTERED].concat();
    for (lint, declared) in ALL.iter().zip(&declared) {
        assert_eq!(Lint { id: LintId::UNNUMBERED, ..*lint }, *declared, "{}", lint.name);
    }
}

#[test]
fn named_ids_are_the_lints_of_their_names() {
    let named = [
        (LintId::WARNINGS, "warnings"),
        (LintId::UNFULFILLED_LINT_EXPECTATIONS, "unfulfilled_lint_expectations"),
        (LintId::RENAMED_AND_REMOVED_LINTS, "renamed_and_removed_lints"),
        (LintId::UNKNOWN_LINTS, "unknown_lints"),
        (LintId::UNUSED_ATTRIBUTES, "unused_attributes"),
        (LintId::FORBIDDEN_LINT_GROUPS, "forbidden_lint_groups"),
        (LintId::DEAD_CODE, "dead_code"),
        (LintId::SINGLE_USE_LIFETIMES, "single_use_lifetimes"),
        (LintId::MISSING_DOCS, "missing_docs"),
    ];
    for (id, name) in named {
        let Some(found) = lints().iter().find(|it| it.name == name) else { panic!("a builtin lint") };
        assert!(core::ptr::eq(id.lint(), found), "{name}");
        assert_eq!(id.lint().name, name);
    }
}

#[test]
fn blaze_is_a_tool_with_its_lints_and_group() {
    let store = Store::default();
    let Some(lint) = lint("blaze::const_impure") else { panic!("blaze's lint") };
    assert_eq!(lint.default_level, Level::Warn);
    // Pin the registered tool lint count independently of the generated index.
    assert_eq!(blaze_lints().len(), 368);
    assert_eq!(index::LINT_COUNT, 1481);
    assert_eq!(core::mem::size_of::<LintSet>(), 24 * 8);
    assert_eq!(blaze_phf::slots(index::LINT_COUNT), 4096);
    assert_eq!(blaze_phf::buckets(index::LINT_COUNT), 371);
    assert_eq!(groups().len(), 32);
    assert_eq!(crate::lint("blaze::redundant_auto_derive").map(|it| it.default_level), Some(Level::Warn));
    assert_eq!(crate::lint("blaze::duplicate_container").map(|it| it.default_level), Some(Level::Allow));
    assert_eq!(crate::lint("blaze::chained_str_match").map(|it| it.default_level), Some(Level::Warn));
    assert_eq!(crate::lint("blaze::unused_dependency").map(|it| it.default_level), Some(Level::Deny));
    assert!(!lint.is_externally_loaded);
    // The compiler's own and the release build's; blaze-lints loads every other.
    let built: Vec<&str> =
        blaze_lints().iter().filter(|it| !it.is_externally_loaded).map(|it| it.name).collect();
    assert_eq!(
        built,
        ["blaze::const_impure", "blaze::dead", "blaze::test_only", "blaze::cfg_only", "blaze::vecreport"]
    );
    let Some(general) = group("blaze::general") else { panic!("blaze's general group") };
    assert_eq!(general.lints.len(), 130);
    let Some(internal) = group("blaze::internal") else { panic!("blaze's internal group") };
    let Some(pedantic) = group("blaze::pedantic_perf") else { panic!("blaze's pedantic_perf group") };
    let Some(edition) = group("blaze::edition") else { panic!("blaze's edition group") };
    let Some(suggest) = group("blaze::suggest") else { panic!("blaze's suggest group") };
    // The edition lints whose advice this blaze already has warn by default (`ready`): a
    // function-like proc macro's replacement, `const fn`, needs nothing new; the rest wait for
    // their switch.
    let warns = [
        ("blaze::proc_macro_fn_like", true),
        ("blaze::proc_macro_derive", ready::REFLECTION_REPLACES_MACROS),
        ("blaze::proc_macro_attribute", ready::REFLECTION_REPLACES_MACROS),
        ("blaze::build_script_ambient", ready::CAPABILITIES_FOR_BUILD_SCRIPTS),
        ("blaze::not_latest_edition", ready::EDITION_SHIPS),
        // Never by default: a crate or a workspace's table asks for it.
        ("blaze::std_use", false),
        ("blaze::as_cast", false),
        ("blaze::implicit_overflow", false),
        ("blaze::global_state", false),
        ("blaze::async_fn", false),
        ("blaze::unmarked_pure", false),
        ("blaze::unmarked_nopanic", false),
        ("blaze::unmarked_noalloc", false),
        ("blaze::unmarked_nonblocking", false),
        ("blaze::mut_ref", false),
        ("blaze::magic_slice_len", true),
        ("blaze::bool_as_int", true),
        ("blaze::manual_slice_idioms", true),
        ("blaze::test_ambient_leak", true),
        ("blaze::mut_for_uniq_borrow", false),
        // `program_lifetime` is `deny` where it fires (below); the two that say where it would
        // pay are `blaze::suggest`'s.
        ("blaze::program_lifetime", false),
        ("blaze::blaze_edition_forget", false),
        ("blaze::blaze_edition_proc_macro", false),
        ("blaze::blaze_edition_macro_rules", false),
        ("blaze::blaze_edition_deref_impl", false),
        ("blaze::blaze_edition_manual_future", false),
        ("blaze::blaze_edition_as_cast", false),
        ("blaze::unwrap_expect_in_prod", false),
        ("blaze::unchecked_index_in_prod", false),
        ("blaze::forbid_unsafe_by_default", false),
        ("blaze::no_macros_in_blaze_edition", false),
        ("blaze::unused_non_unit_return", false),
        ("blaze::legacy_vec_in_blaze_edition", false),
        ("blaze::redundant_auto_derive", true),
        ("blaze::glob_import", false),
        ("blaze::legacy_effect_attr", false),
        ("blaze::reversed_syntax_sugar", false),
        ("blaze::ambiguous_positional_args", false),
        ("blaze::unchecked_int_arith", false),
        ("blaze::legacy_container_wrapper", false),
        ("blaze::async_await_in_edition", false),
        ("blaze::legacy_proof_syntax", false),
        ("blaze::ad_hoc_const_or_safe_prefix", false),
    ];
    assert_eq!(edition.lints.len(), warns.len());
    for it in edition.lints.iter() {
        assert!(warns.iter().any(|(name, _)| *name == it.name), "`{}` says when it warns", it.name);
    }
    // Deny by default, including edition policy and explicit contracts (`#[blaze::checkfree]`,
    // `#[blaze::nopanic]`, `#[blaze::noalloc]`, `#[blaze::nonblocking]`, `#[blaze::pure]`, a
    // `#[blaze::expect(..)]`, `#![blaze::effects]` or `#![blaze::capabilities]`).
    let deny = [
        "blaze::glob_import",
        "blaze::legacy_effect_attr",
        "blaze::reversed_syntax_sugar",
        "blaze::ambiguous_positional_args",
        "blaze::unchecked_int_arith",
        "blaze::legacy_container_wrapper",
        "blaze::async_await_in_edition",
        "blaze::legacy_proof_syntax",
        "blaze::ad_hoc_const_or_safe_prefix",
        "blaze::blaze_edition_as_cast",
        "blaze::unwrap_expect_in_prod",
        "blaze::unchecked_index_in_prod",
        "blaze::forbid_unsafe_by_default",
        "blaze::no_macros_in_blaze_edition",
        "blaze::lossy_map_err",
        "blaze::ignored_fallible_result",
        "blaze::unused_non_unit_return",
        "blaze::legacy_vec_in_blaze_edition",
        "blaze::checkfree",
        "blaze::nopanic",
        "blaze::noalloc",
        "blaze::nonblocking",
        "blaze::loop_turn_effects",
        "blaze::sync_on_answer_path",
        "blaze::pure",
        "blaze::capabilities",
        "blaze::undeclared_effect",
        "blaze::unfulfilled_effect",
        "blaze::program_lifetime",
        "blaze::unreachable",
        "blaze::refinement",
        "blaze::cost_contract",
        "blaze::capability_in_sans_io",
        "blaze::local_borrow_across_do",
        "blaze::suspend_in_sans_io",
        "blaze::coarse_key_in_item_query",
        "blaze::unsafe_disallowed",
        "blaze::unused_dependency",
        "blaze::pod_invariant",
        "blaze::zeroable_invariant",
        "blaze::prefer_expect_over_allow",
        "blaze::wildcard_enum_match",
        "blaze::swallowed_error_cause",
        "blaze::interleaved_bump_vec_push",
        "blaze::quadratic_loop_op",
        "blaze::max_complexity_attr",
        "blaze::fail_open_budget_break",
        "blaze::bool_state_across_try",
        "blaze::lossy_io_in_digest",
        "blaze::nested_linear_scan",
        "blaze::verified_by_construction",
        "blaze::manual_wire_codec",
        "blaze::manual_state_machine",
        "blaze::manual_cap_threading",
        "blaze::non_linear_transfer",
        "blaze::incomplete_key_hash_destructure",
        "blaze::unchecked_align_round",
        "blaze::branded_alloc_new",
        "blaze::unchecked_slice_copy_cast",
        "blaze::unchecked_symbol_underscore_strip",
        "blaze::transmute_lifetime_extend",
        "blaze::unchecked_nan_partial_cmp_sort",
        "blaze::unbounded_with_capacity",
        "blaze::stage0_unsupported_std",
        "blaze::unordered_map_iter_in_codegen",
        // A dependency doing what the workspace did not grant it.
        "blaze::dependency_capability",
        "blaze::dependency_unsafe",
    ];
    for it in &blaze_lints()[1..] {
        let in_ = |g: &Group| g.lints.iter().any(|m| m.name == it.name);
        let (in_general, in_internal, in_pedantic, in_edition, in_suggest) =
            (in_(general), in_(internal), in_(pedantic), in_(edition), in_(suggest));
        assert_eq!(
            usize::from(in_general)
                + usize::from(in_internal)
                + usize::from(in_pedantic)
                + usize::from(in_edition)
                + usize::from(in_suggest),
            1,
            "`{}` is general, internal, pedantic_perf, edition or suggest, once",
            it.name
        );
        let level = if deny.contains(&it.name) {
            Level::Deny
        } else if in_general || warns.contains(&(it.name, true)) {
            Level::Warn
        } else {
            Level::Allow
        };
        assert_eq!(
            it.default_level, level,
            "`{}`: a general lint warns, an internal, pedantic_perf, edition or suggest one waits, but \
             for an edition lint whose advice is ready",
            it.name
        );
    }
    let Some(hot) = group("blaze::hot") else { panic!("blaze's group") };
    let members: Vec<&str> = hot.lints.iter().map(|it| it.name).collect();
    assert_eq!(
        members,
        [
            "blaze::hot_clone",
            "blaze::hot_alloc",
            "blaze::hot_alloc_call",
            "blaze::hot_dyn",
            "blaze::default_hasher",
            "blaze::implicit_allocator",
            "blaze::large_move",
            "blaze::cold_error",
        ]
    );
    assert_eq!(store.check("hot", Some(BLAZE_TOOL)), Checked::Tool(hot.lints, None));
    let Some(hot_dyn) = super::lint("blaze::hot_dyn") else { panic!("blaze-lints' lint") };
    assert_eq!(store.check("hot_dyn", Some(BLAZE_TOOL)), Checked::Tool(hot_dyn.id().alone(), None));
    assert_eq!(store.group_of(hot_dyn), None);
    assert_eq!(
        store.check("std_hashmap", Some(BLAZE_TOOL)),
        Checked::Renamed("blaze::default_hasher")
    );
    assert_eq!(
        store.check("const_impure", Some(BLAZE_TOOL)),
        Checked::Tool(lint.id().alone(), None)
    );
    assert_eq!(store.find_lints("blaze::const_impure"), Some(lint.id().alone()));
    assert!(matches!(store.check("const_purity", Some(BLAZE_TOOL)), Checked::NoLint { .. }));
    assert_eq!(store.check("const_impure", Some("blazer")), Checked::NoTool);
    assert_eq!(store.group_of(lint), None);
}

/// The procedural-macro lints are one group inside `blaze::edition`, and the two that wait for
/// compile-time reflection wait together: one switch turns both to `warn`.
#[test]
fn the_proc_macro_lints_are_a_group_of_the_edition_lints() {
    let store = Store::default();
    let Some(macros) = group("blaze::proc_macro") else { panic!("blaze's proc_macro group") };
    let Some(edition) = group("blaze::edition") else { panic!("blaze's edition group") };
    let names: Vec<&str> = macros.lints.iter().map(|it| it.name).collect();
    assert_eq!(
        names,
        ["blaze::proc_macro_derive", "blaze::proc_macro_attribute", "blaze::proc_macro_fn_like"]
    );
    for it in macros.lints.iter() {
        assert!(edition.lints.iter().any(|m| core::ptr::eq(*m, *it)), "{}", it.name);
        assert!(it.is_externally_loaded, "{}: blaze-lints gives it", it.name);
    }
    assert_eq!(store.check("proc_macro", Some(BLAZE_TOOL)), Checked::Tool(macros.lints, None));
    let level = |name: &str| {
        let Some(it) = lint(name) else { panic!("missing {name}") };
        it.default_level
    };
    assert_eq!(level("blaze::proc_macro_fn_like"), Level::Warn);
    assert_eq!(level("blaze::proc_macro_derive"), level("blaze::proc_macro_attribute"));
    assert_eq!(
        level("blaze::proc_macro_derive"),
        ready::level(ready::REFLECTION_REPLACES_MACROS)
    );
    assert_eq!(
        level("blaze::build_script_ambient"),
        ready::level(ready::CAPABILITIES_FOR_BUILD_SCRIPTS)
    );
    assert_eq!(level("blaze::not_latest_edition"), ready::level(ready::EDITION_SHIPS));
    assert_eq!(ready::level(true), Level::Warn);
    assert_eq!(ready::level(false), Level::Allow);
}

/// `blaze::std_use` is `allow` by default whatever its switch says, and every switch is of a
/// lint of the edition group: what a workspace's `lints-when-ready` table can name.
#[test]
fn std_use_waits_to_be_asked_for_and_every_switch_is_an_edition_lints() {
    let Some(edition) = group("blaze::edition") else { panic!("blaze's edition group") };
    let Some(std_use) = lint("blaze::std_use") else { panic!("blaze's lint") };
    assert_eq!(std_use.default_level, Level::Allow);
    assert!(std_use.is_externally_loaded, "blaze-lints gives it");
    assert_eq!(ready::switch_of("std_use"), Some(ready::BSTD_IN_TREE));
    assert_eq!(ready::switch_of("hot_alloc"), None, "its advice needs nothing new");
    for (name, _) in ready::SWITCHES {
        let full = format!("blaze::{name}");
        assert!(edition.lints.iter().any(|it| it.name == full), "{full}");
    }
}

#[test]
fn group_of_is_the_first_group_without_aliases() {
    let store = Store::default();
    for lint in lints() {
        let first = groups()
            .iter()
            .filter(|it| it.alias_of.is_none())
            .find(|it| it.lints.iter().any(|it| it.name == lint.name));
        assert_eq!(store.group_of(lint), first.map(|it| it.name), "{}", lint.name);
    }
}

#[test]
fn counts_are_rustcs() {
    // 107 of the builtin passes and `foreign_modules`, 148 hardwired, at the pinned nightly
    // (rustc 1.101.0-nightly 16d1ffac1), as `rustc.rs` is generated from its source: a bump
    // that changes a count changes it here, on purpose.
    assert_eq!(lints().len(), 255);
    assert_eq!(internal_lints().len(), 17);
    assert_eq!(internal_group().lints.len(), 15);
    assert_eq!(unregistered().len(), 3);
    let names: Vec<&str> = groups()
        .iter()
        .map(|it| it.name)
        .filter(|name| !name.starts_with("clippy::"))
        .collect();
    assert_eq!(
        names,
        [
            "rust_2018_compatibility",
            "rust_2024_compatibility",
            "rust_2021_compatibility",
            "future_incompatible",
            "nonstandard_style",
            "unused",
            "let_underscore",
            "rust_2018_idioms",
            "keyword_idents",
            "refining_impl_trait",
            "deprecated_safe",
            "unknown_or_malformed_diagnostic_attributes",
            "bad_style",
            "blaze::hot",
            "blaze::general",
            "blaze::pedantic_perf",
            "blaze::edition",
            "blaze::internal",
            "blaze::reach",
            "blaze::proc_macro",
            "blaze::suggest",
            "blaze::trust",
        ]
    );
    // With `repeated_reprs`, since Rust 1.100.
    assert_eq!(group("unused").map(|g| g.lints.len()), Some(25));
    // rustc's renames; blaze's own (`blaze::`) are blaze-lints'.
    assert_eq!(renamed().iter().filter(|(old, _)| !old.starts_with("blaze::")).count(), 18);
    // With `no_mangle_generic_items` (an error since 1.99) and
    // `dependency_on_unit_never_type_fallback` (the never type's stabilization, 1.100), and
    // blaze's own `blaze::unneeded_effect`.
    assert_eq!(removed().len(), 69);
}

#[test]
fn names_are_unique_and_lowercase() {
    let mut seen = BTreeSet::new();
    for lint in all() {
        assert!(seen.insert(lint.name), "`{}` twice", lint.name);
        assert_eq!(lint.name, lint.name.to_lowercase());
    }
    for (old, new) in renamed() {
        assert!(lint(old).is_none(), "`{old}` is renamed and a lint");
        assert!(lint(new).is_some(), "`{old}` renamed to no lint `{new}`");
    }
}

#[test]
fn a_lint() {
    let Some(it) = lint("dead_code") else { panic!("missing dead_code") };
    assert_eq!(it.default_level, Level::Warn);
    assert_eq!(it.desc, "detect unused, unexported items");
    assert!(!it.report_in_external_macro);
    assert!(lint("unreachable_code").is_some_and(|it| it.report_in_external_macro));
    assert!(lint("unused_crate_dependencies").is_some_and(|it| it.crate_level_only));
    assert!(lint("DEAD_CODE").is_none());
    assert_eq!(named("dead_code"), Named::Lint(it));
    assert_eq!(declared("private_macro_use").map(|it| it.default_level), Some(Level::Deny));
    assert_eq!(named("private_macro_use"), Named::Unknown);
}

#[test]
fn edition_levels() {
    let Some(it) = lint("unsafe_op_in_unsafe_fn") else { panic!("missing unsafe_op_in_unsafe_fn") };
    assert_eq!(it.default_level(Edition::Edition2021), Level::Allow);
    assert_eq!(it.default_level(Edition::Edition2024), Level::Warn);
    let Some(it) = lint("static_mut_refs") else { panic!("missing static_mut_refs") };
    assert_eq!(it.default_level(Edition::Edition2015), Level::Warn);
    assert_eq!(it.default_level(Edition::Edition2024), Level::Deny);
}

#[test]
fn future_incompatible() {
    let Some(it) = lint("ambiguous_glob_imports").and_then(|it| it.future_incompatible) else {
        panic!("missing future incompatibility")
    };
    assert_eq!(it.reason, Reason::FutureReleaseError(114095));
    assert!(it.report_in_deps);
    assert_eq!(
        it.reason.reference().to_string(),
        "issue #114095 <https://github.com/rust-lang/rust/issues/114095>"
    );
    assert_eq!(
        it.reason.explanation(Edition::Edition2021).to_string(),
        "this was previously accepted by the compiler but is being phased out; it will become a hard error in a future release!"
    );
    let Some(it) = lint("bare_trait_objects").and_then(|it| it.future_incompatible) else {
        panic!("missing future incompatibility")
    };
    assert_eq!(it.reason.edition(), Some(Edition::Edition2021));
    assert_eq!(
        it.reason.reference().to_string(),
        "<https://doc.rust-lang.org/edition-guide/rust-2021/warnings-promoted-to-error.html>"
    );
    assert_eq!(
        it.reason.explanation(Edition::Edition2018).to_string(),
        "this is accepted in the current edition (Rust 2018) but is a hard error in Rust 2021!"
    );
    assert!(lint("static_mut_refs").and_then(|it| it.future_incompatible).is_some_and(|it| !it.explain_reason));
    let groups = |name: &str| {
        let Some(g) = group(name) else { panic!("missing {name}") };
        g.lints.iter().any(|it| it.name == "bare_trait_objects")
    };
    assert!(groups("rust_2021_compatibility"));
    assert!(!groups("future_incompatible"));
    assert!(groups("rust_2018_idioms"));
}

#[test]
fn renamed_and_removed() {
    assert_eq!(named("bare_trait_object"), Named::Renamed("bare_trait_objects"));
    assert_eq!(named("raw_pointer_derive"), Named::Removed("using derive with raw pointers is ok"));
    // Deleted, not renamed: no alias stands for it.
    assert!(matches!(named("blaze::unneeded_effect"), Named::Removed(_)));
    assert!(lint("blaze::unneeded_effect").is_none());
    assert_eq!(named("broken_intra_doc_links"), Named::Ignored);
    assert_eq!(named("no_such_lint"), Named::Unknown);
    assert!(matches!(named("nonstandard_style"), Named::Group(_)));
    assert_eq!(group("bad_style").and_then(|g| g.alias_of), Some("nonstandard_style"));
    let store = Store::default();
    assert_eq!(store.check("bare_trait_object", None), Checked::Renamed("bare_trait_objects"));
    assert_eq!(
        store.check("raw_pointer_derive", None),
        Checked::Removed("using derive with raw pointers is ok")
    );
}

#[test]
fn check_lint_name() {
    let store = Store::default();
    let Some(dead) = lint("dead_code") else { panic!("missing dead") };
    assert_eq!(store.check("dead_code", None), Checked::Ok(dead.id().alone()));
    assert_eq!(store.check("broken_intra_doc_links", None), Checked::Ok(&[]));
    assert_eq!(store.check("dead_cod", None), Checked::NoLint { suggest: true });
    assert_eq!(store.check("DEAD_CODE", None), Checked::NoLint { suggest: true });
    assert_eq!(store.check("foo", Some("bar")), Checked::NoTool);
    let needless_return = LintId::named("clippy::needless_return");
    assert_eq!(
        store.check("needless_return", Some("clippy")),
        Checked::Tool(needless_return.alone(), None)
    );
    assert_eq!(store.check("not_a_clippy_lint", Some("clippy")), Checked::NoLint { suggest: true });
    assert_eq!(store.check("anything", Some("rustdoc")), Checked::MissingTool);
    assert_eq!(store.check("internal", Some("rustc")), Checked::MissingTool);
    let store = Store { internal: true, registered_tools: &[] };
    assert!(
        matches!(store.check("internal", Some("rustc")), Checked::Tool(lints, None) if lints.len() == 15)
    );
    assert_eq!(store.check("default_hash_type", Some("rustc")), Checked::NoLint { suggest: true });
    assert!(store.is_lint_group("warnings"));
    assert!(store.is_lint_group("unused"));
    assert!(!store.is_lint_group("dead_code"));
}

#[test]
fn clippy_groups_partition_the_registry_at_upstream_levels() {
    let store = Store::default();
    let categories = [
        ("clippy::cargo", Level::Allow, 5),
        ("clippy::complexity", Level::Warn, 146),
        ("clippy::correctness", Level::Deny, 67),
        ("clippy::nursery", Level::Allow, 52),
        ("clippy::pedantic", Level::Allow, 146),
        ("clippy::perf", Level::Warn, 39),
        ("clippy::restriction", Level::Allow, 137),
        ("clippy::style", Level::Warn, 160),
        ("clippy::suspicious", Level::Warn, 86),
    ];
    let mut partition = LintSet::EMPTY;
    let mut union = LintSet::EMPTY;
    for (name, level, count) in categories {
        let Some(group) = group(name) else { panic!("missing group {name}") };
        let Some(short) = name.strip_prefix("clippy::") else { panic!("missing Clippy prefix") };
        assert_eq!(store.check(short, Some("clippy")), Checked::Tool(group.lints, None));
        assert_eq!(store.find_lints(name), Some(group.lints));
        assert_eq!(group.lints.len(), count, "{name}");
        let in_all = matches!(level, Level::Warn | Level::Deny);
        let first = if in_all { "clippy::all" } else { name };
        for lint in group.lints {
            assert_eq!(lint.default_level, level, "{}", lint.name);
            assert_eq!(store.group_of(lint), Some(first));
            assert!(partition.insert(lint.id()), "{}", lint.name);
        }
        if in_all {
            union.union_with(group.members());
        }
    }

    let Some(all_group) = group("clippy::all") else { panic!("missing all_group") };
    assert_eq!(store.check("all", Some("clippy")), Checked::Tool(all_group.lints, None));
    assert_eq!(store.find_lints("clippy::all"), Some(all_group.lints));
    assert_eq!(all_group.members(), &union);
    assert_eq!(all_group.lints.len(), 498);
    assert_eq!(store.groups().filter(|group| group.name.starts_with("clippy::")).count(), 10);

    let registered = clippy_lints();
    assert_eq!(registered.len(), 838);
    assert!(registered.windows(2).all(|pair| pair[0].name < pair[1].name));
    for lint in registered {
        let Some(short) = lint.name.strip_prefix("clippy::") else { panic!("missing Clippy prefix") };
        assert_eq!(store.check(short, Some("clippy")), Checked::Tool(lint.id().alone(), None));
        assert!(lint.is_externally_loaded);
    }
    assert!(partition.iter().eq(registered.iter().map(Lint::id)));
}

#[test]
fn clippy_cli_and_attributes_resolve_in_order() {
    const EQ_OP: LintId = LintId::named("clippy::eq_op");
    const IMPRECISE_FLOPS: LintId = LintId::named("clippy::imprecise_flops");
    const COGNITIVE_COMPLEXITY: LintId = LintId::named("clippy::cognitive_complexity");
    const NEEDLESS_RETURN: LintId = LintId::named("clippy::needless_return");

    let store = Store::default();
    let args = ["-Dclippy::all", "-Wclippy::eq-op"].map(str::to_owned);
    let Ok(cli) = LintOptions::parse(&args) else { panic!("invalid lint flags") };
    let mut levels = [Level::Allow; index::LINT_COUNT];
    for (level, lint) in levels.iter_mut().zip(all()) {
        *level = lint.default_level;
    }
    for (name, level) in cli.opts {
        let Some(members) = store.find_lints(&name) else { panic!("missing {name}") };
        for lint in members {
            levels[lint.id().index()] = level;
        }
    }
    assert_eq!(levels[EQ_OP.index()], Level::Warn);
    assert_eq!(levels[NEEDLESS_RETURN.index()], Level::Deny);

    for (attr, name, changed) in [
        ("allow", "all", NEEDLESS_RETURN),
        ("warn", "nursery", IMPRECISE_FLOPS),
        ("deny", "eq_op", EQ_OP),
        ("expect", "cognitive_complexity", COGNITIVE_COMPLEXITY),
    ] {
        let Some(level) = Level::of_attr(attr) else { panic!("missing level for {attr}") };
        let members = store.lints_named(Some("clippy"), name);
        assert_eq!(store.check(name, Some("clippy")), Checked::Tool(members, None));
        assert!(members.iter().any(|lint| lint.id() == changed));
        for lint in members {
            levels[lint.id().index()] = level;
        }
    }
    assert_eq!(levels[NEEDLESS_RETURN.index()], Level::Allow);
    assert_eq!(levels[IMPRECISE_FLOPS.index()], Level::Warn);
    assert_eq!(levels[EQ_OP.index()], Level::Deny);
    assert_eq!(levels[COGNITIVE_COMPLEXITY.index()], Level::Expect);
}

/// The registry's lookups as they were before the perfect hashes: scans of the tables, with
/// rustc's store's rules (a removed name over a renamed one over an ignored one, the first
/// group of a name). Each perfect-hash lookup is checked against these.
mod by_scan {
    use super::{String, ToOwned, ToString, Vec, format, vec};
    use crate::{
        BLAZE_TOOL, Checked, Group, Lint, Named, PREDEFINED_TOOLS, Store, blaze_lints, clippy,
        clippy_lints, edition_group, internal_group, internal_lints, lints, names, unregistered,
    };

    fn find(tables: &[&'static [Lint]], name: &str) -> Option<&'static Lint> {
        tables.iter().flat_map(|it| it.iter()).find(|it| it.name == name)
    }

    pub(super) fn lint(name: &str) -> Option<&'static Lint> {
        if name.starts_with("clippy::") {
            return find(&[clippy_lints()], name);
        }
        find(&[lints(), blaze_lints()], name)
    }

    pub(super) fn declared(name: &str) -> Option<&'static Lint> {
        lint(name).or_else(|| find(&[internal_lints(), unregistered()], name))
    }

    /// The groups as `build_groups` made them before: by name, as each lint is registered.
    pub(super) fn groups() -> Vec<(&'static str, Vec<&'static Lint>, Option<&'static str>)> {
        let mut groups: Vec<(&'static str, Vec<&'static Lint>, Option<&'static str>)> = Vec::new();
        for lint in lints() {
            if let Some(future) = lint.future_incompatible {
                let name = match future.reason.edition() {
                    Some(edition) => edition_group(edition),
                    None => "future_incompatible",
                };
                match groups.iter_mut().find(|it| it.0 == name) {
                    Some(group) => group.1.push(lint),
                    None => groups.push((name, vec![lint], None)),
                }
            }
        }
        for &(name, members) in names::GROUPS {
            let lints = members
                .iter()
                .map(|member| {
                    let Some(it) = lints().iter().find(|it| it.name == *member) else { panic!("missing {member}") };
                    it
                })
                .collect();
            groups.push((name, lints, None));
        }
        for &(alias, of) in names::ALIASES {
            let Some(group) = groups.iter().find(|it| it.0 == of) else { panic!("missing {of}") };
            let lints = group.1.clone();
            groups.push((alias, lints, Some(of)));
        }
        for &(name, members) in names::BLAZE_GROUPS {
            let lints = members
                .iter()
                .map(|member| {
                    let Some(it) = blaze_lints().iter().find(|it| it.name == *member) else { panic!("missing {member}") };
                    it
                })
                .collect();
            groups.push((name, lints, None));
        }
        for &(name, category) in names::CLIPPY_GROUPS {
            let lints = clippy_lints()
                .iter()
                .enumerate()
                .filter_map(|(at, lint)| clippy::is_member(at, category).then_some(lint))
                .collect();
            groups.push((name, lints, None));
        }
        groups
    }

    pub(super) fn group(name: &str) -> Option<&'static Group> {
        super::groups().iter().find(|it| it.name == name)
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub(super) enum Name {
        Renamed(&'static str),
        Removed(&'static str),
        Ignored,
    }

    /// rustc's `by_name` of a name that is not a lint's nor a group's: the last registered.
    pub(super) fn renaming(name: &str) -> Option<Name> {
        if let Some(&(_, reason)) = names::REMOVED.iter().find(|it| it.0 == name) {
            return Some(Name::Removed(reason));
        }
        if let Some(&(_, new)) = names::RENAMED.iter().find(|it| it.0 == name) {
            return Some(Name::Renamed(new));
        }
        names::IGNORED.contains(&name).then_some(Name::Ignored)
    }

    pub(super) fn named(name: &str) -> Named {
        if let Some(lint) = lint(name) {
            return Named::Lint(lint);
        }
        if let Some(group) = group(name) {
            return Named::Group(group);
        }
        match renaming(name) {
            Some(Name::Renamed(new)) => Named::Renamed(new),
            Some(Name::Removed(reason)) => Named::Removed(reason),
            Some(Name::Ignored) => Named::Ignored,
            None => Named::Unknown,
        }
    }

    pub(super) fn by_name(store: &Store<'_>, name: &str) -> Option<&'static Lint> {
        lint(name).or_else(|| {
            store.internal.then(|| internal_lints().iter().find(|it| it.name == name)).flatten()
        })
    }

    pub(super) fn store_group(store: &Store<'_>, name: &str) -> Option<&'static Group> {
        group(name).or_else(|| (store.internal && name == "rustc::internal").then(internal_group))
    }

    pub(super) fn find_lints(store: &Store<'_>, name: &str) -> Option<Vec<&'static Lint>> {
        if let Some(lint) = by_name(store, name) {
            return Some(vec![lint]);
        }
        match renaming(name) {
            Some(Name::Renamed(new)) => return Some(vec![by_name(store, new)?]),
            Some(Name::Removed(_)) => return None,
            Some(Name::Ignored) => return Some(Vec::new()),
            None => {}
        }
        store_group(store, name).map(|it| it.lints.to_vec())
    }

    pub(super) fn has_lints_of(store: &Store<'_>, tool: &str) -> bool {
        let of = |table: &[Lint]| {
            table.iter().any(|it| it.name.split_once("::").is_some_and(|(it, _)| it == tool))
        };
        of(lints())
            || of(blaze_lints())
            || of(clippy_lints())
            || (store.internal && of(internal_lints()))
    }

    /// [`Checked`] with its lists by name, to compare two of them.
    #[derive(Debug, PartialEq, Eq)]
    pub(super) enum Plain {
        Ok(Vec<&'static str>),
        NoLint(bool),
        NoTool,
        Renamed(&'static str),
        Removed(&'static str),
        Tool(Vec<&'static str>, Option<String>),
        MissingTool,
    }

    fn names_of(lints: &[&'static Lint]) -> Vec<&'static str> {
        lints.iter().map(|it| it.name).collect()
    }

    pub(super) fn plain(checked: Checked<'_>) -> Plain {
        match checked {
            Checked::Ok(lints) => Plain::Ok(names_of(lints)),
            Checked::NoLint { suggest } => Plain::NoLint(suggest),
            Checked::NoTool => Plain::NoTool,
            Checked::Renamed(it) => Plain::Renamed(it),
            Checked::Removed(it) => Plain::Removed(it),
            Checked::Tool(lints, new) => Plain::Tool(names_of(lints), new.map(|it| it.to_string())),
            Checked::MissingTool => Plain::MissingTool,
        }
    }

    /// `Store::check` as it was, with a `String` for the complete name.
    pub(super) fn check(store: &Store<'_>, name: &str, tool: Option<&str>) -> Plain {
        if let Some(tool) = tool {
            if tool != "rustc"
                && tool != "rustdoc"
                && tool != BLAZE_TOOL
                && !PREDEFINED_TOOLS.contains(&tool)
                && !store.registered_tools.iter().any(|it| *it == tool)
            {
                return Plain::NoTool;
            }
        }
        let complete = match tool {
            Some(tool) => format!("{tool}::{name}"),
            None => name.to_owned(),
        };
        if let Some(tool) = tool {
            if let Some(lint) = by_name(store, &complete) {
                return Plain::Tool(vec![lint.name], None);
            }
            if renaming(&complete).is_none() {
                return match store_group(store, &complete) {
                    Some(group) => Plain::Tool(names_of(&group.lints), None),
                    None if has_lints_of(store, tool) => Plain::NoLint(true),
                    None => Plain::MissingTool,
                };
            }
        }
        if let Some(lint) = by_name(store, &complete) {
            return Plain::Ok(vec![lint.name]);
        }
        match renaming(&complete) {
            Some(Name::Renamed(new)) => Plain::Renamed(new),
            Some(Name::Removed(reason)) => Plain::Removed(reason),
            Some(Name::Ignored) => Plain::Ok(Vec::new()),
            None => match store_group(store, &complete) {
                Some(group) => Plain::Ok(names_of(&group.lints)),
                None => {
                    let complete = format!("clippy::{complete}");
                    if let Some(lint) = by_name(store, &complete) {
                        return Plain::Tool(vec![lint.name], Some(complete));
                    }
                    if renaming(&complete).is_some() {
                        return Plain::NoLint(false);
                    }
                    match store_group(store, &complete) {
                        Some(group) => Plain::Tool(names_of(&group.lints), Some(complete)),
                        None => Plain::NoLint(true),
                    }
                }
            },
        }
    }
}

/// Every name the store has: of every lint table, every group and alias, `rustc::internal`,
/// the renamed (old and new), removed and ignored names.
fn every_name() -> Vec<&'static str> {
    let mut names: Vec<&'static str> = all().iter().map(|it| it.name).collect();
    names.extend(groups().iter().map(|it| it.name));
    names.push("rustc::internal");
    names.extend(names::RENAMED.iter().flat_map(|&(old, new)| [old, new]));
    names.extend(names::REMOVED.iter().map(|it| it.0));
    names.extend(names::IGNORED);
    names
}

/// Names near `name` that are none of the store's (or, rarely, another's: each is checked
/// against the scan either way).
fn near_misses(name: &str) -> Vec<String> {
    let mut out = vec![
        format!("{name}_"),
        format!("_{name}"),
        name[..name.len() - 1].to_owned(),
        name[1..].to_owned(),
        name.to_uppercase(),
        format!("{name}\0"),
        format!("{name} "),
        format!("clippy::{name}"),
        format!("rustc::{name}"),
        format!("blaze::{name}"),
    ];
    if let Some((_, rest)) = name.split_once("::") {
        out.push(rest.to_owned());
    }
    let mut flipped = name.as_bytes().to_vec();
    flipped[0] ^= 0x20;
    out.extend(String::from_utf8(flipped).ok());
    out
}

fn names_and_misses() -> Vec<String> {
    let mut names: Vec<String> = every_name().into_iter().map(str::to_owned).collect();
    let misses: Vec<String> = every_name().into_iter().flat_map(near_misses).collect();
    names.extend(misses);
    names.extend(
        ["", "warnings", "unused", "bad_style", "rustc", "clippy::", "::", "a"].map(str::to_owned),
    );
    // Longer than any name of the tables, with and without a tool.
    names.push("x".repeat(index::LONGEST + 1));
    names.push(format!("{}dead_code", "x".repeat(index::LONGEST)));
    names
}

#[test]
fn every_name_is_found_as_by_a_scan() {
    for name in &names_and_misses() {
        let name = name.as_str();
        assert_eq!(lint(name).map(|it| it.name), by_scan::lint(name).map(|it| it.name), "{name:?}");
        assert!(
            lint(name).zip(by_scan::lint(name)).map_or(true, |(a, b)| core::ptr::eq(a, b)),
            "{name:?}"
        );
        assert_eq!(
            declared(name).map(|it| it.name),
            by_scan::declared(name).map(|it| it.name),
            "{name:?}"
        );
        assert!(
            declared(name).zip(by_scan::declared(name)).map_or(true, |(a, b)| core::ptr::eq(a, b)),
            "{name:?}"
        );
        let group = group(name);
        assert_eq!(group.map(|it| it.name), by_scan::group(name).map(|it| it.name), "{name:?}");
        assert!(
            group.zip(by_scan::group(name)).map_or(true, |(a, b)| core::ptr::eq(a, b)),
            "{name:?}"
        );
        assert_eq!(named(name), by_scan::named(name), "{name:?}");
        let renamed = match by_scan::renaming(name) {
            Some(by_scan::Name::Renamed(new)) => Some(new),
            Some(by_scan::Name::Removed(_) | by_scan::Name::Ignored) | None => None,
        };
        assert_eq!(renamed_to(name), renamed, "{name:?}");
        assert_eq!(
            renaming(name.as_bytes()).map(|it| format!("{it:?}")),
            by_scan::renaming(name).map(|it| format!("{it:?}")),
            "{name:?}"
        );
        for internal in [false, true] {
            let store = Store { internal, registered_tools: &["tool"] };
            assert_eq!(
                store.by_name(name.as_bytes()).map(|it| it.name),
                by_scan::by_name(&store, name).map(|it| it.name),
                "{name:?} internal: {internal}"
            );
            assert_eq!(
                store.group(name.as_bytes()).map(|it| it.name),
                by_scan::store_group(&store, name).map(|it| it.name),
                "{name:?} internal: {internal}"
            );
            assert_eq!(
                store.find_lints(name).map(|it| it.to_vec()),
                by_scan::find_lints(&store, name),
                "{name:?} internal: {internal}"
            );
            assert_eq!(
                store.is_lint_group(name),
                name == "warnings" || by_scan::store_group(&store, name).is_some(),
                "{name:?}"
            );
        }
    }
}

#[test]
fn check_is_as_by_a_scan() {
    let mut names = every_name();
    names.extend(
        ["", "warnings", "unused", "bad_style", "rustc", "clippy::", "::", "a"],
    );
    let too_long = "x".repeat(index::LONGEST + 1);
    names.push(&too_long);
    let tools = [
        None,
        Some("rustc"),
        Some("rustdoc"),
        Some("blaze"),
        Some("clippy"),
        Some("tool"),
        Some("nope"),
    ];
    for internal in [false, true] {
        let store = Store { internal, registered_tools: &["tool"] };
        for name in &names {
            // The checks of a name's tool part: `tool::name` written as rustc's attribute
            // parser splits it, and as given.
            let mut asked: Vec<(&str, Option<&str>)> =
                tools.iter().map(|&tool| (*name, tool)).collect();
            if let Some((tool, rest)) = name.split_once("::") {
                asked.push((rest, Some(tool)));
            }
            for (name, tool) in asked {
                assert_eq!(
                    by_scan::plain(store.check(name, tool)),
                    by_scan::check(&store, name, tool),
                    "{name:?} of {tool:?}, internal: {internal}"
                );
            }
        }

        // The raw lookups already check all near misses. Here also check how
        // the attribute path reports them with and without a tool qualifier.
        for miss in every_name().into_iter().flat_map(near_misses) {
            assert_eq!(by_scan::plain(store.check(&miss, None)), by_scan::check(&store, &miss, None));
            if let Some((tool, name)) = miss.split_once("::") {
                assert_eq!(
                    by_scan::plain(store.check(name, Some(tool))),
                    by_scan::check(&store, name, Some(tool)),
                    "{miss}"
                );
            }
        }
    }
}

#[test]
fn groups_are_as_built_by_name() {
    let built = by_scan::groups();
    assert_eq!(groups().len(), built.len());
    assert_eq!(groups().len(), index::GROUP_COUNT);
    for (group, (name, lints, alias_of)) in groups().iter().zip(&built) {
        assert_eq!(group.name, *name);
        assert_eq!(group.alias_of, *alias_of);
        assert_eq!(group.lints.len(), lints.len(), "{name}");
        for (a, b) in group.lints.iter().zip(lints) {
            assert!(core::ptr::eq(*a, *b), "{name}: {} and {}", a.name, b.name);
        }
    }
    for group in groups().iter().chain([internal_group()]) {
        for lint in all() {
            let listed = group.lints.iter().any(|it| core::ptr::eq(*it, lint));
            assert_eq!(group.has(lint.id()), listed, "{} of {}", lint.name, group.name);
        }
        assert_eq!(group.members().iter().count(), group.lints.len(), "{}", group.name);
    }
}

#[test]
fn group_of_an_internal_lint() {
    let store = Store { internal: true, registered_tools: &[] };
    for lint in internal_lints() {
        let first = internal_group()
            .lints
            .iter()
            .any(|it| core::ptr::eq(*it, lint))
            .then_some("rustc::internal");
        assert_eq!(store.group_of(lint), first, "{}", lint.name);
        assert_eq!(Store::default().group_of(lint), None, "{}", lint.name);
    }
    for lint in blaze_lints().iter().chain(unregistered()) {
        assert_eq!(store.group_of(lint), None, "{}", lint.name);
    }
}

#[test]
fn tools_are_as_by_a_scan() {
    let mut tools: Vec<&str> =
        vec!["", "rustc", "rustdoc", "blaze", "clippy", "rust", "blaze:", "rustc::", "r"];
    tools.extend(
        every_name().into_iter().filter_map(|it| it.split_once("::").map(|(tool, _)| tool)),
    );
    for internal in [false, true] {
        let store = Store { internal, registered_tools: &[] };
        for tool in &tools {
            assert_eq!(
                store.has_lints_of(tool),
                by_scan::has_lints_of(&store, tool),
                "{tool:?} internal: {internal}"
            );
        }
    }
    assert!(Store { internal: true, registered_tools: &[] }.has_lints_of("rustc"));
    assert!(!Store::default().has_lints_of("rustc"));
    assert!(Store::default().has_lints_of(BLAZE_TOOL));
    for tool in
        ["rustc", "rustdoc", "blaze", "clippy", "rustfmt", "diagnostic", "miri", "rust_analyzer"]
    {
        assert!(KNOWN_TOOLS.get(tool).is_some(), "{tool}");
        for miss in near_misses(tool) {
            let known = ["rustc", "rustdoc", BLAZE_TOOL].contains(&miss.as_str())
                || PREDEFINED_TOOLS.contains(&miss.as_str());
            assert_eq!(KNOWN_TOOLS.get(&miss).is_some(), known, "{miss:?}");
        }
    }
}

#[test]
fn joined_names_are_the_bytes_of_the_format() {
    for (tool, name) in [("clippy", "x"), ("rustc", "default_hash_types"), ("", ""), ("a", "b::c")]
    {
        assert_eq!(index::Joined::new(tool, name).bytes(), format!("{tool}::{name}").as_bytes());
    }
    let long = "x".repeat(index::LONGEST);
    let exact = "x".repeat(index::LONGEST - 3);
    assert_eq!(index::Joined::new("t", &exact).bytes(), format!("t::{exact}").as_bytes());
    assert!(index::Joined::new("tt", &exact).bytes().is_empty());
    assert_eq!(index::Joined::new("t", &long).bytes(), b"");
    let tools = [long.as_str()];
    let store = Store { internal: false, registered_tools: &tools };
    assert_eq!(store.check(&long, Some(&long)), Checked::MissingTool);
    assert_eq!(store.check(&long, Some(BLAZE_TOOL)), Checked::NoLint { suggest: true });
    assert_eq!(
        store.lints_named(Some(BLAZE_TOOL), "std_hashmap"),
        LintId::named("blaze::default_hasher").alone()
    );
    assert!(store.lints_named(Some(BLAZE_TOOL), "needless_return").is_empty());
    assert!(store.lints_named(Some("rustc"), "internal").is_empty());
}

#[test]
fn level_attrs_are_as_matched() {
    let by_match = |name: &str| match name {
        "allow" => Some(Level::Allow),
        "expect" => Some(Level::Expect),
        "warn" => Some(Level::Warn),
        "deny" => Some(Level::Deny),
        "forbid" => Some(Level::Forbid),
        _ => None,
    };
    let mut names: Vec<String> =
        ["allow", "expect", "warn", "deny", "forbid", "force-warn", "force_warn", "doc", "cfg", ""]
            .map(str::to_owned)
            .to_vec();
    let misses: Vec<String> =
        ["allow", "expect", "warn", "deny", "forbid"].into_iter().flat_map(near_misses).collect();
    names.extend(misses);
    for name in &names {
        assert_eq!(Level::of_attr(name), by_match(name), "{name:?}");
    }
}

#[test]
fn bit_index_cannot_forge_an_unregistered_lint_id() {
    let Some(last) = LintId::from_bit(index::LINT_COUNT - 1) else { panic!("last registered bit") };
    assert_eq!(last.lint().id(), last);
    assert_eq!(LintId::from_bit(index::LINT_COUNT), None);
    assert_eq!(LintId::from_bit(1535), None);
    assert_eq!(LintId::from_bit(usize::MAX), None);
}

#[test]
fn lint_sets_are_as_sets() {
    let mut rng = blaze_ids::rng::SplitMix64::new(0x6c69_6e74_7365_74);
    let mut set = LintSet::EMPTY;
    let mut reference = BTreeSet::new();
    for _ in 0..10_000 {
        let Some(id) = LintId::from_bit(rng.index(index::LINT_COUNT)) else { panic!("missing registered bit") };
        match rng.below(3) {
            0 => {
                assert_eq!(set.remove(id), reference.remove(&id));
            }
            _ => {
                assert_eq!(set.insert(id), reference.insert(id));
            }
        }
        assert_eq!(set.contains(id), reference.contains(&id));
    }
    assert!(set.iter().eq(reference.iter().copied()));
    assert_eq!(set.is_empty(), reference.is_empty());
    assert_eq!(reference.iter().copied().collect::<LintSet>(), set);
    let Some(last) = LintId::from_bit(index::LINT_COUNT - 1) else { panic!("missing registered bit") };
    let edges = LintSet::of(&[LintId(0), LintId(63), LintId(64), last, last]);
    assert!(edges.iter().eq([LintId(0), LintId(63), LintId(64), last]));
    assert!(LintSet::EMPTY.is_empty());
}

#[test]
fn lint_options_keep_overlapping_flags_in_order_and_cap_separate() {
    let args = ["-Wunused", "-Adead-code", "-Dunused", "-Fdead_code", "--force-warn=dead-code"];
    for cap in ["allow", "warn", "deny", "forbid"] {
        let mut line = args.map(str::to_owned).to_vec();
        line.insert(0, format!("--cap-lints={cap}"));
        let Ok(options) = LintOptions::parse(&line) else { panic!("invalid lint flags") };
        assert_eq!(options.cap, Level::of_cap(cap));
        assert_eq!(
            options.opts,
            [
                ("unused".to_owned(), Level::Warn),
                ("dead_code".to_owned(), Level::Allow),
                ("unused".to_owned(), Level::Deny),
                ("dead_code".to_owned(), Level::Forbid),
                ("dead_code".to_owned(), Level::ForceWarn),
            ]
        );
        line.rotate_left(1);
        assert_eq!(LintOptions::parse(&line), Ok(options));
    }
}

#[test]
fn lint_options_are_rustcs_flags_in_order() {
    let args = |args: &[&str]| -> Vec<String> { args.iter().map(|&it| it.to_owned()).collect() };
    let Ok(options) = LintOptions::parse(&args(&[
        "-A",
        "dead-code",
        "-Wunused",
        "--force-warn",
        "x",
        "--deny=clippy::all",
        "--forbid",
        "y",
        "--cap-lints",
        "warn",
    ])) else { panic!("invalid lint flags") };
    assert_eq!(
        options.opts,
        [
            ("dead_code".to_owned(), Level::Allow),
            ("unused".to_owned(), Level::Warn),
            ("x".to_owned(), Level::ForceWarn),
            ("clippy::all".to_owned(), Level::Deny),
            ("y".to_owned(), Level::Forbid),
        ]
    );
    assert_eq!(options.cap, Some(Level::Warn));
    assert_eq!(LintOptions::parse(&args(&[])), Ok(LintOptions::default()));
    assert_eq!(
        LintOptions::parse(&args(&["-D"])).map_err(|err| err.to_string()),
        Err("Argument to option 'D' missing".to_owned())
    );
    assert_eq!(
        LintOptions::parse(&args(&["--cap-lints", "allow", "--cap-lints=deny"])).map_err(|err| err.to_string()),
        Err("Option 'cap-lints' given more than once".to_owned())
    );
    assert_eq!(
        LintOptions::parse(&args(&["--cap-lints", "expect"])).map_err(|err| err.to_string()),
        Err("unknown lint level: `expect`".to_owned())
    );
    assert_eq!(
        LintOptions::parse(&args(&["--cfg", "x"])),
        Err(OptionsError::NotALintFlag { arg: "--cfg" })
    );
    assert!(LintOptions::parse(&args(&["-W", "help"])).is_err());
}

/// Verifies default-warn perf lints (`blaze::shared_lock`, ...) and deny-by-default
/// correctness lints are registered in `blaze::general`.
#[test]
fn high_perf_warn_by_default_lints_are_registered_in_general() {
    let store = Store::default();
    let Some(general) = group("blaze::general") else { panic!("blaze::general group") };
    for short in [
        "shared_lock",
        "alloc_in_loop",
        "collect_then_iter",
        "pointer_chasing_collection",
        "clone_in_loop",
        "indexed_slice_loop",
        "unproven_unsafe",
    ] {
        let full = format!("blaze::{short}");
        let entry = lint(&full).unwrap_or_else(|| panic!("missing lint `{full}`"));
        assert_eq!(entry.default_level, Level::Warn, "`{full}` must warn by default");
        assert!(entry.is_externally_loaded, "`{full}` is externally loaded by blaze-lint");
        assert!(general.has(entry.id()), "`{full}` must belong to `blaze::general`");
        assert_eq!(store.check(short, Some(BLAZE_TOOL)), Checked::Tool(entry.id().alone(), None));
    }

    for short in [
        "prefer_expect_over_allow",
        "wildcard_enum_match",
        "swallowed_error_cause",
        "interleaved_bump_vec_push",
        "quadratic_loop_op",
        "max_complexity_attr",
        "fail_open_budget_break",
        "bool_state_across_try",
        "lossy_io_in_digest",
        "nested_linear_scan",
        "unchecked_align_round",
        "branded_alloc_new",
        "unchecked_slice_copy_cast",
        "unchecked_symbol_underscore_strip",
        "transmute_lifetime_extend",
        "unchecked_nan_partial_cmp_sort",
        "unbounded_with_capacity",
        "stage0_unsupported_std",
        "unordered_map_iter_in_codegen",
        // These two also run on Rust packages at Edition and Strict.
        "lossy_map_err",
        "ignored_fallible_result",
    ] {
        let full = format!("blaze::{short}");
        let entry = lint(&full).unwrap_or_else(|| panic!("missing lint `{full}`"));
        assert_eq!(entry.default_level, Level::Deny, "`{full}` must deny by default");
        assert!(entry.is_externally_loaded, "`{full}` is externally loaded by blaze-lint");
        assert!(general.has(entry.id()), "`{full}` must belong to `blaze::general`");
        assert_eq!(store.check(short, Some(BLAZE_TOOL)), Checked::Tool(entry.id().alone(), None));
    }
}

#[test]
fn correctness_lint_ids_round_trip_through_the_store() {
    const IDS: [LintId; 22] = [
        LintId::named("blaze::fail_open_budget_break"),
        LintId::named("blaze::bool_state_across_try"),
        LintId::named("blaze::lossy_io_in_digest"),
        LintId::named("blaze::nested_linear_scan"),
        LintId::named("blaze::unchecked_align_round"),
        LintId::named("blaze::branded_alloc_new"),
        LintId::named("blaze::unchecked_slice_copy_cast"),
        LintId::named("blaze::unchecked_symbol_underscore_strip"),
        LintId::named("blaze::transmute_lifetime_extend"),
        LintId::named("blaze::unchecked_nan_partial_cmp_sort"),
        LintId::named("blaze::unbounded_with_capacity"),
        LintId::named("blaze::stage0_unsupported_std"),
        LintId::named("blaze::unordered_map_iter_in_codegen"),
        LintId::named("blaze::blaze_edition_as_cast"),
        LintId::named("blaze::unwrap_expect_in_prod"),
        LintId::named("blaze::unchecked_index_in_prod"),
        LintId::named("blaze::forbid_unsafe_by_default"),
        LintId::named("blaze::no_macros_in_blaze_edition"),
        LintId::named("blaze::lossy_map_err"),
        LintId::named("blaze::ignored_fallible_result"),
        LintId::named("blaze::unused_non_unit_return"),
        LintId::named("blaze::legacy_vec_in_blaze_edition"),
    ];
    let store = Store::default();
    for id in IDS {
        let entry = id.lint();
        assert_eq!(LintId::of(entry), id);
        assert!(entry.is_externally_loaded && !entry.desc.is_empty(), "{}", entry.name);
        assert_eq!(store.find_lints(entry.name), Some(id.alone()));
        assert_eq!(blaze_lints().iter().filter(|lint| lint.id() == id).count(), 1);
    }
}
