use crate::TestValue;
use blaze_expand::{CallPath, Edition, ProcCall, ProcKind, lex};
use blaze_own::testing::heap;
use blaze_zir::{Bodies, file_items::OutlineScratch};

use super::build_scripts::{
    BuildScriptPatchInput, BuildScriptPlant, try_patch_build_script,
    try_patch_build_script_with_plant,
};
use super::{PATCH_REGISTRY, PatchKind, registry_entry};
use crate::comptime_patch::{
    Declined, ElisionDeclined, ElisionPlant, ElisionVerdict, Route, check_sources_elision,
    check_sources_elision_with_plant, patched_exports, plan_with_attr, render_tokens, route,
};

struct MacroCase {
    krate: &'static str,
    name: &'static str,
    path: &'static str,
    kind: ProcKind,
    item: &'static str,
    args: Option<&'static str>,
    exotic: &'static str,
    expected: &'static [&'static str],
}

impl MacroCase {
    fn input(&self, unsupported: bool) -> (String, Option<&'static str>) {
        match (self.kind, unsupported) {
            (ProcKind::Derive, true) => (format!("{} {}", self.exotic, self.item), None),
            (ProcKind::Attr, true) => (self.item.to_owned(), Some(self.exotic)),
            (ProcKind::Derive | ProcKind::Attr, false) | (ProcKind::FnLike, _) => (self.item.to_owned(), self.args),
        }
    }

    fn source(&self, input: &str, args: Option<&str>) -> String {
        let attr = match self.kind {
            ProcKind::Derive => format!("derive({})", self.path),
            ProcKind::Attr => match args {
                Some(args) => format!("{}({args})", self.path),
                None => self.path.to_owned(),
            },
            ProcKind::FnLike => unreachable!("fixture covers derives and attributes"),
        };
        format!("#[{attr}] {input}")
    }
}

const MACROS: &[MacroCase] = &[
    MacroCase {
        krate: "tokio_macros", name: "main", path: "tokio::main", kind: ProcKind::Attr,
        item: "async fn main() {}",
        args: Some(r#"flavor = "current_thread""#),
        exotic: r#"crate = "my_tokio""#,
        expected: &["use tokio::runtime::Builder", "Builder::new_current_thread", ".block_on"],
    },
    MacroCase {
        krate: "clap_derive", name: "ValueEnum", path: "clap::ValueEnum", kind: ProcKind::Derive,
        item: r#"enum Color { #[value(name = "red")] Red, Blue }"#,
        args: None,
        exotic: r#"#[value(rename_all = "kebab-case")]"#,
        expected: &["impl ::clap::ValueEnum for Color", "to_possible_value"],
    },
    MacroCase {
        krate: "strum_macros", name: "EnumCount", path: "strum_macros::EnumCount", kind: ProcKind::Derive,
        item: "enum State { Ready, Running }",
        args: None,
        exotic: "#[strum(use_phf)]",
        expected: &["impl ::strum::EnumCount for State", "const COUNT"],
    },
    MacroCase {
        krate: "derive_more", name: "From", path: "derive_more::From", kind: ProcKind::Derive,
        item: "struct Port(u16);",
        args: None,
        exotic: "#[from(forward)]",
        expected: &["::core::convert::From", "for Port"],
    },
    MacroCase {
        krate: "zerocopy_derive", name: "FromBytes", path: "zerocopy::FromBytes", kind: ProcKind::Derive,
        item: "#[repr(C)] struct Bytes(u32);",
        args: None,
        exotic: r#"#[zerocopy(crate = "other")]"#,
        expected: &["::zerocopy::TryFromBytes", "::zerocopy::FromZeros", "::zerocopy::FromBytes"],
    },
    MacroCase {
        krate: "num_enum_derive", name: "TryFromPrimitive", path: "num_enum::TryFromPrimitive", kind: ProcKind::Derive,
        item: "#[repr(u8)] enum Code { First = 4, Second }",
        args: None,
        exotic: "#[num_enum(error_type(name = MyError, constructor = MyError::new))]",
        expected: &["::num_enum::TryFromPrimitive", "::num_enum::TryFromPrimitiveError", "::core::convert::TryFrom"],
    },
    MacroCase {
        krate: "tracing_attributes", name: "instrument", path: "tracing::instrument", kind: ProcKind::Attr,
        item: "async fn greet(name: &str) -> usize { name.len() }",
        args: Some(r#"skip(name), level = "debug", fields(length = name.len()), ret"#),
        exotic: r#"err(level = "debug")"#,
        expected: &["::tracing::span!", "::tracing::Instrument::instrument", "::tracing::event!"],
    },
    MacroCase {
        krate: "async_trait", name: "async_trait", path: "async_trait::async_trait", kind: ProcKind::Attr,
        item: "trait Work { async fn work(&self, n: u32) -> u32; }",
        args: Some("?Send"),
        exotic: "local",
        expected: &["::core::pin::Pin", "::core::future::Future", "'async_trait"],
    },
    MacroCase {
        krate: "pin_project_internal", name: "pin_project", path: "pin_project::pin_project", kind: ProcKind::Attr,
        item: "pub struct Task<T> { #[pin] future: T, ready: bool }",
        args: None,
        exotic: "PinnedDrop",
        expected: &["__TaskProjection", "__TaskProjectionRef", "fn project", "fn project_ref", "Unpin"],
    },
];

#[test]
fn ecosystem_expansions_route_and_outline() {
    let alloc = heap().alloc();
    let mut scratch = OutlineScratch::new_in(alloc);
    for case in MACROS {
        let (input, args) = case.input(false);
        let tokens = lex(&input, Edition::E2021, alloc).required("item must lex");
        let args = args.map(|text| lex(text, Edition::E2021, alloc).required("arguments must lex"));
        let call = ProcCall {
            kind: case.kind,
            input: &tokens,
            attr_args: args.as_ref(),
            file: Ok("/workspace/src/lib.rs"),
            call_path: CallPath::Written,
        };
        let patched = route(case.krate, case.kind, case.name, &call, Edition::E2021, alloc)
            .required("accepted patch must emit and lex");
        let Route::Patch(produced) = patched else {
            panic!("expected expansion for {}::{}", case.krate, case.name);
        };
        let output = render_tokens(&produced.tokens, 0, produced.tokens.len());
        for &expected in case.expected {
            assert!(output.contains(expected), "{} must emit {expected}:\n{output}", case.krate);
        }
        let outline = scratch.outline_with(&output, Edition::E2021, Bodies::Parsed, alloc);
        let errors: Vec<_> = outline.errors().iter().map(|error| outline.message(error)).collect();
        assert!(errors.is_empty(), "{} generated {errors:?}:\n{output}", case.krate);
    }
}

#[test]
fn ecosystem_elision_admits_covered_items_and_declines_exotic_attributes() {
    let alloc = heap().alloc();
    for case in MACROS {
        let (input, args) = case.input(false);
        let source = case.source(&input, args);
        let accepted = check_sources_elision(case.krate, &[(&source, Edition::E2021)], alloc);
        assert!(matches!(accepted, ElisionVerdict::Elided { checked_calls } if checked_calls >= 1),
            "{}: {accepted:?}\n{source}", case.krate);

        let (input, args) = case.input(true);
        let tokens = lex(&input, Edition::E2021, alloc).required("item must lex");
        let args_tokens = args.map(|text| lex(text, Edition::E2021, alloc).required("arguments must lex"));
        assert_eq!(
            plan_with_attr(case.krate, case.kind, case.name, args_tokens.as_ref(), &tokens).err(),
            Some(Declined::Attribute),
            "{}",
            case.krate,
        );
        let source = case.source(&input, args);
        assert_eq!(
            check_sources_elision(case.krate, &[(&source, Edition::E2021)], alloc),
            ElisionVerdict::Required { reason: ElisionDeclined::UnsupportedItem(Declined::Attribute) },
            "{}: {source}",
            case.krate,
        );
    }
}

#[test]
fn ecosystem_elision_distinguishes_attribute_paths_and_composition() {
    let alloc = heap().alloc();
    for (krate, source, checked_calls) in [
        ("tokio_macros", "#[test] fn builtin() {} #[test] async fn wrapped() {}", 1),
        ("tokio_macros", "#[tokio::test] async fn a() {} #[tokio_macros::test] async fn b() {}", 2),
        ("tokio_macros", r#"#[main(flavor = "current_thread")] async fn main() {}"#, 1),
        ("tracing_attributes", "#[instrument] fn f() {}", 1),
        ("async_trait", "#[async_trait] trait Work { async fn work(&self); }", 1),
        ("pin_project_internal", "#[pin_project] struct Task(#[pin] u32);", 1),
    ] {
        assert_eq!(
            check_sources_elision(krate, &[(source, Edition::E2021)], alloc),
            ElisionVerdict::Elided { checked_calls },
            "{source}",
        );
    }
    for (krate, source, reason) in [
        ("pin_project_internal", "#[pinned_drop] impl PinnedDrop for S {}",
            ElisionDeclined::UnpatchedMacro),
        ("pin_project_internal", "#[pin_project::pinned_drop] impl PinnedDrop for S {}",
            ElisionDeclined::UnpatchedMacro),
        ("async_trait", "#[async_trait] #[instrument] trait Work { async fn work(&self); }",
            ElisionDeclined::DynamicMacroExpansion),
        ("tracing_attributes", "#[instrument(fields(value = 1 if true))] fn f() {}",
            ElisionDeclined::UnsupportedItem(Declined::Attribute)),
        ("tokio-macros 2.10.0", "#[tokio::test] async fn wrapped() {}",
            ElisionDeclined::NotPatchedCrate),
        ("clap_derive 4.3.0", "#[derive(clap::Parser)] struct Command;",
            ElisionDeclined::UnpatchedMacro),
    ] {
        assert_eq!(
            check_sources_elision(krate, &[(source, Edition::E2021)], alloc),
            ElisionVerdict::Required { reason },
            "{source}",
        );
    }
}

#[test]
fn ecosystem_elision_oracle_catches_ignored_unknown_attr() {
    let alloc = heap().alloc();
    let scan = |plant| {
        check_sources_elision_with_plant(
            "clap_derive",
            &[("#[external_rewrite] fn f() {} #[derive(clap::ValueEnum)] enum Color { Red }", Edition::E2021)],
            plant,
            alloc,
        )
    };
    let oracle = |verdict| verdict == ElisionVerdict::Required {
        reason: ElisionDeclined::DynamicMacroExpansion,
    };
    assert!(oracle(scan(ElisionPlant::None)));
    let planted = scan(ElisionPlant::IgnoreUnknownAttr);
    assert!(!oracle(planted));
    assert_eq!(planted, ElisionVerdict::Elided { checked_calls: 1 });
}

#[test]
fn attribute_wrappers_preserve_source_observing_macros_by_declining() {
    let alloc = heap().alloc();
    for (krate, name, input, args) in [
        ("tokio_macros", "test", "async fn t() { let n = line!(); }", None),
        ("async_trait", "async_trait", "impl T for U { async fn f() -> u32 { column!() } }", None),
        ("tracing_attributes", "instrument", "fn f() {}", Some("fields(location = here!())")),
    ] {
        let input = lex(input, Edition::E2021, alloc).required("item must lex");
        let args = args.map(|text| lex(text, Edition::E2021, alloc).required("arguments must lex"));
        assert_eq!(
            plan_with_attr(krate, ProcKind::Attr, name, args.as_ref(), &input).err(),
            Some(Declined::HygieneSensitive),
        );
    }
}

#[test]
fn malformed_macro_tokens_are_declined() {
    use blaze_expand::{Ctx, Delim, LitKind, TokenStream};

    let alloc = heap().alloc();
    let ctx = Ctx::root(Edition::E2021);
    let mut malformed = TokenStream::new_in(alloc);
    malformed.literal(LitKind::Str, "é", 1, ctx).required("literal token");
    assert_eq!(
        plan_with_attr("paste", ProcKind::FnLike, "paste", None, &malformed).err(),
        Some(Declined::Unparsed),
    );

    let input = lex("async fn entry() {}", Edition::E2021, alloc).required("entry must lex");
    let mut args = TokenStream::new_in(alloc);
    args.open(Delim::Paren, ctx).required("opening delimiter");
    args.close(Delim::Bracket, ctx).required("closing delimiter");
    assert_eq!(
        plan_with_attr("tokio_macros", ProcKind::Attr, "main", Some(&args), &input).err(),
        Some(Declined::Attribute),
    );
    for source in ["struct T { #[doc = \"dangling\"] }", "struct T(#[doc = \"dangling\"]);"] {
        let tokens = lex(source, Edition::E2021, alloc).required("item must lex");
        assert_eq!(
            plan_with_attr("derive_more", ProcKind::Derive, "Constructor", None, &tokens).err(),
            Some(Declined::Unparsed),
        );
    }
}

const TARGETS: &[&str] = &[
    "aarch64-apple-darwin",
    "x86_64-unknown-linux-gnu",
    "x86_64-pc-windows-msvc",
    "wasm32-unknown-unknown",
];

struct ScriptCase {
    name: &'static str,
    version: &'static str,
    features: &'static [&'static str],
    bare_checks: &'static str,
    valued_checks: &'static [&'static str],
    private_rs: Option<(&'static str, bool)>,
}

const SERDE_CHECKS: &str = "if_docsrs_then_no_serde_core no_core_cstr no_core_error no_core_net \
    no_core_num_saturating no_diagnostic_namespace no_serde_derive no_std_atomic no_std_atomic64 \
    no_target_has_atomic";

const SCRIPTS: &[ScriptCase] = &[
    ScriptCase {
        name: "libc", version: "0.2.191", features: &[],
        bare_checks: "libc_deny_warnings emscripten_old_stat_abi emscripten_fsblkcnt_is_32bit \
            emscripten_sigset_large emscripten_nfds_is_ulong espidf_picolibc espidf_time32 freebsd10 \
            freebsd11 freebsd12 freebsd13 freebsd14 freebsd15 libc_elfv2 vxworks_lt_25_09 \
            libc_pauthtest gnu_file_offset_bits64 gnu_time_bits64 linux_time_bits64 musl_v1_2 \
            musl32_time64 musl_redir_time64 uclibc32_time64",
        valued_checks: &[
            r#"cfg(target_os,values("switch","aix","ohos","hurd","rtems","visionos","nuttx","cygwin","qurt","qnx","helenos"))"#,
            r#"cfg(target_env,values("illumos","wasi","aix","ohos","nto71_iosock"))"#,
            r#"cfg(target_arch,values("loongarch64","mips32r6","mips64r6","csky"))"#,
        ],
        private_rs: None,
    },
    ScriptCase {
        name: "serde", version: "1.0.229", features: &[],
        bare_checks: SERDE_CHECKS,
        valued_checks: &[],
        private_rs: Some(("229", true)),
    },
    ScriptCase {
        name: "serde_core", version: "1.0.229", features: &[],
        bare_checks: SERDE_CHECKS,
        valued_checks: &[],
        private_rs: Some(("229", false)),
    },
    ScriptCase {
        name: "serde_json", version: "1.0.154", features: &[],
        bare_checks: "",
        valued_checks: &[r#"cfg(fast_arithmetic, values("32", "64"))"#],
        private_rs: None,
    },
    ScriptCase {
        name: "anyhow", version: "1.0.105", features: &["std"],
        bare_checks: "anyhow_build_probe anyhow_nightly_testing anyhow_no_clippy_format_args \
            anyhow_no_core_error error_generic_member_access",
        valued_checks: &[],
        private_rs: None,
    },
    ScriptCase {
        name: "thiserror", version: "1.0.69", features: &[],
        bare_checks: "error_generic_member_access thiserror_nightly_testing",
        valued_checks: &[],
        private_rs: None,
    },
    ScriptCase {
        name: "thiserror", version: "2.0.21", features: &[],
        bare_checks: "error_generic_member_access thiserror_nightly_testing thiserror_no_backtrace_type",
        valued_checks: &[],
        private_rs: Some(("21", false)),
    },
    ScriptCase {
        name: "proc-macro2", version: "1.0.107", features: &["proc-macro", "span-locations"],
        bare_checks: "fuzzing no_is_available no_literal_byte_character no_literal_c_string \
            no_source_text proc_macro_span proc_macro_span_file proc_macro_span_location \
            procmacro2_backtrace procmacro2_build_probe procmacro2_nightly_testing \
            procmacro2_semver_exempt randomize_layout span_locations super_unstable wrap_proc_macro",
        valued_checks: &[],
        private_rs: None,
    },
    ScriptCase {
        name: "quote", version: "1.0.47", features: &[],
        bare_checks: "no_diagnostic_namespace",
        valued_checks: &[],
        private_rs: None,
    },
    ScriptCase {
        name: "semver", version: "1.0.26", features: &[],
        bare_checks: "no_alloc_crate no_const_vec_new no_exhaustive_int_match no_non_exhaustive \
            no_nonzero_bitscan no_str_strip_prefix no_track_caller no_unsafe_op_in_unsafe_fn_lint test_node_semver",
        valued_checks: &[],
        private_rs: None,
    },
    ScriptCase {
        name: "parking_lot_core", version: "0.9.12", features: &[],
        bare_checks: "tsan_enabled",
        valued_checks: &[],
        private_rs: None,
    },
    ScriptCase {
        name: "crossbeam-utils", version: "0.8.21", features: &[],
        bare_checks: "",
        valued_checks: &["cfg(crossbeam_no_atomic,crossbeam_sanitize_thread)"],
        private_rs: None,
    },
];

fn expected_cfgs(name: &str, target: &str, nightly: bool) -> &'static [(&'static str, Option<&'static str>)] {
    match (name, target, nightly) {
        ("libc", "x86_64-unknown-linux-gnu", _) => &[("linux_time_bits64", None)],
        ("serde", _, _) => &[("if_docsrs_then_no_serde_core", None)],
        ("serde_json", _, _) => &[("fast_arithmetic", Some("64"))],
        ("anyhow" | "thiserror", _, true) => &[("error_generic_member_access", None)],
        ("proc-macro2", _, true) => &[
            ("span_locations", None),
            ("wrap_proc_macro", None),
            ("proc_macro_span", None),
            ("proc_macro_span_location", None),
            ("proc_macro_span_file", None),
        ],
        ("proc-macro2", _, false) => &[
            ("span_locations", None),
            ("wrap_proc_macro", None),
            ("proc_macro_span_location", None),
            ("proc_macro_span_file", None),
        ],
        _ => &[],
    }
}

#[test]
fn build_script_patches_emit_exact_target_and_channel_outputs() {
    for case in SCRIPTS {
        let mut checks: Vec<_> = case.bare_checks.split_whitespace().map(|name| format!("cfg({name})")).collect();
        checks.extend(case.valued_checks.iter().map(|&check| check.to_owned()));
        if case.name == "serde" {
            checks.insert(0, r#"cfg(feature, values("result"))"#.to_owned());
        }
        let files: Vec<_> = case.private_rs.into_iter().map(|(patch, serde_alias)| {
            let mut source = format!("#[doc(hidden)]\npub mod __private{patch} {{\n    #[doc(hidden)]\n    pub use crate::private::*;\n}}\n");
            if serde_alias {
                source.push_str(&format!("use serde_core::__private{patch} as serde_core_private;\n"));
            }
            ("private.rs", source)
        }).collect();
        for &target in TARGETS {
            for is_nightly in [false, true] {
                let input = BuildScriptPatchInput {
                    crate_name: case.name,
                    version: case.version,
                    rustc_minor: 101,
                    is_nightly,
                    target,
                    features: case.features,
                    has_custom_env_override: false,
                };
                let actual = try_patch_build_script(&input).required("registry must cover the audited build script");
                let cfgs: Vec<_> = actual.cfgs.iter().map(|(name, value)| (name.as_str(), value.as_deref())).collect();
                let context = (case.name, case.version, target, is_nightly);
                assert_eq!(cfgs, expected_cfgs(case.name, target, is_nightly), "{context:?}");
                assert_eq!(actual.check_cfgs, checks, "{context:?}");
                assert_eq!(actual.files, files, "{context:?}");
                assert_eq!(try_patch_build_script(&input), Some(actual), "{context:?}");
            }
        }
    }
}

fn script_input<'a>(crate_name: &'a str, version: &'a str) -> BuildScriptPatchInput<'a> {
    BuildScriptPatchInput {
        crate_name,
        version,
        rustc_minor: 101,
        is_nightly: true,
        target: TARGETS[0],
        features: &[],
        has_custom_env_override: false,
    }
}

#[test]
fn build_script_patches_decline_unsupported_inputs() {
    for (name, version) in [
        ("libc", "0.3.0"),
        ("serde", "2.0.0"),
        ("anyhow", "1.0.999"),
        ("proc-macro2", "1.0.999"),
        ("serde", "1.0.229-alpha.1"),
        ("autocfg", "1.5.1"),
        ("semver", "1.0.28"),
        ("crossbeam-utils", "0.8.22"),
    ] {
        assert_eq!(try_patch_build_script(&script_input(name, version)), None, "{name} {version}");
    }
    for input in [
        BuildScriptPatchInput { target: "riscv64-unknown-none", ..script_input("libc", "0.2.191") },
        BuildScriptPatchInput { rustc_minor: 70, ..script_input("serde", "1.0.229") },
        BuildScriptPatchInput { has_custom_env_override: true, ..script_input("anyhow", "1.0.105") },
        BuildScriptPatchInput { features: &["rustc-dep-of-std"], ..script_input("libc", "0.2.191") },
    ] {
        assert_eq!(try_patch_build_script(&input), None, "{}", input.crate_name);
    }
}

#[test]
fn build_script_oracle_catches_emitting_for_unsupported_version() {
    let input = script_input("anyhow", "1.0.999");
    let oracle = |plant| try_patch_build_script_with_plant(&input, plant).is_none();
    assert!(oracle(BuildScriptPlant::None));
    assert!(!oracle(BuildScriptPlant::EmitForUnsupportedVersion));
}

#[test]
fn registry_names_items_and_compatibility_windows() {
    let names = crate::comptime_patch::SUPPORTED_CRATES;
    for (at, &name) in names.iter().enumerate() {
        assert!(!names.iter().take(at).any(|&prior| prior == name), "duplicate catalog name {name}");
        let entry = registry_entry(PatchKind::ProcMacro, name).required("registered catalog name");
        assert_eq!(patched_exports(name), patched_exports(entry.crate_name), "{name}");
    }
    for (name, version) in [
        ("serde_derive", "1.0.229"),
        ("serde_derive", "1.0.219"),
        ("thiserror_impl", "2.0.21"),
        ("bytemuck_derive", "1.12.1"),
        ("paste", "1.0.15"),
        ("tokio_macros", "2.7.2"),
        ("clap_derive", "4.6.9"),
        ("strum_macros", "0.27.2"),
        ("derive_more", "2.1.1"),
        ("zerocopy_derive", "0.8.66"),
        ("num_enum_derive", "0.7.6"),
        ("tracing_attributes", "0.1.31"),
        ("async_trait", "0.1.92"),
        ("pin_project_internal", "1.1.13"),
    ] {
        let entry = registry_entry(PatchKind::ProcMacro, name).required("proc macro must be registered");
        assert!(PATCH_REGISTRY.iter().any(|row| row.kind == entry.kind
            && row.crate_name == entry.crate_name && row.semver.matches(version)), "{name} {version}");
    }
    for case in SCRIPTS {
        let entry = registry_entry(PatchKind::BuildScript, case.name).required("build script must be registered");
        assert!(PATCH_REGISTRY.iter().any(|row| row.kind == entry.kind
            && row.crate_name == case.name && row.semver.matches(case.version)), "{} {}", case.name, case.version);
    }
    for entry in PATCH_REGISTRY {
        let range = entry.semver;
        assert!(range.min_minor <= range.max_minor, "{}", entry.crate_name);
        assert!(range.min_minor < range.max_minor || range.max_patch.map_or(true, |max| range.min_patch <= max),
            "{}", entry.crate_name);
        let floor = format!("{}.{}.{}", range.major, range.min_minor, range.min_patch);
        assert!(range.matches(&floor), "{} {floor}", entry.crate_name);
        assert!(!range.matches(&format!("{floor}-alpha.1")), "{}", entry.crate_name);
        assert!(!entry.items_or_cfgs.is_empty(), "{}", entry.crate_name);
        assert!(entry.items_or_cfgs.iter().all(|item| !item.is_empty()), "{}", entry.crate_name);
        if entry.kind == PatchKind::ProcMacro {
            assert!(names.contains(&entry.crate_name), "{}", entry.crate_name);
            let label = format!("{} {floor}", entry.crate_name);
            let exports = patched_exports(&label).required("registered release has exports");
            assert!(exports.iter().map(|export| export.name).eq(entry.items_or_cfgs.iter().copied()), "{label}");
        }
    }
}

#[test]
fn registry_range_orders_minor_and_patch_together() {
    let range = super::SemverRange {
        major: 1, min_minor: 0, max_minor: 2, min_patch: 20, max_patch: Some(5),
    };
    for version in ["1.0.20", "1.0.200", "1.1.0", "1.2.5"] {
        assert!(range.matches(version), "{version}");
    }
    for version in ["1.0.19", "1.2.6", "1.3.0", "2.0.20"] {
        assert!(!range.matches(version), "{version}");
    }
}

#[test]
fn multiversion_is_total_and_preserves_input_origins() {
    use crate::comptime_patch::{patched_module_exports, total_macro_archive};
    let checksum = "743fb55ba31b18fb1ecef6bdc9aa2743314978ac084044301a7eee33fb99a20d";
    assert!(total_macro_archive("multiversion_no_op", "1.0.0", checksum));
    assert!(!total_macro_archive("multiversion_no_op", "1.0.1", checksum));
    assert!(!total_macro_archive("multiversion_no_op", "1.0.0", "changed"));
    let label = "multiversion_no_op 1.0.0";
    assert!(!super::supports_proc_macro_version("multiversion_no_op", "1.0.0"));
    let shared = heap().shared();
    assert!(patched_module_exports("multiversion_no_op", shared).is_none());
    let exports = patched_module_exports(label, shared).required("synthetic exports");
    let exports = exports.0.as_slice();
    assert_eq!(exports.len(), 1);
    assert_eq!(exports[0].name, "multiversion");
    assert_eq!(exports[0].kind, ProcKind::Attr);
    assert!(patched_module_exports("multiversion_no_op 1.0.1", shared).is_none());
    let alloc = heap().alloc();
    // Consumer spelling cannot prove which package implements the attribute.
    for source in [
        "#[multiversion] fn f() {}",
        "#[multiversion_no_op::multiversion] fn f() {}",
        "#[crate::multiversion] fn f() {}",
    ] {
        assert_eq!(
            check_sources_elision(label, &[(source, Edition::E2021)], alloc),
            ElisionVerdict::Required { reason: ElisionDeclined::NotPatchedCrate },
            "{source}",
        );
    }
    let input = lex("fn example<'a>(x: &'a u8) -> &'a u8 { macro_rules! id { ($e:expr) => { $e } } id!(x) }", Edition::E2021, alloc).required("macro item must lex");
    let args = lex(r#"targets("x86_64+avx2")"#, Edition::E2021, alloc).required("targets must lex");
    let call = ProcCall {
        kind: ProcKind::Attr, input: &input, attr_args: Some(&args),
        file: Ok("/package/src/mem.rs"), call_path: CallPath::Written,
    };
    let Route::Patch(out) = route(label, call.kind, "multiversion", &call, Edition::E2021, alloc).required("identity attribute") else {
        panic!("identity attribute requested the native module");
    };
    assert_eq!(out.tokens, input);
    assert_eq!(out.origins.len(), input.len());
    for (at, origin) in out.origins.iter().enumerate() {
        assert_eq!(*origin, blaze_expand::TokenOrigin::Input(u32::try_from(at).required("input token index")));
    }
}

#[test]
fn ripgrep_recipes_require_complete_archives_and_match_version_boundaries() {
    use super::build_scripts::{requires_archive, try_patch_digest};
    for (name, version, hash) in [
        ("crossbeam-deque", "0.8.8", "c8c35fc536a2e6481549bc13979293cb51244cd9c72d4ed9e35c22a1d70fa9ae"),
        ("crossbeam-epoch", "0.9.21", "c8c35fc536a2e6481549bc13979293cb51244cd9c72d4ed9e35c22a1d70fa9ae"),
        ("zmij", "1.0.23", "ad320bc635887879bdbbf1b9322da4a157ec2c5a4243bd7c2cf9b6884a3b2a41"),
    ] {
        let mut input = script_input(name, version);
        let digest = blaze_hex::decode_array::<32>(hash.as_bytes()).required("SHA-256");
        assert!(requires_archive(name));
        assert!(try_patch_digest(&input, &digest, |_| None).is_none());
        let output = try_patch_build_script(&input).required("audited archive");
        assert_eq!(output.rerun_if_changed, ["build.rs"]);
        assert!(output.rerun_if_env_changed.is_empty() && output.files.is_empty());
        assert!(output.cfgs.is_empty());
        if name == "zmij" {
            assert_eq!(output.check_cfgs, ["cfg(exhaustive)", r#"cfg(opt_level, values("s"))"#, "cfg(zmij_no_select_unpredictable)"]);
            input.rustc_minor = 87;
            assert_eq!(try_patch_build_script(&input).required("audited archive").cfgs[0].0, "zmij_no_select_unpredictable");
            input.rustc_minor = 88;
            assert!(try_patch_build_script(&input).required("audited archive").cfgs.is_empty());
        } else {
            assert_eq!(output.check_cfgs, ["cfg(crossbeam_sanitize_thread)"]);
            input.target = "x86_64-unknown-linux-gnutsan";
            assert!(try_patch_build_script(&input).is_none());
            input.target = TARGETS[0];
        }
        input.has_custom_env_override = true;
        assert!(try_patch_build_script(&input).is_none());
    }
    let mut input = script_input("encoding_rs", "0.8.44");
    assert!(requires_archive(input.crate_name));
    for minor in [95, 96, 98, 99, 101] {
        input.rustc_minor = minor;
        for nightly in [false, true] {
            input.is_nightly = nightly;
            let output = try_patch_build_script(&input).required("audited release");
            let mut expected = "cargo::rustc-check-cfg=cfg(slow_mm_packus_epi16)\n".to_owned();
            if (96..99).contains(&minor) {
                expected.push_str("cargo:rustc-cfg=slow_mm_packus_epi16\n");
            }
            assert_eq!(output.to_cargo_instructions(), expected);
            assert!(output.files.is_empty());
        }
    }
    // Source alone cannot authenticate the rustversion dependency.
    let hash = b"10340f257415e3adf390f894347b8bf7e0a992098200450b8e3ecd818e6550de";
    assert!(try_patch_digest(&input, &blaze_hex::decode_array::<32>(hash).required("SHA-256"), |_| None).is_none());
    input.has_custom_env_override = true;
    assert!(try_patch_build_script(&input).is_none());
}
