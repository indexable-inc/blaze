//! `#[linkage = ".."]` read once (program.rs `linkage_of`) and never taken as absent: a value
//! blaze's records carry is honoured, any other is refused naming the item and the value.
//!
//! Before (feature-requests 2026-11-27, "`#[linkage = \"..\"]` other than `extern_weak` is
//! accepted silently by front2"): `symbols_of` and statics.rs `static_attrs_of` matched the one
//! string `extern_weak` and read every other value as no attribute, so a `weak` fn was built as
//! an ordinary strong definition. The old front's `linkage_extern_weak_refused_in_front` died
//! with it; `a_fn_s_linkage_is_read_by_symbols_of` restores its property against front2.
//!
//! Tests, one per value class:
//! - `carried_values_are_honoured`: `external` and `extern_weak` read as themselves, written
//!   plain or raw.
//! - `values_blaze_does_not_carry_are_refused_by_name`: the seven definition linkages.
//! - `unknown_and_malformed_values_are_refused`: a string none of the nine (`private`, removed
//!   from Rust; a typo), and a form that is no `= "<string>"`.
//! - `a_fn_s_linkage_is_read_by_symbols_of`: over solved names, `#[linkage = "weak"]` on a fn is
//!   `Front2Refusal::Linkage` naming the fn and `weak`; `extern_weak` is reported (the fn forms
//!   refuse it: tabled.rs `row`, lazy/fill.rs), CONTROL: `#[link_name]` and `external` read.
//!
//! Removing the `"linkage"` arm of `symbols_of` fails the fourth (the `weak` fn reads clean);
//! making `Linkage::carried` true for every value fails the second.

use blaze_expand::seen::SeenRoot;
use blaze_id::{ContentId, CrateItemKey};
use blaze_zir::body::AttrMeta;
use blaze_own::Alloc;
use blaze_scope::crate_env::{CrateEnv, EnvFacts};
use blaze_scope::graph::Sysroot;
use blaze_scope::resolve::{CrateInput, Names, SourceTexts, resolve_crates};
use blaze_scope::task::Serial;
use blaze_surface::Edition;
use blaze_unit_graph::{Implicit, Prelude, StdIs};

use super::{Front2Refusal, Linkage, LinkageRefused, linkage_of};

#[test]
fn carried_values_are_honoured() {
    assert_eq!(linkage_of(AttrMeta::KeyValue, " \"external\""), Ok(Linkage::External));
    assert_eq!(linkage_of(AttrMeta::KeyValue, "\"extern_weak\""), Ok(Linkage::ExternWeak));
    assert_eq!(linkage_of(AttrMeta::KeyValue, "r\"extern_weak\""), Ok(Linkage::ExternWeak));
    assert_eq!(linkage_of(AttrMeta::KeyValue, "r#\"external\"#"), Ok(Linkage::External));
    assert_eq!(linkage_of(AttrMeta::KeyValue, "\"\\x65xtern_weak\""), Ok(Linkage::ExternWeak));
    assert_eq!(linkage_of(AttrMeta::KeyValue, "\"\\u{65}xternal\""), Ok(Linkage::External));
    assert_eq!(linkage_of(AttrMeta::KeyValue, "\"\\x77eak\""), Err(LinkageRefused::Unsupported { value: Linkage::Weak }));
    std::println!("linkage: external and extern_weak (including escaped string literals) are read");
}

#[test]
fn values_blaze_does_not_carry_are_refused_by_name() {
    let refused = [Linkage::AvailableExternally, Linkage::Common, Linkage::Internal, Linkage::LinkOnce, Linkage::LinkOnceOdr, Linkage::Weak, Linkage::WeakOdr];
    assert!(Linkage::ALL.into_iter().filter(|l| !l.carried()).eq(refused), "the values blaze does not carry");
    for value in refused {
        let args = std::format!("\"{}\"", value.written());
        assert_eq!(linkage_of(AttrMeta::KeyValue, &args), Err(LinkageRefused::Unsupported { value }), "{args}");
    }
    let said = std::format!("{}", LinkageRefused::Unsupported { value: Linkage::Weak });
    assert!(said.starts_with("`#[linkage = \"weak\"]` is not supported yet"), "{said}");
    std::println!("linkage: the seven definition linkages are refused by name");
}

#[test]
fn unknown_and_malformed_values_are_refused() {
    assert_eq!(linkage_of(AttrMeta::KeyValue, "\"private\""), Err(LinkageRefused::Unknown { written: "private".into() }));
    assert_eq!(linkage_of(AttrMeta::KeyValue, "\"wek\""), Err(LinkageRefused::Unknown { written: "wek".into() }));
    for (meta, bad) in [
        (AttrMeta::Tokens, "(\"weak\")"),
        (AttrMeta::Path, ""),
        (AttrMeta::Unsafe, "\"weak\""),
        (AttrMeta::KeyValue, "weak"),
        (AttrMeta::KeyValue, "1"),
        (AttrMeta::KeyValue, "\"weak"),
        (AttrMeta::KeyValue, ""),
        (AttrMeta::KeyValue, "r#\"weak\""),
        (AttrMeta::KeyValue, "\""),
        (AttrMeta::KeyValue, "\"a\" \"b\""),
    ] {
        assert!(matches!(linkage_of(meta, bad), Err(LinkageRefused::Malformed { .. })), "({meta:?}, {bad:?}): {:?}", linkage_of(meta, bad));
    }
    std::println!("linkage: unknown and malformed values are refused");
}

const ROOT: &str = "/linkage/src/lib.rs";

struct OneCrate {
    text: &'static str,
    env: CrateEnv<'static>,
}

impl SourceTexts<'static> for OneCrate {
    fn read(&self, krate: usize, path: &str) -> Option<&'static str> {
        (krate == 0 && path == ROOT).then_some(self.text)
    }

    fn crate_env(&self, krate: usize) -> Option<&CrateEnv<'static>> {
        (krate == 0).then_some(&self.env)
    }
}

fn a() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

/// `text` solved as a `no_core` crate named `crate_name` (as ring_in_body_tests.rs `solved` does ring).
fn solved_as(crate_name: &'static str, text: &str) -> &'static Names<'static> {
    let text: &'static str = std::boxed::Box::leak(std::format!("#![no_core]\n{text}").into_boxed_str());
    let facts = EnvFacts {
        crate_name,
        package: Some((crate_name, "0.1.0")),
        bin: None,
        seen: SeenRoot::Package,
        read_folder: "/linkage/",
        build_script: false,
        script: None,
        test_or_bench: false,
        bin_exes: blaze_scope::crate_env::BinNames::NONE,
        meta: None,
    };
    let sources = OneCrate { text, env: CrateEnv::of(facts, a()).unwrap_or_else(|e| panic!("the crate's environment: {e:?}")) };
    let input = CrateInput {
        name: crate_name,
        key: CrateItemKey(ContentId::of("blaze-ladder linkage test crate", crate_name.as_bytes())),
        edition: Edition::E2021,
        implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false },
        root: ROOT,
        shown_from: "/linkage/",
        features: &[],
        deps: &[],
        cfg: &[],
        script: None,
    };
    let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "the test's frame");
    let frame: &'static blaze_mem::Frame = blaze_own::Box::leak_static(blaze_own::Box::new_in(frame, a()));
    let bump = frame.alloc(blaze_own::Erased::new(frame)).bump();
    let names = resolve_crates(&[input], Sysroot::default(), &sources, &Serial, bump).unwrap_or_else(|e| panic!("resolve_crates: {e}"));
    blaze_own::Box::leak_static(blaze_own::Box::new_in(names, a()))
}

/// `text` solved as a `no_core` crate `linkage` (as ring_in_body_tests.rs `solved` does ring).
fn solved(text: &str) -> &'static Names<'static> {
    solved_as("linkage", text)
}

/// `symbols_of` of the item named `name`, as tabled.rs and lazy/fill.rs ask it of a library fn.
fn symbols(names: &'static Names<'static>, name: &str) -> Result<super::Symbols, Front2Refusal> {
    let item = names.crates()[0].tables.texts.values().find(|(t, _)| t.name == Some(name)).map(|(t, _)| *t).unwrap_or_else(|| panic!("no item `{name}`"));
    super::symbols_of(names, item.key, item.key, item.text, name, blaze_own::testing::heap().alloc())
}

#[test]
fn a_fn_s_linkage_is_read_by_symbols_of() {
    let names = solved(
        "#[linkage = \"weak\"] pub fn weak_def() {}\n\
         #[linkage = \"linkonce_odr\"] pub fn once_def() {}\n\
         #[linkage = \"extern_weak\"] pub fn weak_ref() {}\n\
         #[linkage = \"external\"] pub fn plain_def() {}\n\
         #[linkage(\"weak\")] pub fn bad_tokens() {}\n\
         #[linkage] pub fn bad_bare() {}\n\
         #[linkage = 1] pub fn bad_int() {}\n\
         #[linkage = \"private\"] pub fn bad_unknown() {}\n\
         extern \"C\" { #[link_name = \"c_opt_fn\"] fn opt_fn(); }\n",
    );
    for (name, value) in [("weak_def", Linkage::Weak), ("once_def", Linkage::LinkOnceOdr)] {
        match symbols(names, name) {
            Err(Front2Refusal::Linkage { item, refused: LinkageRefused::Unsupported { value: v } }) => {
                assert_eq!((&*item, v), (name, value));
            }
            Err(other) => panic!("`{name}`: {other:?}"),
            Ok(_) => panic!("`{name}`: `#[linkage = \"{}\"]` read as no attribute", value.written()),
        }
    }
    let weak_ref = symbols(names, "weak_ref").unwrap_or_else(|e| panic!("weak_ref: {e:?}"));
    assert!(weak_ref.extern_weak, "`extern_weak` is reported for the fn forms to refuse");
    let plain = symbols(names, "plain_def").unwrap_or_else(|e| panic!("plain_def: {e:?}"));
    assert!(!plain.extern_weak, "`external` is what the fn already is");
    for name in ["bad_tokens", "bad_bare", "bad_int"] {
        match symbols(names, name) {
            Err(Front2Refusal::Linkage { item, refused: LinkageRefused::Malformed { .. } }) => assert_eq!(&*item, name),
            Err(other) => panic!("`{name}` expected Malformed, got {other:?}"),
            Ok(_) => panic!("`{name}` expected Malformed, got Ok"),
        }
    }
    match symbols(names, "bad_unknown") {
        Err(Front2Refusal::Linkage { item, refused: LinkageRefused::Unknown { written } }) => {
            assert_eq!((&*item, &*written), ("bad_unknown", "private"));
        }
        Err(other) => panic!("`bad_unknown` expected Unknown, got {other:?}"),
        Ok(_) => panic!("`bad_unknown` expected Unknown, got Ok"),
    }
    // CONTROL: `#[link_name = ".."]` stays read on a foreign fn.
    let opt = symbols(names, "opt_fn").unwrap_or_else(|e| panic!("opt_fn: {e:?}"));
    assert_eq!(opt.link_name.as_deref(), Some("c_opt_fn"));
    std::println!("linkage: symbols_of refuses weak/linkonce_odr/malformed/unknown by name, reports extern_weak, reads external and link_name");
}

#[test]
fn compiler_builtins_weak_linkage_is_accepted_while_other_linkages_still_refuse() {
    let names = solved_as(
        "compiler_builtins",
        "#[unsafe(no_mangle)] #[linkage = \"weak\"] pub extern \"C\" fn __rust_enable_lse() {}\n\
         #[linkage = \"linkonce_odr\"] pub fn bad_once() {}\n",
    );
    let lse = symbols(names, "__rust_enable_lse").unwrap_or_else(|e| panic!("__rust_enable_lse: {e:?}"));
    assert_eq!(lse.export.as_deref(), Some("__rust_enable_lse"));
    assert!(!lse.extern_weak);
    match symbols(names, "bad_once") {
        Err(Front2Refusal::Linkage { item, refused: LinkageRefused::Unsupported { value: Linkage::LinkOnceOdr } }) => {
            assert_eq!(&*item, "bad_once");
        }
        Err(other) => panic!("expected LinkOnceOdr refusal in compiler_builtins, got {other:?}"),
        Ok(_) => panic!("expected LinkOnceOdr refusal in compiler_builtins, got Ok"),
    }
}

#[test]
fn macro_and_cfg_attr_extern_weak_linkage_preserve_key_value_meta() {
    let names = solved(
        "#![feature(decl_macro, linkage)]\n\
         macro_rules! weak_lit {\n\
             ($name:ident) => {\n\
                 unsafe extern \"C\" {\n\
                     #[linkage = \"extern_weak\"]\n\
                     static $name: *const u8;\n\
                 }\n\
             };\n\
         }\n\
         macro_rules! weak_meta_lit {\n\
             ($name:ident, $l:literal) => {\n\
                 unsafe extern \"C\" {\n\
                     #[linkage = $l]\n\
                     static $name: *const u8;\n\
                 }\n\
             };\n\
         }\n\
         pub(crate) macro weak_decl($name:ident) {\n\
             unsafe extern \"C\" {\n\
                 #[linkage = \"extern_weak\"]\n\
                 static $name: *const u8;\n\
             }\n\
         }\n\
         weak_lit!(from_macro_rules_lit);\n\
         weak_meta_lit!(from_macro_rules_meta, \"extern_weak\");\n\
         weak_decl!(from_decl_macro);\n\
         unsafe extern \"C\" {\n\
             #[cfg_attr(all(), linkage = \"extern_weak\")]\n\
             static from_cfg_attr_on: *const u8;\n\
             #[cfg_attr(any(), linkage = \"private\")]\n\
             static from_cfg_attr_off: *const u8;\n\
         }\n",
    );
    for name in ["from_macro_rules_lit", "from_macro_rules_meta", "from_decl_macro", "from_cfg_attr_on"] {
        let sym = symbols(names, name).unwrap_or_else(|e| panic!("`{name}` should parse `#[linkage = \"extern_weak\"]`: {e:?}"));
        assert!(sym.extern_weak, "`{name}` must carry extern_weak linkage");
    }
    let off = symbols(names, "from_cfg_attr_off").unwrap_or_else(|e| panic!("`from_cfg_attr_off`: {e:?}"));
    assert!(!off.extern_weak, "cfg-disabled linkage must not set extern_weak");
}
