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
use blaze_lower::AttrMeta;
use blaze_own::Alloc;
use blaze_scope::crate_env::{CrateEnv, EnvFacts};
use blaze_scope::graph::Sysroot;
use blaze_scope::resolve::{CrateInput, Names, SourceTexts, resolve_crates};
use blaze_scope::task::Serial;
use blaze_surface::Edition;
use blaze_unit_graph::{Implicit, Prelude, StdIs};

use super::{Front2Refusal, Linkage, LinkageRefused, linkage_of, linkage_of_for};

#[test]
fn carried_values_are_honoured() {
    assert_eq!(linkage_of(AttrMeta::KeyValue, " \"external\""), Ok(Linkage::External));
    assert_eq!(linkage_of(AttrMeta::KeyValue, "\"extern_weak\""), Ok(Linkage::ExternWeak));
    assert_eq!(linkage_of(AttrMeta::KeyValue, "r\"extern_weak\""), Ok(Linkage::ExternWeak));
    assert_eq!(linkage_of(AttrMeta::KeyValue, "r#\"external\"#"), Ok(Linkage::External));
    assert_eq!(linkage_of(AttrMeta::KeyValue, "\"\\x65xtern_weak\""), Ok(Linkage::ExternWeak));
    assert_eq!(linkage_of(AttrMeta::KeyValue, "\"\\u{65}xternal\""), Ok(Linkage::External));
    assert_eq!(linkage_of_for(AttrMeta::KeyValue, "\"weak\"", true), Ok(Linkage::Weak));
    assert_eq!(linkage_of_for(AttrMeta::KeyValue, "\"\\x77eak\"", true), Ok(Linkage::Weak));
    assert_eq!(linkage_of_for(AttrMeta::KeyValue, "\"\\u{77}eak\"", true), Ok(Linkage::Weak));
    assert_eq!(linkage_of(AttrMeta::KeyValue, "\"\\x77eak\""), Err(LinkageRefused::Unsupported { value: Linkage::Weak }));
    std::println!("linkage: external and extern_weak (including escaped string literals) are read (and weak on wasm64)");
}

#[test]
fn values_blaze_does_not_carry_are_refused_by_name() {
    let refused = [Linkage::AvailableExternally, Linkage::Common, Linkage::Internal, Linkage::LinkOnce, Linkage::LinkOnceOdr, Linkage::Weak, Linkage::WeakOdr];
    assert!(Linkage::ALL.into_iter().filter(|l| !l.carried()).eq(refused), "the values blaze does not carry on native");
    for value in refused {
        let args = std::format!("\"{}\"", value.written());
        assert_eq!(linkage_of(AttrMeta::KeyValue, &args), Err(LinkageRefused::Unsupported { value }), "{args}");
        if value == Linkage::Weak {
            assert_eq!(linkage_of_for(AttrMeta::KeyValue, &args, true), Ok(Linkage::Weak), "{args} on wasm");
        } else {
            assert_eq!(linkage_of_for(AttrMeta::KeyValue, &args, true), Err(LinkageRefused::Unsupported { value }), "{args} on wasm");
        }
    }
    let said = std::format!("{}", LinkageRefused::Unsupported { value: Linkage::Weak });
    assert!(said.starts_with("`#[linkage = \"weak\"]` is not supported yet"), "{said}");
    std::println!("linkage: the seven definition linkages are refused by name on native (six on wasm)");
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

/// `text` solved as a `no_core` crate `linkage` with `cfg` atoms (as ring_in_body_tests.rs `solved` does ring).
fn solved_with_cfg(text: &str, cfg: &'static [(&'static str, Option<&'static str>)]) -> &'static Names<'static> {
    let text: &'static str = std::boxed::Box::leak(std::format!("#![no_core]\n{text}").into_boxed_str());
    let facts = EnvFacts {
        crate_name: "linkage",
        package: Some(("linkage", "0.1.0")),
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
        name: "linkage",
        key: CrateItemKey(ContentId::of("blaze-ladder linkage test crate", b"linkage")),
        edition: Edition::E2021,
        implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false },
        root: ROOT,
        shown_from: "/linkage/",
        features: &[],
        deps: &[],
        cfg,
        script: None,
    };
    let frame = blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer).expect("the test's frame");
    let frame: &'static blaze_mem::Frame = blaze_own::Box::leak_static(blaze_own::Box::new_in(frame, a()));
    let bump = frame.alloc(blaze_own::Erased::new(frame)).bump();
    let names = resolve_crates(&[input], Sysroot::default(), &sources, &Serial, bump).unwrap_or_else(|e| panic!("resolve_crates: {e}"));
    blaze_own::Box::leak_static(blaze_own::Box::new_in(names, a()))
}

fn solved(text: &str) -> &'static Names<'static> {
    solved_with_cfg(text, &[])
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
fn wasm64_honours_compiler_builtins_weak_linkage_while_wasm32_and_other_linkages_are_refused() {
    static WASM64_CFG: [(&str, Option<&str>); 4] = [
        ("target_family", Some("wasm")),
        ("target_arch", Some("wasm64")),
        ("target_os", Some("wasi")),
        ("target_env", Some("p1")),
    ];
    static WASM32_CFG: [(&str, Option<&str>); 4] = [
        ("target_family", Some("wasm")),
        ("target_arch", Some("wasm32")),
        ("target_os", Some("wasi")),
        ("target_env", Some("p1")),
    ];
    let src = "#[unsafe(no_mangle)]\n\
               #[cfg_attr(not(any(all(windows, target_env = \"gnu\"), target_os = \"cygwin\")), linkage = \"weak\")]\n\
               pub extern \"C\" fn round(x: f64) -> f64 { x }\n\
               #[linkage = \"linkonce_odr\"] pub fn once_def() {}\n";
    let names64 = solved_with_cfg(src, &WASM64_CFG);
    let round = symbols(names64, "round").unwrap_or_else(|e| panic!("wasm64 round: {e:?}"));
    assert_eq!(round.export.as_deref(), Some("round"));
    assert!(!round.extern_weak);
    match symbols(names64, "once_def") {
        Err(Front2Refusal::Linkage { item, refused: LinkageRefused::Unsupported { value: Linkage::LinkOnceOdr } }) => {
            assert_eq!(&*item, "once_def");
        }
        Err(other) => panic!("wasm64 `once_def` expected Unsupported(LinkOnceOdr), got {other:?}"),
        Ok(_) => panic!("wasm64 `once_def` expected Unsupported(LinkOnceOdr), got Ok"),
    }
    // Control: `wasm32-wasip1` has `target_family = "wasm"` but does NOT use the memory64 backend,
    // so `#[linkage = "weak"]` must still be refused honestly there.
    let names32 = solved_with_cfg(src, &WASM32_CFG);
    match symbols(names32, "round") {
        Err(Front2Refusal::Linkage { item, refused: LinkageRefused::Unsupported { value: Linkage::Weak } }) => {
            assert_eq!(&*item, "round");
        }
        Err(other) => panic!("wasm32 `round` expected Unsupported(Weak), got {other:?}"),
        Ok(_) => panic!("wasm32 `round` must refuse #[linkage = \"weak\"]"),
    }
    std::println!("linkage: wasm64 honours #[linkage = \"weak\"] on compiler_builtins::round; wasm32 and linkonce_odr are refused");
}
