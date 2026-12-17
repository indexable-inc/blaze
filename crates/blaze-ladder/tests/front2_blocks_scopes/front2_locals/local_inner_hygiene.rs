//! End-to-end tests for `#[macro_export(local_inner_macros)]` token hygiene (`Mark::local_inner` /
//! `TextMark::local_inner`) across `blaze-expand`, `blaze-scope`, `blaze-zir`, and `blaze-ladder`
//! (`front2::scoped::ScopedBy` + `check_body`).
//!
//! Covers:
//! - Positive 1 (`nix::ioctl_*` shape): `dep`'s `#[macro_export(local_inner_macros)]` item-level
//!   macro emits a `fn` whose body calls `wrapper!(inner_code!($x))` (nested inside macro args,
//!   forwarded through non-`local_inner_macros` `wrapper!`).
//! - Positive 2 (`prometheus::register_int_gauge!` shape): `dep`'s `#[macro_export(local_inner_macros)]`
//!   body-level macro calls `reg_inner!(opts!($x))` directly inside a caller `fn`, even when the
//!   caller defines a shadowing body-local `macro_rules! opts`.
//! - Negative control 1: the same macros WITHOUT `local_inner_macros` fail to resolve `wrapper` /
//!   `inner_code` / `opts` in the caller crate.
//! - Negative control 2: `::core::stringify!(opts!(1))` inside `local_inner_macros` still yields
//!   `"opts!(1)"` (no token rewriting to `$crate::opts!(1)`), and a caller-supplied argument
//!   `dep::pass_arg!(caller_mac!())` resolves `caller_mac!` in the caller crate (`TokenOrigin::Input`,
//!   `local_inner == false`), not `dep`.
//! - Negative control 3: a non-macro value/type path (`CallerTy`, `CALLER_VAL`) emitted by a
//!   `local_inner_macros` macro resolves in the caller crate, never `$crate::CallerTy` /
//!   `$crate::CALLER_VAL`.

use blaze_drive::key::{ABSENT, Key, Kind, Name};
use blaze_engine::{CellId, Made, Phase, Planned, SVec, Stage, Task};
use blaze_id::{ContentId, CrateItemKey, ItemKey};
use blaze_ladder::front2::project::BodyRef;
use blaze_ladder::front2::project_records::{Listing, list_with};
use blaze_ladder::front2::source::{Load, LoadedExpansion, Log, Records};
use blaze_ladder::front2::tables::recorder::{Recorder, RecorderOpts};
use blaze_ladder::front2::tables::task::{BodyFrame, BodyOut, Make, MakeRefused, SaidWhat, check_body};
use blaze_ladder::front2::tables::view::{Tables, TablesOpts};
use blaze_ladder::{Covariant, format_covariant};
use blaze_own::Alloc;
use blaze_own::cap::{String, Vec};
use blaze_scope::graph::{CrateId, Sysroot};
use blaze_scope::resolve::{CrateInput, Names, SourceTexts, aligned, resolve_crates};
use blaze_scope::task::Serial;
use blaze_scope::{items_record, names_record};
use blaze_surface::Edition;
use blaze_unit_graph::{Implicit, Prelude, StdIs};

const CORE: &str = r#"#![no_core]
#![feature(no_core, lang_items, rustc_attrs, decl_macro)]
pub mod marker {
    #[lang = "pointee_sized"]
    pub trait PointeeSized {}
    #[lang = "meta_sized"]
    pub trait MetaSized: PointeeSized {}
    #[lang = "sized"]
    pub trait Sized: MetaSized {}
    #[lang = "copy"]
    pub trait Copy {}
}
#[rustc_builtin_macro]
pub macro stringify($($t:tt)*) {
    /* compiler built-in */
}
pub mod prelude {
    pub mod v1 {
        pub use crate::marker::{Copy, Sized};
        pub use crate::stringify;
    }
    pub mod rust_2015 {
        pub use super::v1::*;
    }
    pub mod rust_2018 {
        pub use super::v1::*;
    }
    pub mod rust_2021 {
        pub use super::v1::*;
    }
    pub mod rust_2024 {
        pub use super::v1::*;
    }
}
"#;

const DEP: &str = r#"#![no_std]

// Types/consts in `dep` that MUST NOT capture non-macro paths emitted by `local_inner_macros`.
pub type CallerTy = bool;
pub const CALLER_VAL: bool = false;

// Incompatible `caller_mac` in `dep` (bool) vs `app` (u32) to prove caller arguments resolve in `app`.
#[macro_export]
macro_rules! caller_mac {
    () => {
        false
    };
}

// Positive 1 helpers (`nix::ioctl_*` -> `convert_ioctl_res!` -> `request_code_*`).
#[macro_export]
macro_rules! wrapper {
    ($e:expr) => {
        $e + 1u32
    };
}

#[macro_export]
macro_rules! inner_code {
    ($x:expr) => {
        $x
    };
}

#[macro_export(local_inner_macros)]
macro_rules! ioctl_like {
    ($name:ident, $x:expr) => {
        pub fn $name() -> u32 {
            wrapper!(inner_code!($x))
        }
    };
}

// Negative control 1a: identical to `ioctl_like!` WITHOUT `local_inner_macros`.
#[macro_export]
macro_rules! ioctl_no_local {
    ($name:ident, $x:expr) => {
        pub fn $name() -> u32 {
            wrapper!(inner_code!($x))
        }
    };
}

// Positive 2 helpers (`prometheus::register_int_gauge!` -> `opts!`).
#[macro_export]
macro_rules! opts {
    ($x:expr) => {
        $x
    };
}

#[macro_export]
macro_rules! reg_inner {
    ($v:expr) => {
        $v + 2u32
    };
}

#[macro_export(local_inner_macros)]
macro_rules! reg {
    ($x:expr) => {
        reg_inner!(opts!($x))
    };
}

// Negative control 1b: identical to `reg!` WITHOUT `local_inner_macros`.
#[macro_export]
macro_rules! reg_no_local {
    ($x:expr) => {
        reg_inner!(opts!($x))
    };
}

// Negative control 2a: `stringify!(opts!(1))` inside `local_inner_macros` must yield `"opts!(1)"`.
#[macro_export(local_inner_macros)]
macro_rules! str_check {
    () => {
        ::core::stringify!(opts!(1))
    };
}

// Negative control 2b: caller-supplied argument forwarded into `wrapper!($e)`.
#[macro_export(local_inner_macros)]
macro_rules! pass_arg {
    ($e:expr) => {
        wrapper!($e)
    };
}

// Negative control 3: non-macro value/type paths must resolve in caller, NOT `$crate`.
#[macro_export(local_inner_macros)]
macro_rules! emit_val {
    ($name:ident) => {
        pub fn $name() -> CallerTy {
            CALLER_VAL
        }
    };
}
"#;

const APP: &str = r#"#![no_std]

pub type CallerTy = u32;
pub const CALLER_VAL: u32 = 5u32;

macro_rules! caller_mac {
    () => {
        99u32
    };
}

// Positive 1: item-level `local_inner_macros` macro emitting fn body calling `wrapper!(inner_code!(41))`.
dep::ioctl_like!(pos1_ioctl, 41u32);

// Positive 2: direct body-level `local_inner_macros` macro calling `reg_inner!(opts!(7u32))`,
// even with a body-local `macro_rules! opts` of incompatible type (`bool`).
pub fn pos2_reg() -> u32 {
    macro_rules! opts {
        ($x:expr) => {
            true
        };
    }
    dep::reg!(7u32)
}

// Negative control 1a: item-level macro WITHOUT `local_inner_macros` cannot resolve `wrapper!`.
dep::ioctl_no_local!(neg1_ioctl_no_local, 41u32);

// Negative control 1b: body-level macro WITHOUT `local_inner_macros` cannot resolve `reg_inner!` / `opts!`.
pub fn neg1_reg_no_local() -> u32 {
    dep::reg_no_local!(7u32)
}

// Negative control 2a: `stringify!(opts!(1))` inside `local_inner_macros` yields `"opts!(1)"`.
pub fn neg2_stringify() -> &'static str {
    dep::str_check!()
}

// Negative control 2b: caller-supplied `caller_mac!()` resolves in `app` (`u32`), not `dep` (`bool`).
pub fn neg2_caller_arg() -> u32 {
    dep::pass_arg!(caller_mac!())
}

// Negative control 3: non-macro paths (`CallerTy`, `CALLER_VAL`) resolve in `app` (`u32`), not `dep` (`bool`).
dep::emit_val!(neg3_non_macro_paths);

// Same-crate `#[macro_export(local_inner_macros)]` invoked inside a fn body with a shadowing
// body-local `macro_rules! same_crate_helper` (incompatible type `bool`) must resolve to the
// crate root's `#[macro_export] macro_rules! same_crate_helper` (`u32`).
#[macro_export]
macro_rules! same_crate_helper {
    ($x:expr) => {
        $x + 10u32
    };
}

#[macro_export(local_inner_macros)]
macro_rules! same_crate_outer {
    ($x:expr) => {
        same_crate_helper!($x)
    };
}

pub fn pos3_same_crate_local_inner_over_body_shadow() -> u32 {
    macro_rules! same_crate_helper {
        ($x:expr) => {
            true
        };
    }
    same_crate_outer!(32u32)
}
"#;

const APP_AT: usize = 0;
const DEP_AT: usize = 1;
const CORE_AT: usize = 2;
const LANG: &[usize] = &[APP_AT, DEP_AT, CORE_AT];

struct Texts;

impl SourceTexts<'static> for Texts {
    fn read(&self, krate: usize, path: &str) -> Option<&'static str> {
        match (krate, path) {
            (APP_AT, "/app/lib.rs") => Some(APP),
            (DEP_AT, "/dep/lib.rs") => Some(DEP),
            (CORE_AT, "/core/lib.rs") => Some(CORE),
            _ => None,
        }
    }
}

fn a() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

fn input(name: &'static str, root: &'static str, deps: &'static [(&'static str, usize)]) -> CrateInput<'static> {
    CrateInput {
        name,
        key: CrateItemKey(ContentId::of("blaze-ladder local_inner hygiene", name.as_bytes())),
        edition: Edition::E2021,
        implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false },
        root,
        shown_from: "/",
        features: &[],
        deps,
        cfg: &[],
        script: None,
    }
}

#[derive(Clone, Copy)]
struct CrateRecords {
    names: &'static [u8],
    items: &'static [u8],
    files: &'static [(&'static str, &'static str)],
    expansions: &'static [(ItemKey, (&'static str, Option<&'static [u8]>))],
}

struct Kept(&'static [CrateRecords]);

impl Load<'static> for Kept {
    fn names(&self, krate: usize) -> Option<&'static [u8]> {
        Some(self.0.get(krate)?.names)
    }

    fn items(&self, krate: usize) -> Option<&'static [u8]> {
        Some(self.0.get(krate)?.items)
    }

    fn file(&self, krate: usize, path: blaze_scope::package_path::PackagePath<'_>) -> Option<&'static str> {
        self.0.get(krate)?.files.iter().find(|(p, _)| *p == path.as_str()).map(|(_, t)| *t)
    }

    fn expansion(&self, krate: usize, call: ItemKey) -> Option<LoadedExpansion<'static>> {
        let &(_, (text, origins)) = self.0.get(krate)?.expansions.iter().find(|(k, _)| *k == call)?;
        let origins = origins.and_then(|b| blaze_scope::expansion_origins::split(b).ok());
        Some(LoadedExpansion { text, origins })
    }
}

fn build_records() -> (&'static Names<'static>, &'static Records<'static>) {
    let crates = [
        input("app", "/app/lib.rs", &[("dep", DEP_AT), ("core", CORE_AT)]),
        input("dep", "/dep/lib.rs", &[("core", CORE_AT)]),
        input("core", "/core/lib.rs", &[]),
    ];
    let sysroot = Sysroot { core: Some(CrateId(crate::must_ok(u32::try_from(CORE_AT), "crate index"))), alloc: None, std: None, proc_macro: None, bstd: None };
    let bump = blaze_own::testing::bump();
    let names: &'static Names<'static> = bump.alloc_val(
        resolve_crates(&crates, sysroot, &Texts, &Serial, bump).unwrap_or_else(|e| panic!("resolve_crates: {e}")),
    );
    let g = a();
    // Only borrowed record data goes in the bump. The scratch owners stay on the stack.
    let mut kept = Covariant::new(Vec::new(), g);
    let mut keys = Covariant::new(Vec::new(), g);
    let mut crate_names = Covariant::new(Vec::new(), g);
    with alloc = g {
        for c in names.crates() {
            let mut files = Covariant::new(Vec::new(), g);
            for f in c.files.iter() {
                files.push((&*bump.alloc_str(f.package.as_str()), f.text));
            }
            let mut expansions = Covariant::new(Vec::new(), g);
            for (call, e) in c.expansions.iter() {
                if let Some(m) = e.made {
                    let text: &'static str = bump.alloc_str(m.text);
                    let origins = m.origins.ok().map(|b| &*bump.alloc_slice_copy(b));
                    expansions.push((*call, (text, origins)));
                }
            }
            kept.push(CrateRecords {
                names: aligned(&names_record::encode(blaze_own::testing::arena(), c).unwrap_or_else(|e| panic!("names record of `{}`: {e:?}", c.name)), bump),
                items: aligned(&items_record::encode(c, g).unwrap_or_else(|e| panic!("items record of `{}`: {e:?}", c.name)), bump),
                files: bump.alloc_slice_copy(&files),
                expansions: bump.alloc_slice_copy(&expansions),
            });
            keys.push(c.key);
            crate_names.push(c.name);
        }
    }
    let crate_names: &'static [&'static str] = bump.alloc_slice_copy(&crate_names);
    let keys: &'static [CrateItemKey] = bump.alloc_slice_copy(&keys);
    let kept: &'static Kept = bump.alloc_val(Kept(bump.alloc_slice_copy(&kept)));
    let frame: &'static blaze_mem::Frame = bump.alloc_val(crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "frame"));
    let log: &'static Log<'static> = bump.alloc_val(Log::new(crate_names, g));
    let records: &'static Records<'static> = bump.alloc_val(Records::new(keys, kept, log, frame, g));
    (names, records)
}

struct NoEdit;

impl<'a> Make<'a> for NoEdit {
    fn make(&self, want: &CellId, _made: &mut SVec<'a, Made<'a>>) -> Result<ContentId, MakeRefused> {
        let text = format_covariant(a(), format_args!("{want:?}"));
        Ok(ContentId::of("blaze-ladder local_inner cell", text.as_bytes()))
    }
}

fn run_body(records: &'static Records<'static>, key: ItemKey) -> BodyOut<'static> {
    let g = a();
    let unused = Recorder::new(RecorderOpts { alloc: g });
    let tables = Tables::new(TablesOpts { records, impls: None, lang_crates: LANG, reads: &unused });
    let frame: &'static blaze_mem::Frame = blaze_own::testing::bump().alloc_val(crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "body frame"));
    let body = BodyFrame {
        frame,
        alloc: a(),
        plant_drop: None,
        cost: None,
        needs: blaze_ladder::front2::heads::NeedsMet::All,
        heads: None,
        sources: None,
        goals: None,
        prepared: None,
        front: None,
        body_scopes: None,
    };
    let task = Task {
        planned: Planned { name: Name::new(Kind::BodyCheck, key.0), phase: Phase::new(Stage::Bodies, 0), source: ABSENT, file: Name::new(Kind::FileItems, ABSENT) },
        key: Key(ABSENT),
    };
    check_body(tables, &task, &body, &NoEdit, blaze_own::testing::heap().shared()).unwrap_or_else(|e| panic!("body task {key:x}: {e}"))
}

fn fn_key(names: &'static Names<'static>, records: &'static Records<'static>, name: &str) -> ItemKey {
    for listed in list_with(records, Listing::FnsAndInitializers, a()).iter() {
        if let BodyRef::Free(k) = listed.body {
            if names.item_text(k).is_some_and(|item| item.name == Some(name)) {
                return k;
            }
        }
    }
    panic!("function `{name}` not found in app");
}

fn issues(out: &BodyOut<'_>) -> Covariant<'static, Vec<Covariant<'static, String>>> {
    let g = a();
    let mut rows = Covariant::new(Vec::new(), g);
    with alloc = g {
        for s in out.said.iter() {
            rows.push(format_covariant(g, format_args!("{:?}: {}", s.what, s.words.as_str())));
        }
    }
    rows
}

struct NoCfg;
impl blaze_zir::body::Cfg for NoCfg {
    fn atom(&mut self, _: &str, _: Option<&str>) -> blaze_zir::body::CfgAnswer {
        blaze_zir::body::CfgAnswer::No
    }
}

struct NoVals;
impl blaze_zir::body::ValueNames for NoVals {
    fn value_name(&mut self, _: &str) -> blaze_zir::body::ValueName {
        blaze_zir::body::ValueName::Nothing
    }
}

struct NoHost;
impl blaze_expand::ExpandCx for NoHost {
    fn env(&self, _: &str) -> Result<Option<&str>, blaze_expand::HostError> {
        Ok(None)
    }
    fn cfg(&self, _: &blaze_expand::TokenStream<'_>) -> Result<bool, blaze_expand::HostError> {
        Ok(false)
    }
    fn include(&self, _: &str, _: blaze_expand::IncludeAs) -> Result<blaze_expand::Included<'_>, blaze_expand::HostError> {
        Ok(blaze_expand::Included::Missing)
    }
    fn place(&self, _: blaze_expand::PlaceOf) -> Result<blaze_expand::Place<'_>, blaze_expand::HostError> {
        Ok(blaze_expand::Place::Number(1))
    }
    fn run_proc_macro<'a>(
        &self,
        _: &blaze_expand::MacroDefinition<'_>,
        _: blaze_expand::ProcCall<'_>,
        _: Alloc<'a>,
    ) -> Result<blaze_expand::Produced<'a>, blaze_expand::HostError> {
        Err(blaze_expand::HostError { ask: blaze_expand::HostAsk::ProcMacro, why: blaze_expand::HostWhy::Refused })
    }
}

#[test]
fn local_inner_macros_token_hygiene_positives_and_negative_controls() {
    let (names, records) = build_records();
    assert!(names.notes(APP_AT).is_empty(), "app resolve notes: {:?}", names.notes(APP_AT));
    assert!(names.notes(DEP_AT).is_empty(), "dep resolve notes: {:?}", names.notes(DEP_AT));

    // Positive 1 (`nix::ioctl_*` -> `wrapper!(inner_code!(41u32))`): clean!
    let pos1 = run_body(records, fn_key(names, records, "pos1_ioctl"));
    assert!(issues(&pos1).is_empty(), "pos1_ioctl must check clean, got: {:?}", issues(&pos1));

    // Positive 2 (`prometheus::register_int_gauge!` -> `reg_inner!(opts!(7u32))`): clean even with caller local `opts!`!
    let pos2 = run_body(records, fn_key(names, records, "pos2_reg"));
    assert!(issues(&pos2).is_empty(), "pos2_reg must check clean, got: {:?}", issues(&pos2));

    // Negative control 1a & 1b: WITHOUT `local_inner_macros`, bare calls to `dep`'s macros MUST fail to resolve!
    let neg1a = run_body(records, fn_key(names, records, "neg1_ioctl_no_local"));
    assert!(
        neg1a.said.iter().any(|s| matches!(s.what, SaidWhat::NotChecked { .. })),
        "neg1_ioctl_no_local must fail without local_inner_macros, got: {:?}",
        issues(&neg1a)
    );
    let neg1b = run_body(records, fn_key(names, records, "neg1_reg_no_local"));
    assert!(
        neg1b.said.iter().any(|s| matches!(s.what, SaidWhat::NotChecked { .. })),
        "neg1_reg_no_local must fail without local_inner_macros, got: {:?}",
        issues(&neg1b)
    );

    // Negative control 2a: `::core::stringify!(opts!(1))` inside `local_inner_macros` checks clean
    // AND produces `"opts!(1)"` (never `"$crate::opts!(1)"` or `"crate::opts!(1)"`).
    let neg2a_key = fn_key(names, records, "neg2_stringify");
    let neg2a = run_body(records, neg2a_key);
    assert!(issues(&neg2a).is_empty(), "neg2_stringify must check clean, got: {:?}", issues(&neg2a));
    // Verify the exact stringified literal text through `blaze-zir` + `ScopedBy`.
    {
        let alloc = a();
        let item = crate::must_some(names.item_text(neg2a_key), "neg2_stringify item text");
        let scoped = blaze_ladder::front2::scoped::ScopedBy { names: records, module: item.module, prepared: None, blocks: None };
        let mut expand = blaze_zir::body::by_name::ByName::with_names(&scoped, NoHost, alloc);
        let lowered = blaze_zir::body::lower_body_expanding(item.text, Edition::E2021, &mut NoCfg, &mut NoVals, &mut expand, alloc)
            .unwrap_or_else(|e| panic!("neg2_stringify lower: {e:?}"));
        assert!(expand.findings().is_empty(), "neg2_stringify findings: {:?}", expand.findings());
        let view = lowered.view();
        let mut lits = Covariant::new(Vec::new(), alloc);
        for i in 0..crate::must_ok(u32::try_from(view.exprs.len()), "exprs fit u32") {
            let id = blaze_zir::body::ExprId(i);
            if matches!(view.expr(id), Ok(blaze_zir::body::Expr::Lit(blaze_zir::body::Lit::Str))) {
                let r = crate::must_ok(view.expr_range(id), "expr range");
                with alloc = alloc {
                    lits.push(crate::must_ok(view.text_at(r), "str lit text"));
                }
            }
        }
        assert_eq!(lits.as_slice(), ["\"opts! (1)\""], "stringify! must yield \"opts! (1)\" (not $crate::opts!(1) or crate::opts!(1))");
    }

    // Negative control 2b: caller argument `dep::pass_arg!(caller_mac!())` resolves `caller_mac!`
    // in `app` (`u32`), NOT `dep` (`bool`)!
    let neg2b = run_body(records, fn_key(names, records, "neg2_caller_arg"));
    assert!(issues(&neg2b).is_empty(), "neg2_caller_arg must resolve caller_mac! in app (u32), got: {:?}", issues(&neg2b));

    // Negative control 3: non-macro paths (`CallerTy`, `CALLER_VAL`) resolve in `app` (`u32`), NOT `dep` (`bool`)!
    let neg3 = run_body(records, fn_key(names, records, "neg3_non_macro_paths"));
    assert!(issues(&neg3).is_empty(), "neg3_non_macro_paths must resolve CallerTy/CALLER_VAL in app (u32), got: {:?}", issues(&neg3));

    // Same-crate `#[macro_export(local_inner_macros)]` resolves at crate root (`u32`), not body-local shadow (`bool`).
    let pos3 = run_body(records, fn_key(names, records, "pos3_same_crate_local_inner_over_body_shadow"));
    assert!(issues(&pos3).is_empty(), "pos3_same_crate_local_inner_over_body_shadow must resolve at crate root, got: {:?}", issues(&pos3));
}
