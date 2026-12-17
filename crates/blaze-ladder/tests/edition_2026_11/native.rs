//! Follow the written grants through the outline, test discovery and native ABI.

use super::assertions::{must_err, must_ok, must_some};
use blaze_build::abi::Pass;
use blaze_build::{CapabilityParam, EntryReturn, HostCapability, HostEntry, ParamPassing, build_native_entry};
use blaze_id::{ContentId, CrateItemKey};
use blaze_ladder::Covariant;
use blaze_ladder::crates::{program_implicit, syntax_of};
use blaze_ladder::front2::heads::CrateCfg;
use blaze_lir::func::{RefKind, SigId};
use blaze_lir::{Builder, Full, Op, Ty};
use blaze_scope::graph::{CrateId, Sysroot};
use blaze_scope::names::{Why, Written};
use blaze_scope::resolve::{CrateInput, Names, SourceTexts, aligned, resolve_crates};
use blaze_scope::task::Serial;
use blaze_scope::tests_record::{TestsRecord, encode};
use blaze_surface::{Namespace, PathKind};
use blaze_zir::body::{Param, head};
use blaze_zir::{ItemIdx, lower_file};
use edition::{BlazeEdition, PackageEdition};

const BLAZE: BlazeEdition = BlazeEdition::Blaze2026_11;
const APP: &str = "
    fn main() using (alloc, out) {}
    #[blaze::test] fn f() using (alloc) {}
    #[blaze::test] fn typed() using alloc: Alloc<'_> {}
";

// Leave the edition module empty so only the resolver can supply its exports.
const BSTD: &str = "#![no_std]
    pub mod prelude { pub mod blaze_2026_11 {} }
    pub mod cap {
        pub struct Vec; pub struct String; pub struct Box; pub struct Map;
        pub struct Set; pub struct Soa; pub struct OrderMap; pub struct OrderSet;
        pub struct Alloc;
    }
    pub mod cx { pub struct Cx; }
    pub mod fmt { pub fn println() {} pub fn print() {} pub fn format() {} }
    pub mod safety { pub struct RelPath; pub struct Url; }
";

struct Sources;

impl SourceTexts<'static> for Sources {
    fn read(&self, krate: usize, path: &str) -> Option<&'static str> {
        [
            ("/core.rs", "#![no_core] pub mod prelude { pub mod rust_2024 {} }"),
            ("/std.rs", "#![no_std] pub mod prelude { pub mod rust_2024 { pub struct Vec; } }"),
            ("/bstd.rs", BSTD),
            ("/app.rs", APP),
            ("/control.rs", "fn main() {}"),
        ].get(krate).filter(|(root, _)| *root == path).map(|(_, source)| *source)
    }
}

fn resolve() -> Names<'static> {
    let input = |name: &'static str, root: &'static str, manifest: &str| {
        let edition = must_ok(PackageEdition::of_manifest(manifest), "manifest edition");
        CrateInput {
            name,
            key: CrateItemKey(ContentId::of("native entry fixture", name.as_bytes())),
            edition: syntax_of(edition),
            implicit: program_implicit(edition),
            root,
            shown_from: "/",
            features: &[],
            deps: &[],
            cfg: &[],
            script: None,
        }
    };
    let inputs = [
        input("core", "/core.rs", "2024"),
        input("std", "/std.rs", "2024"),
        input("bstd", "/bstd.rs", "2024"),
        CrateInput { cfg: &[("test", None)], ..input("app", "/app.rs", BLAZE.manifest()) },
        input("control", "/control.rs", "2024"),
    ];
    let sys = Sysroot {
        core: Some(CrateId(0)), std: Some(CrateId(1)), bstd: Some(CrateId(2)), ..Sysroot::default()
    };
    must_ok(resolve_crates(&inputs, sys, &Sources, &Serial, blaze_own::testing::bump()), "resolve entries")
}

fn verify_wrapper<'a>(grants: impl Iterator<Item = &'a str>, main: bool) {
    let mut builder = Builder::<_, Full>::new_in(64, blaze_own::testing::heap().alloc());
    let user = builder.reference(RefKind::Func, 0);
    let finish = builder.reference(RefKind::Func, 1);
    let (entry, inputs, expected): (_, &[Ty], &[HostCapability]) = if main {
        let open = builder.reference(RefKind::Func, 2);
        (HostEntry::Main { open }, &[Ty::I32, Ty::PTR], &[HostCapability::Alloc, HostCapability::Out])
    } else {
        (HostEntry::Test, &[Ty::PTR], &[HostCapability::Alloc])
    };
    let adapters = [3, 4].map(|index| builder.reference(RefKind::Func, index));
    let mut requested = expected.iter().copied().zip(adapters);
    must_ok(build_native_entry(&mut builder, entry, user, EntryReturn::Unit, finish, grants, |param| {
        let (capability, adapter) = must_some(requested.next(), "unexpected native grant");
        assert_eq!(param, CapabilityParam { capability, passing: ParamPassing::ByVal });
        Ok((adapter, Pass::Ref))
    }), "build native wrapper");
    assert!(requested.next().is_none());
    let func = must_ok(builder.finish_checked(), "verify native wrapper");
    let view = func.view();
    must_ok(blaze_lir::verify(view), "verify wrapper control flow");
    let sig = view.sig(SigId(view.head.sig));
    assert!(sig.params.iter().map(|param| Ty(param.ty)).eq(inputs.iter().copied()));
    assert!(sig.rets.iter().map(|param| Ty(param.ty)).eq([Ty::I32]));
    let mut invokes = (0..view.len()).filter(|&i| view.op(i) == Op::Invoke);
    let mut call = view.operands(must_some(invokes.next(), "invoke user entry"));
    assert!(invokes.next().is_none());
    assert_eq!(call.reference(), user);
    assert_eq!(view.sig(call.sig()).params.len(), expected.len());
}

#[test]
fn native_main_and_discovered_tests_pass_grants_in_order() {
    let alloc = blaze_own::testing::heap().alloc();
    let file = with alloc = alloc {
        let zir = lower_file(APP.as_bytes(), BLAZE.rust(), BLAZE.default_extensions());
        Covariant::new(must_ok(zir, "lower entries"), alloc)
    };
    assert_eq!(file.view().outline().errors().count(), 0);
    assert!(!file.is_blaze_test(ItemIdx(0)));
    let mut cfg = CrateCfg::atoms_only(&[("test", None)]);
    for index in 0..3 {
        let signature = must_ok(file.lower_item_signature(index, &mut cfg, alloc), "native signature");
        let view = signature.view();
        assert!(view.diags.is_empty(), "{:?}", view.diags);
        let params = must_ok(view.rows(view.list(head::PARAMS)), "native parameters");
        let item = ItemIdx(must_ok(u32::try_from(index), "entry index"));
        let mut grants = must_some(file.using_capabilities(item), "entry grants");
        for &row in params {
            let param = must_ok(Param::decode(row), "native parameter");
            assert!(param.is_using && param.ty.is_some());
            let name = must_some(param.using_name, "capability name");
            assert_eq!(Some(must_ok(view.name_text(name), "grant spelling")), grants.next());
        }
        assert!(grants.next().is_none());
    }
    let names = resolve();
    let app = names.krate(3);
    let main = Written { kind: PathKind::Plain, segments: &["main"] };
    let written = must_ok(names.item_at(app.root, Namespace::Values, main, alloc), "native main");
    assert_eq!(written.krate, 3);
    assert!(app.tables.calls.is_empty());
    verify_wrapper(must_some(file.using_capabilities(ItemIdx(0)), "main grants"), true);

    let section = must_ok(encode(app, alloc), "encode native tests");
    assert!(section.refused.is_empty() && section.duplicated.is_empty());
    let bytes = aligned(&section.bytes, blaze_own::testing::bump());
    let tests = must_ok(TestsRecord::open(bytes), "open native tests");
    assert_eq!(tests.len(), 2);
    for (index, name) in [(1, "f"), (2, "typed")] {
        let item = ItemIdx(index);
        assert!(file.is_blaze_test(item));
        let row = must_some(must_ok(tests.find(name), "read test"), name);
        let grants = must_some(file.using_capabilities(item), "ZIR test grants");
        assert!(must_ok(row.using_capabilities(app), "recorded grants").eq(grants));
        verify_wrapper(must_ok(row.using_capabilities(app), "test wrapper grants"), false);
    }
}

#[test]
fn bare_test_grant_survives_outline_recovery() {
    // The parser requires a type outside parentheses. The recovering ZIR
    // outline still needs to expose the binding before a type is written.
    let alloc = blaze_own::testing::heap().alloc();
    let file = with alloc = alloc {
        let source = b"#[blaze::test] fn f() using alloc {}";
        let zir = lower_file(source, BLAZE.rust(), BLAZE.default_extensions());
        Covariant::new(must_ok(zir, "outline bare test grant"), alloc)
    };
    let item = ItemIdx(0);
    assert!(file.is_blaze_test(item));
    assert!(must_some(file.using_capabilities(item), "bare grant").eq(["alloc"]));
}

#[test]
fn forced_prelude_resolves_unqualified_types_and_functions_to_bstd() {
    let names = resolve();
    let alloc = blaze_own::testing::heap().alloc();
    let root = names.root(3);
    for (ns, module, name) in [
        (Namespace::Types, "cap", "Vec"),
        (Namespace::Types, "cap", "Soa"),
        (Namespace::Types, "safety", "RelPath"),
        (Namespace::Types, "safety", "Url"),
        (Namespace::Values, "fmt", "println"),
        (Namespace::Values, "fmt", "format"),
    ] {
        let bare = Written { kind: PathKind::Plain, segments: &[name] };
        let full = Written { kind: PathKind::Abs, segments: &["std", module, name] };
        let found = must_ok(names.item_at(root, ns, bare, alloc), name);
        let expected = must_ok(names.item_at(root, ns, full, alloc), module);
        assert_eq!(found.krate, 2);
        assert_eq!(found.def.key, expected.def.key);
    }
    let rust = names.root(4);
    let vec = Written { kind: PathKind::Plain, segments: &["Vec"] };
    assert_eq!(must_ok(names.item_at(rust, Namespace::Types, vec, alloc), "Rust Vec").krate, 1);
    let soa = Written { kind: PathKind::Plain, segments: &["Soa"] };
    let error = must_err(names.item_at(rust, Namespace::Types, soa, alloc), "Rust Soa");
    assert_eq!(error.why, Why::NotFound);
}
