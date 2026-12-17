//! The public surface at the actual boundary between two independent crate solves.

use crate::guarded::GuardedVec;
use blaze_own::Bump;
use blaze_surface::{ImplFlags, ItemKind, Namespace, ScopeError, Visibility};

use super::{SyncFrame, entry::input};
use crate::PublicApiSlice;
use crate::crate_scope::{CrateScope, resolve_crate_verified_with};
use crate::graph::Sysroot;
use crate::prepares::Prepares;
use crate::resolve::{ResolveOpts, SourceTexts, aligned};
use crate::scope_record::{DepRecord, Verified};
use crate::task::{MacroBody, Serial};

const SOURCE: &str = "#![no_core]
mod private_mod {
    pub struct PubType;
    impl PubType {
        pub fn visible(&self) -> u32 { 1 }
        fn hidden(&self) -> u32 { 2 }
    }
    fn helper() -> u32 { 3 }
}
pub use private_mod::PubType;
pub trait PublicTrait { fn value(&self) -> u32; }
impl PublicTrait for PubType { fn value(&self) -> u32 { 4 } }
#[macro_export]
macro_rules! make_type { () => { $crate::PubType }; }
";

struct File<'a>(&'a str);

impl<'a> SourceTexts<'a> for File<'a> {
    fn read(&self, _: usize, path: &str) -> Option<&'a str> {
        (path == "/lib.rs").then_some(self.0)
    }
}

fn solve<'a>(text: &str, deps: &[Verified<'a>], bump: Bump<'a>) -> CrateScope<'a> {
    let krate = if deps.is_empty() {
        input("upstream", "/lib.rs", &[])
    } else {
        input("downstream", "/lib.rs", &[("upstream", 0)])
    };
    let opts = ResolveOpts { write_inner: false, ..ResolveOpts::default() };
    let source = File(bump.alloc_str(text));
    let scope = resolve_crate_verified_with(
        &krate, deps, Sysroot::default(), &source, 0, &Serial, Prepares::new_in(bump), opts, bump,
    ).expect("resolve from exports alone");
    assert!(scope.inner.is_empty());
    scope
}

#[test]
fn private_edits_do_not_renumber_public_impls() {
    let frame = SyncFrame::new();
    let bump = frame.bump();
    let base = solve(SOURCE, &[], bump);
    let api = base.public_api();
    for edit in [
        SOURCE.replace("{ 3 }", "{ 30 }"),
        SOURCE.replace("{ 1 }", "{ 11 }").replace("{ 4 }", "{ 44 }"),
        SOURCE.replace("impl PubType", "impl PubType { fn private_only() {} } impl PubType"),
        SOURCE.replace("fn hidden", "fn another_private_method"),
        SOURCE.replace("pub struct PubType;", "fn extra() {} struct Extra; pub struct PubType;"),
        SOURCE.replace("impl PubType", "struct Other; impl Other { pub fn unrelated() {} } impl PubType"),
        SOURCE.replace("impl PublicTrait", "struct Local; impl Local {} impl PublicTrait"),
        SOURCE.replace("impl PublicTrait", "struct Local; impl PublicTrait for Local { fn value(&self) -> u32 { 8 } } impl PublicTrait"),
        SOURCE.replace("impl PublicTrait", "struct Local; impl PublicTrait for &Local { fn value(&self) -> u32 { 8 } } impl PublicTrait"),
        SOURCE.replace("    fn helper() -> u32 { 3 }", "").replace("pub struct PubType;", "fn helper() -> u32 { 3 } pub struct PubType;"),
    ] {
        let changed = solve(&edit, &[], bump);
        assert_eq!(base.api_digest(), changed.api_digest(), "{edit}");
        assert_eq!(api.as_bytes(), changed.public_api().as_bytes(), "{edit}");
        assert_eq!(&base.record[..], &changed.record[..], "{edit}");
    }
}

#[test]
fn a_private_type_inside_an_impl_target_keeps_the_impl_private() {
    let frame = SyncFrame::new();
    let bump = frame.bump();
    let source = "#![no_core]
        pub struct Wrapper<T>(pub T);
        pub trait Marker {}
        struct Local;
        impl Marker for Wrapper<u32> {}
    ";
    let base = export(source, bump);
    for target in [
        "(Local,)", "[Local; 2]", "*const Local", "Wrapper<Local>",
        "fn(Local) -> u32", "fn(u32) -> Local", "unsafe extern \"C\" fn(arg: &Local)",
        "Wrapper<fn(u32) -> (&'static [Local],)>", "fn() -> fn() -> crate::Local",
        "Local::Output", "<Local as Marker>::Output",
    ] {
        let edited = source.replace("struct Local;", &std::format!("struct Local; impl Marker for {target} {{}}"));
        assert_eq!(base.bytes(), export(&edited, bump).bytes(), "{target}");
    }
    assert_ne!(base.bytes(), export(&source.replace("Wrapper<u32>", "Wrapper<u64>"), bump).bytes());
}

#[test]
fn impl_bounds_and_projections_are_checked_in_their_own_namespace() {
    let frame = SyncFrame::new();
    let bump = frame.bump();
    let source = "#![no_core]
        pub struct Wrapper<T>(pub T);
        pub trait Marker<T> {}
        pub trait Source { type Output; }
        trait Hidden { type Output; }
        struct Local;
        struct Output;
    ";
    let base = export(source, bump);
    for header in [
        "impl Marker<Wrapper<Local>> for u32",
        "impl<T: Hidden> Marker<T> for Wrapper<T>",
        "impl<T> Marker<T> for Wrapper<T> where T: Source<Output = Local>",
        "impl<T> Marker<T> for Wrapper<T> where Local: Source",
        "impl<T> Marker<T> for Wrapper<T> where T: Source<Output: Hidden>",
        "impl<T> Marker<<T as Hidden>::Output> for Wrapper<T>",
    ] {
        let edited = std::format!("{source}{header} {{}}");
        assert_eq!(base.bytes(), export(&edited, bump).bytes(), "{header}");
    }
    let inherent = std::format!("{source}impl<T> Wrapper<T> where T: Marker<fn() -> Local> {{ pub fn visible() {{}} }}");
    assert_eq!(base.bytes(), export(&inherent, bump).bytes());
    // A declaration with the same spelling as a binding label, a qualified
    // associated item, an argument label or a parameter cannot hide the impl.
    for header in [
        "impl<T> Marker<T> for Wrapper<T> where T: Source<Output = u32>",
        "impl<T: Source> Marker<<T as Source>::Output> for Wrapper<T>",
        "impl Marker<fn(Local: u32) -> u32> for Wrapper<u32>",
        "impl<Local> Marker<Local> for Wrapper<Local>",
    ] {
        let edited = std::format!("{source}{header} {{}}");
        assert_ne!(base.bytes(), export(&edited, bump).bytes(), "{header}");
    }
}

#[test]
fn const_parameters_do_not_shadow_private_types_in_impl_heads() {
    let frame = SyncFrame::new();
    let bump = frame.bump();
    let source = "#![no_core]
        pub struct Wrapper<T>(pub T);
        pub trait Marker<T> {}
        struct Priv {}
    ";
    let base = export(source, bump);
    for header in [
        "impl<const Priv: usize> Marker<[u8; Priv]> for Wrapper<Priv>",
        "impl<T, const /* value */ Priv: usize> Marker<Priv> for Wrapper<[T; Priv]>",
        "impl<const N: Priv> Marker<u32> for Wrapper<u32>",
    ] {
        let edited = std::format!("{source}{header} {{}}");
        assert_eq!(base.bytes(), export(&edited, bump).bytes(), "{header}");
    }
    for header in [
        "impl<const Priv: usize> Marker<u32> for Wrapper<[u8; Priv]>",
        "impl<Priv, const N: usize> Marker<Priv> for Wrapper<[Priv; N]>",
    ] {
        let edited = std::format!("{source}{header} {{}}");
        assert_ne!(base.bytes(), export(&edited, bump).bytes(), "{header}");
    }
}

#[test]
fn private_declarations_across_item_boundaries_keep_identical_exports() {
    use core::fmt::Write;

    let frame = SyncFrame::new();
    let bump = frame.bump();
    let base = export(SOURCE, bump);
    let mut private = std::string::String::new();
    for i in 1..=513 {
        writeln!(&mut private, "struct Local{i};").expect("write fixture");
        if matches!(i, 255..=257 | 511..=513) {
            let edited = SOURCE.replace("impl PublicTrait", &std::format!("{private}impl PublicTrait"));
            let changed = export(&edited, bump);
            assert_eq!(base.bytes(), changed.bytes(), "{i} private declarations");
        }
    }
}

#[test]
fn edits_to_the_exported_surface_change_the_digest() {
    let frame = SyncFrame::new();
    let bump = frame.bump();
    let base = solve(SOURCE, &[], bump);
    let api = base.public_api();
    for edit in [
        SOURCE.replace("pub use private_mod::PubType;", "pub use private_mod::PubType as PublicAlias; use private_mod::PubType;"),
        SOURCE.replace("pub use", "use"),
        SOURCE.replace("impl PublicTrait for PubType { fn value(&self) -> u32 { 4 } }", ""),
        SOURCE.replace("impl PublicTrait for PubType", "impl PublicTrait for &PubType"),
        SOURCE.replace("fn visible", "fn renamed"),
        SOURCE.replace("fn visible(&self) -> u32", "fn visible(&self) -> u64"),
        SOURCE.replace("pub fn visible", "fn visible"),
        SOURCE.replace("pub trait PublicTrait {", "pub trait PublicTrait { fn added() {}"),
        SOURCE.replace("::PubType };", "::Other };"),
    ] {
        let changed = solve(&edit, &[], bump);
        assert_ne!(api.as_bytes(), changed.public_api().as_bytes(), "{edit}");
        assert_ne!(api.api_digest(), changed.public_api().api_digest(), "{edit}");
    }
}

#[test]
fn a_trait_method_default_changes_the_contract_but_its_body_does_not() {
    let frame = SyncFrame::new();
    let bump = frame.bump();
    let source = "#![no_core]\npub trait Tr { fn required() -> u32; }";
    let required = solve(source, &[], bump);
    let provided = solve(&source.replace("u32;", "u32 { 1 }"), &[], bump);
    let edited = solve(&source.replace("u32;", "u32 { 2 }"), &[], bump);
    assert_ne!(required.api_digest(), provided.api_digest());
    assert_ne!(required.public_api().as_bytes(), provided.public_api().as_bytes());
    assert_eq!(provided.api_digest(), edited.api_digest());
    assert_eq!(provided.public_api().as_bytes(), edited.public_api().as_bytes());
}

#[test]
fn ordinary_exports_include_public_signatures_and_exclude_private_details() {
    let frame = SyncFrame::new();
    let bump = frame.bump();
    let source = "#![no_core]
        pub struct Data { pub field: u32, hidden: u32 }
        pub fn read(_data: &Data) -> u32 { 7 }
        fn helper() -> u32 { 1 }
    ";
    let base = export(source, bump);
    let digest = |proof: Verified<'_>| PublicApiSlice::read(proof.bytes()).expect("exports").api_digest();
    for edit in [
        source.replace("field: u32", "field: u64"),
        source.replace("-> u32 { 7 }", "-> u64 { 7 }"),
        source.replace("pub field", "field"),
    ] {
        let changed = export(&edit, bump);
        assert_ne!(base.bytes(), changed.bytes(), "{edit}");
        assert_ne!(digest(base), digest(changed), "{edit}");
    }
    for edit in [
        source.replace("hidden: u32", "other: u32"),
        source.replace("{ 7 }", "{ 0 }"),
        source.replace("helper() -> u32", "helper() -> u64"),
    ] {
        let changed = export(&edit, bump);
        assert_eq!(base.bytes(), changed.bytes(), "{edit}");
        assert_eq!(digest(base), digest(changed), "{edit}");
    }
}

/// Drop the upstream frame before constructing any downstream state.
fn export<'a>(source: &str, bump: Bump<'a>) -> Verified<'a> {
    let upstream = SyncFrame::new();
    let scope = solve(source, &[], upstream.bump());
    let bytes = aligned(&scope.record, bump);
    let api = PublicApiSlice::read(bytes).expect("read public declarations");
    assert_eq!(api.api_digest(), scope.public_api().api_digest());
    Verified::check(bytes).expect("check exports")
}

#[test]
fn downstream_sees_the_target_and_both_impls_without_the_defining_module() {
    let frame = SyncFrame::new();
    let bump = frame.bump();
    let proof = export(SOURCE, bump);
    let user = solve("#![no_core]
        use upstream::PubType;
        use upstream::PublicTrait;
        use upstream::make_type;
        pub type Built = upstream::make_type!();
        use upstream::private_mod;
        use upstream::private_mod::PubType as Leaked;
        use upstream::hidden;
        use upstream::helper;
    ", &[proof], bump);
    let root = &user.names.done[&user.names.root].scope.0;
    let ty = root.get(Namespace::Types, "PubType").expect("type").def.key;
    let tr = root.get(Namespace::Types, "PublicTrait").expect("trait").def.key;
    let mac = root.get(Namespace::Macros, "make_type").expect("macro").def.key;
    let source = DepRecord::open(proof).macro_of(mac).expect("macro definition");
    assert!(source.export && matches!(source.body, MacroBody::Rules(body) if body.contains("$crate::PubType")));
    for path in ["upstream::private_mod", "upstream::private_mod::PubType", "upstream::hidden", "upstream::helper"] {
        assert!(root.errors.iter().any(|e| matches!(e, ScopeError::Import { path: p, .. } if p.segments.join("::") == path)), "{path}");
    }
    assert_eq!(root.errors.len(), 4);
    let api = PublicApiSlice::read(proof.bytes()).expect("public API");
    let members = |kind, self_key, trait_key, name| {
        let row = api.declarations().find(|d| d.kind == kind && d.self_key == self_key && d.trait_key == trait_key)
            .expect("reachable declaration");
        assert!(row.members().map(|m| (m.kind, m.name)).eq([(ItemKind::Function, name)]));
    };
    members(ItemKind::Impl, Some(ty), None, "visible");
    members(ItemKind::Impl, Some(ty), Some(tr), "value");
    members(ItemKind::Trait, None, Some(tr), "value");
    for private in ["hidden", "helper", "private_mod"] {
        assert!(!api.as_bytes().windows(private.len()).any(|w| w == private.as_bytes()));
    }
}

#[test]
fn a_corrupt_member_name_is_rejected_before_iteration() {
    let frame = SyncFrame::new();
    let bump = frame.bump();
    let proof = export(SOURCE, bump);
    let mut bytes = GuardedVec::from_slice_in(proof.bytes(), bump.alloc());
    let at = bytes.windows("visible".len()).position(|s| s == b"visible").expect("public member");
    bytes[at] = 0xff;
    assert!(PublicApiSlice::read(aligned(&bytes, bump)).is_err());
}

#[test]
fn renamed_transitive_and_anonymous_exports_follow_resolved_keys() {
    let frame = SyncFrame::new();
    let bump = frame.bump();
    let proof = export("#![no_core]
        mod private_mod {
            pub struct PubType;
            impl PubType { pub fn visible() {} }
            pub trait PublicTrait { fn method(); }
            impl PublicTrait for PubType { fn method() {} }
        }
        mod bridge { pub use crate::private_mod::PubType as First; }
        pub use bridge::First as PublicAlias;
        pub use private_mod::PublicTrait as _;
    ", bump);
    let dep = DepRecord::open(proof);
    let root = dep.scope(dep.root()).expect("exports").view();
    let tr = root.traits().next().expect("anonymous trait");
    assert_eq!(tr.vis, Visibility::Public);
    for name in ["PublicTrait", "PubType", "First", "bridge", "private_mod", "_"] {
        assert!(root.get(Namespace::Types, name).is_none(), "{name}");
    }
    let user = solve("#![no_core]\nuse upstream::PublicAlias;", &[proof], bump);
    let imported = &user.names.done[&user.names.root].scope.0;
    let ty = imported.get(Namespace::Types, "PublicAlias").expect("transitive alias").def.key;
    let api = PublicApiSlice::read(proof.bytes()).expect("public API");
    assert!(api.declarations().any(|d| d.kind == ItemKind::Impl && d.self_key == Some(ty)
        && d.trait_key.is_none() && d.members().any(|m| m.name == "visible")));
    assert!(api.declarations().any(|d| d.kind == ItemKind::Trait && d.trait_key == Some(tr.def.key)
        && d.members().any(|m| m.name == "method")));
    assert!(api.declarations().any(|d| d.kind == ItemKind::Impl && d.self_key == Some(ty)
        && d.trait_key == Some(tr.def.key) && d.members().any(|m| m.name == "method")));
}

#[test]
fn a_private_glob_blocker_hides_only_the_colliding_name() {
    let frame = SyncFrame::new();
    let bump = frame.bump();
    let source = "#![no_core]
        mod source {
            pub struct Blocked;
            impl Blocked { pub fn inaccessible() {} }
            pub struct Open;
            impl Open { pub fn accessible() {} }
        }
        mod bridge { pub use crate::source::*; }
        pub use bridge::*;
        struct Blocked;
    ";
    let proof = export(source, bump);
    let user = solve("#![no_core]\nuse upstream::Open; use upstream::Blocked;", &[proof], bump);
    let root = &user.names.done[&user.names.root].scope.0;
    assert!(root.get(Namespace::Types, "Open").is_some());
    assert!(root.get(Namespace::Types, "Blocked").is_none());
    assert_eq!(root.errors.len(), 1);
    let api = PublicApiSlice::read(proof.bytes()).expect("public declarations");
    let mut impls = api.declarations().filter(|d| d.kind == ItemKind::Impl);
    let visible = impls.next().expect("unshadowed impl");
    assert_eq!(visible.self_key, Some(root.get(Namespace::Types, "Open").expect("Open").def.key));
    assert!(visible.members().any(|m| m.name == "accessible"));
    assert!(impls.next().is_none());
    assert_eq!(proof.bytes(), export(&source.replace("inaccessible", "renamed"), bump).bytes());
    let edited = export(&std::format!("{source}struct Unrelated;"), bump);
    assert_eq!(proof.bytes(), edited.bytes());
}

#[test]
fn a_private_function_cannot_shadow_a_record_variant_in_the_value_namespace() {
    let frame = SyncFrame::new();
    let bump = frame.bump();
    // Exercise the linear and indexed variant lookups.
    for extra in ["", "A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P,"] {
        let source = std::format!("#![no_core]
            pub enum Kind {{ Record {{ x: u32 }}, Unit, {extra} }}
            pub use Kind::*;
        ");
        let base = export(&source, bump);
        let edited = export(&std::format!("{source}fn Record() {{}}"), bump);
        assert_eq!(base.bytes(), edited.bytes());
        let user = solve("#![no_core]\nuse upstream::Record;", &[edited], bump);
        let root = &user.names.done[&user.names.root].scope.0;
        assert!(root.errors.is_empty(), "{:?}", root.errors);
        assert!(root.get(Namespace::Types, "Record").is_some());
        assert!(root.get(Namespace::Values, "Record").is_none());
        let blocked = export(&std::format!("{source}fn Unit() {{}}"), bump);
        assert_ne!(base.bytes(), blocked.bytes());
    }
}

#[test]
fn inherent_impls_follow_private_aliases_and_trait_objects_to_public_owners() {
    let frame = SyncFrame::new();
    let bump = frame.bump();
    let proof = export("#![no_core]
        pub struct PubType;
        type PrivateAlias = PubType;
        impl PrivateAlias { pub fn via_alias() {} }
        pub struct Public<T>(pub T);
        type Alias<T> = Public<T>;
        impl Alias<u32> { pub fn via_generic() {} }
        pub trait PublicTrait {}
        impl dyn PublicTrait { pub fn via_dyn() {} }
    ", bump);
    let dep = DepRecord::open(proof);
    let root = dep.scope(dep.root()).expect("root").view();
    assert!(root.get(Namespace::Types, "PrivateAlias").is_none());
    assert!(root.get(Namespace::Types, "Alias").is_none());
    let api = PublicApiSlice::read(proof.bytes()).expect("declarations");
    for (owner, method) in [("PubType", "via_alias"), ("Public", "via_generic"), ("PublicTrait", "via_dyn")] {
        let key = root.get(Namespace::Types, owner).expect("public owner").def.key;
        assert!(api.declarations().any(|d| d.kind == ItemKind::Impl && d.self_key == Some(key)
            && d.trait_key.is_none() && d.members().any(|m| m.name == method)), "{method}");
    }
}

#[test]
fn impl_flags_and_targets_survive_without_owner_ordinals() {
    let frame = SyncFrame::new();
    let bump = frame.bump();
    let source = "#![no_core]
        mod inner { pub struct T; pub trait Marker {} }
        pub use inner::{T as Alias, Marker as _};
        impl !inner::Marker for Alias {}
        pub trait Blanket {}
        impl<U> Blanket for U {}
    ";
    let proof = export(source, bump);
    let dep = DepRecord::open(proof);
    let root = dep.scope(dep.root()).expect("root").view();
    let ty = root.get(Namespace::Types, "Alias").expect("type alias").def.key;
    let tr = root.traits().next().expect("anonymous trait").def.key;
    let api = PublicApiSlice::read(proof.bytes()).expect("declarations");
    let negative = api.declarations().find(|d| d.kind == ItemKind::Impl && d.self_key == Some(ty)).expect("negative impl");
    assert_eq!(negative.trait_key, Some(tr));
    assert!(negative.flags.contains(ImplFlags::NEGATIVE));
    let blanket = api.declarations().find(|d| d.blanket).expect("blanket impl");
    assert_eq!(blanket.self_key, None);
    assert_eq!(blanket.trait_key, Some(root.get(Namespace::Types, "Blanket").expect("blanket trait").def.key));
    for edit in [
        source.replace("pub use inner", "use inner::T; pub use inner"),
        source.replace("pub use inner", "impl Alias { fn private() {} } pub use inner"),
        source.replace("pub use inner", "#[doc(hidden)] impl ! {} pub use inner"),
    ] {
        assert_eq!(proof.bytes(), export(&edit, bump).bytes(), "{edit}");
    }
    assert_ne!(proof.bytes(), export(&source.replace("!inner", "inner"), bump).bytes());
}

#[test]
fn only_reachable_macro_definitions_open_their_definition_site() {
    let frame = SyncFrame::new();
    let bump = frame.bump();
    let source = "#![no_core]
        #![feature(decl_macro)]
        mod inner {
            fn helper() {}
            pub macro expose() { helper() }
        }
    ";
    let private = export(source, bump);
    assert_eq!(private.bytes(), export(&source.replace("helper", "other"), bump).bytes());
    let published = export(&std::format!("{source}pub use inner::expose;"), bump);
    let dep = DepRecord::open(published);
    let root = dep.scope(dep.root()).expect("root").view();
    let def = root.get(Namespace::Macros, "expose").expect("macro").def;
    let site = dep.macro_of(def.key).expect("definition").module;
    let helper = dep.scope(site).expect("definition site").view().get(Namespace::Values, "helper").expect("helper");
    assert_ne!(helper.vis, Visibility::Public);
    assert_ne!(root.get(Namespace::Types, "inner").expect("private module").vis, Visibility::Public);
}

#[test]
fn expansion_published_macro_runs_from_the_record() {
    let frame = SyncFrame::new();
    let bump = frame.bump();
    let source = "#![no_core]
        macro_rules! publish { ($m:item) => { #[macro_export] $m }; }
        mod private_mod { publish! { macro_rules! make_type { () => { pub struct Made; }; } } }
    ";
    let proof = export(source, bump);
    let user = solve("#![no_core]\nupstream::make_type!();", &[proof], bump);
    let root = &user.names.done[&user.names.root].scope.0;
    assert!(root.errors.is_empty(), "{:?}", root.errors);
    assert!(root.get(Namespace::Types, "Made").is_some());
    let changed = export(&source.replace("Made", "NewType"), bump);
    assert_ne!(proof.bytes(), changed.bytes());
}
