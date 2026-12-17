//! Which read an include asks of the crate's texts (resolve.rs `Host::include`): `include!` of
//! items reads a module file ([`SourceTexts::read`]: its `Surface` is what the names read),
//! `include_str!` and `include_bytes!` read DATA ([`SourceTexts::read_data`]: bytes, any bytes,
//! named with the file whose call read them). Before 2026-11-16 the host ignored the kind and
//! read every include as a module file; blaze-cli names.rs then wanted the `Surface` of a JSON
//! file and stopped (`Unlisted`: tempo's `crates/node/tests/assets/test-genesis.json`).

use blaze_own::blaze_int::idx;
use std::string::String;
use std::sync::Mutex;
use std::vec::Vec;

use blaze_expand::seen::SeenRoot;
use blaze_own::Bump;
use blaze_surface::{Namespace, PathKind};

use super::entry::input;
use crate::crate_env::{BinNames, CrateEnv, EnvFacts};
use crate::graph::Sysroot;
use crate::include_place::LeftPackage;
use crate::names::Written;
use crate::resolve::{At, Names, SourceTexts, resolve_crates};
use crate::task::Serial;

/// core `macros/mod.rs`: `include!` "Parses a file as an expression or an item according to
/// the context"; `include_str!` "Includes a UTF-8 encoded file as a string"; `include_bytes!`
/// "Includes a file as a reference to a byte array". "The file is located relative to the
/// current file (similarly to how modules are found)" for all three.
const LIB: &str = "#![no_core]
#[rustc_builtin_macro]
macro_rules! include { () => {} }
#[rustc_builtin_macro]
macro_rules! include_str { () => {} }
#[rustc_builtin_macro]
macro_rules! include_bytes { () => {} }
mod items {
    include!(\"items.rs\");
}
pub use items::A;
pub fn f() {
    include_str!(\"../tests/assets/g.json\");
    include_bytes!(\"blob.bin\");
}
pub fn g() -> u32 {
    let n = include!(\"expr.in\");
    n
}
";

// Keep the outer call past the end of INC. Whitespace and the comment in INC
// distinguish physical source coordinates from those of printed tokens.
const ROOT: &str = r#"#![no_core]
        #[rustc_builtin_macro] macro_rules! include { () => {} }
        #[rustc_builtin_macro] macro_rules! include_str { () => {} }
        #[rustc_builtin_macro] macro_rules! include_bytes { () => {} }
        #[rustc_builtin_macro] macro_rules! concat { () => {} }
        #[rustc_builtin_macro] macro_rules! file { () => {} }
        #[rustc_builtin_macro] macro_rules! line { () => {} }
        #[rustc_builtin_macro] macro_rules! column { () => {} }
        include!("sub/a.rs");
        include!("sub/inc.rs");
"#;
const INC: &str = r#"// Direct call at 2:3 and generated call at 5:6.
  include_bytes!(concat!(file!(), "-", line!(), "-", column!()));
macro_rules! probe { () => { include_bytes!(concat!(file!(), "-", line!(), "-", column!())); } }

     probe!();
   include_bytes!("../../../other/c.bin");
macro_rules! emit { () => { mod foo; } }
emit!();
mod inner { emit!(); }
"#;
const GIT_DIRECT: &str = "/tree/pkg/src/sub/pkg-0.1.0/src/sub/inc.rs-2-3";
const GIT_GENERATED: &str = "/tree/pkg/src/sub/pkg-0.1.0/src/sub/inc.rs-5-6";
const MEMBER_DIRECT: &str = "/tree/pkg/src/sub/pkg/src/sub/inc.rs-2-3";
const MEMBER_GENERATED: &str = "/tree/pkg/src/sub/pkg/src/sub/inc.rs-5-6";

const REPEATED: &str = r#"#![no_core]
#[rustc_builtin_macro] macro_rules! include { () => {} }
#[rustc_builtin_macro] macro_rules! include_bytes { () => {} }
#[rustc_builtin_macro] macro_rules! concat { () => {} }
#[rustc_builtin_macro] macro_rules! file { () => {} }
#[rustc_builtin_macro] macro_rules! line { () => {} }
#[rustc_builtin_macro] macro_rules! column { () => {} }
mod a { include!("sub/shared.rs"); }
mod b { include!("sub/shared.rs"); }
"#;
const SHARED: &str = r#"// Keep whitespace and comments in both expansions.
  include_bytes!(concat!(file!(), "-", line!(), "-", column!()));
pub fn outer() {
    fn middle() {
        fn inner() {
            let n = include!(concat!("../../../other/", file!(), "-", line!(), "-", column!()));
        }
    }
}
pub mod child;
"#;
const SHARED_PATH: &str = "/tree/pkg/src/sub/shared.rs";
const CHILD_PATH: &str = "/tree/pkg/src/sub/child.rs";
const SHARED_DATA: &str = "/tree/pkg/src/sub/pkg/src/sub/shared.rs-2-3";
const INNER_EXPR: &str = "/tree/other/pkg/src/sub/shared.rs-6-21";

static FILES: &[(&str, &[u8])] = &[
    ("/tree/pkg/src/repeated.rs", REPEATED.as_bytes()),
    (SHARED_PATH, SHARED.as_bytes()),
    (CHILD_PATH, b"pub fn f() {}"),
    (SHARED_DATA, b"a"),
    (INNER_EXPR, b"{ struct Local; 42 }"),
    ("/w/src/lib.rs", LIB.as_bytes()),
    ("/w/src/items.rs", b"pub struct A;\n"),
    ("/w/src/expr.in", b"{ struct B; impl B { fn n(&self) -> u32 { 7 } } B.n() }\n"),
    ("/w/tests/assets/g.json", b"{\"chainId\": 1337}\n"),
    ("/w/src/blob.bin", b"\xff\xfe\x00\x01"),
    ("/tree/pkg/src/lib.rs", ROOT.as_bytes()),
    ("/tree/pkg/src/sub/inc.rs", INC.as_bytes()),
    (GIT_DIRECT, b"a"),
    (GIT_GENERATED, b"b"),
    (MEMBER_DIRECT, b"a"),
    (MEMBER_GENERATED, b"b"),
    ("/tree/pkg/src/foo.rs", b"pub struct Decoy;"),
    ("/tree/pkg/src/sub/foo.rs", b"pub struct Included;"),
    ("/tree/pkg/src/sub/inner/foo.rs", b"pub struct Inner;"),
    ("/tree/pkg/src/sub/a.rs", br#"
        mod probes {
            include_bytes!("c.bin");
        }
        macro_rules! load { () => { include!(include_str!("b.txt")); } }
        load!();
    "#),
    ("/tree/pkg/src/sub/b.txt", b"deep/d.rs"),
    ("/tree/pkg/src/sub/c.bin", b"\xff"),
    ("/tree/pkg/src/sub/deep/d.rs", br#"
        include!("../../../../other/items.rs");
        pub fn value() -> u32 { let n = include!("expr/start.in"); n }
    "#),
    ("/tree/pkg/src/sub/deep/expr/start.in", br#"{ struct Start; let n = include!("next.in"); n }"#),
    ("/tree/pkg/src/sub/deep/expr/next.in", b"{ struct Next; 42 }"),
    ("/tree/other/items.rs", br#"
        mod details;
        include!(include_str!("b.txt"));
        mod sibling_probes {
            include_bytes!("c.bin");
        }
    "#),
    ("/tree/other/details.rs", b"pub struct Details;"),
    ("/tree/other/more.rs", b"pub struct Sibling;"),
    ("/tree/other/b.txt", b"more.rs"),
    ("/tree/other/c.bin", b"\xfe"),
];

/// The texts, each ask recorded: module reads by path, data reads by (calling file, path).
#[derive(Default)]
struct Asked {
    modules: Mutex<Vec<String>>,
    data: Mutex<Vec<(String, String)>>,
    env: Option<CrateEnv<'static>>,
    outside: Mutex<Vec<(String, u32, String, String)>>,
}

fn bytes_at(path: &str) -> Option<&'static [u8]> {
    FILES.iter().find(|(at, _)| *at == path).map(|(_, bytes)| *bytes)
}

impl SourceTexts<'static> for Asked {
    fn read(&self, _krate: usize, path: &str) -> Option<&'static str> {
        self.modules.lock().unwrap_or_else(|p| panic!("modules: {p}")).push(String::from(path));
        core::str::from_utf8(bytes_at(path)?).ok()
    }

    fn read_data(&self, _krate: usize, from: &str, path: &str) -> Option<&'static [u8]> {
        self.data.lock().unwrap_or_else(|p| panic!("data: {p}")).push((String::from(from), String::from(path)));
        bytes_at(path)
    }

    fn crate_env(&self, _krate: usize) -> Option<&CrateEnv<'static>> {
        self.env.as_ref()
    }

    fn left_package(&self, krate: usize, left: LeftPackage<'_>) {
        assert_eq!(krate, 0);
        assert_eq!(left.shape, crate::CallShape::FnLike);
        self.outside.lock().unwrap().push((left.from.into(), left.at, left.call.into(), left.path.into()));
    }
}

/// The kind and the place decide the read: `include!("items.rs")` in a module is a module read
/// of `/w/src/items.rs` (and `A` from it resolves); `include!("expr.in")` in `g`'s body is a
/// data read named with `/w/src/lib.rs` (one expression whose block declares `B` and its impl:
/// its whole text is what the names read); and neither data file of `f` is ever read as a
/// module. Without the `match how` in `Host::include` every include is a module read and
/// `data` is empty.
///
/// Changed 2026-11-20 (knowingly): `f`'s `include_str!` and `include_bytes!` are no longer read
/// by the names at all. They are calls in a body whose output is a literal, so they declare
/// nothing there (resolve.rs `LITERAL_BUILTINS`) and the names library does not expand them.
/// No reader needed that read: the body's own lowering reads the file (blaze-ladder
/// body_host.rs, the body's WHOLE read, which blaze-cli engine_bodies.rs `missing_data` checks),
/// and the plan lists it from the text (blaze-cli data_include.rs), not from the names' reads.
///
/// Prints `module reads: [..]; data reads: [..]`.
#[test]
fn an_include_reads_a_module_and_include_str_and_include_bytes_read_data() {
    let asked = Asked::default();
    let texts: &'static Asked = std::boxed::Box::leak(std::boxed::Box::new(asked));
    let crates = [input("w", "/w/src/lib.rs", &[])];
    let names = resolve_crates(&crates, Sysroot::default(), texts, &Serial, super::SyncFrame::leaked()).unwrap_or_else(|e| panic!("resolve_crates: {e}"));
    let modules = texts.modules.lock().unwrap_or_else(|p| panic!("modules: {p}")).clone();
    let mut data = texts.data.lock().unwrap_or_else(|p| panic!("data: {p}")).clone();
    data.sort();
    data.dedup();
    std::println!("module reads: {modules:?}; data reads: {data:?}");
    assert!(modules.iter().any(|path| path == "/w/src/items.rs"), "include! of items is a module read: {modules:?}");
    assert!(!modules.iter().any(|path| path.ends_with(".json") || path.ends_with(".bin") || path.ends_with(".in")), "a data file read as a module: {modules:?}");
    assert_eq!(data, [(String::from("/w/src/lib.rs"), String::from("/w/src/expr.in"))]);
    drop(names);
}

fn resolve_pkg(root: &'static str, seen: SeenRoot<'static>, bump: Bump<'static>) -> (Asked, Names<'static>) {
    let mut krate = input("pkg", root, &[]);
    krate.shown_from = "/tree/pkg/";
    let facts = EnvFacts {
        crate_name: krate.name,
        package: Some(("pkg", "0.1.0")),
        bin: None,
        seen,
        read_folder: krate.shown_from,
        build_script: false,
        #[cfg(feature = "build-script")]
        script: None,
        test_or_bench: false,
        bin_exes: BinNames::NONE,
        meta: None,
    };
    let env = CrateEnv::of(facts, bump.alloc()).unwrap();
    let texts = Asked { env: Some(env), ..Asked::default() };
    let names = resolve_crates(&[krate], Sysroot::default(), &texts, &Serial, bump).unwrap_or_else(|e| panic!("{seen:?}: {e}"));
    (texts, names)
}

fn byte_of(path: &str, spelling: &str) -> u32 {
    let raw = core::str::from_utf8(bytes_at(path).unwrap()).unwrap();
    u32::try_from(raw.find(spelling).unwrap()).unwrap()
}

#[test]
fn repeated_includes_distinguish_items_and_preserve_nested_call_coordinates() {
    let bump = super::SyncFrame::leaked();
    let (texts, names) = resolve_pkg("/tree/pkg/src/repeated.rs", SeenRoot::member("pkg").unwrap(), bump);
    let solved = names.krate(0);
    let mut files = solved.files.iter().enumerate().filter(|(_, file)| file.path == SHARED_PATH);
    let file_id = u32::try_from(files.next().unwrap().0).unwrap();
    assert!(files.next().is_none());
    let direct = byte_of(SHARED_PATH, "include_bytes!");
    let inner = byte_of(SHARED_PATH, "include!");
    let [(a, first), (b, second)] = ["a", "b"].map(|module| {
        let path = Written { kind: PathKind::Plain, segments: &[module, "outer"] };
        let key = names.item_at(names.root(0), Namespace::Values, path, bump.alloc()).unwrap().def.key;
        let place = names.place(key).unwrap();
        assert_eq!(names.key_at(place.krate, place.at, place.item), Some(key));
        let At::Expansion(call) = place.at else { panic!("expected an include expansion for {module}") };
        assert_eq!(solved.expansions[&call].made.unwrap().text, SHARED);
        assert_eq!(names.module_of(key), Some(solved.tables.calls[&call].module));
        assert!(solved.tables.calls.values().any(|src| {
            src.name == "include_bytes" && src.place.and_then(|p| p.text) == Some(place.at)
                && src.loc.offset == direct && src.loc.file == file_id
        }));
        (key, place)
    });
    assert_ne!(a, b);
    assert_ne!(first.at, second.at);
    assert_eq!(first.item, second.item);

    // Both child modules read the same path and outline entry, but each owns its file.
    let [(a_child, a_place), (b_child, b_place)] = ["a", "b"].map(|module| {
        let path = Written { kind: PathKind::Plain, segments: &[module, "child", "f"] };
        let key = names.item_at(names.root(0), Namespace::Values, path, bump.alloc()).unwrap().def.key;
        let place = names.place(key).unwrap();
        let At::File(file) = place.at else { panic!("expected an external file for {module}::child::f") };
        assert_eq!(solved.files[idx(file)].path, CHILD_PATH);
        assert_eq!(names.key_at(place.krate, place.at, place.item), Some(key));
        (key, place)
    });
    assert_ne!(a_child, b_child);
    assert_ne!(a_place.at, b_place.at);
    assert_eq!(a_place.item, b_place.item);

    // Each local function is copied through another synthetic block module.
    assert_eq!(solved.tables.calls.values().filter(|src| {
        src.name == "include" && src.loc.offset == inner && src.loc.file == file_id
    }).count(), 2);
    let data = texts.data.lock().unwrap();
    for expected in [SHARED_DATA, INNER_EXPR] {
        assert!(data.iter().any(|(from, path)| from == SHARED_PATH && path == expected), "{data:?}");
    }
    let outside = texts.outside.lock().unwrap();
    assert!(!outside.is_empty());
    for (from, at, call, path) in outside.iter() {
        assert_eq!((from.as_str(), *at, call.as_str(), path.as_str()), (SHARED_PATH, inner, "include", INNER_EXPR));
    }
}

/// Each text read supplies the next item's path. The two probe modules put
/// `include_bytes!` in item position solely to observe the
/// resolver's reads. Their literal results declare no items. In a body these calls would
/// intentionally be skipped, so the body instead exercises nested expression includes.
#[test]
fn nested_includes_follow_the_writing_file_across_package_boundaries() {
    for (seen, direct, generated) in [
        (SeenRoot::git("pkg").unwrap(), GIT_DIRECT, GIT_GENERATED),
        (SeenRoot::member("pkg").unwrap(), MEMBER_DIRECT, MEMBER_GENERATED),
    ] {
        let bump = super::SyncFrame::leaked();
        let (texts, names) = resolve_pkg("/tree/pkg/src/lib.rs", seen, bump);
        let modules = texts.modules.lock().unwrap();
        let deep = "/tree/pkg/src/sub/deep/d.rs";
        let sibling = "/tree/other/items.rs";
        for file in [deep, sibling, "/tree/other/more.rs", "/tree/pkg/src/sub/foo.rs", "/tree/pkg/src/sub/inner/foo.rs"] {
            assert!(modules.iter().any(|path| path == file), "{seen:?}: missing {file} in {modules:?}, notes {:?}", names.notes(0));
        }
        assert!(!modules.iter().any(|path| path == "/tree/pkg/src/foo.rs"), "{seen:?}: loaded decoy");
        let details = names.krate(0).files.iter().find(|file| file.path == "/tree/other/details.rs").unwrap();
        assert_eq!(details.shown, "../other/details.rs");
        if matches!(seen, SeenRoot::Git { .. }) {
            let shown = texts.env.as_ref().unwrap().shown_file(details.shown, bump.alloc()).unwrap();
            assert_eq!(shown.as_str(), "pkg-0.1.0/../other/details.rs");
        }
        let mut data = texts.data.lock().unwrap().clone();
        data.sort();
        data.dedup();
        let a = "/tree/pkg/src/sub/a.rs";
        let inc = "/tree/pkg/src/sub/inc.rs";
        let start = "/tree/pkg/src/sub/deep/expr/start.in";
        let solved = names.krate(0);
        // load! writes the include of d.rs. Its context must survive the function
        // body and the subsequent expression rewrite, along with physical offsets.
        for (path, spelling) in [(deep, r#"include!("expr/start.in")"#), (start, r#"include!("next.in")"#)] {
            let offset = byte_of(path, spelling);
            let src = solved.tables.calls.values().find(|src| {
                src.name == "include" && src.loc.offset == offset && solved.files[idx(src.loc.file)].path == path
            }).unwrap_or_else(|| panic!("missing call in {path} at {offset}"));
            let crate::nested_input::CallTokens::Expansion(input) = src.tokens else {
                panic!("lost include tokens in {path} at {offset}");
            };
            let stream = input.of.stream;
            let open = &stream.tokens()[usize::try_from(input.start).unwrap() - 1];
            assert!(stream.non_transparent_mark(open.ctx).is_some(), "lost include context in {path}");
            let At::Expansion(owner) = src.place.unwrap().text.unwrap() else { panic!("expected block expansion") };
            let made = solved.expansions[&owner].made.unwrap();
            let column = made.column.unwrap();
            assert!((0..column.len()).any(|i| column.mark(i).is_some()), "lost block marks in {path}");
        }
        let (&probe, src) = solved.tables.calls.iter().find(|(_, src)| src.name == "probe").unwrap();
        assert_eq!(solved.files[idx(src.loc.file)].path, inc);
        let at = src.place.unwrap().text.unwrap();
        let At::Expansion(owner) = at else { panic!("probe! was written by include!") };
        assert_eq!(solved.expansions[&owner].made.unwrap().text, INC);
        let made = solved.expansions[&probe].made.unwrap();
        assert_eq!(crate::expansion_origins::OriginsView::open(made.origins.unwrap()).unwrap().text, at);
        let deep_text = core::str::from_utf8(bytes_at(deep).unwrap()).unwrap();
        assert!(solved.tables.texts.values().any(|(item, place)| {
            item.text.contains("fn value()") && matches!(place, At::Expansion(call) if solved.expansions[call].made.unwrap().text == deep_text)
        }));
        let reads: Vec<_> = data.iter().map(|(from, path)| (from.as_str(), path.as_str())).collect();
        assert_eq!(reads, [
            (sibling, "/tree/other/b.txt"),
            (sibling, "/tree/other/c.bin"),
            (a, "/tree/pkg/src/sub/b.txt"),
            (a, "/tree/pkg/src/sub/c.bin"),
            (deep, start),
            (start, "/tree/pkg/src/sub/deep/expr/next.in"),
            (inc, "/tree/other/c.bin"),
            (inc, direct),
            (inc, generated),
        ], "{seen:?}, notes {:?}", names.notes(0));

        let mut outside = texts.outside.lock().unwrap().clone();
        outside.sort();
        outside.dedup();
        assert!(ROOT.find("include!(\"sub/inc.rs\")").unwrap() > INC.len());
        // The eager include_str! read shares its outer include!'s host.
        let eager = byte_of(sibling, "include!(include_str!");
        let findings: Vec<_> = outside.iter().map(|(from, at, call, path)| {
            (from.as_str(), *at, call.as_str(), path.as_str())
        }).collect();
        assert_eq!(findings, [
            (sibling, eager, "include", "/tree/other/more.rs"),
            (sibling, eager, "include_str", "/tree/other/b.txt"),
            (sibling, byte_of(sibling, "include_bytes!"), "include_bytes", "/tree/other/c.bin"),
            (deep, byte_of(deep, "include!("), "include", sibling),
            (inc, byte_of(inc, r#"include_bytes!("../../../other/c.bin")"#), "include_bytes", "/tree/other/c.bin"),
        ], "{seen:?}");
    }
}
