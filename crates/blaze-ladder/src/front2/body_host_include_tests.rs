use core::cell::Cell;

use blaze_expand::seen::SeenRoot;
use blaze_expand::{DefAt, DefSite, ExpandCx, Export, HostAsk, HostError, HostWhy, IncludeAs, Included, LocalInner, ReadAnswer, ReadKind};
use blaze_id::{ContentId, CrateItemKey, ItemKey};
use blaze_mem::Frame;
use blaze_scope::crate_env::{CrateEnv, EnvFacts};
use blaze_scope::graph::Sysroot;
use blaze_scope::package_path::PackagePath;
use blaze_scope::resolve::{CrateInput, SourceTexts, aligned, resolve_crates};
use blaze_scope::surface::BlockScopes;
use blaze_scope::task::{Par, Serial};
use blaze_scope::{items_record, names_record};
use blaze_surface::Edition;
use blaze_unit_graph::{Implicit, Prelude, StdIs};

use super::body_host::{BodyHost, Sourced};
use super::source::{Load, LoadedExpansion, Log, NamesSource, Records};
use super::tables::recorder::{Recorder, RecorderOpts};
use super::tables::view::{Tables, TablesOpts};

const LIB: &str = r#"#![no_core]
pub fn f() { let _ = (include_str!("../assets/text"), include_bytes!("blob")); }
macro_rules! make { () => { fn generated() { let _ = include_str!("../assets/text"); } }; }
make!();
"#;
// DeferredReads deliberately refuses template calls with opaque host reads.
// Exercise the host directly and expand a transparent template beside it.
const CODE_LIB: &str = r#"#![no_core]
pub fn f() { let _ = (include_str!("../assets/text"), include_bytes!("blob"), env!("CARGO_PKG_VERSION")); }
macro_rules! make { () => { fn generated() { f(); } }; }
make!();
mod last;
"#;
const APP: &str = "#![no_core]\nextern crate pkg as _; use pkg::f as alias; pub fn root() { alias(); }";
const HELD_LIB: &str = r#"#![no_core]
pub fn f() {
    macro_rules! require_capability { ($name:ident, $method:ident, $ty:ident) => {}; }
    require_capability!(env, need_env, Env);
    struct Local;
    impl Local {
        fn read() { let _ = include_bytes!("blob"); }
    }
    Local::read();
}
#[macro_export]
macro_rules! invoke { () => { $crate::f() }; }
macro_rules! sources { ($path:literal) => { fn generated() { let _ = include_str!($path); } }; }
sources!("../assets/text");
#[cfg(test)]
fn disabled() { let _ = include_str!("not-in-the-pack"); }
mod last;
"#;
const HELD_APP: &str = r#"#![no_core]
pub fn root() {
    extern crate pkg as local_pkg;
    use local_pkg::invoke as run;
    macro_rules! wrapper { () => { run!() }; }
    struct Local;
    impl Local { fn call() { wrapper!(); } }
    Local::call();
}
"#;
const TEXT: &[u8] = "café\n".as_bytes();
const BLOB: &[u8] = &[0xff, 0, 0xfe];

#[derive(Clone, Copy)]
struct Original {
    lib: &'static str,
    app: &'static str,
    last: Option<&'static str>,
}

impl<'a> SourceTexts<'a> for Original {
    fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
        if krate == 0 && path == "/old/pkg/src/lib.rs" {
            Some(self.lib)
        } else if krate == 0 && path == "/old/pkg/src/last.rs" {
            self.last
        } else {
            (krate == 1 && path == "/old/app/lib.rs").then_some(self.app)
        }
    }
}

struct Files<'a> {
    env: CrateEnv<'a>,
    reads: Cell<usize>,
}

impl<'a> SourceTexts<'a> for Files<'a> {
    fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
        panic!("body data read as Rust text in crate {krate} at {path}")
    }

    fn crate_env(&self, krate: usize) -> Option<&CrateEnv<'a>> {
        (krate == 0).then_some(&self.env)
    }

    fn read_data(&self, krate: usize, from: &str, path: &str) -> Option<&'a [u8]> {
        assert_eq!(krate, 0);
        self.reads.set(self.reads.get() + 1);
        match (from, path) {
            ("/7/pkg/src/lib.rs", "/7/pkg/assets/text") => Some(TEXT),
            ("/7/pkg/src/lib.rs", "/7/pkg/src/blob") => Some(BLOB),
            ("/7/pkg/src/lib.rs", "/7/pkg/src/missing") => None,
            ("/7/pkg/src/lib.rs", "/7/pkg/src/sub/outer.rs") => Some(br#"(include!("inner.rs"), include_str!("text"))"#),
            ("/7/pkg/src/sub/outer.rs", "/7/pkg/src/sub/inner.rs") => Some(br#"(
  concat!(file!(), line!(), column!()), include_bytes!("blob"))"#),
            ("/7/pkg/src/sub/outer.rs", "/7/pkg/src/sub/text") => Some(TEXT),
            ("/7/pkg/src/sub/inner.rs", "/7/pkg/src/sub/blob") => Some(b"inner"),
            _ => panic!("unexpected data read from {from} of {path}"),
        }
    }
}

#[derive(Clone, Copy)]
struct Kept<'a> {
    names: &'a [&'a [u8]],
    items: &'a [&'a [u8]],
    original: Original,
    /// The generated function's expansion as its record keeps it: the call, its text, its origins
    /// in their joined form (empty: the solve kept none).
    made: (ItemKey, &'a str, &'a [u8]),
}

impl<'a> Load<'a> for Kept<'a> {
    fn names(&self, krate: usize) -> Option<&'a [u8]> {
        self.names.get(krate).copied()
    }

    fn items(&self, krate: usize) -> Option<&'a [u8]> {
        self.items.get(krate).copied()
    }

    fn file(&self, krate: usize, path: PackagePath<'_>) -> Option<&'a str> {
        if krate == 0 && path.as_str() == "src/lib.rs" {
            Some(self.original.lib)
        } else if krate == 0 && path.as_str() == "src/last.rs" {
            self.original.last
        } else {
            (krate == 1 && path.as_str() == "lib.rs").then_some(self.original.app)
        }
    }

    fn expansion(&self, krate: usize, call: ItemKey) -> Option<LoadedExpansion<'a>> {
        let (made, text, bytes) = self.made;
        if krate != 0 || call != made {
            return None;
        }
        let origins = if bytes.is_empty() {
            (&[][..], &[][..])
        } else {
            blaze_scope::expansion_origins::split(bytes).unwrap_or_else(|e| panic!("the fixture's origins of {call:?}: {e:?}"))
        };
        Some(LoadedExpansion { text, origins: Some(origins) })
    }
}

fn package_files<'a>(version: &'static str, alloc: blaze_own::Alloc<'a>) -> Files<'a> {
    Files {
        env: crate::must_ok(CrateEnv::of(EnvFacts {
            crate_name: "pkg", package: Some(("pkg", version)), bin: None,
            seen: SeenRoot::Package, read_folder: "/7/pkg/", build_script: false,
            script: None, test_or_bench: false, bin_exes: blaze_scope::crate_env::BinNames::NONE, meta: None,
        }, alloc), "the reader's package"),
        reads: Cell::new(0),
    }
}

fn package() -> CrateInput<'static> {
    CrateInput {
        name: "pkg", key: CrateItemKey(ContentId::of("record-backed body include test", b"pkg")),
        root: "/old/pkg/src/lib.rs", shown_from: "/old/pkg/", edition: Edition::E2021,
        implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false },
        features: &[], deps: &[], cfg: &[], script: None,
    }
}

fn encode<'a>(
    frame: &'a Frame, bump: blaze_own::Bump<'a>, solved: &blaze_scope::resolve::Names<'a>, original: Original,
) -> Kept<'a> {
    let pkg = crate::must_some(solved.try_krate(0), "package");
    let (_, at) = crate::must_some(pkg.tables.texts.values().find(|(row, _)| row.name == Some("generated")), "generated function");
    let blaze_scope::resolve::At::Expansion(call) = *at else {
        panic!("the macro-made function is placed in an expansion")
    };
    let made = crate::must_some(pkg.expansions.get(&call).and_then(|e| e.made), "generated function expansion");
    Kept {
        names: frame.alloc_slice_from_iter(solved.crates().iter().map(|krate| {
            aligned(&crate::must_ok(names_record::encode(blaze_own::Arena::of(bump), krate), "names record"), bump)
        })),
        items: frame.alloc_slice_from_iter(solved.crates().iter().map(|krate| {
            aligned(&crate::must_ok(items_record::encode(krate, bump.alloc()), "items record"), bump)
        })),
        original,
        made: (call, made.text, crate::must_some(made.origins, "the make! origins")),
    }
}

#[test]
fn linked_code_identity_matches_records_across_dependency_and_host_edits() {
    check_linked_identity(&Serial, CODE_LIB, APP);
}

#[test]
fn linked_code_identity_matches_records_across_held_bodies_and_host_edits() {
    struct Bodies;
    impl Par for Bodies {
        fn map<T, F: Fn(usize) -> T>(&self, n: usize, f: F, out: &mut blaze_scope::GuardedVec<'_, T>) {
            Serial.map(n, f, out);
        }

        fn block_scopes(&self) -> BlockScopes {
            BlockScopes::Bodies
        }
    }
    check_linked_identity(&Bodies, HELD_LIB, HELD_APP);
}

fn check_linked_identity(par: &impl Par, lib: &'static str, app_text: &'static str) {
    use super::code_id::{DigestError, linked_code_id};
    use super::keys::{Keys, checker_of};

    let identity = |last: &'static str, version: &'static str| {
        let frame = crate::must_ok(Frame::new(blaze_mem::tag::Tag::Infer), "the records frame");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let alloc = bump.alloc();
        let files = package_files(version, alloc);
        let sources = Sourced(&files);
        let pkg = package();
        let app = CrateInput {
            name: "app", key: CrateItemKey(ContentId::of("record-backed body include test", b"app")),
            root: "/old/app/lib.rs", shown_from: "/old/app/", deps: &[("pkg", 0)], ..pkg
        };
        let original = Original { lib, app: app_text, last: Some(last) };
        let solved = crate::must_ok(resolve_crates(&[pkg, app], Sysroot::default(), &original, par, bump), "resolve");
        let app_names = crate::must_some(solved.try_krate(1), "app");
        let pkg_names = crate::must_some(solved.try_krate(0), "package");
        let root = crate::must_some(app_names.tables.texts.values().find(|(row, _)| row.name == Some("root")), "app root").0;
        if par.block_scopes() == BlockScopes::Bodies {
            assert!(app_names.bodies.iter().any(|body| body.src.key == root.key));
            assert!(pkg_names.bodies.iter().any(|body| body.src.text.contains("require_capability!")));
        }
        let kept = encode(&frame, bump, &solved, original);
        let log = &*frame.alloc(Log::new(&["pkg", "app"], alloc));
        let crates = [pkg.key, app.key];
        let records = &*frame.alloc(Records::new(&crates, &kept, log, &frame, alloc));

        // Separate caches force both paths to read the dependency and its host inputs.
        let heap = blaze_own::testing::heap().alloc();
        let keys = Keys::new_in(heap);
        let item = checker_of(root.key);
        let expected = crate::must_ok(linked_code_id(
            &solved, Some(&sources), &keys, item, root.key, root.text, &[],
            &mut blaze_hash::HashMap::new_in(heap), alloc,
        ), "solved closure");
        assert_eq!(files.reads.replace(0), 2);
        let actual = linked_code_id(
            records, Some(&sources), &keys, item, root.key, crate::must_some(records.text_of(root.key), "root text").text,
            &[], &mut blaze_hash::HashMap::new_in(heap), alloc,
        );
        assert!(records.errors().is_empty(), "{:?}", records.errors());
        assert_eq!(actual, Ok(expected));
        assert_eq!(files.reads.get(), 2);

        // Head jobs must also invalidate on an edit with no item row.
        let recorder = Recorder::new(RecorderOpts { alloc });
        let tables = Tables::new(TablesOpts { records, reads: &recorder, impls: None, lang_crates: &[] });
        assert_eq!(linked_code_id(
            tables, Some(&sources), &keys, item, root.key, root.text, &[],
            &mut blaze_hash::HashMap::new_in(heap), alloc,
        ), Ok(expected));
        let reads = crate::must_ok(recorder.finish(), "complete code identity reads");
        assert!(reads.contains(&super::tables::recorder::TableRead::File { krate: pkg.key.prefix(), file: 1 }));
        assert!(records.errors().is_empty(), "{:?}", records.errors());

        // A missing host is distinct from a missing record. The diagnostic
        // must identify the item requesting the include, even in a dependency.
        if par.block_scopes() == BlockScopes::Modules {
            let f = crate::must_some(pkg_names.tables.texts.values().find(|(row, _)| row.name == Some("f")), "function f").0;
            let refused = Err(DigestError::At("code_id_of host refused include", f.key));
            assert_eq!(linked_code_id(
                &solved, None, &keys, item, root.key, root.text, &[],
                &mut blaze_hash::HashMap::new_in(heap), alloc,
            ), refused);
            assert_eq!(linked_code_id(
                records, None, &keys, item, root.key, root.text, &[],
                &mut blaze_hash::HashMap::new_in(heap), alloc,
            ), refused);
            assert!(records.errors().iter().any(|error| matches!(error,
                super::source::SourceError::Gap { question: "code_id_of host refused include", key: Some(key) }
                    if *key == f.key
            )));
        }

        // Losing the trailing source must refuse the whole closure, even
        // though every item row still has its text.
        let missing = Kept { original: Original { last: None, ..original }, ..kept };
        let missing_log = &*frame.alloc(Log::new(&["pkg", "app"], alloc));
        let incomplete = &*frame.alloc(Records::new(&crates, &missing, missing_log, &frame, alloc));
        let reason = items_record::IncompleteReason::MissingFileText;
        assert_eq!(linked_code_id(
            incomplete, Some(&sources), &keys, item, root.key, root.text, &[],
            &mut blaze_hash::HashMap::new_in(heap), alloc,
        ), Err(DigestError::Incomplete(reason)));
        assert!(incomplete.errors().iter().any(|error| matches!(error,
            super::source::SourceError::Gap { question, key: Some(key) }
                if *question == reason.message() && *key == pkg_names.root
        )));
        expected
    };
    let before = identity("// empty", "1.0.0");
    assert_ne!(before, identity("// changed", "1.0.0"), "trailing module with no item rows");
    // The held case forwards bare `env` without a direct env! call. Only
    // the complete environment inventory can account for that read.
    assert_ne!(before, identity("// empty", "1.0.1"), "dependency environment");
}

/// Before (tempo c0255wave87, 8 `#[tokio::test]` bodies of crates/node/tests/it): over records
/// a macro-made body's include was `Refused` (body_host.rs `body_file` walked `place_of` of the
/// expansion's call, which is no item row). Now `BodyHost::of` reads the call part of the
/// expansion's origins (`NamesSource::call_text`) and the include is relative to the calling
/// file (the Reference, `include!`). Twin: `../../elsewhere` from the same body is `Outside`.
/// Run t67 (2026-11-21) still failed `Refused` here: the body host is given the `Tables` view,
/// which kept `NamesSource::call_text`'s default (`call_origin`, refused over records by
/// design); tables/view.rs now serves it from the records' call part. Twin: `missing` from
/// the macro-made body is `Missing`, asked relative to the calling file.
#[test]
fn a_record_backed_body_reads_data_relative_to_its_calling_file() {
    use blaze_build_script::guarded::GuardedVec;
    use blaze_build_script::outputs::{FileLimits, Outputs, OutputsRef};

    let frame = crate::must_ok(Frame::new(blaze_mem::tag::Tag::Infer), "the records frame");
    let erased = blaze_own::Erased::new(&frame);
    let bump = erased.bump();
    let alloc = bump.alloc();
    let mut files = package_files("1.0.0", alloc);
    let mut script = Outputs::new_in("/out", alloc);
    let generated_files: &[(&str, &[u8])] = &[
        ("gen/outer.rs", br#"(include!("sub/inner.rs"), include_bytes!("blob"))"#),
        ("gen/sub/inner.rs", b"(\n\n    concat!(file!(), line!(), column!()))"),
        ("gen/blob", b"generated"),
    ];
    for &(path, bytes) in generated_files {
        crate::must_ok(script.add_file(path, bytes, FileLimits::DEFAULT, alloc), "generated file");
    }
    let mut encoded = GuardedVec::new_in(alloc);
    script.encode_into(&mut encoded);
    let outputs = crate::must_ok(OutputsRef::open(bump.alloc_slice_copy(encoded.as_slice())), "script outputs");
    files.env = files.env.joined(outputs, bump);
    let input = package();
    let original = Original { lib: LIB, app: APP, last: None };
    let solved = crate::must_ok(resolve_crates(&[input], Sysroot::default(), &original, &Serial, bump), "resolve the fixture");
    let (item, module, _) = crate::must_some(solved.items(0)
        .find(|(key, _, _)| solved.item_text(*key).and_then(|row| row.name) == Some("f")), "the function f");
    let generated = crate::must_some(solved.items(0)
        .find(|(key, _, _)| solved.item_text(*key).and_then(|row| row.name) == Some("generated"))
        .map(|(key, _, _)| key), "the macro-made function");
    let kept = encode(&frame, bump, &solved, original);
    let sources = Sourced(&files);
    {
        let solved_host = BodyHost::of(&solved, Some(&sources), 0, generated, module, alloc);
        assert_eq!(solved_host.include("../assets/text", IncludeAs::Str), Ok(Included::Bytes(TEXT)));
    }
    files.reads.set(0);
    let keys = [input.key];
    // In the frame, so it lives as long as the records made in it (first compile: a local
    // declared after the frame did not).
    let log = &*frame.alloc(Log::new(&["pkg"], alloc));
    let records = frame.alloc(Records::new(&keys, &kept, log, &frame, alloc));
    let place = crate::must_some(super::body_left::body_place(&*records, 0, item, LIB.len(), || Some("/7/pkg/src/lib.rs")), "record-backed diagnostic location");
    assert_eq!(place.from, "/7/pkg/src/lib.rs");
    assert!(LIB[crate::must_ok(usize::try_from(place.start), "start offset")..].starts_with("pub fn f"));
    let recorder = Recorder::new(RecorderOpts { alloc });
    let tables = Tables::new(TablesOpts { records, reads: &recorder, impls: None, lang_crates: &[] });
    let host = BodyHost::of(tables, Some(&sources), 0, item, module, alloc);
    assert_eq!(host.include("../assets/text", IncludeAs::Str), Ok(Included::Bytes(TEXT)));
    assert_eq!(host.include("blob", IncludeAs::Bytes), Ok(Included::Bytes(BLOB)));
    assert_eq!(host.include("missing", IncludeAs::Str), Ok(Included::Missing));
    assert_eq!(host.include("../../elsewhere", IncludeAs::Bytes), Ok(Included::Outside));
    assert_eq!(files.reads.get(), 3, "the missing file was consulted and the outside file was not");

    // The macro-made body over records: its include is relative to the file the `make!()` call
    // is written in, read from the call part of the expansion's origins (`call_text`).
    let generated_records = BodyHost::of(tables, Some(&sources), 0, generated, module, alloc);
    assert_eq!(generated_records.include("../assets/text", IncludeAs::Str), Ok(Included::Bytes(TEXT)), "a macro-made body over records");
    assert_eq!(generated_records.include("../../elsewhere", IncludeAs::Bytes), Ok(Included::Outside), "TWIN: a path out of the package from the macro-made body");
    assert_eq!(files.reads.get(), 4, "the macro-made body's include read once, the outside one never");
    // TWIN: a path with no file, from the macro-made body: asked of the reader as
    // `/7/pkg/src/missing` from `/7/pkg/src/lib.rs` (`Files::read_data` asserts the calling file
    // and panics on any other path), answered `Missing`, never `Refused`: the file asked is the
    // written path joined to the calling file's folder.
    assert_eq!(generated_records.include("missing", IncludeAs::Str), Ok(Included::Missing), "TWIN: a missing file from the macro-made body");
    assert_eq!(files.reads.get(), 5, "the missing file was asked once, relative to the calling file");
    files.reads.set(4);

    let source = crate::must_some(records.file_paths(0, 0), "the invocation's physical file");
    // The body stage's physical invocation file, given: the same answer.
    let generated_host = BodyHost::of_with_file(tables, Some(&sources), 0, generated, module, source, alloc);
    assert_eq!(generated_host.include("../assets/text", IncludeAs::Str), Ok(Included::Bytes(TEXT)));
    assert_eq!(files.reads.get(), 5, "the macro-made body's include is resolved against its invocation file");

    let planted = BodyHost::planted_solved_file(tables, &sources, 0, item, module, alloc);
    assert_eq!(planted.include("../assets/text", IncludeAs::Str), Err(HostError { ask: HostAsk::Include, why: HostWhy::Refused }));
    assert_eq!(files.reads.get(), 5, "the solved-only lookup refused before reading the file");

    let builtin = DefAt {
        site: DefSite { krate: input.key, module: Some(module) },
        edition: input.edition, export: Export::Exported, local_inner: LocalInner::No, transparency: None,
    };
    let mut expand = blaze_zir::body::by_name::ByName::new(&[], builtin, host, alloc);
    let text = crate::must_some(tables.text_of(item), "the recorded function body").text;
    let lowered = crate::must_ok(blaze_zir::body::lower_body_expanding(text, input.edition, &mut super::heads::CrateCfg::atoms_only(&[]), &mut blaze_zir::body::NoModule, &mut expand, alloc), "lower the two builtins");
    assert_eq!(lowered.view().unhandled().count(), 0);
    assert!(expand.findings().is_empty());
    let reads = expand.reads();
    assert_eq!(reads.list().len(), 2);
    for (kind, path, bytes) in [(ReadKind::IncludeStr, "../assets/text", TEXT), (ReadKind::IncludeBytes, "blob", BLOB)] {
        let read = crate::must_some(reads.list().iter().find(|read| read.kind == kind && reads.subject(read) == path), path);
        assert_eq!(read.answer, ReadAnswer::Digest(ContentId::of("blaze v2 expand included file 1", bytes)));
    }
    assert!(records.errors().is_empty(), "{:?}", records.errors());

    // The sibling reads after each include must return to the parent's file.
    let includes = super::body_host::IncludeFiles::new(erased.bump());
    let mut sites = crate::guarded::Covariant::new(blaze_hash::cap::Map::new(), alloc);
    let host = BodyHost::of_body(tables, Some(&sources), 0, item, None, module, Some(&includes), alloc);
    let mut expand = blaze_zir::body::by_name::ByName::new(&[], builtin, host, alloc);
    let text = r#"fn f() {
        let _ = (include!("sub/outer.rs"), include!(concat!(env!("OUT_DIR"), "/gen/outer.rs")), include_bytes!("blob"));
    }"#;
    let lowered = crate::must_ok(blaze_zir::body::lower_body_expanding(
        text, input.edition, &mut super::heads::CrateCfg::atoms_only(&[]), &mut blaze_zir::body::NoModule,
        &mut includes.track(&mut expand, &mut sites), alloc,
    ), "lower nested includes");
    assert_eq!(lowered.view().unhandled().count(), 0);
    assert!(expand.findings().is_empty(), "{:?}", expand.findings());
    let reads = expand.reads().list();
    for (kind, answer) in [
        (ReadKind::Line, ReadAnswer::Number(2)),
        (ReadKind::Column, ReadAnswer::Number(3)),
        (ReadKind::File, ReadAnswer::of_place(blaze_expand::Place::Text("/out/gen/sub/inner.rs"))),
        (ReadKind::Line, ReadAnswer::Number(3)),
        (ReadKind::Column, ReadAnswer::Number(5)),
    ] {
        assert!(reads.iter().any(|r| r.kind == kind && r.answer == answer), "missing {kind:?} = {answer:?}");
    }
    for bytes in [&b"inner"[..], &b"generated"[..], BLOB] {
        let digest = ReadAnswer::Digest(ContentId::of("blaze v2 expand included file 1", bytes));
        assert!(reads.iter().any(|r| r.kind == ReadKind::IncludeBytes && r.answer == digest));
    }
}
