//! One held body per module and one fresh reader per body. Scale both dimensions
//! together so a file walk or workspace hash per stretch grows quadratically.

#[path = "support/assertions.rs"]
pub mod assertions;
use assertions::{must_ok, must_some};

use core::cell::Cell;
use core::sync::atomic::{AtomicUsize, Ordering};
use core::time::Duration;
use std::collections::BTreeMap;
use std::sync::{Barrier, OnceLock};

use blaze_id::{ContentId, CrateItemKey, ItemKey};
use blaze_ladder::front2::body::CrateBodyScopes;
use blaze_ladder::front2::buckets::{ImplShelf, ImplShelfOpts, TableSet, impl_tables_out, write_impl_tables};
use blaze_ladder::front2::source::{Load, LoadedExpansion, Log, Records};
use blaze_mem::{Frame, SharedBump, Tag};
use blaze_own::{Arena, Box as ArenaBox, DropWith, Erased};
use blaze_scope::GuardedVec;
use blaze_scope::body_scope::{body_scope_key, body_scope_key_from_parts};
use blaze_scope::graph::Sysroot;
use blaze_scope::held_bodies_record::{self, HeldBodiesRecord, HeldBodySource, VerifiedHeldBodies};
use blaze_scope::items_record::{self, ItemsRecord};
use blaze_scope::names_record;
use blaze_scope::package_path::PackagePath;
use blaze_scope::resolve::{CrateInput, SourceTexts, aligned, resolve_crates};
use blaze_scope::surface::BlockScopes;
use blaze_scope::task::{Par, Serial};
use blaze_surface::Edition;
use blaze_unit_graph::{Implicit, Prelude, StdIs};
use bstd::io::Io;
use bstd::telemetry::{Brief, Field};

struct Modules<'a>(&'a BTreeMap<String, String>);

impl<'a> SourceTexts<'a> for Modules<'a> {
    fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
        assert_eq!(krate, 0);
        self.0.get(path).map(String::as_str)
    }
}

impl Par for Modules<'_> {
    // The caller owns this buffer. Use the exact output type required by blaze_scope::task::Par.
    fn map<T, F: Fn(usize) -> T>(&self, n: usize, f: F, out: &mut GuardedVec<'_, T>) {
        Serial.map(n, f, out);
    }

    fn block_scopes(&self) -> BlockScopes {
        BlockScopes::Bodies
    }
}

struct ScopeId {
    id: ContentId,
    reads: Cell<usize>,
}

impl<'a> Load<'a> for ScopeId {
    fn content_id(&self, krate: usize) -> Option<ContentId> {
        assert_eq!(krate, 0);
        self.reads.set(self.reads.get() + 1);
        Some(self.id)
    }

    fn proc_macro(&self, krate: usize) -> Option<bool> {
        (krate == 0).then_some(false)
    }

    fn names(&self, _: usize) -> Option<&'a [u8]> {
        panic!("solver fingerprint reopened the names record")
    }

    fn items(&self, _: usize) -> Option<&'a [u8]> {
        panic!("solver fingerprint reopened the items record")
    }

    fn file(&self, _: usize, _: PackagePath<'_>) -> Option<&'a str> {
        panic!("solver fingerprint read a file")
    }

    fn expansion(&self, _: usize, _: ItemKey) -> Option<LoadedExpansion<'a>> {
        panic!("solver fingerprint read an expansion")
    }
}

fn hashed_bytes(n: usize) -> u64 {
    let mut files = BTreeMap::new();
    let mut root = String::from("#![no_core]\npub trait T {} pub struct S; impl T for S {}\n");
    for i in 0..n {
        root.push_str(&format!("mod m{i:02};\n"));
        files.insert(format!("/0/src/m{i:02}.rs"), format!("pub fn f() {{ struct Local{i:02}; let _ = Local{i:02}; }}\n"));
    }
    let input = CrateInput {
        name: "demo",
        key: CrateItemKey(ContentId::of("body scaling", b"demo")),
        root: "/0/src/lib.rs",
        shown_from: "/0/",
        edition: Edition::E2021,
        implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false },
        features: &[],
        deps: &[],
        cfg: &[],
        script: None,
    };
    files.insert(input.root.into(), root);
    let modules = Modules(&files);
    let frame = must_ok(Frame::with_reserve(64 << 20, Tag::Nameres), "fixture");
    let erased = Erased::new(&frame);
    let bump = erased.bump();
    let alloc = bump.alloc();
    let solved = must_ok(resolve_crates(&[input], Sysroot::default(), &modules, &modules, bump), "resolve");
    let names = &*ArenaBox::into_bump_ref(ArenaBox::new_in(solved, bump));
    let krate = names.krate(0);
    let bytes = must_ok(held_bodies_record::write(krate, alloc), "held bodies");
    let held = HeldBodiesRecord::open(must_ok(VerifiedHeldBodies::check(aligned(&bytes, bump)), "verify held bodies"));
    assert_eq!(held.len(), n);
    assert_eq!(krate.files.len(), n + 1);
    let expected: BTreeMap<_, _> = krate.bodies.iter().map(|h| (h.src.key, body_scope_key(input.key, h))).collect();

    let names_bytes = must_ok(names_record::encode(Arena::of(bump), krate), "names");
    let items_bytes = must_ok(items_record::encode_for(krate, false, alloc), "items");
    let mut digest = blaze_ids::Hasher::new("body scaling scope");
    digest.part(&names_bytes).part(&items_bytes);
    let load = ScopeId { id: digest.finish(), reads: Cell::new(0) };
    let items = must_ok(ItemsRecord::open(aligned(&items_bytes, bump), alloc), "open items");
    assert_eq!(items.impls(), 1);
    let row = must_some(must_ok(items.impl_at(0), "read impl"), "one impl");
    let tables = must_ok(write_impl_tables(names, 0, &[row], alloc), "file impl");
    let mut shelf = ImplShelf::new(ImplShelfOpts {});
    must_ok(shelf.put(input.key, &tables.records), "shared shelf");
    let table_id = impl_tables_out(&tables.records);
    tables.records.drop_with(alloc);

    let arena = Box::new(must_ok(SharedBump::new(16 << 20, Tag::Nameres), "group"));
    let scopes = CrateBodyScopes::default();
    let mut reads = vec![0usize; krate.files.len()];
    let snapshot = OnceLock::new();
    let keys = [input.key];
    let cx = must_ok(Io::sim(1).cx(Duration::MAX, 1 << 20), "meter");
    // Freeze the worker contribution so only the calling thread's byte count advances.
    let tally = cx.on_worker(|worker| *worker.meter());
    let meter = || Brief::now(&tally).get(Field::Hashed);
    let start = meter();
    for (stretch, body) in held.iter().enumerate() {
        let files = must_ok(scopes.files(&arena, reads.len(), input.edition, input.shown_from, |index| {
            let i = must_ok(usize::try_from(index), "file index");
            reads[i] += 1;
            let file = krate.files[i];
            Ok((file.path, file.text))
        }), "group files");
        let HeldBodySource::File(index) = body.source else { panic!("expected a file body") };
        let source = files[must_ok(usize::try_from(index), "file index")];
        let text = must_some(body.slice_text(source.text), "held text");
        let key = body_scope_key_from_parts(input.key, body.key, body.module, text);
        assert_eq!(key, expected[&body.key], "the cached file must match the held row");

        let reader = must_ok(Frame::with_reserve(1 << 20, Tag::Other), "stretch");
        let storage = Erased::new(&reader);
        let g = storage.handle();
        let view = &*reader.alloc(TableSet::lent(&shelf, g));
        let log = reader.alloc(Log::new(&["demo"], g));
        let records = Records::new(&keys, &load, log, &reader, g);
        let records = ArenaBox::into_bump_ref(ArenaBox::new_in(records, &reader));
        records.share_solver_snapshot(view, &snapshot);
        let before = meter();
        let id = must_some(records.solver_snapshot(Some(view)), "solver snapshot");
        assert_eq!(snapshot.get(), Some(&Some(id)));
        let work = meter() - before;
        if stretch == 0 {
            assert!(work > 0, "the first solver snapshot must register hashed bytes");
        } else {
            assert_eq!(work, 0, "rehashing shared records");
        }
        let before_table = meter();
        let table = must_ok(view.content_id(input.key), "impl table identity");
        assert_eq!(table, table_id, "the shelf must retain the writer's identity");
        assert_eq!(meter() - before_table, 0, "solver missed the shared table identity");
    }
    let hashed = meter() - start;
    assert_eq!(reads, vec![1; n + 1], "outline each file once across stretches");
    assert_eq!(load.reads.get(), 1, "one scope identity per group");
    hashed
}

#[test]
fn held_body_work_scales_with_files_plus_bodies() {
    let small = hashed_bytes(10);
    let large = hashed_bytes(100);
    assert!(large <= 10 * small, "BLAKE3 bytes grew faster than body count: {small} to {large}");
}

#[test]
fn scope_files_survive_worker_handoff_and_cache_read_errors() {
    let arena = Box::new(must_ok(SharedBump::new(16 << 20, Tag::Nameres), "group"));
    let scopes = CrateBodyScopes::default();
    let start = Barrier::new(2);
    let reads = AtomicUsize::new(0);
    let read = || {
        let path = String::from("/0/src/lib.rs");
        let text = String::from("fn f() {}");
        start.wait();
        let files = must_ok(scopes.files(&arena, 1, Edition::E2021, "/0/", |_| {
            reads.fetch_add(1, Ordering::Relaxed);
            Ok((path.as_str(), text.as_str()))
        }), "racing worker");
        assert_eq!(files[0].text, text.as_str());
    };
    std::thread::scope(|workers| {
        let left = workers.spawn(&read);
        let right = workers.spawn(&read);
        must_ok(left.join(), "left worker");
        must_ok(right.join(), "right worker");
    });
    assert_eq!(reads.load(Ordering::Relaxed), 1, "only one initializer may read");
    // Both workers' input strings have now been dropped.
    let files = must_ok(scopes.files(&arena, 1, Edition::E2021, "/0/", |_| panic!("read twice")), "handoff");
    assert_eq!(files[0].path, "/0/src/lib.rs");
    assert_eq!(files[0].text, "fn f() {}");

    let failed = CrateBodyScopes::default();
    let first = failed.files(&arena, 2, Edition::E2021, "/0/", |index| {
        if index == 0 { Ok(("/0/src/lib.rs", "mod missing;")) } else { Err("missing module") }
    });
    assert!(matches!(first, Err("missing module")));
    let next = failed.files(&arena, 2, Edition::E2021, "/0/", |_| panic!("retried a failed generation"));
    assert!(matches!(next, Err("missing module")));
}

#[cfg(target_pointer_width = "64")]
#[test]
fn oversized_file_count_is_rejected_before_allocation() {
    let arena = Box::new(must_ok(SharedBump::new(16 << 20, Tag::Nameres), "group"));
    let scopes = CrateBodyScopes::default();
    let result = scopes.files(&arena, 1usize << 32, Edition::E2021, "/0/", |_| panic!("read oversized input"));
    assert!(matches!(result, Err("held scope file count exceeds u32")));
}
