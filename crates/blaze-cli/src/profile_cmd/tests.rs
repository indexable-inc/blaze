use blaze_cas::plain::Settings;
use blaze_own::{BrandedAlloc, LinearGuard, Share as _, with_brand};
use blaze_profile::{GenerationId, ProfileStore, ResolutionSource, ResolvedCommand, record_payload_digest};
use bstd::cx::Cx;
use bstd::fs::{Content, Dir, Durable, ReadWrite};
use bstd::mem::{Bytes, TASK_FRAME};
use bstd::path::Path;
use bstd::test::BUDGET;

use super::{InstallOptions, ProfileAction, ProfileOutput, execute_profile_command, install_local_binary, page_key};
use crate::store::plain_place::{self, Facts, StoreAlloc};

const WORKSPACE: &str = "/workspace";
const PROJECT: &str = "/workspace/proj-a";
const NESTED: &str = "/workspace/proj-a/nested/dir";
const OTHER: &str = "/workspace/other";

fn read_profile_file(cx: &Cx, home: &Dir<ReadWrite>, path: &str) -> std::vec::Vec<u8> {
    let mut bytes = Bytes::new_in(cx.frame(), "profile E2E read");
    home.read_all(cx, &Path::new(path).expect("profile path"), &mut bytes)
        .expect("read profile file");
    bytes.as_slice().to_vec()
}

fn verify_current<'id>(
    cx: &Cx,
    home: &Dir<ReadWrite>,
    alloc: &BrandedAlloc<'id, StoreAlloc>,
    id: GenerationId,
    verify: impl FnOnce(&ProfileStore<'id>),
) {
    let current = read_profile_file(cx, home, "current");
    let wire = read_profile_file(cx, home, "profile.bzex01");
    let decoded = LinearGuard::new(
        ProfileStore::decode_wire(alloc, &wire).expect("verify persisted BZEX01"),
        |decoded| decoded.free(alloc),
    );
    let store = &decoded.store;
    let generation = store.generations().active_generation().expect("active generation");
    assert_eq!(generation.id, id);
    let mut hex = [0; 64];
    let root = blaze_hex::encode_array_str::<32, 64>(generation.root_hash.as_bytes(), &mut hex);
    let expected_current = std::format!("gen={}\nroot={root}\n", id.raw());
    assert_eq!(current, expected_current.as_bytes());
    verify(store);
}

#[test]
fn profile_commands_switch_rollback_pin_and_collect_real_generations() {
    let temp = blaze_core::temp::TempDir::for_test("blaze-profile-e2e-");
    let io = bstd::test::native(temp.path()).expect("native profile world");
    let cx = io.cx(BUDGET, TASK_FRAME).expect("profile context");
    let root = io.need_fs().expect("native filesystem").root();
    let path = Path::new("profile").expect("profile directory path");
    let home = root.make_dir(&cx, &path, Durable::Yes).expect("create profile directory");
    let heap = blaze_own::testing::heap().alloc();
    let driver = root.lend(&Path::new("store").expect("store path"));
    let cfg = plain_place::config(
        driver.dir().share(),
        &Settings::default(),
        Facts { boot: Some(1), nonce: 3701 },
        heap,
    );
    let lent = plain_place::open(driver, cfg, heap).expect("open real Lent store");

    with_brand(|brand| {
        let alloc = BrandedAlloc::new(heap, brand);
        let install = |payload: &[u8]| {
            install_local_binary(
                &cx,
                &home,
                &lent,
                &alloc,
                InstallOptions {
                    command: "tool",
                    target: "aarch64-apple-darwin",
                    pin_generation: false,
                    directory: None,
                },
                payload,
            )
            .expect("install binary")
        };
        let execute = |cwd, action| {
            execute_profile_command(&cx, &home, &alloc, cwd, action).expect("profile command")
        };
        let resolve = |cwd| {
            let ProfileOutput::Resolved(Some(resolved)) =
                execute(cwd, ProfileAction::Resolve { command: "tool", dir: None })
            else {
                panic!("expected an installed command");
            };
            resolved
        };

        let v1 = install(b"tool executable version one");
        let v2 = install(b"tool executable version two");
        let v3 = install(b"tool executable version three");
        assert_eq!([v1.generation.raw(), v2.generation.raw(), v3.generation.raw()], [1, 2, 3]);
        let snapshots = [
            "generations/gen-1.bzex01",
            "generations/gen-2.bzex01",
            "generations/gen-3.bzex01",
        ];
        let originals = snapshots.map(|path| read_profile_file(&cx, &home, path));
        for (wire, id) in originals.iter().zip([v1.generation, v2.generation, v3.generation]) {
            let decoded = LinearGuard::new(
                ProfileStore::decode_wire(&alloc, wire).expect("verify generation snapshot"),
                |decoded| decoded.free(&alloc),
            );
            assert_eq!(decoded.store.generations().active_generation_id(), Some(id));
        }
        let [record_v1, record_v2, record_v3] = {
            let wire = read_profile_file(&cx, &home, "profile.bzex01");
            let decoded = LinearGuard::new(
                ProfileStore::decode_wire(&alloc, &wire).expect("verify initial profile"),
                |decoded| decoded.free(&alloc),
            );
            [v1.app_hash, v2.app_hash, v3.app_hash].map(|app| {
                let manifest = decoded.store.registry().resolve_app(&app).expect("installed app");
                assert_eq!(manifest.code_records.len(), 1);
                manifest.code_records[0].record_hash
            })
        };
        verify_current(&cx, &home, &alloc, v3.generation, |_| {});

        assert!(matches!(
            execute(WORKSPACE, ProfileAction::Switch(v1.generation)),
            ProfileOutput::Generation(active) if active == v1.generation
        ));
        verify_current(&cx, &home, &alloc, v1.generation, |_| {});
        let old_current = read_profile_file(&cx, &home, "current");
        assert!(matches!(
            execute(WORKSPACE, ProfileAction::Switch(v3.generation)),
            ProfileOutput::Generation(active) if active == v3.generation
        ));
        verify_current(&cx, &home, &alloc, v3.generation, |_| {});

        // Model interruption after publishing the profile image but before updating current.
        let current_path = Path::new("current").expect("current path");
        home.publish_synced(&cx, &current_path, Content::bytes(&old_current))
            .expect("restore pre-switch pointer");
        assert!(matches!(execute(WORKSPACE, ProfileAction::List), ProfileOutput::Generations(_)));
        verify_current(&cx, &home, &alloc, v3.generation, |_| {});

        assert!(matches!(
            execute(WORKSPACE, ProfileAction::Rollback),
            ProfileOutput::Generation(active) if active == v2.generation
        ));
        verify_current(&cx, &home, &alloc, v2.generation, |_| {});

        let ProfileOutput::Generations(generations) = execute(WORKSPACE, ProfileAction::List) else {
            panic!("expected generation list");
        };
        assert_eq!(generations.len(), 3);
        assert!(generations.iter().any(|entry| entry.id == v2.generation && entry.active));
        assert!(generations.iter().any(|entry| entry.id == v3.generation && entry.parent == Some(v2.generation)));

        assert!(matches!(
            execute(WORKSPACE, ProfileAction::Pin { target: "1", dir: None, command: None, unpin: false }),
            ProfileOutput::Pin
        ));
        let mut hex = [0; 64];
        let app = blaze_hex::encode_array_str::<32, 64>(v1.app_hash.as_bytes(), &mut hex);
        assert!(matches!(
            execute(WORKSPACE, ProfileAction::Pin { target: app, dir: Some(PROJECT), command: Some("tool"), unpin: false }),
            ProfileOutput::Pin
        ));

        let pinned = ResolvedCommand {
            app_hash: v1.app_hash,
            source: ResolutionSource::DirectoryPin { ancestor_depth: 2 },
        };
        let active = ResolvedCommand {
            app_hash: v2.app_hash,
            source: ResolutionSource::ActiveGeneration(v2.generation),
        };
        assert_eq!(resolve(NESTED), pinned);
        assert_eq!(resolve(OTHER), active);
        for (path, original) in snapshots.iter().zip(originals.iter()) {
            assert_eq!(&read_profile_file(&cx, &home, path), original);
        }

        let before_gc = read_profile_file(&cx, &home, "profile.bzex01");
        let ProfileOutput::Gc(dry_run) = execute(
            WORKSPACE,
            ProfileAction::Gc { keep_ancestors: 0, dry_run: true },
        ) else {
            panic!("expected GC report");
        };
        assert_eq!(read_profile_file(&cx, &home, "profile.bzex01"), before_gc);
        let ProfileOutput::Gc(reclaimed) = execute(
            WORKSPACE,
            ProfileAction::Gc { keep_ancestors: 0, dry_run: false },
        ) else {
            panic!("expected GC report");
        };
        assert_eq!(reclaimed, dry_run);
        assert_eq!(reclaimed.reclaimed_generations, 1);
        assert_eq!(reclaimed.reclaimed_apps, 1);
        assert_eq!(reclaimed.reclaimed_records, 1);
        assert!(reclaimed.reclaimed_bytes > 0);

        verify_current(&cx, &home, &alloc, v2.generation, |store| {
            let log = store.generations();
            assert!(log.get_generation(v1.generation).expect("pinned generation").pinned);
            assert!(log.get_generation(v3.generation).is_none());
            let registry = store.registry();
            assert!(registry.contains_app(&v1.app_hash));
            assert!(registry.contains_app(&v2.app_hash));
            assert!(!registry.contains_app(&v3.app_hash));
            assert!(registry.lookup_page(&record_v3).is_none());
            for (record, expected) in [
                (record_v1, b"tool executable version one"),
                (record_v2, b"tool executable version two"),
            ] {
                let page = registry.lookup_page(&record).expect("live record");
                assert_eq!(registry.read_verified_page(page).expect("verified record").bytes(), expected);
                let key = page_key(record_payload_digest(super::EXECUTABLE_CHIP, expected));
                let cached = lent.get(&key).expect("read Lent page").expect("cached live record");
                assert_eq!(cached.bytes, expected);
            }
        });
        for (path, original) in snapshots[..2].iter().zip(originals[..2].iter()) {
            assert_eq!(&read_profile_file(&cx, &home, path), original);
        }
        assert!(home
            .stat(&cx, &Path::new(snapshots[2]).expect("snapshot path"))
            .expect("stat reclaimed generation snapshot")
            .is_none());
        assert_eq!(resolve(NESTED), pinned);
        assert_eq!(resolve(OTHER), active);
    });
}
