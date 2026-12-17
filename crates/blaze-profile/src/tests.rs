//! Comprehensive `#![no_std]` unit, causal, invariant-oracle, planted-bug, wire-corruption, and
//! OOM-atomicity tests for `blaze-profile`.
//!
//! Every test runs under `blaze_own::testing::Counting` and asserts `counting.assert_empty()` to
//! guarantee zero leaks, zero double-frees, and zero layout mismatches.

#![blaze::sans_io]

use blaze_ids::extent::{
    ExtentEntry, ExtentKind, ExtentManifestMode, ExtentRef, MANIFEST_HEADER_LEN, ManifestRole,
    STORE_EXTENT_ALIGNMENT, UnifiedExtentManifest,
};
use blaze_own::testing::{Counting, every_failure, heap};
use blaze_own::{
    Alloc, BrandedAlloc, DropWith, Erased, LinearGuard,
    cap::{CompactVec, Vec},
};

use crate::gc::ReclaimEntries;
use crate::{
    AppHash, CodeRecordContext, CodeRecordHash, CodeRecordIdentity, CodeRecordInput, GcPolicy,
    GenerationId, ProfileError, ProfileStore,
    ReclaimPlan, ResolutionSource, compute_code_record_hash, compute_def_hash, record_payload_digest,
    empty_generation_hash,
};

const TARGET_TRIPLE: &str = "aarch64-apple-darwin";
const TARGET_CHIP: &str = "apple-m4";
const CONTEXT: CodeRecordContext = CodeRecordContext {
    abi_version: 1,
    cpu_features: [2; 32],
    layout_digest: [3; 32],
    producer_semantics: 4,
    opt_assumptions: [5; 32],
};

/// Helper constructing a verified [`CodeRecordInput`] from canonical definition tag + bytes.
fn make_record<'a>(
    def_tag: &[u8],
    mono_args: &'a [u8],
    target_chip: &'a str,
    payload: &'a [u8],
) -> CodeRecordInput<'a> {
    CodeRecordInput {
        identity: CodeRecordIdentity {
            def_hash: compute_def_hash(def_tag),
            mono_args,
            target_chip,
            context: CONTEXT,
        },
        expected_payload_digest: record_payload_digest(target_chip, payload),
        payload,
    }
}

#[test]
fn code_record_identity_separates_all_dimensions_and_field_boundaries() {
    let base = make_record(b"f", b"a", "bc", b"code").identity;
    let hash = compute_code_record_hash(base);
    for context in [
        CodeRecordContext { abi_version: 2, ..CONTEXT },
        CodeRecordContext { cpu_features: [7; 32], ..CONTEXT },
        CodeRecordContext { layout_digest: [7; 32], ..CONTEXT },
        CodeRecordContext { producer_semantics: 5, ..CONTEXT },
        CodeRecordContext { opt_assumptions: [7; 32], ..CONTEXT },
    ] {
        assert_ne!(hash, compute_code_record_hash(CodeRecordIdentity { context, ..base }));
    }
    for changed in [
        CodeRecordIdentity { def_hash: compute_def_hash(b"g"), ..base },
        CodeRecordIdentity { mono_args: b"ab", ..base },
        CodeRecordIdentity { target_chip: "c", ..base },
        CodeRecordIdentity { mono_args: b"ab", target_chip: "c", ..base },
    ] {
        assert_ne!(hash, compute_code_record_hash(changed));
    }
}

// ---------------------------------------------------------------------------
// 1. 4-App Cross-App Function-Level CodeRecord Deduplication + Verify-Once
// ---------------------------------------------------------------------------

#[test]
fn four_apps_cross_app_coderecord_dedup_and_verify_once() {
    let counting = Counting::new(heap().alloc());
    BrandedAlloc::scope(&counting, |alloc| {
        let mut store = LinearGuard::new(ProfileStore::new(), |s| s.free(alloc));

        // Shared `bstd` + `blaze_blake3` function CodeRecords reused across all 4 apps.
        let bstd_vec_payload = [0xA1u8; 2048];
        let bstd_map_payload = [0xA2u8; 4096];
        let bstd_text_payload = [0xA3u8; 1024];
        let blake3_compress_payload = [0xB1u8; 3072];
        let blake3_tree_payload = [0xB2u8; 2048];

        // App-unique function CodeRecords.
        let blaze_driver_payload = [0xC1u8; 1536];
        let ripgrep_dfa_payload = [0xC2u8; 1280];
        let arbor_dag_payload = [0xC3u8; 1024];
        let ix_rpc_payload = [0xC4u8; 1792];

        let r_bstd_vec = make_record(b"bstd::vec::grow", b"u8", TARGET_CHIP, &bstd_vec_payload);
        let r_bstd_map = make_record(b"bstd::map::lookup", b"Hash32", TARGET_CHIP, &bstd_map_payload);
        let r_bstd_text = make_record(b"bstd::text::write_str", b"", TARGET_CHIP, &bstd_text_payload);
        let r_blake3_c =
            make_record(b"blaze_blake3::compress_8x", b"neon", TARGET_CHIP, &blake3_compress_payload);
        let r_blake3_t =
            make_record(b"blaze_blake3::hash_tree", b"neon", TARGET_CHIP, &blake3_tree_payload);

        let r_blaze = make_record(b"blaze::driver_main", b"", TARGET_CHIP, &blaze_driver_payload);
        let r_rg = make_record(b"ripgrep::dfa_search", b"utf8", TARGET_CHIP, &ripgrep_dfa_payload);
        let r_arbor = make_record(b"arbor::dag_diff", b"", TARGET_CHIP, &arbor_dag_payload);
        let r_ix = make_record(b"ix::rpc_dispatch", b"quic", TARGET_CHIP, &ix_rpc_payload);

        let blaze_hash = store
            .install_app(
                alloc,
                "blaze",
                TARGET_TRIPLE,
                &[r_bstd_vec, r_bstd_map, r_bstd_text, r_blake3_c, r_blake3_t, r_blaze],
            )
            .expect("install blaze");
        let rg_hash = store
            .install_app(
                alloc,
                "ripgrep",
                TARGET_TRIPLE,
                &[r_bstd_vec, r_bstd_map, r_bstd_text, r_blake3_c, r_blake3_t, r_rg],
            )
            .expect("install ripgrep");
        let arbor_hash = store
            .install_app(
                alloc,
                "arbor",
                TARGET_TRIPLE,
                &[r_bstd_vec, r_bstd_map, r_bstd_text, r_blake3_c, r_blake3_t, r_arbor],
            )
            .expect("install arbor");
        let ix_hash = store
            .install_app(
                alloc,
                "ix",
                TARGET_TRIPLE,
                &[r_bstd_vec, r_bstd_map, r_bstd_text, r_blake3_c, r_blake3_t, r_ix],
            )
            .expect("install ix");

        assert_eq!(store.registry().app_count(), 4);
        // 5 shared + 4 unique = 9 physical CodeRecords total (not 24!).
        assert_eq!(store.registry().live_page_count(), 9);

        let shared_sum = 2048u64 + 4096 + 1024 + 3072 + 2048; // 12,288 B
        let unique_sum = 1536u64 + 1280 + 1024 + 1792; // 5,632 B
        let expected_logical = shared_sum * 4 + unique_sum; // 54,784 B
        let expected_physical = shared_sum + unique_sum; // 17,920 B

        let stats = store.dedup_stats();
        assert_eq!(stats.logical_bytes, expected_logical);
        assert_eq!(stats.physical_bytes, expected_physical);
        assert!(stats.physical_bytes < stats.logical_bytes);
        assert_eq!(stats.shared_bytes_saved, expected_logical - expected_physical);
        assert_eq!(stats.shared_records_count, 5);
        assert_eq!(stats.dedup_ratio_x1000, (expected_logical * 1000) / expected_physical);
        assert!(stats.dedup_ratio_x1000 > 3000); // > 3.0x savings!
        // 5 shared records deduplicated across 3 subsequent apps = 15 causal dedup hits.
        assert_eq!(store.registry().dedup_hits(), 15);
        assert_eq!(
            usize::try_from(expected_physical).expect("fit"),
            store.registry().physical_slab_bytes()
        );

        // Verify all 4 apps map shared `bstd` and `blaze_blake3` records to the exact same SharedPageId.
        let m_blaze = store.registry().resolve_app(&blaze_hash).expect("blaze manifest");
        let m_rg = store.registry().resolve_app(&rg_hash).expect("rg manifest");
        let m_arbor = store.registry().resolve_app(&arbor_hash).expect("arbor manifest");
        let m_ix = store.registry().resolve_app(&ix_hash).expect("ix manifest");

        for i in 0..5 {
            let h = m_blaze.code_records[i].record_hash;
            assert_eq!(h, m_rg.code_records[i].record_hash);
            assert_eq!(h, m_arbor.code_records[i].record_hash);
            assert_eq!(h, m_ix.code_records[i].record_hash);
            let pid = store.registry().lookup_page(&h).expect("shared page id");
            let page = store.registry().read_verified_page(pid).expect("verified page");
            assert_eq!(page.app_ref_count(), 4);
        }

        // Verify-once invariant (Rule 74 & Rule 23): launching/reading verified pages 100x
        // performs ZERO additional BLAKE3 verifications.
        let verifs_after_install = store.registry().install_verifications();
        assert_eq!(verifs_after_install, 24);
        for _ in 0..100 {
            for manifest in [m_blaze, m_rg, m_arbor, m_ix] {
                for rec in manifest.code_records {
                    let page = store
                        .registry()
                        .read_verified_page_by_hash(&rec.record_hash)
                        .expect("launch page");
                    assert_eq!(page.payload_digest(), rec.payload_digest);
                    assert_eq!(page.bytes().len(), usize::try_from(rec.byte_len).expect("len"));
                }
            }
        }
        assert_eq!(store.registry().install_verifications(), verifs_after_install);
    });
    counting.assert_empty();
}

// ---------------------------------------------------------------------------
// 2. Strict Install-Time Integrity & Conflict Rejection
// ---------------------------------------------------------------------------

#[test]
fn tampered_coderecord_and_conflict_rejected_loudly() {
    let counting = Counting::new(heap().alloc());
    BrandedAlloc::scope(&counting, |alloc| {
        let mut store = LinearGuard::new(ProfileStore::new(), |s| s.free(alloc));

        let good_payload = [0x5Au8; 512];
        let mut tampered_payload = good_payload;
        tampered_payload[257] ^= 0x01; // 1-bit flip!

        let valid_input = make_record(b"bstd::crypto::verify", b"", TARGET_CHIP, &good_payload);
        let bad_input = CodeRecordInput { payload: &tampered_payload, ..valid_input };

        let err = store
            .install_app(alloc, "evil", TARGET_TRIPLE, &[bad_input])
            .expect_err("tampered payload must fail loudly");
        assert!(matches!(err, ProfileError::CorruptCodeRecord { .. }));
        // Atomic on error: zero state committed.
        assert_eq!(store.registry().app_count(), 0);
        assert_eq!(store.registry().live_page_count(), 0);

        // Install valid app first.
        let _ = store
            .install_app(alloc, "good", TARGET_TRIPLE, &[valid_input])
            .expect("install good");

        // The same compilation identity cannot describe two distinct payloads.
        let conflicting_input = CodeRecordInput {
            expected_payload_digest: record_payload_digest(bad_input.identity.target_chip, &tampered_payload),
            ..bad_input
        };
        let conflict_err = store
            .install_app(alloc, "spoof", TARGET_TRIPLE, &[conflicting_input])
            .expect_err("conflicting code record must fail");
        assert!(matches!(conflict_err, ProfileError::ConflictingCodeRecord { .. }));
        assert_eq!(store.registry().app_count(), 1);

        // Duplicate record in one manifest must fail loudly.
        let dup_err = store
            .install_app(alloc, "dup", TARGET_TRIPLE, &[valid_input, valid_input])
            .expect_err("duplicate record in manifest must fail");
        assert!(matches!(dup_err, ProfileError::DuplicateRecordInManifest { .. }));
    });
    counting.assert_empty();
}

// ---------------------------------------------------------------------------
// 3. Atomic Promote + O(1) Rollback + Switch
// ---------------------------------------------------------------------------

#[test]
fn atomic_promote_and_o1_rollback() {
    let counting = Counting::new(heap().alloc());
    BrandedAlloc::scope(&counting, |alloc| {
        let mut store = LinearGuard::new(ProfileStore::new(), |s| s.free(alloc));

        let p_v1 = [0x11u8; 256];
        let p_v2 = [0x22u8; 256];
        let p_rg = [0x33u8; 256];

        let blaze_v1 = store
            .install_app(
                alloc,
                "blaze",
                TARGET_TRIPLE,
                &[make_record(b"blaze::v1", b"", TARGET_CHIP, &p_v1)],
            )
            .expect("blaze v1");
        let blaze_v2 = store
            .install_app(
                alloc,
                "blaze",
                TARGET_TRIPLE,
                &[make_record(b"blaze::v2", b"", TARGET_CHIP, &p_v2)],
            )
            .expect("blaze v2");
        let rg_v1 = store
            .install_app(
                alloc,
                "rg",
                TARGET_TRIPLE,
                &[make_record(b"rg::v1", b"", TARGET_CHIP, &p_rg)],
            )
            .expect("rg v1");

        // Refuses promoting uninstalled AppHash.
        let fake_hash = AppHash::from_bytes([0xFF; 32]);
        assert_eq!(
            store.promote(alloc, "ghost", fake_hash),
            Err(ProfileError::AppNotFound { app_hash: fake_hash })
        );

        let g1 = store.promote(alloc, "blaze", blaze_v1).expect("gen 1");
        let g2 = store.promote(alloc, "rg", rg_v1).expect("gen 2");
        let g3 = store.promote(alloc, "blaze", blaze_v2).expect("gen 3");
        assert_eq!(g1.raw(), 1);
        assert_eq!(g2.raw(), 2);
        assert_eq!(g3.raw(), 3);
        assert_eq!(store.generations().active_generation_id(), Some(g3));

        // Active gen 3 has blaze@v2 and rg@v1.
        assert_eq!(
            store.resolve_command_canonical("/home/dev", "blaze").expect("res").map(|r| r.app_hash),
            Some(blaze_v2)
        );
        assert_eq!(
            store.resolve_command_canonical("/home/dev", "rg").expect("res").map(|r| r.app_hash),
            Some(rg_v1)
        );

        // O(1) rollback -> gen 2: blaze reverts to v1, rg stays v1.
        let rolled = store.rollback().expect("rollback to gen 2");
        assert_eq!(rolled, g2);
        assert_eq!(
            store.resolve_command_canonical("/home/dev", "blaze").expect("res"),
            Some(crate::ResolvedCommand {
                app_hash: blaze_v1,
                source: ResolutionSource::ActiveGeneration(g2),
            })
        );
        assert_eq!(
            store.resolve_command_canonical("/home/dev", "rg").expect("res").map(|r| r.app_hash),
            Some(rg_v1)
        );

        // O(1) rollback -> gen 1: rg disappears, blaze stays v1.
        assert_eq!(store.rollback().expect("rollback to gen 1"), g1);
        assert_eq!(store.resolve_command_canonical("/home/dev", "rg").expect("res"), None);
        assert_eq!(
            store.resolve_command_canonical("/home/dev", "blaze").expect("res").map(|r| r.app_hash),
            Some(blaze_v1)
        );

        // Rollback from gen 1 fails cleanly with NoParentGeneration.
        assert_eq!(store.rollback(), Err(ProfileError::NoParentGeneration { id: g1 }));

        // O(1) forward switch back to gen 3.
        store.switch_generation(g3).expect("switch to gen 3");
        assert_eq!(
            store.resolve_command_canonical("/home/dev", "blaze").expect("res").map(|r| r.app_hash),
            Some(blaze_v2)
        );
    });
    counting.assert_empty();
}

// ---------------------------------------------------------------------------
// 4. Per-Directory Pinning, Ancestor Walk, Windows Paths & Traversal Rejection
// ---------------------------------------------------------------------------

#[test]
fn per_directory_pinning_ancestor_walk_and_traversal_rejection() {
    let counting = Counting::new(heap().alloc());
    BrandedAlloc::scope(&counting, |alloc| {
        let mut store = LinearGuard::new(ProfileStore::new(), |s| s.free(alloc));

        let p1 = [0x01u8; 128];
        let p2 = [0x02u8; 128];
        let p3 = [0x03u8; 128];
        let blaze_v1 = store
            .install_app(alloc, "blaze", TARGET_TRIPLE, &[make_record(b"b1", b"", TARGET_CHIP, &p1)])
            .expect("v1");
        let blaze_v2 = store
            .install_app(alloc, "blaze", TARGET_TRIPLE, &[make_record(b"b2", b"", TARGET_CHIP, &p2)])
            .expect("v2");
        let blaze_v3 = store
            .install_app(alloc, "blaze", TARGET_TRIPLE, &[make_record(b"b3", b"", TARGET_CHIP, &p3)])
            .expect("v3");

        let g1 = store.promote(alloc, "blaze", blaze_v3).expect("global v3");

        // Pin repoA -> blaze@v1, repoB -> blaze@v2, nested repoA/sub -> blaze@v3.
        store.pin_directory(alloc, "/work/repoA/", "blaze", blaze_v1).expect("pin repoA");
        store.pin_directory(alloc, "/work/repoB", "blaze", blaze_v2).expect("pin repoB");
        store
            .pin_directory(alloc, "/work/repoA/sub", "blaze", blaze_v3)
            .expect("pin nested");
        // Windows path pinning (normalized to `C:/Projects/WinRepo`).
        store
            .pin_directory(alloc, "c:\\Projects\\WinRepo\\", "blaze", blaze_v2)
            .expect("pin windows");

        // Simultaneous per-directory resolution: repoA gets v1, repoB gets v2!
        let r_a = store
            .resolve_command(alloc, "/work/repoA/crates/core", "blaze")
            .expect("resolve repoA")
            .expect("found");
        assert_eq!(r_a.app_hash, blaze_v1);
        assert_eq!(r_a.source, ResolutionSource::DirectoryPin { ancestor_depth: 2 });

        let r_b = store
            .resolve_command(alloc, "/work/repoB/src", "blaze")
            .expect("resolve repoB")
            .expect("found");
        assert_eq!(r_b.app_hash, blaze_v2);
        assert_eq!(r_b.source, ResolutionSource::DirectoryPin { ancestor_depth: 1 });

        // Nested override wins over parent repoA pin.
        let r_nested = store
            .resolve_command(alloc, "/work/repoA/sub/deep", "blaze")
            .expect("resolve nested")
            .expect("found");
        assert_eq!(r_nested.app_hash, blaze_v3);
        assert_eq!(r_nested.source, ResolutionSource::DirectoryPin { ancestor_depth: 1 });

        // Unpinned directory falls back to active_gen (v3).
        let r_global = store
            .resolve_command(alloc, "/work/other/dir", "blaze")
            .expect("resolve global")
            .expect("found");
        assert_eq!(r_global.app_hash, blaze_v3);
        assert_eq!(r_global.source, ResolutionSource::ActiveGeneration(g1));

        // Windows ancestor walk matches normalized drive & slash form.
        let r_win = store
            .resolve_command(alloc, "C:\\Projects\\WinRepo\\crates\\cli", "blaze")
            .expect("resolve win")
            .expect("found");
        assert_eq!(r_win.app_hash, blaze_v2);
        assert_eq!(r_win.source, ResolutionSource::DirectoryPin { ancestor_depth: 2 });

        // Adversarial path traversal & invalid paths MUST be rejected everywhere.
        let traversal_cases = [
            "/work/repoA/../repoB",
            "/work/repoA/..",
            "../repoA",
            "..",
            "/work/./repoA",
            "C:\\Projects\\..\\Secret",
        ];
        for bad in traversal_cases {
            assert_eq!(
                store.resolve_command(alloc, bad, "blaze"),
                Err(ProfileError::PathTraversal),
                "expected PathTraversal for {bad}"
            );
            assert_eq!(
                store.pin_directory(alloc, bad, "blaze", blaze_v1),
                Err(ProfileError::PathTraversal),
                "expected PathTraversal on pin for {bad}"
            );
        }

        let invalid_cases = ["", "relative/path", "/work//repoA", "/work/repoA\0x", "C://foo"];
        for bad in invalid_cases {
            assert_eq!(
                store.resolve_command(alloc, bad, "blaze"),
                Err(ProfileError::InvalidPath),
                "expected InvalidPath for {bad}"
            );
        }
    });
    counting.assert_empty();
}

// ---------------------------------------------------------------------------
// 5. Reachability GC + Shared Record Preservation + Planted-Bug Controls
// ---------------------------------------------------------------------------

/// GC invariant oracle verifying BOTH soundness (every reachable root survives with byte-identical
/// payloads) AND completeness (zero unreachable generations, apps, or CodeRecords remain).
fn assert_gc_oracle<'id, A: core::alloc::Allocator>(
    alloc: &BrandedAlloc<'id, A>,
    store: &ProfileStore<'id>,
    policy: GcPolicy,
) {
    // 1. Completeness: follow-up GC plan MUST be completely empty.
    let followup = LinearGuard::new(store.plan_gc(alloc, policy).expect("followup plan"), |p| {
        p.free(alloc)
    });
    assert!(
        followup.is_empty(),
        "GC oracle completeness violation: leftover dead gens={}, apps={}, records={}",
        followup.dead_generations.len(),
        followup.dead_apps.len(),
        followup.dead_records.len()
    );

    // 2. Soundness: every binding in every surviving generation & directory pin resolves to an
    //    installed manifest whose every CodeRecord page is live and matches its ExtentId.
    for g in store.generations().generations() {
        for b in g.bindings.as_slice() {
            let m = store
                .registry()
                .resolve_app(&b.app_hash)
                .expect("surviving generation app must be installed");
            for rec in m.code_records {
                let page = store
                    .registry()
                    .read_verified_page_by_hash(&rec.record_hash)
                    .expect("surviving app CodeRecord must be live");
                assert_eq!(record_payload_digest(page.identity().target_chip, page.bytes()), rec.payload_digest);
            }
        }
    }
    for pin in store.generations().directory_pins() {
        let m = store
            .registry()
            .resolve_app(&pin.app_hash)
            .expect("pinned dir app must be installed");
        for rec in m.code_records {
            let page = store
                .registry()
                .read_verified_page_by_hash(&rec.record_hash)
                .expect("pinned dir CodeRecord must be live");
            assert_eq!(record_payload_digest(page.identity().target_chip, page.bytes()), rec.payload_digest);
        }
    }
}

#[test]
fn gc_reclaims_dead_gen_preserves_shared_and_planted_bug_controls() {
    let counting = Counting::new(heap().alloc());
    BrandedAlloc::scope(&counting, |alloc| {
        let mut store = LinearGuard::new(ProfileStore::new(), |s| s.free(alloc));

        let shared_bstd = [0xAAu8; 4096];
        let shared_blake3 = [0xBBu8; 2048];
        let v1_only = [0x11u8; 1500];
        let v2_only = [0x22u8; 1600];
        let rg_only = [0x33u8; 1700];
        let arbor_only = [0x44u8; 1800];

        let r_bstd = make_record(b"bstd::core", b"", TARGET_CHIP, &shared_bstd);
        let r_blake3 = make_record(b"blaze_blake3::hash", b"", TARGET_CHIP, &shared_blake3);
        let r_v1 = make_record(b"blaze::v1_only", b"", TARGET_CHIP, &v1_only);
        let r_v2 = make_record(b"blaze::v2_only", b"", TARGET_CHIP, &v2_only);
        let r_rg = make_record(b"ripgrep::only", b"", TARGET_CHIP, &rg_only);
        let r_arbor = make_record(b"arbor::only", b"", TARGET_CHIP, &arbor_only);

        let bstd_hash = compute_code_record_hash(r_bstd.identity);
        let blake3_hash = compute_code_record_hash(r_blake3.identity);
        let v1_rec_hash = compute_code_record_hash(r_v1.identity);
        let arbor_rec_hash = compute_code_record_hash(r_arbor.identity);

        let blaze_v1 = store
            .install_app(alloc, "blaze", TARGET_TRIPLE, &[r_bstd, r_blake3, r_v1])
            .expect("blaze v1");
        let blaze_v2 = store
            .install_app(alloc, "blaze", TARGET_TRIPLE, &[r_bstd, r_blake3, r_v2])
            .expect("blaze v2");
        let rg_v1 = store
            .install_app(alloc, "ripgrep", TARGET_TRIPLE, &[r_bstd, r_blake3, r_rg])
            .expect("rg v1");
        let arbor_v1 = store
            .install_app(alloc, "arbor", TARGET_TRIPLE, &[r_bstd, r_arbor])
            .expect("arbor v1");

        let bstd_page_id = store.registry().lookup_page(&bstd_hash).expect("bstd pid");
        let blake3_page_id = store.registry().lookup_page(&blake3_hash).expect("blake3 pid");

        // gen 1: blaze@v1 + rg@v1. gen 2: blaze@v2 + rg@v1. arbor@v1 pinned only via directory.
        let g1 = store
            .promote_batch(alloc, &[("blaze", blaze_v1), ("rg", rg_v1)])
            .expect("gen 1");
        let g2 = store.promote(alloc, "blaze", blaze_v2).expect("gen 2");
        store
            .pin_directory(alloc, "/work/arbor_repo", "arbor", arbor_v1)
            .expect("pin arbor dir");

        let slab_before = store.registry().physical_slab_bytes();
        assert_eq!(slab_before, 4096 + 2048 + 1500 + 1600 + 1700 + 1800);

        let erased = Erased::new(alloc.alloc());
        let handle = erased.handle();

        // --- Planted-Bug Control #1 (Soundness guard): trying to delete a shared live record
        //     used by surviving apps MUST be refused by `apply_gc` by construction! ---
        {
            let mut bad_dead_gens = LinearGuard::new(Vec::new(), |v| v.drop_with(handle));
            with alloc = handle { bad_dead_gens.try_push(g1).expect("push g1"); }
            let mut bad_dead_apps = LinearGuard::new(Vec::new(), |v| v.drop_with(handle));
            with alloc = handle { bad_dead_apps.try_push(blaze_v1).expect("push blaze_v1"); }
            let mut bad_dead_records = LinearGuard::new(Vec::new(), |v| v.drop_with(handle));
            // Planted bug: naively marks `bstd` (shared with blaze_v2, rg_v1, arbor_v1!) as dead.
            with alloc = handle { bad_dead_records.try_push(bstd_hash).expect("push bstd"); }
            let bad_plan = LinearGuard::new(
                ReclaimPlan {
                    policy: GcPolicy::strict(),
                    _brand: alloc.brand(),
                    entries: ReclaimEntries {
                        dead_generations: LinearGuard::dismiss(bad_dead_gens),
                        dead_apps: LinearGuard::dismiss(bad_dead_apps),
                        dead_records: LinearGuard::dismiss(bad_dead_records),
                    },
                    live_generations_count: 1,
                    live_apps_count: 3,
                    live_records_count: 5,
                    reclaimable_bytes: 4096,
                },
                |p| p.free(alloc),
            );
            assert_eq!(
                store.apply_gc(alloc, &bad_plan),
                Err(ProfileError::CannotReclaimLiveRecord { record_hash: bstd_hash })
            );
            // Nothing was mutated on refusal.
            assert_eq!(store.generations().generation_count(), 2);
            assert_eq!(store.registry().physical_slab_bytes(), slab_before);
        }

        // Omitting the last owner's unshared record must abort before mutation.
        let plan = LinearGuard::new(
            store.plan_gc(alloc, GcPolicy::strict()).expect("plan gc"),
            |p| p.free(alloc),
        );
        assert_eq!(plan.dead_generations.as_slice(), &[g1]);
        assert_eq!(plan.dead_apps.as_slice(), &[blaze_v1]);
        assert_eq!(plan.dead_records.as_slice(), &[v1_rec_hash]);
        assert_eq!(plan.reclaimable_bytes, 1500);

        {
            let mut buggy_gens = LinearGuard::new(Vec::new(), |v| v.drop_with(handle));
            with alloc = handle { buggy_gens.try_push(g1).expect("push"); }
            let mut buggy_apps = LinearGuard::new(Vec::new(), |v| v.drop_with(handle));
            with alloc = handle { buggy_apps.try_push(blaze_v1).expect("push"); }
            let buggy_plan = LinearGuard::new(
                ReclaimPlan {
                    policy: GcPolicy::strict(),
                    _brand: alloc.brand(),
                    entries: ReclaimEntries {
                        dead_generations: LinearGuard::dismiss(buggy_gens),
                        dead_apps: LinearGuard::dismiss(buggy_apps),
                        dead_records: Vec::new(), // planted bug: forgot dead_records!
                    },
                    live_generations_count: 1,
                    live_apps_count: 3,
                    live_records_count: 6,
                    reclaimable_bytes: 0,
                },
                |p| p.free(alloc),
            );
            let before = LinearGuard::new(store.encode_wire(alloc).expect("before"), |e| e.free(alloc));
            assert_eq!(
                store.apply_gc(alloc, &buggy_plan),
                Err(ProfileError::WireOrphanPage { record_hash: v1_rec_hash })
            );
            let after = LinearGuard::new(store.encode_wire(alloc).expect("after"), |e| e.free(alloc));
            assert_eq!(before.as_bytes(), after.as_bytes());
        }
        let report = store.apply_gc(alloc, &plan).expect("apply complete plan");
        assert_eq!(report.reclaimed_records, 1);
        assert_eq!(report.reclaimed_bytes, 1500);

        // Physical slab shrank by EXACTLY `v1_only` (1500 bytes)!
        assert_eq!(store.registry().physical_slab_bytes(), slab_before - 1500);
        assert_eq!(store.registry().lookup_page(&v1_rec_hash), None);

        // Surviving shared pages keep stable SharedPageIds and byte-identical contents.
        assert_eq!(store.registry().lookup_page(&bstd_hash), Some(bstd_page_id));
        assert_eq!(store.registry().lookup_page(&blake3_hash), Some(blake3_page_id));
        assert_eq!(
            store.registry().read_verified_page(bstd_page_id).expect("bstd").bytes(),
            &shared_bstd
        );
        assert_eq!(
            store.registry().read_verified_page(blake3_page_id).expect("blake3").bytes(),
            &shared_blake3
        );
        // Active generation & directory pin survived cleanly.
        assert_eq!(store.generations().active_generation_id(), Some(g2));
        assert_eq!(
            store.resolve_command_canonical("/work/arbor_repo", "arbor").expect("arbor").map(|r| r.app_hash),
            Some(arbor_v1)
        );
        // Rollback into reclaimed gen 1 fails cleanly (no dangling generation).
        assert_eq!(store.rollback(), Err(ProfileError::GenerationNotFound { id: g1 }));

        assert_gc_oracle(alloc, &store, GcPolicy::strict());

        // Unpin `/work/arbor_repo` and run GC -> `arbor@v1` and `arbor_only` are reclaimed while
        // shared `bstd` stays alive (still referenced by `blaze@v2` and `rg@v1`).
        assert!(store.unpin_directory(alloc, "/work/arbor_repo", "arbor").expect("unpin"));
        let plan2 = LinearGuard::new(
            store.plan_gc(alloc, GcPolicy::strict()).expect("plan2"),
            |p| p.free(alloc),
        );
        assert_eq!(plan2.dead_apps.as_slice(), &[arbor_v1]);
        assert_eq!(plan2.dead_records.as_slice(), &[arbor_rec_hash]);
        let rep2 = store.apply_gc(alloc, &plan2).expect("apply2");
        assert_eq!(rep2.reclaimed_apps, 1);
        assert_eq!(rep2.reclaimed_records, 1);
        assert_eq!(rep2.reclaimed_bytes, 1800);
        assert_eq!(store.registry().lookup_page(&bstd_hash), Some(bstd_page_id));
        assert_gc_oracle(alloc, &store, GcPolicy::strict());
    });
    counting.assert_empty();
}

#[test]
fn stale_gc_plan_cannot_orphan_a_previously_shared_page() {
    let counting = Counting::new(heap().alloc());
    BrandedAlloc::scope(&counting, |alloc| {
        let mut store = LinearGuard::new(ProfileStore::new(), |s| s.free(alloc));
        let shared = make_record(b"shared", b"", TARGET_CHIP, b"code");
        let record_hash = compute_code_record_hash(shared.identity);
        let a = store.install_app(alloc, "a", TARGET_TRIPLE, &[shared]).expect("install a");
        let b = store.install_app(alloc, "b", TARGET_TRIPLE, &[shared]).expect("install b");
        store.pin_directory(alloc, "/work", "cmd", a).expect("pin a");
        let stale = LinearGuard::new(
            store.plan_gc(alloc, GcPolicy::strict()).expect("plan to remove b"),
            |p| p.free(alloc),
        );
        assert_eq!(stale.dead_apps.as_slice(), &[b]);
        assert!(stale.dead_records.is_empty());
        store.pin_directory(alloc, "/work", "cmd", b).expect("replace pin");
        let fresh = LinearGuard::new(
            store.plan_gc(alloc, GcPolicy::strict()).expect("plan to remove a"),
            |p| p.free(alloc),
        );
        assert_eq!(store.apply_gc(alloc, &fresh).expect("remove a").reclaimed_apps, 1);
        assert!(store.unpin_directory(alloc, "/work", "cmd").expect("unpin b"));
        assert_eq!(store.apply_gc(alloc, &stale), Err(ProfileError::WireOrphanPage { record_hash }));
        assert!(store.registry().contains_app(&b));
        store.encode_wire(alloc).expect("still encodable").free(alloc);
    });
    counting.assert_empty();
}

// ---------------------------------------------------------------------------
// 6. Deterministic BZEX01 Wire Round-Trip & 1-Bit Corruption Rejection
// ---------------------------------------------------------------------------

#[test]
fn profile_payloads_share_extent_identity_by_role() {
    let bytes = b"same bytes";
    for (chip, kind) in [
        (TARGET_CHIP, ExtentKind::Executable),
        (crate::AUXILIARY_CHIP, ExtentKind::ColdPayload),
        (crate::SEGMENT_CHIP, ExtentKind::ReadOnly),
    ] {
        assert_eq!(record_payload_digest(chip, bytes), ExtentRef::new(kind, STORE_EXTENT_ALIGNMENT, bytes).id);
    }
}

#[test]
fn exhausted_generation_keeps_wire_and_active_root_unchanged() {
    let counting = Counting::new(heap().alloc());
    BrandedAlloc::scope(&counting, |alloc| {
        let mut store = LinearGuard::new(ProfileStore::new(), |s| s.free(alloc));
        let app = store
            .install_app(alloc, "tool", TARGET_TRIPLE, &[make_record(b"v1", b"", TARGET_CHIP, b"one")])
            .expect("install");
        let active = store.promote(alloc, "tool", app).expect("active");
        store.generations.set_wire_header_state(u64::MAX - 1, Some(active)).expect("last valid next id");
        let before = LinearGuard::new(store.encode_wire(alloc).expect("before"), |e| e.free(alloc));
        assert_eq!(store.remove_command(alloc, "tool"), Err(ProfileError::GenerationIdOverflow));
        let after = LinearGuard::new(store.encode_wire(alloc).expect("after"), |e| e.free(alloc));
        assert_eq!(before.as_bytes(), after.as_bytes());
        let loaded = LinearGuard::new(
            ProfileStore::decode_wire(alloc, after.as_bytes()).expect("round trip"),
            |d| d.free(alloc),
        );
        assert_eq!(loaded.store.generations().active_generation_id(), Some(active));
        assert_eq!(loaded.store.generations().next_generation_id(), u64::MAX - 1);
    });
    counting.assert_empty();
}

#[test]
fn generation_wire_shares_unchanged_bindings_across_branches_and_gc() {
    let counting = Counting::new(heap().alloc());
    BrandedAlloc::scope(&counting, |alloc| {
        let mut store = LinearGuard::new(ProfileStore::new(), |s| s.free(alloc));
        let first = store
            .install_app(alloc, "tool", TARGET_TRIPLE, &[make_record(b"v1", b"", TARGET_CHIP, b"one")])
            .expect("install v1");
        let second = store
            .install_app(alloc, "tool", TARGET_TRIPLE, &[make_record(b"v2", b"", TARGET_CHIP, b"two")])
            .expect("install v2");
        let names = [
            "a", "aa", "ab", "ac", "ad", "ae", "af", "ag", "ah", "ai", "aj", "ak", "al",
            "am", "an", "ao", "ap", "aq", "ar", "as", "at", "au", "av", "aw", "ax", "ay",
        ];
        let base = store.promote_batch(alloc, &names.map(|name| (name, first))).expect("base");
        let initial = LinearGuard::new(store.encode_wire(alloc).expect("base wire"), |e| e.free(alloc));
        let mut tip = base;
        for round in 0..24 {
            let app = if round % 2 == 0 { second } else { first };
            tip = store.promote(alloc, "a", app).expect("replace prefix");
        }
        let log = store.generations();
        assert_eq!(
            log.get_generation(base).expect("base").root_hash,
            log.get_generation(tip).expect("tip").root_hash
        );
        store.switch_generation(base).expect("fork");
        let fork = store.remove_command(alloc, "a").expect("delete prefix");
        let image = LinearGuard::new(store.encode_wire(alloc).expect("history"), |e| e.free(alloc));
        // Even just the unchanged app hashes in flat snapshots would exceed this bound.
        assert!(image.as_bytes().len() - initial.as_bytes().len() < 25 * (names.len() - 1) * 32);
        let mut decoded = LinearGuard::new(
            ProfileStore::decode_wire(alloc, image.as_bytes()).expect("decode history"),
            |d| d.free(alloc),
        );
        let restored = &mut decoded.store;
        assert_eq!(restored.generations().active_generation_id(), Some(fork));
        assert_eq!(restored.resolve_command_canonical("/", "a").expect("deleted"), None);
        assert_eq!(restored.rollback().expect("fork parent"), base);
        restored.switch_generation(tip).expect("other branch");
        restored.rollback().expect("previous replacement");
        assert_eq!(
            restored.resolve_command_canonical("/", "a").expect("lookup").map(|r| r.app_hash),
            Some(second)
        );

        // Removing the parent must leave the surviving branch independently decodable.
        restored.switch_generation(fork).expect("select fork");
        let plan = LinearGuard::new(restored.plan_gc(alloc, GcPolicy::strict()).expect("plan"), |p| {
            p.free(alloc)
        });
        restored.apply_gc(alloc, &plan).expect("prune");
        let pruned = LinearGuard::new(restored.encode_wire(alloc).expect("encode fork"), |e| e.free(alloc));
        let mut survivor = LinearGuard::new(
            ProfileStore::decode_wire(alloc, pruned.as_bytes()).expect("decode fork"),
            |d| d.free(alloc),
        );
        assert_eq!(survivor.store.rollback(), Err(ProfileError::GenerationNotFound { id: base }));
        let active = survivor.store.generations().active_generation().expect("surviving fork");
        assert_eq!(active.lookup("a"), None);
        for name in &names[1..] {
            assert_eq!(active.lookup(name), Some(first));
        }
    });
    counting.assert_empty();
}

#[test]
fn wire_bzex01_roundtrip_determinism_and_1bit_corruption() {
    let counting = Counting::new(heap().alloc());
    BrandedAlloc::scope(&counting, |alloc| {

        let shared_a = [0x61u8; 512];
        let shared_b = [0x62u8; 384];
        let uniq_1 = [0x71u8; 256];
        let uniq_2 = [0x72u8; 320];

        let r_sa = make_record(b"bstd::alloc", b"arena", TARGET_CHIP, &shared_a);
        let r_sb = make_record(b"blaze_blake3::scalar", b"", TARGET_CHIP, &shared_b);
        let r_u1 = make_record(b"blaze::main", b"", TARGET_CHIP, &uniq_1);
        let r_u2 = make_record(b"ix::main", b"", TARGET_CHIP, &uniq_2);

        // Build Store A installing apps in order (blaze, ix).
        let mut store_a = LinearGuard::new(ProfileStore::new(), |s| s.free(alloc));
        let h_blaze_a = store_a
            .install_app(alloc, "blaze", TARGET_TRIPLE, &[r_sa, r_sb, r_u1])
            .expect("a blaze");
        let h_ix_a = store_a
            .install_app(alloc, "ix", TARGET_TRIPLE, &[r_sa, r_sb, r_u2])
            .expect("a ix");
        let g1_a = store_a.promote(alloc, "blaze", h_blaze_a).expect("g1");
        store_a.pin_generation(g1_a).expect("pin g1");
        let _g2_a = store_a.promote(alloc, "ix", h_ix_a).expect("g2");
        store_a
            .pin_directory(alloc, "/work/repoA", "blaze", h_blaze_a)
            .expect("pin a");

        // Build Store B installing apps in REVERSE order (ix, blaze) — wire bytes MUST be identical!
        let mut store_b = LinearGuard::new(ProfileStore::new(), |s| s.free(alloc));
        let h_ix_b = store_b
            .install_app(alloc, "ix", TARGET_TRIPLE, &[r_sa, r_sb, r_u2])
            .expect("b ix");
        let h_blaze_b = store_b
            .install_app(alloc, "blaze", TARGET_TRIPLE, &[r_sa, r_sb, r_u1])
            .expect("b blaze");
        assert_eq!(h_blaze_a, h_blaze_b);
        assert_eq!(h_ix_a, h_ix_b);
        let g1_b = store_b.promote(alloc, "blaze", h_blaze_b).expect("g1");
        store_b.pin_generation(g1_b).expect("pin g1");
        let _g2_b = store_b.promote(alloc, "ix", h_ix_b).expect("g2");
        store_b
            .pin_directory(alloc, "/work/repoA", "blaze", h_blaze_b)
            .expect("pin b");

        let enc_a = LinearGuard::new(store_a.encode_wire(alloc).expect("encode a"), |e| {
            e.free(alloc)
        });
        let enc_b = LinearGuard::new(store_b.encode_wire(alloc).expect("encode b"), |e| {
            e.free(alloc)
        });

        let manifest = UnifiedExtentManifest::decode(enc_a.as_bytes()).expect("authenticated prefix");
        assert_eq!(manifest.header.mode, ExtentManifestMode::ProfileGraph);
        assert_eq!(manifest.header.role, ManifestRole::Profile);
        assert_eq!(manifest.header.root, enc_a.root_digest.0);
        assert_eq!(manifest.entries().count(), store_a.registry().live_page_count());
        assert_eq!(enc_a.root_digest, enc_b.root_digest);
        assert_eq!(enc_a.as_bytes(), enc_b.as_bytes());

        // Round-trip decode & full verification.
        let decoded = LinearGuard::new(
            ProfileStore::decode_wire(alloc, enc_a.as_bytes()).expect("decode wire"),
            |d| d.free(alloc),
        );
        assert_eq!(decoded.root_digest, enc_a.root_digest);
        assert_eq!(decoded.store.dedup_stats(), store_a.dedup_stats());
        assert_eq!(
            decoded.store.generations().active_generation_id(),
            store_a.generations().active_generation_id()
        );
        assert_eq!(
            decoded.store.resolve_command_canonical("/work/repoA/src", "blaze").expect("res"),
            store_a.resolve_command_canonical("/work/repoA/src", "blaze").expect("res")
        );
        assert_eq!(
            decoded.store.resolve_command_canonical("/other", "ix").expect("res"),
            store_a.resolve_command_canonical("/other", "ix").expect("res")
        );

        // Re-encoding decoded store reproduces byte-for-byte identical BZEX01 wire image.
        let enc_rt = LinearGuard::new(
            decoded.store.encode_wire(alloc).expect("re-encode"),
            |e| e.free(alloc),
        );
        assert_eq!(enc_rt.as_bytes(), enc_a.as_bytes());

        // Probe header fields, root, contract, extent table and payloads.
        let orig = enc_a.as_bytes();
        let len = orig.len();
        let table = MANIFEST_HEADER_LEN + manifest.contract.len();
        let probe_offsets = [
            0usize, 6, 7, 8, 12, 16, MANIFEST_HEADER_LEN - 1,
            MANIFEST_HEADER_LEN, MANIFEST_HEADER_LEN + 150,
            table - 1, table, manifest.header.prefix_len - 1,
            manifest.header.prefix_len, len - 1,
        ];
        let erased = Erased::new(alloc.alloc());
        let handle = erased.handle();
        let store_alloc = alloc;
        with alloc = handle {
            for &offset in &probe_offsets {
                let mut corrupted = LinearGuard::new(
                    CompactVec::try_with_capacity(len).expect("cap"),
                    |v| v.drop_with(handle),
                );
                corrupted.try_extend_from_slice(orig).expect("copy");
                corrupted.as_mut_slice()[offset] ^= 0x01; // exact 1-bit flip
                if let Ok(d) = ProfileStore::decode_wire(store_alloc, corrupted.as_slice()) {
                    d.free(store_alloc);
                    panic!("1-bit flip at offset {offset} MUST be rejected");
                }
            }

            // A valid outer root cannot authorize a contradictory startup bit.
            let mut forged = LinearGuard::new(CompactVec::new(), |v| v.drop_with(handle));
            forged.try_extend_from_slice(orig).expect("copy");
            forged.as_mut_slice()[table] ^= 1;
            let header = UnifiedExtentManifest::encode(
                manifest.header.mode, manifest.header.role, manifest.contract,
                &forged.as_slice()[table..manifest.header.prefix_len],
            ).expect("recompute manifest root");
            forged.as_mut_slice()[..MANIFEST_HEADER_LEN].copy_from_slice(&header);
            match ProfileStore::decode_wire(store_alloc, forged.as_slice()) {
                Err(ProfileError::WireRecordMetadataMismatch { .. }) => {}
                Err(error) => panic!("expected descriptor mismatch, got {error:?}"),
                Ok(decoded) => {
                    decoded.free(store_alloc);
                    panic!("accepted a startup bit contradicting the producer");
                }
            }

            // Truncated wire and trailing garbage MUST be rejected.
            match ProfileStore::decode_wire(store_alloc, &orig[..len - 1]) {
                Err(ProfileError::WireTruncated) => {}
                Ok(d) => {
                    d.free(store_alloc);
                    panic!("truncated wire must be rejected");
                }
                Err(other) => panic!("expected WireTruncated, got {other:?}"),
            }
            let mut with_trailer = LinearGuard::new(
                CompactVec::try_with_capacity(len + 1).expect("cap"),
                |v| v.drop_with(handle),
            );
            with_trailer.try_extend_from_slice(orig).expect("copy");
            with_trailer.try_push(0u8).expect("push");
            match ProfileStore::decode_wire(store_alloc, with_trailer.as_slice()) {
                Err(ProfileError::WireTrailingBytes { remaining: 1 }) => {}
                Ok(d) => {
                    d.free(store_alloc);
                    panic!("trailing garbage must be rejected");
                }
                Err(other) => panic!("expected WireTrailingBytes(1), got {other:?}"),
            }
        }
    });
    counting.assert_empty();
}

// ---------------------------------------------------------------------------
// 7. Exhaustive Allocation-Failure Atomicity (Zero Leaks Under OOM)
// ---------------------------------------------------------------------------

#[test]
fn exhaustive_oom_zero_leaks_and_no_panics() {
    let payload_shared = [0x42u8; 128];
    let payload_u1 = [0x43u8; 96];
    let payload_u2 = [0x44u8; 96];
    let r_s = make_record(b"bstd::shared", b"", TARGET_CHIP, &payload_shared);
    let r_1 = make_record(b"app1::main", b"", TARGET_CHIP, &payload_u1);
    let r_2 = make_record(b"app2::main", b"", TARGET_CHIP, &payload_u2);

    let base = heap().alloc();
    let points = every_failure(&base, |failing_alloc| -> Result<(), ProfileError> {
        BrandedAlloc::scope(failing_alloc, |alloc| {
            let mut store = LinearGuard::new(ProfileStore::new(), |s| s.free(alloc));

            let a1 = store.install_app(alloc, "app1", TARGET_TRIPLE, &[r_s, r_1])?;
            let a2 = store.install_app(alloc, "app2", TARGET_TRIPLE, &[r_s, r_2])?;
            let _g1 = store.promote(alloc, "app", a1)?;
            let _g2 = store.promote(alloc, "app", a2)?;
            // Do NOT pin `a1` so GC actually reclaims `g1`, `a1`, and `r_1`, exercising
            // atomic payload & key slab compaction under every OOM failure point!
            let plan = LinearGuard::new(store.plan_gc(alloc, GcPolicy::strict())?, |p| {
                p.free(alloc)
            });
            let _ = store.apply_gc(alloc, &plan)?;
            // Post-GC invariant: physical_slab_bytes always matches dedup_stats().physical_bytes.
            assert_eq!(
                u64::try_from(store.registry().physical_slab_bytes()).unwrap_or(u64::MAX),
                store.dedup_stats().physical_bytes
            );
            store.pin_directory(alloc, "/work/p", "app", a2)?;
            let encoded = LinearGuard::new(store.encode_wire(alloc)?, |e| e.free(alloc));
            let decoded = ProfileStore::decode_wire(alloc, encoded.as_bytes())?;
            decoded.free(alloc);
            Ok(())
        })
    })
    .expect("zero leaks and zero panics across every allocation failure point");
    assert!(points > 0);

    // Also verify GenerationId::new(0) is None and non-zero is Some.
    assert_eq!(GenerationId::new(0), None);
    assert_eq!(GenerationId::new(7).map(GenerationId::raw), Some(7));
    assert_eq!(CodeRecordHash::ZERO.as_bytes(), &[0u8; 32]);
}

// ---------------------------------------------------------------------------
// 8. Crafted-Wire Inner Validation (Valid Outer Checksum, Malicious Body)
// ---------------------------------------------------------------------------

fn append_context(body: &mut CompactVec<u8>) using alloc: Alloc<'_> {
    body.try_extend_from_slice(&CONTEXT.abi_version.to_le_bytes()).expect("ABI");
    body.try_extend_from_slice(&CONTEXT.cpu_features).expect("CPU");
    body.try_extend_from_slice(&CONTEXT.layout_digest).expect("layout");
    body.try_extend_from_slice(&CONTEXT.producer_semantics.to_le_bytes()).expect("producer");
    body.try_extend_from_slice(&CONTEXT.opt_assumptions).expect("assumptions");
}

fn wrap_wire_body(body: &[u8], payload: Option<&[u8]>) -> CompactVec<u8> using alloc: Alloc<'_> {
    let entry = payload.map(|bytes| ExtentEntry {
        extent: ExtentRef::new(ExtentKind::Executable, STORE_EXTENT_ALIGNMENT, bytes),
        startup: true,
    }.encode());
    let table = entry.as_ref().map_or(&[][..], |bytes| &bytes[..]);
    let header = UnifiedExtentManifest::encode(
        ExtentManifestMode::ProfileGraph, ManifestRole::Profile, body, table,
    ).expect("authenticated test manifest");
    let mut wire = LinearGuard::new(CompactVec::new(), |v| v.drop_with(alloc));
    wire.try_extend_from_slice(&header).expect("header");
    wire.try_extend_from_slice(body).expect("contract");
    wire.try_extend_from_slice(table).expect("table");
    if let Some(bytes) = payload {
        wire.try_extend_from_slice(bytes).expect("payload");
    }
    LinearGuard::dismiss(wire)
}

#[test]
fn impossible_wire_sizes_fail_before_allocating() {
    let counting = Counting::new(heap().alloc());
    BrandedAlloc::scope(&counting, |alloc| {
        let reject = |wire: &[u8], expected: ProfileError| {
            let before = counting.allocations();
            match ProfileStore::decode_wire(alloc, wire) {
                Err(error) => assert_eq!(error, expected),
                Ok(decoded) => {
                    decoded.free(alloc);
                    panic!("accepted impossible profile sizes");
                }
            }
            assert_eq!(counting.allocations(), before);
        };
        let erased = Erased::new(alloc.alloc());
        let handle = erased.handle();
        with alloc = handle {
            // 64 individually legal extents total one byte more than the u32 slab.
            // Only the authenticated prefix is needed to prove the overflow.
            let mut extent = ExtentRef::new(ExtentKind::Executable, STORE_EXTENT_ALIGNMENT, b"x");
            extent.len = u64::try_from(crate::MAX_WIRE_PAYLOAD_BYTES).expect("payload cap");
            let entry = ExtentEntry { extent, startup: true }.encode();
            let body = [0u8; 64 * 180];
            let mut wire = LinearGuard::new(CompactVec::new(), |v| v.drop_with(handle));
            wire.try_extend_from_slice(&[0; MANIFEST_HEADER_LEN]).expect("header space");
            wire.try_extend_from_slice(&body).expect("page space");
            let table_start = wire.len();
            for _ in 0..64 {
                wire.try_extend_from_slice(&entry).expect("extent");
            }
            let header = UnifiedExtentManifest::encode(
                ExtentManifestMode::ProfileGraph, ManifestRole::Profile,
                &body, &wire.as_slice()[table_start..],
            ).expect("authenticate sizes");
            wire.as_mut_slice()[..MANIFEST_HEADER_LEN].copy_from_slice(&header);
            reject(wire.as_slice(), ProfileError::SlabOverflow);

            // One app with two references and no pages, despite room for both hashes.
            let mut app = [0u8; 50 + 64];
            app[0] = 1;
            app[36] = 1;
            app[40] = b'a';
            app[41] = 1;
            app[45] = b't';
            app[46] = 2;
            let refs = LinearGuard::new(wrap_wire_body(&app, None), |v| v.drop_with(handle));
            reject(refs.as_slice(), ProfileError::WireLimitExceeded);

            // With no parent the sole change needs a hash, even though a removal fits.
            let mut generation = [0u8; 24 + 53 + 6 + 4];
            generation[4] = 2;
            generation[12] = 1;
            generation[20] = 1;
            generation[24] = 1;
            generation[73] = 1;
            generation[77] = 1;
            generation[81] = b'x';
            let changes = LinearGuard::new(wrap_wire_body(&generation, None), |v| v.drop_with(handle));
            reject(changes.as_slice(), ProfileError::WireTruncated);

            // Enough bytes for the change alone, or for it and a second generation,
            // but one byte short of the mandatory pin count in either case.
            let mut truncated = [0u8; 24 + 53 + 38 + 53 + 3];
            truncated[..generation.len()].copy_from_slice(&generation);
            truncated[82] = 1;
            for count in [1u8, 2] {
                truncated[20] = count;
                let len = 24 + usize::from(count) * 53 + 38 + 3;
                let wire = LinearGuard::new(wrap_wire_body(&truncated[..len], None), |v| v.drop_with(handle));
                reject(wire.as_slice(), ProfileError::WireTruncated);
            }
        }
    });
    counting.assert_empty();
}

#[test]
fn wire_utf8_error_points_to_first_invalid_byte_in_image() {
    let counting = Counting::new(heap().alloc());
    BrandedAlloc::scope(&counting, |brand| {
        let erased = Erased::new(brand.alloc());
        let handle = erased.handle();
        with alloc = handle {
            let mut body = [0u8; 4 + 32 + 4 + 3 + 4 + 1 + 4 + 24];
            body[0] = 1;
            body[36] = 3;
            body[40..43].copy_from_slice(b"\xc3\xa9\xff");
            let wire = LinearGuard::new(wrap_wire_body(&body, None), |v| v.drop_with(handle));
            match ProfileStore::decode_wire(brand, wire.as_slice()) {
                Err(ProfileError::WireInvalidUtf8 { at, cause }) => {
                    assert_eq!(cause.valid_up_to(), 2);
                    assert_eq!(at, MANIFEST_HEADER_LEN + 42);
                    assert_eq!(wire.as_slice()[at], 0xff);
                }
                Err(other) => panic!("expected invalid UTF-8, got {other:?}"),
                Ok(decoded) => {
                    decoded.free(brand);
                    panic!("accepted malformed app name");
                }
            }
        }
    });
    counting.assert_empty();
}

#[test]
fn crafted_wire_inner_validation_adversarial() {
    let counting = Counting::new(heap().alloc());
    BrandedAlloc::scope(&counting, |alloc| {

        let bundle = UnifiedExtentManifest::encode(
            ExtentManifestMode::InlineStream, ManifestRole::StoreBundle, &[], &[],
        ).expect("authenticated bundle header");
        let mut oversized = UnifiedExtentManifest::encode(
            ExtentManifestMode::ProfileGraph, ManifestRole::Profile, &[], &[],
        ).expect("profile header");
        oversized[8..12].copy_from_slice(&u32::MAX.to_le_bytes());
        for (header, expected) in [
            (bundle, ProfileError::WireWrongRole),
            (oversized, ProfileError::WireLimitExceeded),
        ] {
            match ProfileStore::decode_wire(alloc, &header) {
                Err(error) => assert_eq!(error, expected),
                Ok(decoded) => {
                    decoded.free(alloc);
                    panic!("accepted an invalid profile header");
                }
            }
        }

        let erased = Erased::new(alloc.alloc());
        let handle = erased.handle();
        let store_alloc = alloc;
        with alloc = handle {
            // 1. Forged CodeRecordHash (valid payload digest & valid outer BLAKE3 checksum, wrong key!).
            {
                let payload = [0x99u8; 32];
                let def = compute_def_hash(b"legit::fn");
                let forged_key = CodeRecordHash::from_bytes([0xDE; 32]);
                let mut body = LinearGuard::new(CompactVec::new(), |v| v.drop_with(handle));
                body.try_extend_from_slice(forged_key.as_bytes()).expect("rk");
                body.try_extend_from_slice(def.as_bytes()).expect("def");
                body.try_extend_from_slice(&0u32.to_le_bytes()).expect("mono len");
                body.try_extend_from_slice(&8u32.to_le_bytes()).expect("chip len");
                body.try_extend_from_slice(b"apple-m4").expect("chip");
                append_context(&mut body);
                // 0 apps, empty gens, 0 pins
                body.try_extend_from_slice(&0u32.to_le_bytes()).expect("apps");
                body.try_extend_from_slice(&1u64.to_le_bytes()).expect("next");
                body.try_extend_from_slice(&0u64.to_le_bytes()).expect("active");
                body.try_extend_from_slice(&0u32.to_le_bytes()).expect("gens");
                body.try_extend_from_slice(&0u32.to_le_bytes()).expect("pins");
                let wire = LinearGuard::new(wrap_wire_body(body.as_slice(), Some(&payload)), |v| v.drop_with(handle));
                match ProfileStore::decode_wire(store_alloc, wire.as_slice()) {
                    Err(ProfileError::WireRecordHashMismatch { expected, .. }) => {
                        assert_eq!(expected, forged_key);
                    }
                    Ok(d) => {
                        d.free(store_alloc);
                        panic!("forged CodeRecordHash must be rejected");
                    }
                    Err(other) => panic!("expected WireRecordHashMismatch, got {other:?}"),
                }
            }

            // 2. Orphan page (valid CodeRecordHash & payload, 0 apps referencing it).
            {
                let payload = [0x88u8; 16];
                let def = compute_def_hash(b"orphan::fn");
                let rk = compute_code_record_hash(CodeRecordIdentity {
                    def_hash: def,
                    mono_args: b"",
                    target_chip: TARGET_CHIP,
                    context: CONTEXT,
                });
                let mut body = LinearGuard::new(CompactVec::new(), |v| v.drop_with(handle));
                body.try_extend_from_slice(rk.as_bytes()).expect("rk");
                body.try_extend_from_slice(def.as_bytes()).expect("def");
                body.try_extend_from_slice(&0u32.to_le_bytes()).expect("mono");
                let chip_len = u32::try_from(TARGET_CHIP.len()).expect("clen");
                body.try_extend_from_slice(&chip_len.to_le_bytes()).expect("clen");
                body.try_extend_from_slice(TARGET_CHIP.as_bytes()).expect("chip");
                append_context(&mut body);
                body.try_extend_from_slice(&0u32.to_le_bytes()).expect("0 apps");
                body.try_extend_from_slice(&1u64.to_le_bytes()).expect("next");
                body.try_extend_from_slice(&0u64.to_le_bytes()).expect("active");
                body.try_extend_from_slice(&0u32.to_le_bytes()).expect("0 gens");
                body.try_extend_from_slice(&0u32.to_le_bytes()).expect("0 pins");
                let wire = LinearGuard::new(wrap_wire_body(body.as_slice(), Some(&payload)), |v| v.drop_with(handle));
                match ProfileStore::decode_wire(store_alloc, wire.as_slice()) {
                    Err(ProfileError::WireOrphanPage { record_hash }) => assert_eq!(record_hash, rk),
                    Ok(d) => {
                        d.free(store_alloc);
                        panic!("orphan page must be rejected");
                    }
                    Err(other) => panic!("expected WireOrphanPage, got {other:?}"),
                }

                // The claimed reference would consume the generation and pin headers.
                // Reject the size before looking up the deliberately unknown hash.
                let page_len = body.len() - 28;
                body.truncate(page_len);
                let mut apps = [0u8; 4 + 46 + 32 + 23];
                apps[0] = 1;
                apps[36] = 1;
                apps[40] = b'a';
                apps[41] = 1;
                apps[45] = b't';
                apps[46] = 1;
                body.try_extend_from_slice(&apps).expect("truncated apps");
                let wire = LinearGuard::new(wrap_wire_body(body.as_slice(), Some(&payload)), |v| v.drop_with(handle));
                match ProfileStore::decode_wire(store_alloc, wire.as_slice()) {
                    Err(ProfileError::WireTruncated) => {}
                    Err(other) => panic!("expected truncated references, got {other:?}"),
                    Ok(d) => {
                        d.free(store_alloc);
                        panic!("accepted truncated references");
                    }
                }
            }

            // 3. Inflated count (claims 200,000 apps in a 4-byte body) rejected with WireTruncated
            //    BEFORE any allocation!
            {
                let mut body = LinearGuard::new(CompactVec::new(), |v| v.drop_with(handle));
                body.try_extend_from_slice(&200_000u32.to_le_bytes()).expect("apps");
                let wire = LinearGuard::new(wrap_wire_body(body.as_slice(), None), |v| v.drop_with(handle));
                match ProfileStore::decode_wire(store_alloc, wire.as_slice()) {
                    Err(ProfileError::WireTruncated) => {}
                    Ok(d) => {
                        d.free(store_alloc);
                        panic!("inflated app_count must fail");
                    }
                    Err(other) => panic!("expected WireTruncated, got {other:?}"),
                }
            }

            // Isolate each generation invariant with a valid outer checksum.
            let g1 = GenerationId::new(1).expect("g1");
            let empty = empty_generation_hash();
            let forged = crate::GenerationHash::ZERO;
            for (active, parent, root, expected) in [
                (1u64, 1u64, empty, ProfileError::WireInvalidParent { id: g1, parent: g1 }),
                (0, 0, empty, ProfileError::WireMissingActiveGeneration),
                (1, 0, forged, ProfileError::WireGenerationHashMismatch { expected: forged, actual: empty }),
            ] {
                let mut body = LinearGuard::new(CompactVec::new(), |v| v.drop_with(handle));
                body.try_extend_from_slice(&0u32.to_le_bytes()).expect("0 apps");
                body.try_extend_from_slice(&2u64.to_le_bytes()).expect("next");
                body.try_extend_from_slice(&active.to_le_bytes()).expect("active");
                body.try_extend_from_slice(&1u32.to_le_bytes()).expect("1 gen");
                body.try_extend_from_slice(&1u64.to_le_bytes()).expect("id 1");
                body.try_extend_from_slice(&parent.to_le_bytes()).expect("parent");
                body.try_push(0u8).expect("unpinned");
                body.try_extend_from_slice(root.as_bytes()).expect("root");
                body.try_extend_from_slice(&0u32.to_le_bytes()).expect("0 changes");
                body.try_extend_from_slice(&0u32.to_le_bytes()).expect("0 pins");
                let wire = LinearGuard::new(wrap_wire_body(body.as_slice(), None), |v| v.drop_with(handle));
                match ProfileStore::decode_wire(store_alloc, wire.as_slice()) {
                    Err(error) => assert_eq!(error, expected),
                    Ok(d) => {
                        d.free(store_alloc);
                        panic!("expected {expected:?}");
                    }
                }
            }
        }
    });
    counting.assert_empty();
}

// ---------------------------------------------------------------------------
// 9. Root Pins, Windows Alias Hardening, Ancestor Retention & GC Slot Reuse
// ---------------------------------------------------------------------------

#[test]
fn root_pins_windows_aliases_ancestor_retention_and_gc_slot_reuse() {
    let counting = Counting::new(heap().alloc());
    BrandedAlloc::scope(&counting, |alloc| {
        let mut store = LinearGuard::new(ProfileStore::new(), |s| s.free(alloc));

        let p1 = [0x10u8; 64];
        let p2 = [0x20u8; 64];
        let p3 = [0x30u8; 64];
        let a1 = store
            .install_app(alloc, "tool", TARGET_TRIPLE, &[make_record(b"t1", b"", TARGET_CHIP, &p1)])
            .expect("a1");
        let a2 = store
            .install_app(alloc, "tool", TARGET_TRIPLE, &[make_record(b"t2", b"", TARGET_CHIP, &p2)])
            .expect("a2");
        let a3 = store
            .install_app(alloc, "tool", TARGET_TRIPLE, &[make_record(b"t3", b"", TARGET_CHIP, &p3)])
            .expect("a3");

        // Root `/` and `C:/` pinning & descendant resolution via both APIs.
        store.pin_directory(alloc, "/", "tool", a1).expect("pin /");
        store.pin_directory(alloc, "c:\\", "tool", a2).expect("pin C:/");
        assert_eq!(
            store.resolve_command_canonical("/", "tool").expect("root").map(|r| (r.app_hash, r.source)),
            Some((a1, ResolutionSource::DirectoryPin { ancestor_depth: 0 }))
        );
        assert_eq!(
            store.resolve_command_canonical("/a/b", "tool").expect("desc").map(|r| (r.app_hash, r.source)),
            Some((a1, ResolutionSource::DirectoryPin { ancestor_depth: 2 }))
        );
        assert_eq!(
            store.resolve_command_canonical("C:/sub", "tool").expect("win").map(|r| (r.app_hash, r.source)),
            Some((a2, ResolutionSource::DirectoryPin { ancestor_depth: 1 }))
        );

        // Equivalent Windows spellings replace existing pin rather than duplicating.
        store.pin_directory(alloc, "C:/", "tool", a3).expect("replace C:/");
        assert_eq!(store.generations().directory_pins().len(), 2);
        assert_eq!(
            store.resolve_command_canonical("C:/sub", "tool").expect("win replaced").map(|r| r.app_hash),
            Some(a3)
        );

        // Reject POSIX literal backslash, Windows trailing dot/space, and noncanonical fast-path inputs.
        assert_eq!(store.resolve_command(alloc, "/work/a\\b", "tool"), Err(ProfileError::InvalidPath));
        assert_eq!(store.resolve_command(alloc, "C:\\repo.\\sub", "tool"), Err(ProfileError::InvalidPath));
        assert_eq!(store.resolve_command(alloc, "C:\\repo \\sub", "tool"), Err(ProfileError::InvalidPath));
        assert_eq!(store.resolve_command_canonical("/work/", "tool"), Err(ProfileError::InvalidPath));
        assert_eq!(store.resolve_command_canonical("c:/sub", "tool"), Err(ProfileError::InvalidPath));
        assert_eq!(store.resolve_command_canonical("C:\\sub", "tool"), Err(ProfileError::InvalidPath));

        // Clear root pins so we can test generation ancestor retention & remove_command & slot reuse.
        assert!(store.unpin_directory(alloc, "/", "tool").expect("unpin /"));
        assert!(store.unpin_directory(alloc, "C:/", "tool").expect("unpin C:/"));

        let g1 = store.promote(alloc, "tool", a1).expect("g1");
        let g2 = store.promote(alloc, "tool", a2).expect("g2");
        let g3 = store.promote(alloc, "tool", a3).expect("g3");

        // Pin & unpin generation lifecycle.
        store.pin_generation(g1).expect("pin g1");
        store.unpin_generation(g1).expect("unpin g1");

        // `keep_recent_ancestors: 1` from g3 keeps g3 + g2, reclaims g1 + a1!
        let policy = GcPolicy { keep_recent_ancestors: 1 };
        let plan = LinearGuard::new(store.plan_gc(alloc, policy).expect("plan"), |p| p.free(alloc));
        assert_eq!(plan.dead_generations.as_slice(), &[g1]);
        assert_eq!(plan.dead_apps.as_slice(), &[a1]);
        let rep = store.apply_gc(alloc, &plan).expect("apply");
        assert_eq!(rep.reclaimed_generations, 1);
        assert_eq!(rep.reclaimed_apps, 1);
        assert_eq!(rep.reclaimed_records, 1);
        // Rollback 1 step to g2 still works cleanly!
        assert_eq!(store.rollback().expect("rollback to g2"), g2);
        store.switch_generation(g3).expect("back to g3");

        // `remove_command` removes binding cleanly in g4.
        let _g4 = store.remove_command(alloc, "tool").expect("remove tool");
        assert_eq!(store.resolve_command_canonical("/home", "tool").expect("none"), None);

        // Repeated install + promote + GC churn must reuse freed page slots (bounded slot count!)
        // AND reject stale SharedPageIds from reclaimed slots via epoch mismatch.
        let initial_slots = store.registry().page_slot_count();
        let mut stale_pid = None;
        for round in 0u8..12 {
            let payload = [round.wrapping_add(0x50); 64];
            let def_tag = [b'c', b'h', b'u', b'r', b'n', round];
            let rec = make_record(&def_tag, b"", TARGET_CHIP, &payload);
            let rec_hash = compute_code_record_hash(rec.identity);
            let h = store
                .install_app(alloc, "churn", TARGET_TRIPLE, &[rec])
                .expect("install churn");
            if round == 0 {
                stale_pid = store.registry().lookup_page(&rec_hash);
            }
            let _ = store.promote(alloc, "churn", h).expect("promote churn");
            let p = LinearGuard::new(
                store.plan_gc(alloc, GcPolicy::strict()).expect("gc churn"),
                |p| p.free(alloc),
            );
            let _ = store.apply_gc(alloc, &p).expect("apply churn");
        }
        assert!(
            store.registry().page_slot_count() <= initial_slots + 2,
            "page slots must be reused across GC churn (got {}, initial {})",
            store.registry().page_slot_count(),
            initial_slots
        );
        // Stale SharedPageId from round 0 MUST return None even after its slot was recycled!
        let old_pid = stale_pid.expect("round 0 pid");
        assert_eq!(store.registry().read_verified_page(old_pid), None);
    });
    counting.assert_empty();
}
