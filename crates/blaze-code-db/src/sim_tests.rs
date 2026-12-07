//! Comprehensive unit tests and `blaze-sim` deterministic simulation tests (DSTs) over
//! [`bstd::block::SimBlockIo`] for `blaze-code-db`.
//!
//! Every test runs inside [`blaze_own::with_brand`] over [`blaze_own::testing::Counting`]
//! and asserts **zero leaked allocations** (`counting.assert_empty()`).

#![blaze::sans_io]

use core::fmt;
use core::mem;

use blaze_git::ssh_sign::Ed25519SigningKey;
use blaze_git::storage::Signature;
use blaze_item_merkle::{ItemKind, ItemNodeInput, NodeDigest, encode_item_node};
use blaze_own::cap::CompactVec;
use blaze_own::planted::{NoPlant, Plant, Plants};
use blaze_own::testing::{Counting, TestHeap};
use blaze_own::{BrandedAlloc, DropWith, Erased, LinearGuard, UnmanagedVec, with_brand};
use blaze_sim::{Broken, Config, Tape, check, controls};
use blaze_surface::Edition;
use blaze_world::Tree;
use bstd::block::{Blocks, SimBlockIo};

use crate::datalog::{
    Atom, ColFilter, DatalogLimits, DatalogResult, EDB_EDGE, EDB_FIELD, EDB_IMPL, EDB_ITEM,
    EDB_ITEM_PUB, EDB_PARAM, FIRST_USER_PRED, FilterOp, PredId, Row, Rule, SelectSpec,
    SnapshotColumns, SortDir, StrInterner, Term, Val, evaluate_datalog,
};
use crate::format::{
    AttestationDigest, AttestationInput, CodeDbError, CommandVerdict, RecordKind, SandboxPolicy,
    SnapshotDigest, SuperblockPayload, VerifiedAttestation, VerifiedSnapshot,
    encode_attestation_record,
};
use crate::ingest::{
    IngestOpts, WorkspaceFile, derive_item_key, export_snapshot_to_git_pack,
    format_commit_trailers, import_git_pack_into_tx, import_workspace, parse_commit_trailers,
};
use crate::plant::CodeDbPlant;
use crate::query::{
    AttestationDelta, BlastRadius, CallPathsResult, ContextSlice, TypedSemanticDiff, TypedSnapshot,
    semantic_diff,
};
use crate::refactor::{
    DbRefactorOutcome, ParamFillStrategy, RefactorMode, RefactorOp, TypedBinding, UnresolvedHole,
    execute_refactor, execute_refactor_planted,
};
use crate::store::{
    CodeDb, CodeDbConfig, CodeDbTx, StagedAsset, StagedItemOp, StagedRecord, StoredRef,
};
use crate::sync::{
    AttestationBundleData, MergeOutcome, RecordChunkData, SemanticConflict, SignedPeerRef,
    SyncLimits, SyncMsg, SyncPeer, SyncRejectReason, SyncStep, TrustPolicy, decode_sync_msg,
    encode_sync_msg, merge_snapshots, sign_peer_ref, verify_peer_ref, verify_peer_ref_planted,
};
use crate::world_tree::CodeDbTree;

fn test_signing_key(seed_byte: u8) -> Ed25519SigningKey {
    Ed25519SigningKey::from_seed([seed_byte; 32])
}

fn sample_workspace<'a>() -> [WorkspaceFile<'a>; 3] {
    [
        WorkspaceFile {
            crate_name: "demo",
            rel_path: "Cargo.toml",
            bytes: b"[package]\nname = \"demo\"\nversion = \"0.1.0\"\n",
        },
        WorkspaceFile {
            crate_name: "demo",
            rel_path: "src/math.rs",
            bytes: br#"//! Math utilities
#![allow(dead_code)]

pub struct Point {
    pub x: i32,
    pub y: i32,
}

pub trait Measurable {
    fn norm(&self) -> i32;
}

impl Point {
    pub fn origin() -> i32 { 0 }
}

impl Measurable for Point {
    fn norm(&self) -> i32 { self.x + self.y }
}

pub fn leaf_add(a: i32, b: i32) -> i32 {
    a + b
}

pub fn mid_scale(v: i32, k: i32) -> i32 {
    leaf_add(v, k) * 2
}
"#,
        },
        WorkspaceFile {
            crate_name: "demo",
            rel_path: "src/lib.rs",
            bytes: br#"use crate::math::mid_scale;

pub mod math;

pub fn top_entry(x: i32, ctx: &Ctx) -> i32 {
    // comment mentioning leaf_add should never be rewritten
    mid_scale(x, 3) + leaf_add(x, 1)
}

pub fn ambiguous_caller(a: i32, c1: &Ctx, c2: &Ctx) -> i32 {
    leaf_add(a, 5)
}
"#,
        },
    ]
}

// ---------------------------------------------------------------------------
// 1. Struct layout proofs (zero stored allocators!) + Counting::assert_empty()
// ---------------------------------------------------------------------------

#[test]
fn zero_stored_allocators_struct_sizes_and_zero_leaks() {
    #[cfg(target_pointer_width = "64")]
    {
        assert_eq!(mem::size_of::<SuperblockPayload>(), 96);
        assert_eq!(mem::size_of::<StoredRef<'_>>(), 48);
        assert_eq!(mem::size_of::<StagedRecord<'_>>(), 56);
        assert_eq!(mem::size_of::<StagedAsset<'_>>(), 56);
        assert_eq!(mem::size_of::<StagedItemOp<'_>>(), 80);
        assert_eq!(mem::size_of::<CodeDbTx<'_>>(), 144);
        assert_eq!(mem::size_of::<CodeDbTree<'_>>(), 112);
        // Packed-slice `TypedSnapshot` (adds modules/assets/origins in 1 table + 1 arena, 0 stored allocators!)
        assert_eq!(mem::size_of::<TypedSnapshot<'_>>(), 296);
        // SoA packed-slice `TypedSemanticDiff`: down from 192B / 7 Vecs -> 136B / 1-2 Vecs!
        assert_eq!(mem::size_of::<TypedSemanticDiff<'_>>(), 136);
        assert_eq!(mem::size_of::<BlastRadius<'_>>(), 56);
        assert_eq!(mem::size_of::<CallPathsResult<'_>>(), 32);
        assert_eq!(mem::size_of::<ContextSlice<'_>>(), 80);
        assert_eq!(mem::size_of::<TypedBinding<'_>>(), 32);
        assert_eq!(mem::size_of::<UnresolvedHole<'_>>(), 88);
        assert_eq!(mem::size_of::<DbRefactorOutcome<'_>>(), 248);
        // New PR-2 sync & datalog structs (zero stored allocators!)
        assert_eq!(mem::size_of::<TrustPolicy<'_>>(), 24);
        assert_eq!(mem::size_of::<RecordChunkData<'_>>(), 32);
        assert_eq!(mem::size_of::<AttestationBundleData<'_>>(), 32);
        assert_eq!(mem::size_of::<SignedPeerRef<'_>>(), 200);
        assert_eq!(mem::size_of::<SemanticConflict<'_>>(), 152);
        assert_eq!(mem::size_of::<MergeOutcome<'_>>(), 48);
        assert_eq!(mem::size_of::<SnapshotColumns<'_, '_>>(), 216);
        assert_eq!(mem::size_of::<DatalogResult<'_, '_>>(), 56);
        assert_eq!(mem::size_of::<Row>(), 32);
    }

    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let io = SimBlockIo::new_4k(Blocks(128), 1, &counting).expect("sim block");
        let db = CodeDb::open(io, CodeDbConfig::COMPACT, &alloc).expect("open fresh db");
        assert_eq!(db.generation(), 0);
        assert!(db.head_snapshot().is_empty());
        let tx = db.begin_tx();
        tx.abort(&alloc);
        let _io = db.free(&alloc);
    });
    counting.assert_empty();
}

// ---------------------------------------------------------------------------
// 2. BZAT01 Ed25519 attestation signing, verification & tamper rejection
// ---------------------------------------------------------------------------

#[test]
fn bzat01_ed25519_verify_and_tamper_rejection() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let key = test_signing_key(0x42);
        let snap = SnapshotDigest([0x11; 32]);
        let n1 = NodeDigest([0x22; 32]);
        let n2 = NodeDigest([0x33; 32]);

        let (att_dig, encoded) = encode_attestation_record(
            &AttestationInput {
                snapshot_digest: snap,
                prev_attestation: AttestationDigest::EMPTY,
                verdict: CommandVerdict::Pass,
                sandbox_policy: SandboxPolicy::Strict,
                timestamp_ns: 1_700_000_000,
                command: "blaze test -p demo",
                tested_nodes: &[n2, n1, n1], // unsorted + dupes -> canonicalized!
            },
            &key,
            &alloc,
        )
        .expect("encode BZAT01");
        let encoded = LinearGuard::new(encoded, |v| v.free(&alloc));

        // Happy path verification.
        let view = VerifiedAttestation::open(encoded.as_slice(), &alloc).expect("verify BZAT01");
        assert_eq!(view.attestation_digest(), att_dig);
        assert_eq!(view.snapshot_digest(), snap);
        assert_eq!(view.signer_pubkey(), key.public_key());
        assert_eq!(view.verdict(), CommandVerdict::Pass);
        assert_eq!(view.sandbox_policy(), SandboxPolicy::Strict);
        assert_eq!(view.command(), "blaze test -p demo");
        assert_eq!(view.tested_node_count(), 2);
        assert!(view.covers_node(n1));
        assert!(view.covers_node(n2));
        assert!(!view.covers_node(NodeDigest([0x99; 32])));

        // Tamper every critical field: MUST fail loudly!
        let tamper_offsets = [
            12usize, // verdict
            13,      // sandbox_policy
            20,      // attestation_digest
            52,      // snapshot_digest
            84,      // prev_attestation
            116,     // signer_pubkey
            148,     // namespace ("blaze-codedb-v1")
            162,     // timestamp_ns
            190,     // Ed25519 signature R
            230,     // Ed25519 signature S
            250,     // command text
        ];
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let mut bad = LinearGuard::new(
            with alloc = alloc_cap { CompactVec::from_slice(encoded.as_slice()) },
            |v| v.drop_with(alloc_cap),
        );
        for off in tamper_offsets {
            bad[off] ^= 0x01;
            let res = VerifiedAttestation::open(bad.as_slice(), &alloc);
            assert!(res.is_err(), "tampered byte at offset {off} MUST be rejected");
            bad[off] ^= 0x01;
        }

        // Planted-bug control: SkipAttestationVerify allows a flipped signature byte through!
        bad[195] ^= 0x80;
        assert!(VerifiedAttestation::open(bad.as_slice(), &alloc).is_err());
        let planted_ok = VerifiedAttestation::open_planted(
            bad.as_slice(),
            &alloc,
            Plant(CodeDbPlant::SkipAttestationVerify),
        );
        assert!(
            planted_ok.is_ok(),
            "planted bug control SkipAttestationVerify must bypass signature check"
        );
    });
    counting.assert_empty();
}

// ---------------------------------------------------------------------------
// 3. Transaction item/asset API, O(1) branch switching/undo, abort zero-writes
// ---------------------------------------------------------------------------

#[test]
fn tx_item_asset_refs_branch_switch_and_abort_zero_writes() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let io = SimBlockIo::new_4k(Blocks(128), 7, &counting).expect("sim block");
        let mut db = LinearGuard::new(
            CodeDb::open(io, CodeDbConfig::COMPACT, &alloc).expect("open"),
            |d| d.drop_with(&alloc),
        );

        let key_a = derive_item_key("demo", "src/lib.rs", ItemKind::Fn, "alpha", 0);
        let node_a1 = LinearGuard::new(
            encode_item_node(
                &ItemNodeInput {
                    kind: ItemKind::Fn,
                    surface_bytes: b"pub fn alpha() -> u32",
                    bindings_bytes: b"",
                    bzir01_bytes: b"{ 1 }",
                    edges: &[],
                },
                &alloc,
            )
            .expect("node a1"),
            |v| v.free(&alloc),
        );

        let mut tx1 = LinearGuard::new(db.begin_tx(), |t| t.abort(&alloc));
        tx1.put_item("src/lib.rs", key_a, node_a1.as_slice(), &alloc).expect("put_item");
        tx1.put_asset("README.md", b"# demo\n", &alloc).expect("put_asset");
        let snap1 = db.commit_tx(LinearGuard::dismiss(tx1), &alloc).expect("commit tx1");
        db.set_branch("main", snap1, &alloc).expect("set main");

        // Abort a second tx and prove ZERO disk writes (generation & slab_cursor unchanged!).
        let gen_before = db.generation();
        let cursor_before = db.slab_cursor();
        let node_a2 = LinearGuard::new(
            encode_item_node(
                &ItemNodeInput {
                    kind: ItemKind::Fn,
                    surface_bytes: b"pub fn alpha() -> u32",
                    bindings_bytes: b"",
                    bzir01_bytes: b"{ 2 }",
                    edges: &[],
                },
                &alloc,
            )
            .expect("node a2"),
            |v| v.free(&alloc),
        );
        let mut aborted_tx = db.begin_tx();
        aborted_tx.put_item("src/lib.rs", key_a, node_a2.as_slice(), &alloc).expect("stage");
        // Verify CodeDbTree::over_tx sees the uncommitted edit in memory with zero disk writes!
        let overlay_tree = LinearGuard::new(
            CodeDbTree::over_tx(&mut db, &mut aborted_tx, &alloc).expect("over_tx"),
            |t| t.free(&alloc),
        );
        let overlay_src = core::str::from_utf8(overlay_tree.file("src/lib.rs").expect("lib.rs"))
            .expect("utf8");
        assert!(overlay_src.contains("{ 2 }"));
        drop(overlay_tree);
        aborted_tx.abort(&alloc);
        assert_eq!(db.generation(), gen_before);
        assert_eq!(db.slab_cursor(), cursor_before);
        assert_eq!(db.head_snapshot(), snap1);

        // Commit a feature branch removing `key_a`, then O(1) switch back to `main`!
        let mut tx2 = LinearGuard::new(db.begin_tx(), |t| t.abort(&alloc));
        tx2.remove_item("src/lib.rs", key_a, &alloc).expect("remove_item");
        let snap2 = db.commit_tx(LinearGuard::dismiss(tx2), &alloc).expect("commit tx2");
        db.set_branch("feat-empty", snap2, &alloc).expect("set feat");
        assert_ne!(snap1, snap2);

        let switched = db.switch_branch("main", &alloc).expect("switch main");
        assert_eq!(switched, snap1);
        assert_eq!(db.head_snapshot(), snap1);

        let committed_tree = LinearGuard::new(
            CodeDbTree::over_snapshot(&mut db, snap1, &alloc).expect("over_snapshot"),
            |t| t.free(&alloc),
        );
        assert_eq!(committed_tree.file("README.md"), Some(&b"# demo\n"[..]));
        let src1 = core::str::from_utf8(committed_tree.file("src/lib.rs").expect("lib.rs"))
            .expect("utf8");
        assert!(src1.contains("{ 1 }"));
    });
    counting.assert_empty();
}

// ---------------------------------------------------------------------------
// 4. Ingest -> CodeDbTree -> TypedSemanticDiff -> Git PACK round-trip
// ---------------------------------------------------------------------------

#[test]
fn ingest_diff_world_tree_and_git_pack_round_trip() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let io = SimBlockIo::new_4k(Blocks(256), 11, &counting).expect("sim block");
        let mut db = LinearGuard::new(
            CodeDb::open(io, CodeDbConfig::COMPACT, &alloc).expect("open"),
            |d| d.drop_with(&alloc),
        );

        let ws = sample_workspace();
        let mut tx1 = LinearGuard::new(db.begin_tx(), |t| t.abort(&alloc));
        let _ = import_workspace(
            &mut tx1,
            &ws,
            IngestOpts {
                edition: Edition::E2024,
                timestamp_ns: 100,
                preserve_origin_map: true,
            },
            &alloc,
        )
        .expect("import v1");
        let snap1 = db.commit_tx(LinearGuard::dismiss(tx1), &alloc).expect("commit v1");

        // Verify origin_map was recorded.
        let s1_bytes = LinearGuard::new(
            db.read_record(RecordKind::Snapshot, snap1.as_bytes(), &alloc).expect("read snap1"),
            |v| v.free(&alloc),
        );
        let s1_view = VerifiedSnapshot::open(s1_bytes.as_slice()).expect("verify snap1");
        assert_eq!(s1_view.origin_count(), 3);
        assert_eq!(s1_view.module_count(), 2);
        assert_eq!(s1_view.asset_count(), 1);
        drop(s1_bytes);

        // Verify CodeDbTree implements blaze_world::Tree cleanly over snap1.
        let tree1 = LinearGuard::new(
            CodeDbTree::over_snapshot(&mut db, snap1, &alloc).expect("tree1"),
            |t| t.free(&alloc),
        );
        assert_eq!(tree1.file_count(), 3);
        assert!(tree1.file("Cargo.toml").is_some());
        let math_rendered = core::str::from_utf8(tree1.file("src/math.rs").expect("math.rs"))
            .expect("utf8");
        assert!(math_rendered.contains("//! Math utilities"));
        assert!(math_rendered.contains("#![allow(dead_code)]"));
        assert!(math_rendered.contains("pub fn leaf_add"));

        // Body-only edit to `leaf_add`: MUST yield BodyOnlyChanged + ZERO invalidated dependents!
        let mut ws_body_edit = ws;
        ws_body_edit[1].bytes = br#"//! Math utilities
#![allow(dead_code)]

pub struct Point {
    pub x: i32,
    pub y: i32,
}

pub trait Measurable {
    fn norm(&self) -> i32;
}

impl Point {
    pub fn origin() -> i32 { 0 }
}

impl Measurable for Point {
    fn norm(&self) -> i32 { self.x + self.y }
}

pub fn leaf_add(a: i32, b: i32) -> i32 {
    a.wrapping_add(b)
}

pub fn mid_scale(v: i32, k: i32) -> i32 {
    leaf_add(v, k) * 2
}
"#;
        let mut tx2 = LinearGuard::new(db.begin_tx(), |t| t.abort(&alloc));
        let _ = import_workspace(
            &mut tx2,
            &ws_body_edit,
            IngestOpts { edition: Edition::E2024, timestamp_ns: 200, preserve_origin_map: false },
            &alloc,
        )
        .expect("import v2");
        let snap2 = db.commit_tx(LinearGuard::dismiss(tx2), &alloc).expect("commit v2");

        let t1 = LinearGuard::new(
            TypedSnapshot::load(&mut db, None, snap1, &alloc).expect("load t1"),
            |t| t.free(&alloc),
        );
        let t2 = LinearGuard::new(
            TypedSnapshot::load(&mut db, None, snap2, &alloc).expect("load t2"),
            |t| t.free(&alloc),
        );
        let diff_body = LinearGuard::new(
            semantic_diff(&t1, &t2, &alloc).expect("diff body"),
            |d| d.free(&alloc),
        );
        let leaf_key = t1.find_key_by_name(Some("src/math.rs"), "leaf_add").expect("leaf_add");
        assert_eq!(diff_body.body_only_changed(), &[leaf_key]);
        assert!(diff_body.surface_changed().is_empty());
        assert!(diff_body.invalidated_dependents().is_empty());
        assert_eq!(diff_body.attestation_delta, AttestationDelta::Unchanged(None));

        // Signature edit to `leaf_add`: MUST yield SurfaceChanged + invalidate mid_scale & callers!
        let mut ws_sig_edit = ws;
        ws_sig_edit[1].bytes = br#"//! Math utilities
#![allow(dead_code)]

pub struct Point {
    pub x: i32,
    pub y: i32,
}

pub trait Measurable {
    fn norm(&self) -> i32;
}

impl Point {
    pub fn origin() -> i32 { 0 }
}

impl Measurable for Point {
    fn norm(&self) -> i32 { self.x + self.y }
}

pub fn leaf_add(a: i64, b: i64) -> i64 {
    a + b
}

pub fn mid_scale(v: i32, k: i32) -> i32 {
    leaf_add(v, k) * 2
}
"#;
        let mut tx3 = LinearGuard::new(db.begin_tx(), |t| t.abort(&alloc));
        let _ = import_workspace(
            &mut tx3,
            &ws_sig_edit,
            IngestOpts { edition: Edition::E2024, timestamp_ns: 300, preserve_origin_map: false },
            &alloc,
        )
        .expect("import v3");
        let snap3 = db.commit_tx(LinearGuard::dismiss(tx3), &alloc).expect("commit v3");
        let t3 = LinearGuard::new(
            TypedSnapshot::load(&mut db, None, snap3, &alloc).expect("load t3"),
            |t| t.free(&alloc),
        );
        let diff_sig = LinearGuard::new(
            semantic_diff(&t1, &t3, &alloc).expect("diff sig"),
            |d| d.free(&alloc),
        );
        assert!(diff_sig.surface_changed().contains(&leaf_key));
        let mid_key = t1.find_key_by_name(Some("src/math.rs"), "mid_scale").expect("mid_scale");
        let top_key = t1.find_key_by_name(Some("src/lib.rs"), "top_entry").expect("top_entry");
        assert!(diff_sig.invalidated_dependents().contains(&mid_key));
        assert!(diff_sig.invalidated_dependents().contains(&top_key));

        // Git PACK export -> import round-trip + commit trailer formatting/parsing!
        let author = Signature {
            name: "Blaze Bot",
            email: "bot@blaze.dev",
            timestamp: 1_700_000_000,
            tz: "+0000",
        };
        let exported = LinearGuard::new(
            export_snapshot_to_git_pack(&mut db, None, snap1, "Initial snapshot", author, &alloc)
                .expect("export git pack"),
            |e| e.free(&alloc),
        );
        assert!(exported.pack_bytes.as_slice().starts_with(b"PACK"));

        // Verify trailer helper directly with an attestation digest too.
        let att_dig = AttestationDigest([0xab; 32]);
        let msg = LinearGuard::new(
            format_commit_trailers("Test commit", snap1, Some(att_dig), &alloc).expect("trailers"),
            |s| s.free(&alloc),
        );
        let parsed_tr = parse_commit_trailers(msg.as_str());
        assert_eq!(parsed_tr.snapshot, Some(snap1));
        assert_eq!(parsed_tr.attestation, Some(att_dig));

        // Unpack Git PACK into a fresh second CodeDb and verify identical item graph!
        let io2 = SimBlockIo::new_4k(Blocks(256), 12, &counting).expect("sim block 2");
        let mut db2 = LinearGuard::new(
            CodeDb::open(io2, CodeDbConfig::COMPACT, &alloc).expect("open db2"),
            |d| d.drop_with(&alloc),
        );
        let mut tx_imp = LinearGuard::new(db2.begin_tx(), |t| t.abort(&alloc));
        let (reimported_snap, pack_trailers) = import_git_pack_into_tx(
            &mut tx_imp,
            exported.pack_bytes.as_slice(),
            "demo",
            IngestOpts { edition: Edition::E2024, timestamp_ns: 100, preserve_origin_map: false },
            &alloc,
        )
        .expect("import git pack");
        let _ = db2.commit_tx(LinearGuard::dismiss(tx_imp), &alloc).expect("commit db2");
        assert_eq!(pack_trailers.snapshot, Some(snap1));

        let t_re = LinearGuard::new(
            TypedSnapshot::load(&mut db2, None, reimported_snap, &alloc).expect("load re"),
            |t| t.free(&alloc),
        );
        assert_eq!(t_re.item_count(), t1.item_count());
        let diff_rt = LinearGuard::new(
            semantic_diff(&t1, &t_re, &alloc).expect("diff roundtrip"),
            |d| d.free(&alloc),
        );
        assert!(
            diff_rt.is_empty(),
            "Git PACK export -> import round-trip MUST preserve exact item Merkle trees"
        );
    });
    counting.assert_empty();
}

// ---------------------------------------------------------------------------
// 5. IDE graph queries: usages, deps, impls_of, call_paths, blast_radius,
//    search_by_signature, and budget-packed context_slice with BZAT01!
// ---------------------------------------------------------------------------

#[test]
fn ide_graph_queries_and_budgeted_context_slice() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let io = SimBlockIo::new_4k(Blocks(256), 21, &counting).expect("sim block");
        let mut db = LinearGuard::new(
            CodeDb::open(io, CodeDbConfig::COMPACT, &alloc).expect("open"),
            |d| d.drop_with(&alloc),
        );

        let ws = sample_workspace();
        let mut tx = LinearGuard::new(db.begin_tx(), |t| t.abort(&alloc));
        let _ = import_workspace(&mut tx, &ws, IngestOpts::DEFAULT, &alloc).expect("import");
        let snap = db.commit_tx(LinearGuard::dismiss(tx), &alloc).expect("commit");

        // Attach a signed BZAT01 attestation covering `mid_scale`!
        let t_pre = LinearGuard::new(
            TypedSnapshot::load(&mut db, None, snap, &alloc).expect("load pre"),
            |t| t.free(&alloc),
        );
        let mid_key = t_pre.find_key_by_name(Some("src/math.rs"), "mid_scale").expect("mid_scale");
        let mid_idx = t_pre.index_of_key(mid_key).expect("mid idx");
        let mid_node = t_pre.items()[mid_idx].node_digest;
        drop(t_pre);

        let sk = test_signing_key(0x55);
        let mut tx_att = LinearGuard::new(db.begin_tx(), |t| t.abort(&alloc));
        let _att = tx_att
            .put_attestation(
                &AttestationInput {
                    snapshot_digest: snap,
                    prev_attestation: AttestationDigest::EMPTY,
                    verdict: CommandVerdict::Pass,
                    sandbox_policy: SandboxPolicy::Hermetic,
                    timestamp_ns: 999,
                    command: "blaze test -p demo",
                    tested_nodes: &[mid_node],
                },
                &sk,
                &alloc,
            )
            .expect("stage att");
        let _ = db.commit_tx(LinearGuard::dismiss(tx_att), &alloc).expect("commit att");

        let typed = LinearGuard::new(
            TypedSnapshot::load(&mut db, None, snap, &alloc).expect("load typed"),
            |t| t.free(&alloc),
        );

        let leaf = typed.find_key_by_name(Some("src/math.rs"), "leaf_add").expect("leaf");
        let mid = typed.find_key_by_name(Some("src/math.rs"), "mid_scale").expect("mid");
        let top = typed.find_key_by_name(Some("src/lib.rs"), "top_entry").expect("top");
        let point = typed.find_key_by_name(Some("src/math.rs"), "Point").expect("Point");
        let meas = typed.find_key_by_name(Some("src/math.rs"), "Measurable").expect("Measurable");

        // usages & deps
        let leaf_usages = LinearGuard::new(
            typed.usages(leaf, 2, &alloc).expect("usages"),
            |v| v.free(&alloc),
        );
        assert!(leaf_usages.as_slice().iter().any(|u| u.key == mid && u.depth == 1));
        assert!(leaf_usages.as_slice().iter().any(|u| u.key == top));

        let top_deps = LinearGuard::new(
            typed.deps(top, 2, &alloc).expect("deps"),
            |v| v.free(&alloc),
        );
        assert!(top_deps.as_slice().iter().any(|d| d.key == mid && d.depth == 1));
        assert!(top_deps.as_slice().iter().any(|d| d.key == leaf));

        // impls_of (both inherent `impl Point` and trait `impl Measurable for Point`)
        let point_impls = LinearGuard::new(
            typed.impls_of(point, &alloc).expect("impls Point"),
            |v| v.free(&alloc),
        );
        assert_eq!(point_impls.len(), 2);
        let trait_impls = LinearGuard::new(
            typed.impls_of(meas, &alloc).expect("impls Measurable"),
            |v| v.free(&alloc),
        );
        assert_eq!(trait_impls.len(), 1);

        // call_paths: diamond paths `top -> leaf` AND `top -> mid -> leaf`!
        let paths = LinearGuard::new(
            typed.call_paths(top, leaf, 4, 8, &alloc).expect("call_paths"),
            |p| p.free(&alloc),
        );
        assert_eq!(paths.path_count(), 2);

        // blast_radius
        let br = LinearGuard::new(
            typed.blast_radius(&[leaf], &alloc).expect("blast_radius"),
            |b| b.free(&alloc),
        );
        assert!(br.direct_callers.as_slice().contains(&mid));
        assert!(br.transitive_items.as_slice().contains(&top));
        assert_eq!(br.crates_touched, 1);

        // search_by_signature
        let sig_hits = LinearGuard::new(
            typed.search_by_signature("ctx:&Ctx", &alloc).expect("search"),
            |v| v.free(&alloc),
        );
        assert_eq!(sig_hits.as_slice(), &[top]);

        // context_slice: packs target full body + callee signature-only + caller + BZAT01!
        let slice = LinearGuard::new(
            typed.context_slice(mid, 512, &alloc).expect("context_slice"),
            |s| s.free(&alloc),
        );
        assert!(slice.estimated_tokens <= 512);
        assert_eq!(slice.included_callees, 1);
        assert_eq!(slice.included_callers, 1);
        assert_eq!(slice.included_attestations, 1);
        assert!(slice.text.as_str().contains("leaf_add(v, k) * 2")); // target body
        assert!(slice.text.as_str().contains("pub fn leaf_add(a:i32,b:i32)->i32;")); // callee sig only
        assert!(!slice.text.as_str().contains("a + b")); // callee body NOT leaked!
        assert!(slice.text.as_str().contains("BZAT01")); // covering attestation!
    });
    counting.assert_empty();
}

// ---------------------------------------------------------------------------
// 6. Atomic DbRefactor Engine: all 8 ops + DryRun/CommitIfClean + Holes + Plant
// ---------------------------------------------------------------------------

#[test]
fn atomic_db_refactor_all_eight_ops_and_two_phase_holes() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let io = SimBlockIo::new_4k(Blocks(512), 33, &counting).expect("sim block");
        let mut db = LinearGuard::new(
            CodeDb::open(io, CodeDbConfig::COMPACT, &alloc).expect("open"),
            |d| d.drop_with(&alloc),
        );

        let ws = sample_workspace();
        let mut tx = LinearGuard::new(db.begin_tx(), |t| t.abort(&alloc));
        let _ = import_workspace(&mut tx, &ws, IngestOpts::DEFAULT, &alloc).expect("import");
        let base = db.commit_tx(LinearGuard::dismiss(tx), &alloc).expect("commit");

        let t0 = LinearGuard::new(
            TypedSnapshot::load(&mut db, None, base, &alloc).expect("load t0"),
            |t| t.free(&alloc),
        );
        let leaf = t0.find_key_by_name(Some("src/math.rs"), "leaf_add").expect("leaf");
        let mid = t0.find_key_by_name(Some("src/math.rs"), "mid_scale").expect("mid");
        let top = t0.find_key_by_name(Some("src/lib.rs"), "top_entry").expect("top");
        let ambig = t0.find_key_by_name(Some("src/lib.rs"), "ambiguous_caller").expect("ambig");
        drop(t0);

        // (A) AddParam with ThreadInScope -> top_entry has 1 `&Ctx`, ambiguous_caller has 2 `&Ctx`
        //     and mid_scale has 0 `&Ctx` => emits structured UnresolvedHoles + ZERO disk writes!
        let gen0 = db.generation();
        let out_holes = LinearGuard::new(
            execute_refactor(
                &mut db,
                Some(base),
                &[RefactorOp::AddParam {
                    fn_key: leaf,
                    name: "ctx",
                    ty: "&Ctx",
                    index: 2,
                    strategy: ParamFillStrategy::ThreadInScope,
                }],
                RefactorMode::CommitIfClean,
                1000,
                &alloc,
            )
            .expect("refactor holes"),
            |o| o.free(&alloc),
        );
        assert!(!out_holes.committed, "CommitIfClean MUST abort when UnresolvedHoles exist");
        assert_eq!(db.generation(), gen0, "aborted refactor must perform ZERO disk writes");
        assert_eq!(out_holes.unresolved_holes.len(), 2); // mid_scale (0 bindings) + ambiguous_caller (2 bindings)
        let ambig_hole = out_holes
            .unresolved_holes
            .as_slice()
            .iter()
            .find(|h| h.caller_key == ambig)
            .expect("hole for ambiguous_caller");
        assert_eq!(ambig_hole.in_scope_bindings.len(), 3); // a: i32, c1: &Ctx, c2: &Ctx

        // Planted bug control: SkipRefactorHoleCheck commits despite holes!
        let planted_out = LinearGuard::new(
            execute_refactor_planted(
                &mut db,
                Some(base),
                &[RefactorOp::AddParam {
                    fn_key: leaf,
                    name: "ctx",
                    ty: "&Ctx",
                    index: 2,
                    strategy: ParamFillStrategy::ThreadInScope,
                }],
                RefactorMode::CommitIfClean,
                1001,
                |_| Ok(0),
                Plant(CodeDbPlant::SkipRefactorHoleCheck),
                &alloc,
            )
            .expect("planted refactor"),
            |o| o.free(&alloc),
        );
        assert!(planted_out.committed, "planted SkipRefactorHoleCheck must violate hole guard");
        // Switch back to `base` cleanly in O(1)!
        db.switch_head(base, &alloc).expect("undo to base");

        // Turn 2: Resolve all callers cleanly with PerCallerMap + CommitIfClean!
        let per_caller = [(mid, "ctx"), (top, "ctx"), (ambig, "c1")];
        let out_clean = LinearGuard::new(
            execute_refactor(
                &mut db,
                Some(base),
                &[RefactorOp::AddParam {
                    fn_key: leaf,
                    name: "ctx",
                    ty: "&Ctx",
                    index: 2,
                    strategy: ParamFillStrategy::PerCallerMap(&per_caller),
                }],
                RefactorMode::CommitIfClean,
                1002,
                &alloc,
            )
            .expect("refactor clean"),
            |o| o.free(&alloc),
        );
        assert!(out_clean.committed);
        assert!(out_clean.unresolved_holes.is_empty());
        let snap_after_add = out_clean.snapshot_digest.expect("committed snap");
        let tree_add = LinearGuard::new(
            CodeDbTree::over_snapshot(&mut db, snap_after_add, &alloc).expect("tree add"),
            |t| t.free(&alloc),
        );
        let lib_add = core::str::from_utf8(tree_add.file("src/lib.rs").expect("lib.rs")).unwrap();
        assert!(lib_add.contains("leaf_add(x, 1, ctx)"));
        assert!(lib_add.contains("leaf_add(a, 5, c1)"));

        // (B) DryRun NEVER commits even when clean!
        let gen_pre_dry = db.generation();
        let out_dry = LinearGuard::new(
            execute_refactor(
                &mut db,
                Some(base),
                &[RefactorOp::RenameItem { item: leaf, new_name: "sum_two" }],
                RefactorMode::DryRun,
                1003,
                &alloc,
            )
            .expect("dry run"),
            |o| o.free(&alloc),
        );
        assert!(!out_dry.committed);
        assert_eq!(db.generation(), gen_pre_dry);
        assert_eq!(out_dry.semantic_diff.renamed().len(), 1);

        // (C) RenameItem CommitIfClean (verifies comment mentioning leaf_add is untouched!)
        let out_ren = LinearGuard::new(
            execute_refactor(
                &mut db,
                Some(base),
                &[RefactorOp::RenameItem { item: leaf, new_name: "sum_two" }],
                RefactorMode::CommitIfClean,
                1004,
                &alloc,
            )
            .expect("rename"),
            |o| o.free(&alloc),
        );
        assert!(out_ren.committed);
        let tree_ren = LinearGuard::new(
            CodeDbTree::over_snapshot(&mut db, out_ren.snapshot_digest.unwrap(), &alloc).unwrap(),
            |t| t.free(&alloc),
        );
        let lib_ren = core::str::from_utf8(tree_ren.file("src/lib.rs").unwrap()).unwrap();
        assert!(lib_ren.contains("sum_two(x, 1)"));
        assert!(lib_ren.contains("// comment mentioning leaf_add should never be rewritten"));

        // (D) MoveItem + RemoveParam + ReorderParams + ChangeReturnType + InlineFunction + ExtractFunction
        let out_move = LinearGuard::new(
            execute_refactor(
                &mut db,
                Some(base),
                &[RefactorOp::MoveItem {
                    item: leaf,
                    dest_module: "src/ops.rs",
                    leave_reexport: true,
                }],
                RefactorMode::CommitIfClean,
                1005,
                &alloc,
            )
            .expect("move"),
            |o| o.free(&alloc),
        );
        assert!(out_move.committed);
        assert_eq!(out_move.semantic_diff.moved().len(), 1);
        let tree_mv = LinearGuard::new(
            CodeDbTree::over_snapshot(&mut db, out_move.snapshot_digest.unwrap(), &alloc).unwrap(),
            |t| t.free(&alloc),
        );
        assert!(tree_mv.file("src/ops.rs").is_some());

        let out_rem = LinearGuard::new(
            execute_refactor(
                &mut db,
                Some(base),
                &[RefactorOp::RemoveParam { fn_key: leaf, index: 1 }],
                RefactorMode::CommitIfClean,
                1006,
                &alloc,
            )
            .expect("remove param"),
            |o| o.free(&alloc),
        );
        assert!(out_rem.committed);
        let tree_rem = LinearGuard::new(
            CodeDbTree::over_snapshot(&mut db, out_rem.snapshot_digest.unwrap(), &alloc).unwrap(),
            |t| t.free(&alloc),
        );
        let lib_rem = core::str::from_utf8(tree_rem.file("src/lib.rs").unwrap()).unwrap();
        assert!(lib_rem.contains("leaf_add(x)"));

        let out_reord = LinearGuard::new(
            execute_refactor(
                &mut db,
                Some(base),
                &[RefactorOp::ReorderParams { fn_key: leaf, permutation: &[1, 0] }],
                RefactorMode::CommitIfClean,
                1007,
                &alloc,
            )
            .expect("reorder params"),
            |o| o.free(&alloc),
        );
        assert!(out_reord.committed);
        let tree_reord = LinearGuard::new(
            CodeDbTree::over_snapshot(&mut db, out_reord.snapshot_digest.unwrap(), &alloc).unwrap(),
            |t| t.free(&alloc),
        );
        let lib_reord = core::str::from_utf8(tree_reord.file("src/lib.rs").unwrap()).unwrap();
        assert!(lib_reord.contains("leaf_add(1, x)"));

        let out_ret = LinearGuard::new(
            execute_refactor(
                &mut db,
                Some(base),
                &[RefactorOp::ChangeReturnType {
                    fn_key: leaf,
                    new_ty: "Result<i32, ()>",
                    wrap_body_prefix: Some("Ok("),
                    wrap_body_suffix: Some(")"),
                }],
                RefactorMode::CommitIfClean,
                1008,
                &alloc,
            )
            .expect("change return type"),
            |o| o.free(&alloc),
        );
        assert!(out_ret.committed);
        let tree_ret = LinearGuard::new(
            CodeDbTree::over_snapshot(&mut db, out_ret.snapshot_digest.unwrap(), &alloc).unwrap(),
            |t| t.free(&alloc),
        );
        let math_ret = core::str::from_utf8(tree_ret.file("src/math.rs").unwrap()).unwrap();
        assert!(math_ret.contains("->Result<i32,()>"));
        assert!(math_ret.contains("Ok(a + b)"));

        let out_inl = LinearGuard::new(
            execute_refactor(
                &mut db,
                Some(base),
                &[RefactorOp::InlineFunction { fn_key: leaf, call_sites: None }],
                RefactorMode::CommitIfClean,
                1009,
                &alloc,
            )
            .expect("inline fn"),
            |o| o.free(&alloc),
        );
        assert!(out_inl.committed);
        let tree_inl = LinearGuard::new(
            CodeDbTree::over_snapshot(&mut db, out_inl.snapshot_digest.unwrap(), &alloc).unwrap(),
            |t| t.free(&alloc),
        );
        let lib_inl = core::str::from_utf8(tree_inl.file("src/lib.rs").unwrap()).unwrap();
        assert!(lib_inl.contains("(x + 1)"));

        let t_mid = LinearGuard::new(
            TypedSnapshot::load(&mut db, None, base, &alloc).expect("load mid"),
            |t| t.free(&alloc),
        );
        let mid_idx = t_mid.index_of_key(mid).expect("mid idx");
        let mid_body = t_mid.item_body_str(mid_idx).expect("mid body");
        let ext_start = mid_body.find("leaf_add(v, k)").expect("subexpr");
        let ext_end = ext_start + "leaf_add(v, k)".len();
        drop(t_mid);

        let out_ext = LinearGuard::new(
            execute_refactor(
                &mut db,
                Some(base),
                &[RefactorOp::ExtractFunction {
                    from_item: mid,
                    byte_range: (ext_start, ext_end),
                    new_name: "extracted_sum",
                    visibility: "pub",
                    return_ty: "i32",
                }],
                RefactorMode::CommitIfClean,
                1010,
                &alloc,
            )
            .expect("extract fn"),
            |o| o.free(&alloc),
        );
        assert!(out_ext.committed);
        let tree_ext = LinearGuard::new(
            CodeDbTree::over_snapshot(&mut db, out_ext.snapshot_digest.unwrap(), &alloc).unwrap(),
            |t| t.free(&alloc),
        );
        let math_ext = core::str::from_utf8(tree_ext.file("src/math.rs").unwrap()).unwrap();
        assert!(math_ext.contains("pub fn extracted_sum(v:i32,k:i32)->i32"));
        assert!(math_ext.contains("extracted_sum(v, k)"));

        // Pre-commit verifier failure aborts with ZERO disk writes!
        let gen_pre_err = db.generation();
        let out_err = LinearGuard::new(
            execute_refactor_planted(
                &mut db,
                Some(base),
                &[RefactorOp::RenameItem { item: leaf, new_name: "bad_rename" }],
                RefactorMode::CommitIfClean,
                1011,
                |_tree| Ok(3), // simulated 3 typecheck errors!
                NoPlant,
                &alloc,
            )
            .expect("err refactor"),
            |o| o.free(&alloc),
        );
        assert!(!out_err.committed);
        assert_eq!(out_err.predicted_errors, 3);
        assert_eq!(db.generation(), gen_pre_err);
    });
    counting.assert_empty();
}

// ---------------------------------------------------------------------------
// 7. blaze-sim DST: Torn-512B-sector power cuts mid-commit, mid-compaction,
//    mid-refactor + invariant oracle + planted-bug negative controls!
// ---------------------------------------------------------------------------

/// Typed invariant violations checked by the `CodeDb` crash-recovery DST oracle.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum DbBroken {
    Harness(&'static str),
    ReopenFailed,
    HeadMismatch,
    AcknowledgedCommitLost,
    SnapshotUnreadable,
    RefOrFileLost,
}

impl fmt::Display for DbBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            DbBroken::Harness(why) => write!(f, "harness failure: {why}"),
            DbBroken::ReopenFailed => f.write_str("reopen after crash failed"),
            DbBroken::HeadMismatch => {
                f.write_str("recovered head_snapshot matched neither pre- nor post-op state")
            }
            DbBroken::AcknowledgedCommitLost => {
                f.write_str("acknowledged commit_tx was lost after crash")
            }
            DbBroken::SnapshotUnreadable => {
                f.write_str("committed snapshot records unreadable/corrupt after torn sector crash")
            }
            DbBroken::RefOrFileLost => {
                f.write_str("committed file or main branch ref disappeared after crash/reopen")
            }
        }
    }
}

/// Subset of `CodeDbPlant` variants exercised by the crash-recovery storage DST.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum CrashPlant {
    None,
    SkipPreFlipFlush,
    SkipWalReplay,
}

impl Plants for CrashPlant {}

impl CrashPlant {
    const fn to_codedb(self) -> CodeDbPlant {
        match self {
            CrashPlant::None => CodeDbPlant::None,
            CrashPlant::SkipPreFlipFlush => CodeDbPlant::SkipPreFlipFlush,
            CrashPlant::SkipWalReplay => CodeDbPlant::SkipWalReplay,
        }
    }
}

blaze_sim::plants! {
    impl CrashPlant breaks DbBroken {
        None,
        SkipPreFlipFlush => DbBroken::SnapshotUnreadable | DbBroken::ReopenFailed,
        SkipWalReplay => DbBroken::SnapshotUnreadable | DbBroken::RefOrFileLost,
    }
}

fn run_codedb_crash_dst(tape: &Tape, crash_plant: CrashPlant) -> Result<(), Broken<DbBroken>> {
    let plant = Plant(crash_plant.to_codedb());
    let counting = Counting::new(TestHeap);
    let seed = tape.range(1..1_000_000, "disk_seed");
    let steps = tape.range(6..19, "steps");

    let mut result: Result<(), Broken<DbBroken>> = Ok(());

    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let io = match SimBlockIo::new_4k(Blocks(192), seed, &counting) {
            Ok(io) => io,
            Err(_) => {
                result = Err(Broken::Oracle(DbBroken::Harness("SimBlockIo::new_4k")));
                return;
            }
        };

        let mut db = match CodeDb::open_planted(io, CodeDbConfig::COMPACT, &alloc, plant) {
            Ok(db) => db,
            Err(_) => {
                result = Err(Broken::Oracle(DbBroken::ReopenFailed));
                return;
            }
        };

        // Reference oracle state: exact last durable committed `(head_snapshot, item_value_tag)`.
        let mut durable_head = SnapshotDigest::EMPTY;
        let mut durable_val: Option<u32> = None;
        let key_x = derive_item_key("dst", "src/lib.rs", ItemKind::Fn, "f", 0);

        for step in 0..steps {
            let op = tape.range(0..4, "op");
            let cut_power = tape.bool("cut_power");
            let cut_after = tape.range(0..5, "cut_after") as u32;

            if op <= 1 {
                let new_val = (step as u32).saturating_add(1);
                let mut body = [b'{', b' ', b'0', b'0', b' ', b'}'];
                body[2] = b'0' + ((new_val / 10) % 10) as u8;
                body[3] = b'0' + (new_val % 10) as u8;
                let node_bytes = match encode_item_node(
                    &ItemNodeInput {
                        kind: ItemKind::Fn,
                        surface_bytes: b"pub fn f() -> u32",
                        bindings_bytes: b"",
                        bzir01_bytes: &body,
                        edges: &[],
                    },
                    &alloc,
                ) {
                    Ok(v) => v,
                    Err(_) => {
                        let _ = db.free(&alloc);
                        result = Err(Broken::Oracle(DbBroken::Harness("encode_item_node")));
                        return;
                    }
                };
                let node_bytes = LinearGuard::new(node_bytes, |v| v.free(&alloc));

                let mut tx = LinearGuard::new(db.begin_tx(), |t| t.abort(&alloc));
                if tx.put_item("src/lib.rs", key_x, node_bytes.as_slice(), &alloc).is_err() {
                    let _ = db.free(&alloc);
                    result = Err(Broken::Oracle(DbBroken::Harness("tx.put_item")));
                    return;
                }
                let staged_snap = match db.materialize_tx_snapshot(&mut tx, &alloc) {
                    Ok(s) => s,
                    Err(_) => {
                        let _ = db.free(&alloc);
                        result = Err(Broken::Oracle(DbBroken::Harness("materialize_tx_snapshot")));
                        return;
                    }
                };
                if tx.set_ref("main", staged_snap, &alloc).is_err() {
                    let _ = db.free(&alloc);
                    result = Err(Broken::Oracle(DbBroken::Harness("tx.set_ref")));
                    return;
                }

                if cut_power {
                    db.io_mut().arm_power_cut(cut_after);
                }

                let commit_res = db.commit_tx(LinearGuard::dismiss(tx), &alloc);
                db.io_mut().disarm_power_cut();

                if cut_power {
                    let mut raw_io = db.free(&alloc);
                    raw_io.crash();

                    let mut reopened =
                        match CodeDb::open_planted(raw_io, CodeDbConfig::COMPACT, &alloc, plant) {
                            Ok(d) => d,
                            Err(_) => {
                                result = Err(Broken::Oracle(DbBroken::ReopenFailed));
                                return;
                            }
                        };

                    let rec_head = reopened.head_snapshot();
                    let accepted_new = rec_head == staged_snap;
                    let kept_old = rec_head == durable_head;
                    if !accepted_new && !kept_old {
                        let _ = reopened.free(&alloc);
                        result = Err(Broken::Oracle(DbBroken::HeadMismatch));
                        return;
                    }
                    if commit_res.is_ok() && !accepted_new {
                        let _ = reopened.free(&alloc);
                        result = Err(Broken::Oracle(DbBroken::AcknowledgedCommitLost));
                        return;
                    }

                    if !rec_head.is_empty() {
                        match CodeDbTree::over_snapshot(&mut reopened, rec_head, &alloc) {
                            Ok(tree) => {
                                let expected_val =
                                    if accepted_new { Some(new_val) } else { durable_val };
                                let ok = tree.file("src/lib.rs").is_some()
                                    && reopened.get_ref("main") == Some(rec_head);
                                tree.free(&alloc);
                                if !ok || expected_val.is_none() {
                                    let _ = reopened.free(&alloc);
                                    result = Err(Broken::Oracle(DbBroken::RefOrFileLost));
                                    return;
                                }
                            }
                            Err(_) => {
                                let _ = reopened.free(&alloc);
                                result = Err(Broken::Oracle(DbBroken::SnapshotUnreadable));
                                return;
                            }
                        }
                    }

                    if accepted_new {
                        durable_head = staged_snap;
                        durable_val = Some(new_val);
                    }
                    db = reopened;
                } else {
                    match commit_res {
                        Ok(h) => {
                            durable_head = h;
                            durable_val = Some(new_val);
                        }
                        Err(_) => {
                            let _ = db.free(&alloc);
                            result = Err(Broken::Oracle(DbBroken::Harness("clean commit_tx")));
                            return;
                        }
                    }
                }
            } else if op == 2 {
                if cut_power {
                    db.io_mut().arm_power_cut(cut_after);
                }
                let _compact_res = db.compact(&alloc);
                db.io_mut().disarm_power_cut();

                if cut_power {
                    let mut raw_io = db.free(&alloc);
                    raw_io.crash();
                    let mut reopened =
                        match CodeDb::open_planted(raw_io, CodeDbConfig::COMPACT, &alloc, plant) {
                            Ok(d) => d,
                            Err(_) => {
                                result = Err(Broken::Oracle(DbBroken::ReopenFailed));
                                return;
                            }
                        };
                    if reopened.head_snapshot() != durable_head {
                        let _ = reopened.free(&alloc);
                        result = Err(Broken::Oracle(DbBroken::HeadMismatch));
                        return;
                    }
                    if !durable_head.is_empty() {
                        match CodeDbTree::over_snapshot(&mut reopened, durable_head, &alloc) {
                            Ok(tree) => {
                                let ok = tree.file("src/lib.rs").is_some()
                                    && reopened.get_ref("main") == Some(durable_head);
                                tree.free(&alloc);
                                if !ok {
                                    let _ = reopened.free(&alloc);
                                    result = Err(Broken::Oracle(DbBroken::RefOrFileLost));
                                    return;
                                }
                            }
                            Err(_) => {
                                let _ = reopened.free(&alloc);
                                result = Err(Broken::Oracle(DbBroken::SnapshotUnreadable));
                                return;
                            }
                        }
                    }
                    db = reopened;
                }
            } else {
                let mut raw_io = db.free(&alloc);
                raw_io.crash();
                let mut reopened =
                    match CodeDb::open_planted(raw_io, CodeDbConfig::COMPACT, &alloc, plant) {
                        Ok(d) => d,
                        Err(_) => {
                            result = Err(Broken::Oracle(DbBroken::ReopenFailed));
                            return;
                        }
                    };
                if reopened.head_snapshot() != durable_head {
                    let _ = reopened.free(&alloc);
                    result = Err(Broken::Oracle(DbBroken::HeadMismatch));
                    return;
                }
                if !durable_head.is_empty() {
                    match CodeDbTree::over_snapshot(&mut reopened, durable_head, &alloc) {
                        Ok(tree) => {
                            let ok = tree.file("src/lib.rs").is_some()
                                && reopened.get_ref("main") == Some(durable_head);
                            tree.free(&alloc);
                            if !ok {
                                let _ = reopened.free(&alloc);
                                result = Err(Broken::Oracle(DbBroken::RefOrFileLost));
                                return;
                            }
                        }
                        Err(_) => {
                            let _ = reopened.free(&alloc);
                            result = Err(Broken::Oracle(DbBroken::SnapshotUnreadable));
                            return;
                        }
                    }
                }
                db = reopened;
            }
        }

        let _io = db.free(&alloc);
    });

    counting.assert_empty();
    result
}

#[test]
fn dst_torn_sector_power_cuts_mid_commit_and_mid_compaction() {
    check(Config::cases(64), |tape| run_codedb_crash_dst(tape, CrashPlant::None));
}

#[test]
fn dst_planted_bug_controls_are_caught() {
    controls(Config::cases(64), run_codedb_crash_dst);
}

#[test]
fn dst_power_cut_mid_refactor_is_strictly_atomic() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let ws = sample_workspace();

        // Cut power at EVERY single IO step (0..=8) during an atomic DbRefactor commit!
        for cut_step in 0u32..=8 {
            let io = SimBlockIo::new_4k(Blocks(256), 99 + u64::from(cut_step), &counting)
                .expect("sim block");
            let mut db = CodeDb::open(io, CodeDbConfig::COMPACT, &alloc).expect("open");
            let mut tx = LinearGuard::new(db.begin_tx(), |t| t.abort(&alloc));
            let _ = import_workspace(&mut tx, &ws, IngestOpts::DEFAULT, &alloc).expect("import");
            let base = db.commit_tx(LinearGuard::dismiss(tx), &alloc).expect("commit base");

            let t0 = LinearGuard::new(
                TypedSnapshot::load(&mut db, None, base, &alloc).expect("load t0"),
                |t| t.free(&alloc),
            );
            let leaf = t0.find_key_by_name(Some("src/math.rs"), "leaf_add").expect("leaf");
            drop(t0);

            db.io_mut().arm_power_cut(cut_step);
            let ref_res = execute_refactor(
                &mut db,
                Some(base),
                &[RefactorOp::RenameItem { item: leaf, new_name: "renamed_leaf" }],
                RefactorMode::CommitIfClean,
                5000,
                &alloc,
            );
            db.io_mut().disarm_power_cut();
            let post_snap = match ref_res {
                Ok(out) => {
                    let s = out.snapshot_digest;
                    out.free(&alloc);
                    s
                }
                Err(_) => None,
            };

            let mut raw_io = db.free(&alloc);
            raw_io.crash();

            let mut reopened = CodeDb::open(raw_io, CodeDbConfig::COMPACT, &alloc)
                .expect("reopen after mid-refactor power cut");
            let head = reopened.head_snapshot();
            if let Some(expected_post) = post_snap {
                assert_eq!(
                    head, expected_post,
                    "acknowledged refactor commit at step {cut_step} MUST survive crash"
                );
            }

            // Verify all-or-nothing atomicity across BOTH modules (`src/math.rs` AND `src/lib.rs`)!
            let tree = LinearGuard::new(
                CodeDbTree::over_snapshot(&mut reopened, head, &alloc).expect("tree"),
                |t| t.free(&alloc),
            );
            let math_src = core::str::from_utf8(tree.file("src/math.rs").unwrap()).unwrap();
            let lib_src = core::str::from_utf8(tree.file("src/lib.rs").unwrap()).unwrap();
            if head == base {
                assert!(math_src.contains("pub fn leaf_add"));
                assert!(lib_src.contains("leaf_add(x, 1)"));
            } else {
                assert!(math_src.contains("pub fn renamed_leaf"));
                assert!(lib_src.contains("renamed_leaf(x, 1)"));
                assert!(!math_src.contains("pub fn leaf_add"));
            }
            drop(tree);
            let _ = reopened.free(&alloc);
        }
    });
    counting.assert_empty();
}

#[test]
fn invalid_paths_and_refs_are_refused() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let io = SimBlockIo::new_4k(Blocks(64), 3, &counting).expect("sim block");
        let mut db = LinearGuard::new(
            CodeDb::open(io, CodeDbConfig::COMPACT, &alloc).expect("open"),
            |d| d.drop_with(&alloc),
        );
        let mut tx = LinearGuard::new(db.begin_tx(), |t| t.abort(&alloc));
        assert!(matches!(
            tx.put_asset("../escape.rs", b"bad", &alloc),
            Err(CodeDbError::InvalidName { .. })
        ));
        assert!(matches!(
            tx.put_asset("/abs.rs", b"bad", &alloc),
            Err(CodeDbError::InvalidName { .. })
        ));
        assert!(matches!(
            tx.set_ref("bad..ref", SnapshotDigest::EMPTY, &alloc),
            Err(CodeDbError::InvalidName { .. })
        ));
        assert!(matches!(
            db.switch_branch("nonexistent", &alloc),
            Err(CodeDbError::MissingRef)
        ));
    });
    counting.assert_empty();
}

// ---------------------------------------------------------------------------
// 7. Decentralized Sync: Signed Per-Peer Refs, TrustPolicy & Planted Control
// ---------------------------------------------------------------------------

#[test]
fn sync_signed_refs_trust_policy_forged_sig_and_planted_control() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let key_alice = test_signing_key(0xA1);
        let key_mallory = test_signing_key(0xE9);
        let snap = SnapshotDigest([0x55; 32]);

        let mut trust = LinearGuard::new(TrustPolicy::allowlist(), |t| t.free(&alloc));
        trust.add_signer(*key_alice.public_key(), &alloc).expect("add alice");

        let sref = LinearGuard::new(
            sign_peer_ref(&key_alice, "main", snap, None, 1, 1000, &alloc).expect("sign"),
            |r| r.free(&alloc),
        );

        // 1. Trusted valid signature succeeds and produces `<pubkey_hex>/main`.
        let verified = verify_peer_ref(&sref, &trust, &alloc).expect("verify alice");
        assert_eq!(verified.snapshot(), snap);
        assert_eq!(verified.seq(), 1);
        let cname = LinearGuard::new(
            verified.canonical_ref_name(&alloc).expect("canonical name"),
            |s| s.free(&alloc),
        );
        assert!(cname.as_str().ends_with("/main"));
        assert_eq!(cname.len(), 64 + 1 + 4);

        // 2. Wire round-trip (`encode_sync_msg` -> `decode_sync_msg`) preserves signed ref!
        let msg = LinearGuard::new(
            SyncMsg::SignedRef(sref.try_clone_in(&alloc).expect("clone")),
            |m| m.free(&alloc),
        );
        let wire = LinearGuard::new(encode_sync_msg(&msg, &alloc).expect("encode"), |v| v.free(&alloc));
        let decoded = LinearGuard::new(
            decode_sync_msg(wire.as_slice(), &alloc).expect("decode"),
            |m| m.free(&alloc),
        );
        if let SyncMsg::SignedRef(ref dref) = *decoded {
            let dv = verify_peer_ref(dref, &trust, &alloc).expect("verify decoded");
            assert_eq!(dv.snapshot(), snap);
        } else {
            panic!("expected SignedRef");
        }

        // 3. Untrusted signer (even with valid Ed25519 signature) is rejected!
        let mallory_ref = LinearGuard::new(
            sign_peer_ref(&key_mallory, "main", snap, None, 1, 1000, &alloc).expect("sign mallory"),
            |r| r.free(&alloc),
        );
        assert!(matches!(
            verify_peer_ref(&mallory_ref, &trust, &alloc),
            Err(CodeDbError::UntrustedSigner)
        ));

        // 4. Forged signature from a trusted pubkey is rejected in production,
        //    and caught by the `SkipPeerRefVerify` planted-bug negative control!
        let mut forged = LinearGuard::new(sref.try_clone_in(&alloc).expect("clone"), |r| r.free(&alloc));
        forged.signature[0] ^= 0xFF;
        assert!(matches!(
            verify_peer_ref(&forged, &trust, &alloc),
            Err(CodeDbError::InvalidSignature(_))
        ));
        // Planted control: disabling verification lets forged signature slip through!
        let planted_ok = verify_peer_ref_planted(
            &forged,
            &trust,
            &alloc,
            Plant(CodeDbPlant::SkipPeerRefVerify),
        );
        assert!(planted_ok.is_ok(), "planted SkipPeerRefVerify must reproduce the bug");
    });
    counting.assert_empty();
}

// ---------------------------------------------------------------------------
// 8. Conflict-Free Semantic 3-Way Merge (Same Module Disjoint Items vs Conflict)
// ---------------------------------------------------------------------------

#[test]
fn sync_conflict_free_semantic_3way_merge_same_module_and_conflict() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let io = SimBlockIo::new_4k(Blocks(256), 77, &counting).expect("sim block");
        let mut db = LinearGuard::new(
            CodeDb::open(io, CodeDbConfig::COMPACT, &alloc).expect("open"),
            |d| d.drop_with(&alloc),
        );

        let base_ws = sample_workspace();
        let mut tx_base = LinearGuard::new(db.begin_tx(), |t| t.abort(&alloc));
        let _base_snap =
            import_workspace(&mut tx_base, &base_ws, IngestOpts::DEFAULT, &alloc).expect("base");
        let base_snap = db.commit_tx(LinearGuard::dismiss(tx_base), &alloc).expect("commit base");

        // Peer A edits `leaf_add` inside `src/math.rs`.
        let mut ws_ours = base_ws;
        ws_ours[1].bytes = br#"//! Math utilities
#![allow(dead_code)]

pub struct Point {
    pub x: i32,
    pub y: i32,
}

pub trait Measurable {
    fn norm(&self) -> i32;
}

impl Point {
    pub fn origin() -> i32 { 0 }
}

impl Measurable for Point {
    fn norm(&self) -> i32 { self.x + self.y }
}

pub fn leaf_add(a: i32, b: i32) -> i32 {
    a.wrapping_add(b)
}

pub fn mid_scale(v: i32, k: i32) -> i32 {
    leaf_add(v, k) * 2
}
"#;
        let mut tx_a = LinearGuard::new(db.begin_tx(), |t| t.abort(&alloc));
        let _ = import_workspace(
            &mut tx_a,
            &ws_ours,
            IngestOpts { edition: Edition::E2024, timestamp_ns: 10, preserve_origin_map: false },
            &alloc,
        )
        .expect("ours");
        let ours_snap = db.commit_tx(LinearGuard::dismiss(tx_a), &alloc).expect("commit ours");

        // Peer B edits `mid_scale` inside the EXACT SAME `src/math.rs` module!
        let mut ws_theirs = base_ws;
        ws_theirs[1].bytes = br#"//! Math utilities
#![allow(dead_code)]

pub struct Point {
    pub x: i32,
    pub y: i32,
}

pub trait Measurable {
    fn norm(&self) -> i32;
}

impl Point {
    pub fn origin() -> i32 { 0 }
}

impl Measurable for Point {
    fn norm(&self) -> i32 { self.x + self.y }
}

pub fn leaf_add(a: i32, b: i32) -> i32 {
    a + b
}

pub fn mid_scale(v: i32, k: i32) -> i32 {
    leaf_add(v, k) * 4
}
"#;
        let mut tx_b = LinearGuard::new(db.begin_tx(), |t| t.abort(&alloc));
        let _ = import_workspace(
            &mut tx_b,
            &ws_theirs,
            IngestOpts { edition: Edition::E2024, timestamp_ns: 20, preserve_origin_map: false },
            &alloc,
        )
        .expect("theirs");
        let theirs_snap = db.commit_tx(LinearGuard::dismiss(tx_b), &alloc).expect("commit theirs");

        // 3-way merge of disjoint items in the SAME module MUST succeed with 0 conflicts!
        let mut tx_m = LinearGuard::new(db.begin_tx(), |t| t.abort(&alloc));
        let outcome = LinearGuard::new(
            merge_snapshots(&mut db, base_snap, ours_snap, theirs_snap, &mut tx_m, 30, &alloc)
                .expect("merge"),
            |o| o.free(&alloc),
        );
        let merged_snap = match *outcome {
            MergeOutcome::Clean { merged_snapshot, auto_merged_modules, auto_merged_items } => {
                assert!(auto_merged_modules >= 1);
                assert!(auto_merged_items >= 2);
                merged_snapshot
            }
            MergeOutcome::Conflicted { .. } => panic!("disjoint items in same module must merge cleanly"),
        };
        let committed_merge = db.commit_tx(LinearGuard::dismiss(tx_m), &alloc).expect("commit merge");
        assert_eq!(committed_merge, merged_snap);

        // Verify BOTH peers' edits exist in the merged snapshot!
        let tree = LinearGuard::new(
            CodeDbTree::over_snapshot(&mut db, committed_merge, &alloc).expect("tree"),
            |t| t.free(&alloc),
        );
        let math_src = core::str::from_utf8(tree.file("src/math.rs").expect("math.rs")).expect("utf8");
        assert!(math_src.contains("a.wrapping_add(b)"), "ours edit preserved");
        assert!(math_src.contains("leaf_add(v, k) * 4"), "theirs edit preserved");

        // Now test a TRUE conflict: Peer C ALSO edits `leaf_add` differently!
        let mut ws_conflict = base_ws;
        ws_conflict[1].bytes = br#"//! Math utilities
#![allow(dead_code)]

pub struct Point {
    pub x: i32,
    pub y: i32,
}

pub trait Measurable {
    fn norm(&self) -> i32;
}

impl Point {
    pub fn origin() -> i32 { 0 }
}

impl Measurable for Point {
    fn norm(&self) -> i32 { self.x + self.y }
}

pub fn leaf_add(a: i32, b: i32) -> i32 {
    a.saturating_add(b)
}

pub fn mid_scale(v: i32, k: i32) -> i32 {
    leaf_add(v, k) * 2
}
"#;
        let mut tx_c = LinearGuard::new(db.begin_tx(), |t| t.abort(&alloc));
        let _ = import_workspace(
            &mut tx_c,
            &ws_conflict,
            IngestOpts { edition: Edition::E2024, timestamp_ns: 25, preserve_origin_map: false },
            &alloc,
        )
        .expect("conflict");
        let conflict_snap = db.commit_tx(LinearGuard::dismiss(tx_c), &alloc).expect("commit c");

        let mut tx_mc = LinearGuard::new(db.begin_tx(), |t| t.abort(&alloc));
        let c_outcome = LinearGuard::new(
            merge_snapshots(&mut db, base_snap, ours_snap, conflict_snap, &mut tx_mc, 40, &alloc)
                .expect("merge conflict"),
            |o| o.free(&alloc),
        );
        let leaf_key = derive_item_key("demo", "src/math.rs", ItemKind::Fn, "leaf_add", 0);
        match &*c_outcome {
            MergeOutcome::Conflicted { conflicts } => {
                assert_eq!(conflicts.len(), 1);
                assert_eq!(conflicts[0].item_key, leaf_key);
                assert_eq!(conflicts[0].module_path.as_str(), "src/math.rs");
                assert!(conflicts[0].base.is_some());
                assert!(conflicts[0].ours.is_some());
                assert!(conflicts[0].theirs.is_some());
                assert_ne!(conflicts[0].ours, conflicts[0].theirs);
            }
            MergeOutcome::Clean { .. } => panic!("conflicting edits to same item must report SemanticConflict"),
        }
    });
    counting.assert_empty();
}

// ---------------------------------------------------------------------------
// 9. `blaze-sim` DST: 2-Peer & 3-Peer Decentralized Sync Under Packet Drops,
//    Reorders, Network Partitions, Forged Signatures & Concurrent Merges!
// ---------------------------------------------------------------------------

fn push_sync_msg<'id, A: core::alloc::Allocator>(
    q: &mut CompactVec<(usize, usize, UnmanagedVec<'id, u8>)>,
    from: usize,
    to: usize,
    msg: SyncMsg<'id>,
    alloc: &BrandedAlloc<'id, A>,
) {
    let msg = LinearGuard::new(msg, move |m| m.free(alloc));
    let encoded = encode_sync_msg(&msg, alloc).expect("encode wire");
    let erased = Erased::new(alloc.alloc());
    let pushed = with alloc = erased.handle() { q.try_push((from, to, encoded)) };
    if let Err(r) = pushed {
        r.value.2.free(alloc);
        panic!("oom");
    }
}

#[test]
fn dst_decentralized_2peer_and_3peer_sync_with_drops_reorders_partitions() {
    let counting = Counting::new(TestHeap);
    check(Config::cases(32), |tape| {
        let drop_pct = tape.int_in(0..=25, "packet drop %") as usize;
        let reorder_enabled = tape.coin("reorder packets");
        let partition_steps = tape.int_in(0..=6, "partition duration") as usize;
        let inject_forged = tape.coin("inject forged signed ref");
        let three_peers = tape.coin("three peer mesh");
        let seed_a = tape.next_u64("seed_a");
        let seed_b = tape.next_u64("seed_b");
        let seed_c = tape.next_u64("seed_c");

        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let key_a = test_signing_key(0x11);
            let key_b = test_signing_key(0x22);
            let key_c = test_signing_key(0x33);

            let io_a = SimBlockIo::new_4k(Blocks(256), seed_a, &counting).expect("io_a");
            let io_b = SimBlockIo::new_4k(Blocks(256), seed_b, &counting).expect("io_b");
            let io_c = SimBlockIo::new_4k(Blocks(256), seed_c, &counting).expect("io_c");

            let mut db_a = LinearGuard::new(
                CodeDb::open(io_a, CodeDbConfig::COMPACT, &alloc).expect("open a"),
                |d| d.drop_with(&alloc),
            );
            let mut db_b = LinearGuard::new(
                CodeDb::open(io_b, CodeDbConfig::COMPACT, &alloc).expect("open b"),
                |d| d.drop_with(&alloc),
            );
            let mut db_c = LinearGuard::new(
                CodeDb::open(io_c, CodeDbConfig::COMPACT, &alloc).expect("open c"),
                |d| d.drop_with(&alloc),
            );

            // Seed common base snapshot on all peers.
            let base_ws = sample_workspace();
            let base_a = {
                let mut tx = LinearGuard::new(db_a.begin_tx(), |t| t.abort(&alloc));
                let _ = import_workspace(&mut tx, &base_ws, IngestOpts::DEFAULT, &alloc).expect("base a");
                db_a.commit_tx(LinearGuard::dismiss(tx), &alloc).expect("commit a")
            };
            let base_b = {
                let mut tx = LinearGuard::new(db_b.begin_tx(), |t| t.abort(&alloc));
                let _ = import_workspace(&mut tx, &base_ws, IngestOpts::DEFAULT, &alloc).expect("base b");
                db_b.commit_tx(LinearGuard::dismiss(tx), &alloc).expect("commit b")
            };
            let base_c = {
                let mut tx = LinearGuard::new(db_c.begin_tx(), |t| t.abort(&alloc));
                let _ = import_workspace(&mut tx, &base_ws, IngestOpts::DEFAULT, &alloc).expect("base c");
                db_c.commit_tx(LinearGuard::dismiss(tx), &alloc).expect("commit c")
            };
            assert_eq!(base_a, base_b);
            assert_eq!(base_b, base_c);

            // Peer A edits `leaf_add`, Peer B concurrently edits `mid_scale` in the SAME `src/math.rs`!
            let mut ws_a = base_ws;
            ws_a[1].bytes = br#"//! Math utilities
#![allow(dead_code)]

pub struct Point {
    pub x: i32,
    pub y: i32,
}

pub trait Measurable {
    fn norm(&self) -> i32;
}

impl Point {
    pub fn origin() -> i32 { 0 }
}

impl Measurable for Point {
    fn norm(&self) -> i32 { self.x + self.y }
}

pub fn leaf_add(a: i32, b: i32) -> i32 {
    a + b + 1
}

pub fn mid_scale(v: i32, k: i32) -> i32 {
    leaf_add(v, k) * 2
}
"#;
            let snap_a = {
                let mut tx = LinearGuard::new(db_a.begin_tx(), |t| t.abort(&alloc));
                let _ = import_workspace(
                    &mut tx,
                    &ws_a,
                    IngestOpts { edition: Edition::E2024, timestamp_ns: 100, preserve_origin_map: false },
                    &alloc,
                )
                .expect("a edit");
                db_a.commit_tx(LinearGuard::dismiss(tx), &alloc).expect("commit a edit")
            };

            let mut ws_b = base_ws;
            ws_b[1].bytes = br#"//! Math utilities
#![allow(dead_code)]

pub struct Point {
    pub x: i32,
    pub y: i32,
}

pub trait Measurable {
    fn norm(&self) -> i32;
}

impl Point {
    pub fn origin() -> i32 { 0 }
}

impl Measurable for Point {
    fn norm(&self) -> i32 { self.x + self.y }
}

pub fn leaf_add(a: i32, b: i32) -> i32 {
    a + b
}

pub fn mid_scale(v: i32, k: i32) -> i32 {
    leaf_add(v, k) * 8
}
"#;
            let snap_b = {
                let mut tx = LinearGuard::new(db_b.begin_tx(), |t| t.abort(&alloc));
                let _ = import_workspace(
                    &mut tx,
                    &ws_b,
                    IngestOpts { edition: Edition::E2024, timestamp_ns: 200, preserve_origin_map: false },
                    &alloc,
                )
                .expect("b edit");
                db_b.commit_tx(LinearGuard::dismiss(tx), &alloc).expect("commit b edit")
            };

            let make_trust = || {
                let mut t = TrustPolicy::allowlist();
                t.add_signer(*key_a.public_key(), &alloc).expect("add a");
                t.add_signer(*key_b.public_key(), &alloc).expect("add b");
                t.add_signer(*key_c.public_key(), &alloc).expect("add c");
                t
            };

            let mut peer_a = LinearGuard::new(
                SyncPeer::new(*key_a.public_key(), make_trust(), SyncLimits::DEFAULT),
                |p| p.free(&alloc),
            );
            let mut peer_b = LinearGuard::new(
                SyncPeer::new(*key_b.public_key(), make_trust(), SyncLimits::DEFAULT),
                |p| p.free(&alloc),
            );
            let mut peer_c = LinearGuard::new(
                SyncPeer::new(*key_c.public_key(), make_trust(), SyncLimits::DEFAULT),
                |p| p.free(&alloc),
            );

            // Simulated in-flight packet queue `(from, to, wire_bytes)`.
            let erased = Erased::new(alloc.alloc());
            let alloc_cap = erased.handle();
            let mut wire_queue = LinearGuard::new(
                CompactVec::new(),
                |mut v: CompactVec<(usize, usize, UnmanagedVec<'_, u8>)>| {
                    while let Some((_, _, b)) = v.pop() {
                        b.free(&alloc);
                    }
                    v.drop_with(alloc_cap);
                },
            );

            // Inject a forged signature into Peer B if drawn: MUST be rejected!
            if inject_forged {
                let mut forged = LinearGuard::new(
                    sign_peer_ref(&key_a, "forged", SnapshotDigest([0x99; 32]), None, 99, 1, &alloc)
                        .expect("sign forged"),
                    |r| r.free(&alloc),
                );
                forged.signature[7] ^= 0x5A;
                let step = LinearGuard::new(
                    peer_b
                        .receive(&mut db_b, SyncMsg::SignedRef(LinearGuard::dismiss(forged)), &alloc)
                        .expect("receive forged"),
                    |s| s.free(&alloc),
                );
                assert!(matches!(*step, SyncStep::Rejected { reason: SyncRejectReason::InvalidSignature }));
            }

            // Peer A advertises signed ref to B (and C in 3-peer mesh); B advertises to A.
            let adv_a_to_b = peer_a
                .advertise_signed_ref(&key_a, "main", snap_a, None, 1, 100, &alloc)
                .expect("adv a");
            push_sync_msg(&mut wire_queue, 0, 1, adv_a_to_b, &alloc);
            let adv_b_to_a = peer_b
                .advertise_signed_ref(&key_b, "main", snap_b, None, 1, 200, &alloc)
                .expect("adv b");
            push_sync_msg(&mut wire_queue, 1, 0, adv_b_to_a, &alloc);
            if three_peers {
                let adv_a_to_c = peer_a
                    .advertise_signed_ref(&key_a, "main", snap_a, None, 1, 100, &alloc)
                    .expect("adv a->c");
                push_sync_msg(&mut wire_queue, 0, 2, adv_a_to_c, &alloc);
                let adv_b_to_c = peer_b
                    .advertise_signed_ref(&key_b, "main", snap_b, None, 1, 200, &alloc)
                    .expect("adv b->c");
                push_sync_msg(&mut wire_queue, 1, 2, adv_b_to_c, &alloc);
            }

            // Drive the lossy/reordering/partitioning simulated network until convergence!
            let mut prng = seed_a ^ seed_b.rotate_left(17) ^ 0x9E37_79B9_7F4A_7C15;
            let mut next_rand = || -> usize {
                prng ^= prng << 13;
                prng ^= prng >> 7;
                prng ^= prng << 17;
                prng as usize
            };

            let peer_count = if three_peers { 3usize } else { 2usize };
            for step_idx in 0..80usize {
                let partitioned = step_idx < partition_steps;

                // Deliver one queued packet (with optional reorder & simulated drop).
                if !wire_queue.is_empty() && !partitioned {
                    let pick = if reorder_enabled { next_rand() % wire_queue.len() } else { 0 };
                    let (from, to, pkt) = wire_queue.remove_swap(pick);
                    let pkt = LinearGuard::new(pkt, |v| v.free(&alloc));
                    let dropped = (next_rand() % 100) < drop_pct;
                    if !dropped {
                        let decoded = decode_sync_msg(pkt.as_slice(), &alloc).expect("decode");
                        let step = match to {
                            0 => peer_a.receive(&mut db_a, decoded, &alloc).expect("rx a"),
                            1 => peer_b.receive(&mut db_b, decoded, &alloc).expect("rx b"),
                            _ => peer_c.receive(&mut db_c, decoded, &alloc).expect("rx c"),
                        };
                        match step {
                            SyncStep::Send(reply) => push_sync_msg(&mut wire_queue, to, from, reply, &alloc),
                            other => other.free(&alloc),
                        }
                    }
                }

                // Periodic poll_outbound (only when queue is drained or on retransmit ticks,
                // avoiding unbounded broadcast storms!).
                if wire_queue.is_empty() || step_idx % 8 == 7 {
                    for pid in 0..peer_count {
                        let step = match pid {
                            0 => peer_a.poll_outbound(&mut db_a, &alloc).expect("poll a"),
                            1 => peer_b.poll_outbound(&mut db_b, &alloc).expect("poll b"),
                            _ => peer_c.poll_outbound(&mut db_c, &alloc).expect("poll c"),
                        };
                        match step {
                            SyncStep::Send(out_msg) => {
                                for dst in 0..peer_count {
                                    if dst != pid && wire_queue.len() < 32 {
                                        let enc = encode_sync_msg(&out_msg, &alloc).expect("enc");
                                        let pushed = with alloc = alloc_cap {
                                            wire_queue.try_push((pid, dst, enc))
                                        };
                                        if let Err(r) = pushed {
                                            r.value.2.free(&alloc);
                                            panic!("oom");
                                        }
                                    }
                                }
                                out_msg.free(&alloc);
                            }
                            other => other.free(&alloc),
                        }
                    }
                }

                // Re-advertise roots once if the initial SignedRef itself was dropped!
                if step_idx == partition_steps + 4 {
                    if !db_b.has_record(RecordKind::Snapshot, snap_a.as_bytes()) {
                        let m = peer_a
                            .advertise_signed_ref(&key_a, "main", snap_a, None, 1, 100, &alloc)
                            .expect("re-adv a");
                        push_sync_msg(&mut wire_queue, 0, 1, m, &alloc);
                    }
                    if !db_a.has_record(RecordKind::Snapshot, snap_b.as_bytes()) {
                        let m = peer_b
                            .advertise_signed_ref(&key_b, "main", snap_b, None, 1, 200, &alloc)
                            .expect("re-adv b");
                        push_sync_msg(&mut wire_queue, 1, 0, m, &alloc);
                    }
                    if three_peers && !db_c.has_record(RecordKind::Snapshot, snap_a.as_bytes()) {
                        let m = peer_a
                            .advertise_signed_ref(&key_a, "main", snap_a, None, 1, 100, &alloc)
                            .expect("re-adv a->c");
                        push_sync_msg(&mut wire_queue, 0, 2, m, &alloc);
                    }
                    if three_peers && !db_c.has_record(RecordKind::Snapshot, snap_b.as_bytes()) {
                        let m = peer_b
                            .advertise_signed_ref(&key_b, "main", snap_b, None, 1, 200, &alloc)
                            .expect("re-adv b->c");
                        push_sync_msg(&mut wire_queue, 1, 2, m, &alloc);
                    }
                }

                let ab_ready = db_a.has_record(RecordKind::Snapshot, snap_b.as_bytes())
                    && db_b.has_record(RecordKind::Snapshot, snap_a.as_bytes())
                    && peer_a.pending_wants() == 0
                    && peer_b.pending_wants() == 0;
                let c_ready = !three_peers
                    || (db_c.has_record(RecordKind::Snapshot, snap_a.as_bytes())
                        && db_c.has_record(RecordKind::Snapshot, snap_b.as_bytes())
                        && peer_c.pending_wants() == 0);
                if ab_ready && c_ready && wire_queue.is_empty() {
                    break;
                }
            }

            // Drain any remaining queued messages cleanly without drops to finish convergence.
            for _ in 0..40 {
                if !db_b.has_record(RecordKind::Snapshot, snap_a.as_bytes()) {
                    let m = peer_a
                        .advertise_signed_ref(&key_a, "main", snap_a, None, 1, 100, &alloc)
                        .expect("final adv a");
                    push_sync_msg(&mut wire_queue, 0, 1, m, &alloc);
                }
                if !db_a.has_record(RecordKind::Snapshot, snap_b.as_bytes()) {
                    let m = peer_b
                        .advertise_signed_ref(&key_b, "main", snap_b, None, 1, 200, &alloc)
                        .expect("final adv b");
                    push_sync_msg(&mut wire_queue, 1, 0, m, &alloc);
                }
                if three_peers && !db_c.has_record(RecordKind::Snapshot, snap_a.as_bytes()) {
                    let m = peer_a
                        .advertise_signed_ref(&key_a, "main", snap_a, None, 1, 100, &alloc)
                        .expect("final adv a->c");
                    push_sync_msg(&mut wire_queue, 0, 2, m, &alloc);
                }
                if three_peers && !db_c.has_record(RecordKind::Snapshot, snap_b.as_bytes()) {
                    let m = peer_b
                        .advertise_signed_ref(&key_b, "main", snap_b, None, 1, 200, &alloc)
                        .expect("final adv b->c");
                    push_sync_msg(&mut wire_queue, 1, 2, m, &alloc);
                }
                while let Some((from, to, pkt)) = wire_queue.pop() {
                    let pkt = LinearGuard::new(pkt, |v| v.free(&alloc));
                    let decoded = decode_sync_msg(pkt.as_slice(), &alloc).expect("decode");
                    let step = match to {
                        0 => peer_a.receive(&mut db_a, decoded, &alloc).expect("rx a"),
                        1 => peer_b.receive(&mut db_b, decoded, &alloc).expect("rx b"),
                        _ => peer_c.receive(&mut db_c, decoded, &alloc).expect("rx c"),
                    };
                    match step {
                        SyncStep::Send(reply) => push_sync_msg(&mut wire_queue, to, from, reply, &alloc),
                        other => other.free(&alloc),
                    }
                }
                for pid in 0..peer_count {
                    let step = match pid {
                        0 => peer_a.poll_outbound(&mut db_a, &alloc).expect("poll a"),
                        1 => peer_b.poll_outbound(&mut db_b, &alloc).expect("poll b"),
                        _ => peer_c.poll_outbound(&mut db_c, &alloc).expect("poll c"),
                    };
                    match step {
                        SyncStep::Send(out_msg) => {
                            for dst in 0..peer_count {
                                if dst != pid {
                                    let enc = encode_sync_msg(&out_msg, &alloc).expect("enc");
                                    let pushed = with alloc = alloc_cap {
                                        wire_queue.try_push((pid, dst, enc))
                                    };
                                    if let Err(r) = pushed {
                                        r.value.2.free(&alloc);
                                        panic!("oom");
                                    }
                                }
                            }
                            out_msg.free(&alloc);
                        }
                        other => other.free(&alloc),
                    }
                }
                if wire_queue.is_empty()
                    && db_a.has_record(RecordKind::Snapshot, snap_b.as_bytes())
                    && db_b.has_record(RecordKind::Snapshot, snap_a.as_bytes())
                    && (!three_peers
                        || (db_c.has_record(RecordKind::Snapshot, snap_a.as_bytes())
                            && db_c.has_record(RecordKind::Snapshot, snap_b.as_bytes())))
                {
                    break;
                }
            }

            // Oracle 1: Peer A & Peer B (and Peer C in 3-peer mesh) all converged and NEVER accepted forged refs!
            assert!(db_a.has_record(RecordKind::Snapshot, snap_b.as_bytes()));
            assert!(db_b.has_record(RecordKind::Snapshot, snap_a.as_bytes()));
            assert_eq!(db_b.ref_count(), 1, "only valid peer A ref stored, forged rejected");

            // Oracle 2: Conflict-free 3-way merge on BOTH Peer A and Peer B produces the EXACT SAME
            // deterministic `SnapshotDigest`!
            let merged_a = {
                let mut tx = LinearGuard::new(db_a.begin_tx(), |t| t.abort(&alloc));
                let out = LinearGuard::new(
                    merge_snapshots(&mut db_a, base_a, snap_a, snap_b, &mut tx, 500, &alloc)
                        .expect("merge a"),
                    |o| o.free(&alloc),
                );
                let MergeOutcome::Clean { merged_snapshot, .. } = *out else {
                    panic!("expected clean merge on peer A");
                };
                let c = db_a.commit_tx(LinearGuard::dismiss(tx), &alloc).expect("commit merge a");
                assert_eq!(c, merged_snapshot);
                c
            };
            let merged_b = {
                let mut tx = LinearGuard::new(db_b.begin_tx(), |t| t.abort(&alloc));
                let out = LinearGuard::new(
                    merge_snapshots(&mut db_b, base_b, snap_a, snap_b, &mut tx, 500, &alloc)
                        .expect("merge b"),
                    |o| o.free(&alloc),
                );
                let MergeOutcome::Clean { merged_snapshot, .. } = *out else {
                    panic!("expected clean merge on peer B");
                };
                let c = db_b.commit_tx(LinearGuard::dismiss(tx), &alloc).expect("commit merge b");
                assert_eq!(c, merged_snapshot);
                c
            };
            assert_eq!(merged_a, merged_b, "convergent deterministic merge across peers");
            if three_peers {
                let mut tx = LinearGuard::new(db_c.begin_tx(), |t| t.abort(&alloc));
                let out = LinearGuard::new(
                    merge_snapshots(&mut db_c, base_c, snap_a, snap_b, &mut tx, 500, &alloc)
                        .expect("merge c"),
                    |o| o.free(&alloc),
                );
                let MergeOutcome::Clean { merged_snapshot, .. } = *out else {
                    panic!("expected clean merge on peer C");
                };
                assert_eq!(merged_snapshot, merged_a, "3rd peer merges to identical SnapshotDigest");
            }
        });
    });
    counting.assert_empty();
}

// ---------------------------------------------------------------------------
// 10. Columnar Views + Stratified Semi-Naive Datalog Fixpoint Engine + `select`
// ---------------------------------------------------------------------------

#[test]
fn datalog_recursive_callers_params_stratified_negation_cycles_and_select() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let io = SimBlockIo::new_4k(Blocks(128), 99, &counting).expect("sim block");
        let mut db = LinearGuard::new(
            CodeDb::open(io, CodeDbConfig::COMPACT, &alloc).expect("open"),
            |d| d.drop_with(&alloc),
        );

        // Workspace with transitive calls, a `"clock"` param, a call cycle (ping <-> pong),
        // an unreachable helper, a struct with fields, and an impl!
        let ws = [
            WorkspaceFile {
                crate_name: "svc",
                rel_path: "src/lib.rs",
                bytes: br#"
pub struct Clock {
    pub epoch: u64,
    pub tz: i32,
}

impl Clock {
    pub fn now(&self) -> u64 { self.epoch }
}

pub fn api_entry(req: u32, clock: &Clock) -> u64 {
    handler(req, clock)
}

fn handler(req: u32, clock: &Clock) -> u64 {
    deep_tick(clock, req)
}

fn deep_tick(clock: &Clock, salt: u32) -> u64 {
    ping(salt as u64) + clock.epoch
}

fn ping(n: u64) -> u64 {
    if n == 0 { 0 } else { pong(n - 1) }
}

fn pong(n: u64) -> u64 {
    if n == 0 { 1 } else { ping(n - 1) }
}

fn dead_helper(clock: &Clock) -> u64 {
    clock.epoch
}
"#,
            },
        ];

        let mut tx = LinearGuard::new(db.begin_tx(), |t| t.abort(&alloc));
        let _snap = import_workspace(&mut tx, &ws, IngestOpts::DEFAULT, &alloc).expect("import");
        let snap = db.commit_tx(LinearGuard::dismiss(tx), &alloc).expect("commit");

        let tsnap = LinearGuard::new(
            TypedSnapshot::load(&mut db, None, snap, &alloc).expect("load"),
            |t| t.free(&alloc),
        );
        let cols = LinearGuard::new(
            SnapshotColumns::from_snapshot(&tsnap, &alloc).expect("cols"),
            |c| c.free(&alloc),
        );
        assert!(cols.param_count() >= 6);
        assert_eq!(cols.field_count(), 2);
        assert_eq!(cols.impl_count(), 1);

        // Build exact prompt query + stratified negation (`not_reached_from_pub`):
        //   reaches(A, B) :- edge(A, Call, B).
        //   reaches(A, C) :- edge(A, Call, B), reaches(B, C).
        //   hit(F, P)     :- param(F, P, "clock"), reaches(Pub, F), item_pub(Pub).
        //   reached(F)    :- reaches(Pub, F), item_pub(Pub).
        //   unreached_clock(F) :- param(F, P, "clock"), !item_pub(F), !reached(F).
        let mut interner = LinearGuard::new(StrInterner::new(), |s| s.free(&alloc));
        let clock_str = interner.intern("clock", &alloc).expect("intern clock");

        const REACHES: PredId = PredId(FIRST_USER_PRED);
        const HIT: PredId = PredId(FIRST_USER_PRED + 1);
        const REACHED: PredId = PredId(FIRST_USER_PRED + 2);
        const UNREACHED_CLOCK: PredId = PredId(FIRST_USER_PRED + 3);
        const SYM_CONN: PredId = PredId(FIRST_USER_PRED + 4);

        let rules = [
            Rule::new(
                Atom::pos(REACHES, &[Term::Var(0), Term::Var(1)]),
                &[Atom::pos(
                    EDB_EDGE,
                    &[Term::Var(0), Term::Const(Val::EdgeKind(blaze_item_merkle::EdgeKind::Call)), Term::Var(1)],
                )],
            ),
            Rule::new(
                Atom::pos(REACHES, &[Term::Var(0), Term::Var(2)]),
                &[
                    Atom::pos(
                        EDB_EDGE,
                        &[Term::Var(0), Term::Const(Val::EdgeKind(blaze_item_merkle::EdgeKind::Call)), Term::Var(1)],
                    ),
                    Atom::pos(REACHES, &[Term::Var(1), Term::Var(2)]),
                ],
            ),
            // Symmetric transitive closure induces true multi-node cycles on every call edge,
            // proving semi-naive fixpoint cycle termination!
            Rule::new(
                Atom::pos(SYM_CONN, &[Term::Var(0), Term::Var(1)]),
                &[Atom::pos(
                    EDB_EDGE,
                    &[Term::Var(0), Term::Const(Val::EdgeKind(blaze_item_merkle::EdgeKind::Call)), Term::Var(1)],
                )],
            ),
            Rule::new(
                Atom::pos(SYM_CONN, &[Term::Var(1), Term::Var(0)]),
                &[Atom::pos(
                    EDB_EDGE,
                    &[Term::Var(0), Term::Const(Val::EdgeKind(blaze_item_merkle::EdgeKind::Call)), Term::Var(1)],
                )],
            ),
            Rule::new(
                Atom::pos(SYM_CONN, &[Term::Var(0), Term::Var(2)]),
                &[
                    Atom::pos(SYM_CONN, &[Term::Var(0), Term::Var(1)]),
                    Atom::pos(SYM_CONN, &[Term::Var(1), Term::Var(2)]),
                ],
            ),
            Rule::new(
                Atom::pos(HIT, &[Term::Var(1), Term::Var(2)]),
                &[
                    Atom::pos(EDB_PARAM, &[Term::Var(1), Term::Var(2), Term::Const(Val::Str(clock_str))]),
                    Atom::pos(REACHES, &[Term::Var(0), Term::Var(1)]),
                    Atom::pos(EDB_ITEM_PUB, &[Term::Var(0)]),
                ],
            ),
            Rule::new(
                Atom::pos(REACHED, &[Term::Var(1)]),
                &[
                    Atom::pos(REACHES, &[Term::Var(0), Term::Var(1)]),
                    Atom::pos(EDB_ITEM_PUB, &[Term::Var(0)]),
                ],
            ),
            Rule::new(
                Atom::pos(UNREACHED_CLOCK, &[Term::Var(0)]),
                &[
                    Atom::pos(EDB_PARAM, &[Term::Var(0), Term::Var(1), Term::Const(Val::Str(clock_str))]),
                    Atom::neg(EDB_ITEM_PUB, &[Term::Var(0)]),
                    Atom::neg(REACHED, &[Term::Var(0)]),
                ],
            ),
        ];

        let res = LinearGuard::new(
            evaluate_datalog(
                &cols,
                LinearGuard::dismiss(interner),
                &rules,
                DatalogLimits::DEFAULT,
                &alloc,
            )
            .expect("eval datalog"),
            |r| r.free(&alloc),
        );

        assert_eq!(res.strata_count, 2, "negation over `reached` creates stratum 1");

        let api_idx = tsnap.index_of_key(tsnap.find_key_by_name(None, "api_entry").unwrap()).unwrap() as u32;
        let handler_idx = tsnap.index_of_key(tsnap.find_key_by_name(None, "handler").unwrap()).unwrap() as u32;
        let deep_idx = tsnap.index_of_key(tsnap.find_key_by_name(None, "deep_tick").unwrap()).unwrap() as u32;
        let ping_idx = tsnap.index_of_key(tsnap.find_key_by_name(None, "ping").unwrap()).unwrap() as u32;
        let dead_idx = tsnap.index_of_key(tsnap.find_key_by_name(None, "dead_helper").unwrap()).unwrap() as u32;

        // Transitive reachability `api_entry -> handler -> deep_tick -> ping`!
        let reaches_rows = res.rows(REACHES);
        assert!(reaches_rows.contains(&Row::new2(Val::Item(api_idx), Val::Item(handler_idx))));
        assert!(reaches_rows.contains(&Row::new2(Val::Item(api_idx), Val::Item(deep_idx))));
        assert!(reaches_rows.contains(&Row::new2(Val::Item(api_idx), Val::Item(ping_idx))));
        // Symmetric cyclic closure terminates cleanly and contains self-loops & reverse paths!
        let sym_rows = res.rows(SYM_CONN);
        assert!(sym_rows.contains(&Row::new2(Val::Item(api_idx), Val::Item(api_idx))));
        assert!(sym_rows.contains(&Row::new2(Val::Item(ping_idx), Val::Item(api_idx))));

        // Transitive callers + `"clock"` parameter match: `handler` (pos 1) and `deep_tick` (pos 0)!
        let hit_rows = res.rows(HIT);
        assert!(hit_rows.contains(&Row::new2(Val::Item(handler_idx), Val::Int(1))));
        assert!(hit_rows.contains(&Row::new2(Val::Item(deep_idx), Val::Int(0))));
        assert!(!hit_rows.iter().any(|r| r.col(0) == Val::Item(dead_idx)));

        // Stratified negation finds `dead_helper` (has `"clock"` param, non-pub, not reached from pub)!
        let unreached = res.rows(UNREACHED_CLOCK);
        assert_eq!(unreached, &[Row::new1(Val::Item(dead_idx))]);

        // Relational `select(...)` filter + descending sort + top-1!
        let top1 = LinearGuard::new(
            res.select(
                &SelectSpec {
                    pred: HIT,
                    filters: &[ColFilter { col: 1, op: FilterOp::Ge, value: Val::Int(0) }],
                    sort_by: Some((1, SortDir::Desc)),
                    limit: Some(1),
                },
                &alloc,
            )
            .expect("select top1"),
            |v| v.free(&alloc),
        );
        assert_eq!(top1.len(), 1);
        assert_eq!(top1[0], Row::new2(Val::Item(handler_idx), Val::Int(1)));

        // Verify built-in `EDB_FIELD` and `EDB_IMPL` relations populated cleanly.
        assert_eq!(res.rows(EDB_FIELD).len(), 2);
        assert_eq!(res.rows(EDB_IMPL).len(), 1);
        assert!(!res.rows(EDB_ITEM).is_empty());

        // Unstratifiable negative cycle MUST be rejected loudly!
        const BAD_P: PredId = PredId(FIRST_USER_PRED + 10);
        let bad_rules = [Rule::new(
            Atom::pos(BAD_P, &[Term::Var(0)]),
            &[Atom::pos(EDB_ITEM_PUB, &[Term::Var(0)]), Atom::neg(BAD_P, &[Term::Var(0)])],
        )];
        match evaluate_datalog(
            &cols,
            StrInterner::new(),
            &bad_rules,
            DatalogLimits::DEFAULT,
            &alloc,
        ) {
            Ok(r) => {
                r.free(&alloc);
                panic!("expected unstratifiable negative cycle to be rejected");
            }
            Err(CodeDbError::Datalog { .. }) => {}
            Err(other) => panic!("expected CodeDbError::Datalog, got {other:?}"),
        }
    });
    counting.assert_empty();
}

#[test]
fn prop_datalog_reachability_matches_bfs_on_random_cyclic_graphs() {
    let counting = Counting::new(TestHeap);
    check(Config::cases(24), |tape| {
        let n = tape.int_in(3..=7, "node count") as usize;
        // Generate random directed edges among `n` functions (including self-loops & cycles).
        let mut adj = [[false; 7]; 7];
        for i in 0..n {
            for j in 0..n {
                if tape.coin("edge") {
                    adj[i][j] = true;
                }
            }
        }

        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let mut src = LinearGuard::new(
                blaze_own::UnmanagedString::new(),
                |s: blaze_own::UnmanagedString<'_>| s.free(&alloc),
            );
            let names = ["f0", "f1", "f2", "f3", "f4", "f5", "f6"];
            for i in 0..n {
                src.try_push_str(&alloc, "pub fn ").unwrap();
                src.try_push_str(&alloc, names[i]).unwrap();
                src.try_push_str(&alloc, "() {\n").unwrap();
                for j in 0..n {
                    if adj[i][j] {
                        src.try_push_str(&alloc, "    ").unwrap();
                        src.try_push_str(&alloc, names[j]).unwrap();
                        src.try_push_str(&alloc, "();\n").unwrap();
                    }
                }
                src.try_push_str(&alloc, "}\n").unwrap();
            }

            let io = SimBlockIo::new_4k(Blocks(128), 55, &counting).expect("sim block");
            let mut db = LinearGuard::new(
                CodeDb::open(io, CodeDbConfig::COMPACT, &alloc).expect("open"),
                |d| d.drop_with(&alloc),
            );
            let ws = [WorkspaceFile {
                crate_name: "g",
                rel_path: "src/lib.rs",
                bytes: src.as_bytes(),
            }];
            let mut tx = LinearGuard::new(db.begin_tx(), |t| t.abort(&alloc));
            let _snap = import_workspace(&mut tx, &ws, IngestOpts::DEFAULT, &alloc).expect("import");
            let snap = db.commit_tx(LinearGuard::dismiss(tx), &alloc).expect("commit");

            let tsnap = LinearGuard::new(
                TypedSnapshot::load(&mut db, None, snap, &alloc).expect("load"),
                |t| t.free(&alloc),
            );
            let cols = LinearGuard::new(
                SnapshotColumns::from_snapshot(&tsnap, &alloc).expect("cols"),
                |c| c.free(&alloc),
            );

            const REACHES: PredId = PredId(FIRST_USER_PRED);
            let rules = [
                Rule::new(
                    Atom::pos(REACHES, &[Term::Var(0), Term::Var(1)]),
                    &[Atom::pos(
                        EDB_EDGE,
                        &[
                            Term::Var(0),
                            Term::Const(Val::EdgeKind(blaze_item_merkle::EdgeKind::Call)),
                            Term::Var(1),
                        ],
                    )],
                ),
                Rule::new(
                    Atom::pos(REACHES, &[Term::Var(0), Term::Var(2)]),
                    &[
                        Atom::pos(
                            EDB_EDGE,
                            &[
                                Term::Var(0),
                                Term::Const(Val::EdgeKind(blaze_item_merkle::EdgeKind::Call)),
                                Term::Var(1),
                            ],
                        ),
                        Atom::pos(REACHES, &[Term::Var(1), Term::Var(2)]),
                    ],
                ),
            ];
            let res = LinearGuard::new(
                evaluate_datalog(&cols, StrInterner::new(), &rules, DatalogLimits::DEFAULT, &alloc)
                    .expect("eval"),
                |r| r.free(&alloc),
            );

            // Compare Datalog `reaches` against Floyd-Warshall / BFS reference oracle on actual EDB edges!
            let m = tsnap.item_count();
            let mut reach_oracle = [[false; 16]; 16];
            for e in tsnap.fwd_edges() {
                if e.edge_kind == blaze_item_merkle::EdgeKind::Call {
                    reach_oracle[e.from_idx as usize][e.to_idx as usize] = true;
                }
            }
            for k in 0..m {
                for i in 0..m {
                    for j in 0..m {
                        if reach_oracle[i][k] && reach_oracle[k][j] {
                            reach_oracle[i][j] = true;
                        }
                    }
                }
            }

            let rows = res.rows(REACHES);
            let mut expected = 0usize;
            for i in 0..m {
                for j in 0..m {
                    let in_dl = rows.contains(&Row::new2(Val::Item(i as u32), Val::Item(j as u32)));
                    assert_eq!(in_dl, reach_oracle[i][j], "mismatch at ({i}, {j})");
                    if reach_oracle[i][j] {
                        expected += 1;
                    }
                }
            }
            assert_eq!(rows.len(), expected);
        });
    });
    counting.assert_empty();
}
