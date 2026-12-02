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
use blaze_own::planted::{NoPlant, Plant, Plants};
use blaze_own::testing::{Counting, TestHeap};
use blaze_own::{BrandedAlloc, DropWith, LinearGuard, UnmanagedVec, with_brand};
use blaze_sim::{Broken, Config, Tape, check, controls};
use blaze_surface::Edition;
use blaze_world::Tree;
use bstd::block::{Blocks, SimBlockIo};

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
        assert_eq!(mem::size_of::<CodeDbTree<'_>>(), 64);
        assert_eq!(mem::size_of::<TypedSnapshot<'_>>(), 200);
        assert_eq!(mem::size_of::<TypedSemanticDiff<'_>>(), 192);
        assert_eq!(mem::size_of::<BlastRadius<'_>>(), 56);
        assert_eq!(mem::size_of::<CallPathsResult<'_>>(), 32);
        assert_eq!(mem::size_of::<ContextSlice<'_>>(), 80);
        assert_eq!(mem::size_of::<TypedBinding<'_>>(), 32);
        assert_eq!(mem::size_of::<UnresolvedHole<'_>>(), 88);
        assert_eq!(mem::size_of::<DbRefactorOutcome<'_>>(), 304);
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
        for off in tamper_offsets {
            let mut bad = LinearGuard::new(
                UnmanagedVec::try_from_slice_in(&alloc, encoded.as_slice()).expect("copy"),
                |v| v.free(&alloc),
            );
            bad[off] ^= 0x01;
            let res = VerifiedAttestation::open(bad.as_slice(), &alloc);
            assert!(res.is_err(), "tampered byte at offset {off} MUST be rejected");
        }

        // Planted-bug control: SkipAttestationVerify allows a flipped signature byte through!
        let mut bad_sig = LinearGuard::new(
            UnmanagedVec::try_from_slice_in(&alloc, encoded.as_slice()).expect("copy"),
            |v| v.free(&alloc),
        );
        bad_sig[195] ^= 0x80;
        assert!(VerifiedAttestation::open(bad_sig.as_slice(), &alloc).is_err());
        let planted_ok = VerifiedAttestation::open_planted(
            bad_sig.as_slice(),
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
        assert_eq!(diff_body.body_only_changed.as_slice(), &[leaf_key]);
        assert!(diff_body.surface_changed.is_empty());
        assert!(diff_body.invalidated_dependents.is_empty());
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
        assert!(diff_sig.surface_changed.as_slice().contains(&leaf_key));
        let mid_key = t1.find_key_by_name(Some("src/math.rs"), "mid_scale").expect("mid_scale");
        let top_key = t1.find_key_by_name(Some("src/lib.rs"), "top_entry").expect("top_entry");
        assert!(diff_sig.invalidated_dependents.as_slice().contains(&mid_key));
        assert!(diff_sig.invalidated_dependents.as_slice().contains(&top_key));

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
        assert_eq!(out_dry.semantic_diff.renamed.len(), 1);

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
        assert_eq!(out_move.semantic_diff.moved.len(), 1);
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
