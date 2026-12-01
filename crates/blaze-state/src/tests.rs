//! Unit tests and `blaze-sim` planted-bug DSTs proving all 9 `StatePlant` controls
//! (rule 43 `dst-not-review`).

use core::alloc::Allocator;
use core::fmt;

use blaze_cbor::Limits as CborLimits;
use blaze_data::pointer::PathLimits;
use blaze_data::{Int, Map, Value, merge_unknown_into};
use blaze_ids::ContentId;
use blaze_machine::{CompiledMachine, DriveOpts, Handler, Perform, drive};
use blaze_own::testing::heap;
use blaze_own::{Box as OwnBox, FixedString, FixedVec, String as OwnString, Vec as OwnVec};
use blaze_sim::{Broken, Config, Tape};

use crate::{
    AutoOp, BreakingDelta, CommittedGen, EnumDesc, EnumVariantDesc, FieldDesc, FieldId,
    MigrationPlan, PrimTy, ReloadEffect, ReloadEvent, ReloadHost, ReloadLimits, ReloadPhase,
    SchemaDesc, StateBytes, StateError, StatePlant, StateQuery, StateRoot, StateSchema, TypeDesc,
    ValueDiffKind, VfsTxEffect, VfsTxEvent, VfsTxGate, VfsTxPhase, WideningCast,
    build_migration_prompt_tab, diff_schemas, diff_schemas_planted, diff_state_values,
    diff_state_values_tab, migrate_auto, migrate_auto_planted, verify_synthesized_migration,
    verify_synthesized_migration_planted,
};

// ------------------------------------------------------------------------------------------------
// Sample State Roots Declared via `state_schema!` (Zero Proc Macros, Zero Unsafe)
// ------------------------------------------------------------------------------------------------

#[derive(Clone, PartialEq, Debug)]
struct AppStateV1 {
    tick: u64,
    score: u32,
    hp: u16,
    legacy_tag: u32,
    name: FixedString<64>,
    ratio: f32,
    big: u128,
    note: Option<u32>,
    items: FixedVec<u32, 8>,
    raw: StateBytes<16>,
}

crate::state_schema! {
    for AppStateV1, version = 1 {
        tick: u64,
        score: u32 { default = 0u32 },
        hp: u16 { id = 10, default = 100u16 },
        legacy_tag: u32,
        name: FixedString<64>,
        ratio: f32,
        big: u128,
        note: Option<u32>,
        items: FixedVec<u32, 8>,
        raw: StateBytes<16>,
    }
    invariants = |s: &Self| {
        if s.score > 1_000_000 {
            return Err(StateError::invariant("score exceeds 1_000_000"));
        }
        Ok(())
    }
}

#[derive(Clone, PartialEq, Debug)]
struct AppStateV2 {
    // Reordered relative to V1; `hp` renamed to `health` and widened `u16 -> u64`;
    // `ratio` widened `f32 -> f64`; `score` wrapped `u32 -> Option<u64>`;
    // `bonus` added with default; `opt_flag` added as Option; `legacy_tag` dropped.
    name: FixedString<64>,
    tick: u64,
    health: u64,
    score: Option<u64>,
    ratio: f64,
    big: u128,
    note: Option<u32>,
    items: FixedVec<u32, 8>,
    raw: StateBytes<16>,
    bonus: u32,
    opt_flag: Option<bool>,
}

crate::state_schema! {
    for AppStateV2, version = 2 {
        name: FixedString<64>,
        tick: u64,
        health: u64 { id = 10, renamed_from = "hp", default = 100u64 },
        score: Option<u64>,
        ratio: f64,
        big: u128,
        note: Option<u32>,
        items: FixedVec<u32, 8>,
        raw: StateBytes<16>,
        bonus: u32 = 77u32,
        opt_flag: Option<bool>,
    }
    invariants = |s: &Self| {
        if s.health == 0 {
            return Err(StateError::invariant("health must be positive"));
        }
        Ok(())
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
struct SimpleV1 {
    counter: u32,
    legacy: u32,
}

crate::state_schema! {
    for SimpleV1, version = 1 {
        counter: u32,
        legacy: u32,
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
struct SimpleV2 {
    counter: u64,
    doubled: u64,
}

crate::state_schema! {
    for SimpleV2, version = 2 {
        counter: u64,
        doubled: u64,
    }
    invariants = |s: &Self| {
        if s.doubled != s.counter.saturating_mul(2) {
            return Err(StateError::invariant("doubled must equal 2 * counter"));
        }
        Ok(())
    }
}

fn fixed_str<const N: usize>(s: &str) -> FixedString<N> {
    let mut out = FixedString::new();
    out.try_push_str(s).expect("string fits");
    out
}

fn sample_v1() -> AppStateV1 {
    let mut items = FixedVec::new();
    items.push(10).expect("fits");
    items.push(20).expect("fits");
    items.push(30).expect("fits");
    AppStateV1 {
        tick: 42,
        score: 500,
        hp: 85,
        legacy_tag: 9001,
        name: fixed_str("blaze-node"),
        ratio: 0.5_f32,
        big: u128::from(u64::MAX) + 99,
        note: Some(7),
        items,
        raw: StateBytes::try_from_slice(&[0xde, 0xad, 0xbe, 0xef]).expect("4 bytes fit"),
    }
}

fn mk_committed(generation: u64, salt: u8) -> CommittedGen {
    let mut cb3 = [0u8; 32];
    cb3[0] = salt.wrapping_add(1);
    cb3[1] = u8::try_from(generation & 0xff).unwrap_or(1);
    let mut oid = [0u8; 20];
    oid[0] = salt.wrapping_add(17);
    oid[1] = u8::try_from(generation & 0xff).unwrap_or(1);
    let mut wt = [0u8; 32];
    wt[0] = salt.wrapping_add(33);
    wt[1] = u8::try_from(generation & 0xff).unwrap_or(1);
    CommittedGen {
        generation,
        commit_b3: ContentId(cb3),
        commit_oid: oid,
        work_tree_b3: ContentId(wt),
    }
}

fn field<A: Allocator + Copy>(
    name: &str,
    ty: TypeDesc<A>,
    default: Option<Value<A>>,
    renamed_from: Option<&str>,
    alloc: A,
) -> FieldDesc<A> {
    FieldDesc {
        id: FieldId::from_name(name),
        name: OwnString::from_str_in(name, alloc),
        ty,
        default,
        renamed_from: renamed_from.map(|r| OwnString::from_str_in(r, alloc)),
    }
}

fn mk_schema<A: Allocator + Copy>(
    name: &str,
    version: u32,
    fields: OwnVec<FieldDesc<A>, A>,
    alloc: A,
) -> SchemaDesc<A> {
    SchemaDesc::new(OwnString::from_str_in(name, alloc), version, fields, alloc)
        .expect("schema creation succeeds")
}

// ------------------------------------------------------------------------------------------------
// M1 Unit Tests: StateSchema, StateRoot, Queries, CBOR Snapshot/Restore, Diff & Auto-Migration
// ------------------------------------------------------------------------------------------------

#[test]
fn state_schema_macro_hash_matches_runtime_and_root_queries_roundtrip() {
    let h = heap();
    let alloc = h.alloc();

    let desc = AppStateV1::schema_desc(alloc).expect("schema_desc");
    assert_eq!(desc.hash, AppStateV1::SCHEMA_HASH);
    assert_eq!(desc.recompute_hash(alloc).expect("recompute"), AppStateV1::SCHEMA_HASH);

    let cg = mk_committed(1, 1);
    let root = StateRoot::with_committed(sample_v1(), cg, alloc);

    // RFC 6901 pointer query.
    let hp_val = root.query(StateQuery::Pointer("/hp")).expect("pointer /hp");
    assert_eq!(hp_val, Value::<blaze_own::Alloc<'_>>::Int(Int::from_u64(85)));
    let item1 = root.query(StateQuery::Pointer("/items/1")).expect("pointer /items/1");
    assert_eq!(item1, Value::<blaze_own::Alloc<'_>>::Int(Int::from_u64(20)));
    assert!(matches!(
        root.query(StateQuery::Pointer("/does_not_exist")),
        Err(StateError::NotFound { .. })
    ));

    // Bounded JSONPath query.
    let all_items = root
        .query(StateQuery::JsonPath { expr: "$.items[*]", limits: PathLimits::SHIPPED })
        .expect("jsonpath");
    assert_eq!(all_items.as_list().map(|l| l.len()), Some(3));

    // Compact `blaze-tab` query rendering.
    let tab = root.query_tab(StateQuery::Root).expect("query_tab");
    assert!(tab.as_str().contains("blaze-node"));
    assert!(tab.as_str().contains("hp:85"));

    // Canonical CBOR snapshot + verified restore.
    let snap = root.snapshot_cbor(CborLimits::SHIPPED).expect("snapshot");
    assert_eq!(snap.schema_hash, AppStateV1::SCHEMA_HASH);
    assert_eq!(snap.committed, Some(cg));

    let restored = StateRoot::<AppStateV1, _>::restore_cbor_verified(
        snap.cbor.as_slice(),
        snap.digest,
        CborLimits::SHIPPED,
        alloc,
    )
    .expect("verified restore");
    assert_eq!(restored.get(), root.get());
    assert_eq!(restored.committed(), Some(cg));

    // Tampered digest is strictly refused.
    assert!(matches!(
        StateRoot::<AppStateV1, _>::restore_cbor_verified(
            snap.cbor.as_slice(),
            ContentId([0xff; 32]),
            CborLimits::SHIPPED,
            alloc,
        ),
        Err(StateError::DigestMismatch { .. })
    ));

    // Wrong target schema is strictly refused.
    assert!(matches!(
        StateRoot::<AppStateV2, _>::restore_cbor(snap.cbor.as_slice(), CborLimits::SHIPPED, alloc),
        Err(StateError::SchemaMismatch { .. })
    ));

    // Invariant violation refused on snapshot.
    let mut bad = sample_v1();
    bad.score = 2_000_000;
    let bad_root = StateRoot::new(bad, 1, alloc);
    assert!(matches!(
        bad_root.snapshot_cbor(CborLimits::SHIPPED),
        Err(StateError::InvariantViolation { .. })
    ));

    // State value diff & `blaze-tab` rendering.
    let mut v1_b = sample_v1();
    v1_b.score = 999;
    let val_a = root.query(StateQuery::Root).expect("root a");
    let val_b = StateRoot::new(v1_b, 2, alloc).query(StateQuery::Root).expect("root b");
    let entries = diff_state_values(&val_a, &val_b, 64, alloc).expect("diff");
    assert_eq!(entries.len(), 1);
    assert_eq!(entries[0].path.as_str(), "/score");
    assert_eq!(entries[0].kind, ValueDiffKind::Changed);
    let diff_tab = diff_state_values_tab(entries.as_slice(), alloc).expect("diff tab");
    assert!(diff_tab.as_str().contains("/score"));
}

#[test]
fn diff_schemas_auto_and_breaking_classification_is_exact() {
    let h = heap();
    let alloc = h.alloc();

    let s1 = AppStateV1::schema_desc(alloc).expect("v1");
    let s2 = AppStateV2::schema_desc(alloc).expect("v2");

    // 1. Trivial identical schema.
    assert!(matches!(
        diff_schemas(&s1, &s1, alloc).expect("trivial"),
        MigrationPlan::Trivial { schema_hash } if schema_hash == s1.hash
    ));

    // 2. Full auto-migratable transition (reorder + rename + widen + wrap Option + defaults + drop).
    let plan = diff_schemas(&s1, &s2, alloc).expect("v1->v2");
    let auto = match plan {
        MigrationPlan::AutoMigratable(p) => p,
        other => panic!("expected AutoMigratable, got {other:?}"),
    };
    assert!(auto.ops.iter().any(|op| matches!(
        op,
        AutoOp::RenameField { from, to, widen: Some(WideningCast::IntWiden { from: PrimTy::U16, to: PrimTy::U64 }), .. }
            if from.as_str() == "hp" && to.as_str() == "health"
    )));
    assert!(auto.ops.iter().any(|op| matches!(
        op,
        AutoOp::DropField { name, preserve_in_unknown: true, .. } if name.as_str() == "legacy_tag"
    )));

    // 3. Execute `migrate_auto` on real CBOR snapshot and strictly decode as V2!
    let root_v1 = StateRoot::with_committed(sample_v1(), mk_committed(1, 2), alloc);
    let snap_v1 = root_v1.snapshot_cbor(CborLimits::SHIPPED).expect("snap v1");
    let migrated = migrate_auto(snap_v1.cbor.as_slice(), &auto, CborLimits::SHIPPED, alloc)
        .expect("migrate_auto");
    assert_eq!(migrated.preserved_unknown_count, 1);
    assert_eq!(
        migrated.snapshot.preserved_unknown.get("legacy_tag"),
        Some(&Value::Int(Int::from_u64(9001)))
    );

    let root_v2 = StateRoot::<AppStateV2, _>::restore_cbor(
        migrated.snapshot.cbor.as_slice(),
        CborLimits::SHIPPED,
        alloc,
    )
    .expect("restore V2");
    assert_eq!(root_v2.get().health, 85);
    assert_eq!(root_v2.get().score, Some(500));
    assert_eq!(root_v2.get().bonus, 77);
    assert_eq!(root_v2.get().opt_flag, None);
    assert_eq!(root_v2.get().ratio, 0.5_f64);

    // Unknown-field downgrade round-trip preserves dropped `legacy_tag` cleanly.
    let mut re_emitted = root_v2.query(StateQuery::Root).expect("v2 val").into_map().expect("map");
    merge_unknown_into(&mut re_emitted, root_v2.preserved_unknown(), alloc);
    assert_eq!(re_emitted.get("legacy_tag"), Some(&Value::Int(Int::from_u64(9001))));

    // 4. Lossless `uN -> iM` for M > N allowed; `u32 -> i32` and `i32 -> u32` refused!
    let mut f_u16 = OwnVec::new_in(alloc);
    f_u16.push(field("x", TypeDesc::Prim(PrimTy::U16), None, None, alloc));
    let s_u16 = mk_schema("Num", 1, f_u16, alloc);

    let mut f_i32 = OwnVec::new_in(alloc);
    f_i32.push(field("x", TypeDesc::Prim(PrimTy::I32), None, None, alloc));
    let s_i32 = mk_schema("Num", 2, f_i32, alloc);
    assert!(matches!(
        diff_schemas(&s_u16, &s_i32, alloc).expect("u16->i32"),
        MigrationPlan::AutoMigratable(_)
    ));

    let mut f_u32 = OwnVec::new_in(alloc);
    f_u32.push(field("x", TypeDesc::Prim(PrimTy::U32), None, None, alloc));
    let s_u32 = mk_schema("Num", 1, f_u32, alloc);
    assert!(matches!(
        diff_schemas(&s_u32, &s_i32, alloc).expect("u32->i32"),
        MigrationPlan::NeedsSynthesizedMigration { report, .. }
            if report.breaking.iter().any(|b| matches!(b, BreakingDelta::NarrowingConversion { .. }))
    ));

    // 5. Missing default on added required field refused.
    let mut f_add = OwnVec::new_in(alloc);
    f_add.push(field("x", TypeDesc::Prim(PrimTy::U32), None, None, alloc));
    f_add.push(field("req_new", TypeDesc::Prim(PrimTy::Bool), None, None, alloc));
    let s_add = mk_schema("Num", 2, f_add, alloc);
    assert!(matches!(
        diff_schemas(&s_u32, &s_add, alloc).expect("missing default"),
        MigrationPlan::NeedsSynthesizedMigration { report, .. }
            if report.breaking.iter().any(|b| matches!(b, BreakingDelta::AddedRequiredFieldNoDefault { .. }))
    ));

    // 6. Ambiguous rename/split refused.
    let mut f_split = OwnVec::new_in(alloc);
    f_split.push(field("x_lo", TypeDesc::Prim(PrimTy::U16), None, None, alloc));
    f_split.push(field("x_hi", TypeDesc::Prim(PrimTy::U16), None, None, alloc));
    let s_split = mk_schema("Num", 2, f_split, alloc);
    assert!(matches!(
        diff_schemas(&s_u32, &s_split, alloc).expect("split"),
        MigrationPlan::NeedsSynthesizedMigration { report, .. }
            if report.breaking.iter().any(|b| matches!(b, BreakingDelta::AmbiguousRenameOrSplit { .. }))
    ));

    // 7. Additive enum variant allowed; removed enum variant refused!
    let mk_enum_schema = |variants: &[&str], ver: u32| {
        let mut vs = OwnVec::new_in(alloc);
        for (i, &vn) in variants.iter().enumerate() {
            vs.push(EnumVariantDesc {
                name: OwnString::from_str_in(vn, alloc),
                discriminant: i64::try_from(i).unwrap_or(0),
                fields: OwnVec::new_in(alloc),
            });
        }
        let mut fs = OwnVec::new_in(alloc);
        fs.push(field(
            "mode",
            TypeDesc::Enum(EnumDesc { name: OwnString::from_str_in("Mode", alloc), variants: vs }),
            None,
            None,
            alloc,
        ));
        mk_schema("WithEnum", ver, fs, alloc)
    };

    let e_v1 = mk_enum_schema(&["Idle", "Active"], 1);
    let e_v2_add = mk_enum_schema(&["Idle", "Active", "Paused"], 2);
    let e_v2_rem = mk_enum_schema(&["Idle"], 2);

    assert!(matches!(
        diff_schemas(&e_v1, &e_v2_add, alloc).expect("add variant"),
        MigrationPlan::AutoMigratable(_)
    ));
    assert!(matches!(
        diff_schemas(&e_v1, &e_v2_rem, alloc).expect("remove variant"),
        MigrationPlan::NeedsSynthesizedMigration { report, .. }
            if report.breaking.iter().any(|b| matches!(b, BreakingDelta::RemovedEnumVariant { .. }))
    ));

    // 8. `Option<T> -> T` incompatible type refused.
    let mut f_opt = OwnVec::new_in(alloc);
    f_opt.push(field(
        "x",
        TypeDesc::Option(OwnBox::new_in(TypeDesc::Prim(PrimTy::U32), alloc)),
        None,
        None,
        alloc,
    ));
    let s_opt = mk_schema("Num", 1, f_opt, alloc);
    assert!(matches!(
        diff_schemas(&s_opt, &s_u32, alloc).expect("opt->t"),
        MigrationPlan::NeedsSynthesizedMigration { report, .. }
            if report.breaking.iter().any(|b| matches!(b, BreakingDelta::IncompatibleTypeChange { .. }))
    ));
}

#[test]
fn prompt_tab_and_synthesized_migration_verification() {
    let h = heap();
    let alloc = h.alloc();

    let s1 = SimpleV1::schema_desc(alloc).expect("s1");
    let s2 = SimpleV2::schema_desc(alloc).expect("s2");

    let plan = diff_schemas(&s1, &s2, alloc).expect("diff");
    let prompt_spec = match plan {
        MigrationPlan::NeedsSynthesizedMigration { prompt_spec, .. } => prompt_spec,
        other => panic!("expected NeedsSynthesizedMigration, got {other:?}"),
    };

    let root_v1 = StateRoot::new(SimpleV1 { counter: 21, legacy: 9 }, 1, alloc);
    let sample = root_v1.query(StateQuery::Root).expect("sample");
    let prompt_tab =
        build_migration_prompt_tab(&prompt_spec, &sample, 4, alloc).expect("prompt tab");
    assert!(prompt_tab.as_str().contains("SimpleV1"));
    assert!(prompt_tab.as_str().contains("SimpleV2"));
    assert!(prompt_tab.as_str().contains("breaking_deltas"));

    let snap_v1 = root_v1.snapshot_cbor(CborLimits::SHIPPED).expect("snap v1");

    // 1. Valid deterministic synthesized migration passes all checks.
    let verified = verify_synthesized_migration::<SimpleV2, _>(
        snap_v1.cbor.as_slice(),
        |v1_bytes, a| {
            let r1 = StateRoot::<SimpleV1, _>::restore_cbor(v1_bytes, CborLimits::SHIPPED, a)?;
            let c = u64::from(r1.get().counter);
            let r2 = StateRoot::new(SimpleV2 { counter: c, doubled: c * 2 }, r1.generation(), a);
            Ok(r2.snapshot_cbor(CborLimits::SHIPPED)?.cbor)
        },
        CborLimits::SHIPPED,
        alloc,
    )
    .expect("valid synthesized migration");
    assert_eq!(verified.state, SimpleV2 { counter: 21, doubled: 42 });

    // 2. Migration violating V2::check_invariants() is strictly rejected.
    let inv_err = verify_synthesized_migration::<SimpleV2, _>(
        snap_v1.cbor.as_slice(),
        |v1_bytes, a| {
            let r1 = StateRoot::<SimpleV1, _>::restore_cbor(v1_bytes, CborLimits::SHIPPED, a)?;
            // Encode manually without invariant check to simulate raw synthesized bytes.
            let mut m = Map::new_in(a);
            let _ = m.insert(OwnString::from_str_in("counter", a), Value::Int(Int::from_u64(21)));
            let _ = m.insert(OwnString::from_str_in("doubled", a), Value::Int(Int::from_u64(999)));
            let snap = crate::root::encode_snapshot_envelope(
                SimpleV2::SCHEMA_HASH,
                r1.generation(),
                None,
                Value::Map(m),
                &Map::new_in(a),
                CborLimits::SHIPPED.most_bytes,
                a,
            )?;
            Ok(snap.cbor)
        },
        CborLimits::SHIPPED,
        alloc,
    );
    assert!(matches!(inv_err, Err(StateError::InvariantViolation { .. })));

    // 3. Non-deterministic synthesized migration is strictly rejected.
    let mut call_count = 0u64;
    let nondet_err = verify_synthesized_migration::<SimpleV2, _>(
        snap_v1.cbor.as_slice(),
        |v1_bytes, a| {
            call_count += 1;
            let r1 = StateRoot::<SimpleV1, _>::restore_cbor(v1_bytes, CborLimits::SHIPPED, a)?;
            let c = u64::from(r1.get().counter) + call_count;
            let r2 = StateRoot::new(SimpleV2 { counter: c, doubled: c * 2 }, r1.generation(), a);
            Ok(r2.snapshot_cbor(CborLimits::SHIPPED)?.cbor)
        },
        CborLimits::SHIPPED,
        alloc,
    );
    assert!(matches!(nondet_err, Err(StateError::NonDeterministicMigration { .. })));
}

// ------------------------------------------------------------------------------------------------
// M2 Unit Tests: VfsTxGate DoWorkflow + ReloadHost Timeout/Queue Bounds
// ------------------------------------------------------------------------------------------------

struct MockTxDriver<'a> {
    alloc: blaze_own::Alloc<'a>,
    next_schema: SchemaDesc<blaze_own::Alloc<'a>>,
    next_gen: CommittedGen,
    committed_count: usize,
    aborted_count: usize,
}

impl<'a> Handler<VfsTxEffect<blaze_own::Alloc<'a>>> for MockTxDriver<'a> {
    type Error = StateError;

    fn perform<Out>(
        &mut self,
        request: VfsTxEffect<blaze_own::Alloc<'a>>,
        deliver: impl FnOnce(Perform<VfsTxEvent<blaze_own::Alloc<'a>>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let ev = match request {
            VfsTxEffect::RunBlazeCheck { .. } => VfsTxEvent::BlazeCheckDone { result: Ok(()) },
            VfsTxEffect::ExtractStateSchema { .. } => {
                VfsTxEvent::SchemaExtracted { result: Ok(self.next_schema.clone()) }
            }
            VfsTxEffect::DryRunAutoMigration { plan } => {
                VfsTxEvent::AutoDryRunDone { result: Ok(plan.plan_digest) }
            }
            VfsTxEffect::RequestLlmMigration { .. } => VfsTxEvent::SynthesizedSourceReady {
                source_rust: OwnString::from_str_in("fn migrate(v: V1) -> V2 { .. }", self.alloc),
            },
            VfsTxEffect::CompileAndVerifyMigration { v2, .. } => {
                VfsTxEvent::SynthesizedVerifyDone { result: Ok(v2.0) }
            }
            VfsTxEffect::AtomicCommitAndFlipVfs { lease, .. } => {
                let _ = lease.commit();
                self.committed_count += 1;
                VfsTxEvent::CommitAndFlipDone { result: Ok(self.next_gen) }
            }
            VfsTxEffect::AbortTx { lease, reason, .. } => {
                let _ = lease.abort();
                self.aborted_count += 1;
                VfsTxEvent::Cancel { reason }
            }
        };
        Ok(deliver(Perform::Answered(ev)))
    }
}

#[test]
fn vfs_tx_gate_drives_cleanly_through_blaze_machine_do_workflow() {
    let h = heap();
    let alloc = h.alloc();

    let base = mk_committed(1, 5);
    let next = mk_committed(2, 6);
    let v1_schema = AppStateV1::schema_desc(alloc).expect("v1");
    let v2_schema = AppStateV2::schema_desc(alloc).expect("v2");
    let sample = StateRoot::new(sample_v1(), 1, alloc).query(StateQuery::Root).expect("sample");

    let gate = VfsTxGate::new(100, Some(base), v1_schema, sample, next.work_tree_b3, 4, alloc);
    let mut driver = MockTxDriver {
        alloc,
        next_schema: v2_schema,
        next_gen: next,
        committed_count: 0,
        aborted_count: 0,
    };

    let res = drive(
        &mut driver,
        &mut (),
        CompiledMachine::new(gate),
        DriveOpts { max_steps: 32 },
    )
    .expect("drive succeeds");
    assert_eq!(res, Ok(next));
    assert_eq!(driver.committed_count, 1);
    assert_eq!(driver.aborted_count, 0);
}

#[test]
fn reload_host_enforces_queue_cap_and_quiesce_timeout_rollback() {
    let h = heap();
    let alloc = h.alloc();

    let g1 = mk_committed(1, 10);
    let g2 = mk_committed(2, 11);
    let s1 = SimpleV1::schema_desc(alloc).expect("s1");
    let limits = ReloadLimits {
        max_queued_events: 2,
        quiesce_timeout_ns: 100,
        ..ReloadLimits::SHIPPED
    };
    let mut host = ReloadHost::<u32, _>::new(g1, s1.hash, limits, alloc);

    // Start one in-flight turn on gen 1.
    let effs = host.step(ReloadEvent::AppEvent(10)).expect("app 10");
    assert_eq!(effs.len(), 1);
    let permit_10 = match effs.into_iter().next() {
        Some(ReloadEffect::RunTurn { permit, event: 10 }) => permit,
        other => panic!("expected RunTurn(10), got {other:?}"),
    };
    assert_eq!(host.in_flight(), 1);

    // Trigger reload + JIT staged -> enters Quiescing.
    let _ = host
        .step(ReloadEvent::VfsFlipped {
            target: g2,
            new_schema: s1.clone(),
            plan: MigrationPlan::Trivial { schema_hash: s1.hash },
            synthesized_code: None,
        })
        .expect("vfs flip");
    let _ = host.step(ReloadEvent::JitStaged { txn_id: 77 }).expect("jit staged");
    assert!(matches!(host.phase(), ReloadPhase::Quiescing { in_flight: 1, .. }));

    // Buffer 2 events (at cap), 3rd event refused with EventQueueFull.
    assert!(host.step(ReloadEvent::AppEvent(20)).expect("q 20").is_empty());
    assert!(host.step(ReloadEvent::AppEvent(30)).expect("q 30").is_empty());
    assert_eq!(
        host.step(ReloadEvent::AppEvent(40)).expect_err("queue full"),
        StateError::EventQueueFull { limit: 2 }
    );

    // Monotonic clock tick reaches timeout -> Rollback with StagedJitToken + drains 20 & 30 on V1.
    let rolled = host.step(ReloadEvent::Tick { now_ns: 100 }).expect("timeout tick");
    assert_eq!(rolled.len(), 3);
    let mut rolled_it = rolled.into_iter();
    match rolled_it.next() {
        Some(ReloadEffect::Rollback {
            token: Some(tok),
            kept,
            reason: StateError::QuiesceTimeout { in_flight: 1, .. },
        }) => {
            assert_eq!(tok.abort(), 77);
            assert_eq!(kept, g1);
        }
        other => panic!("expected Rollback(QuiesceTimeout), got {other:?}"),
    }
    let p20 = match rolled_it.next() {
        Some(ReloadEffect::RunTurn { permit, event: 20 }) => {
            assert_eq!(permit.generation(), 1);
            permit
        }
        other => panic!("expected RunTurn(20) on gen 1, got {other:?}"),
    };
    let p30 = match rolled_it.next() {
        Some(ReloadEffect::RunTurn { permit, event: 30 }) => {
            assert_eq!(permit.generation(), 1);
            permit
        }
        other => panic!("expected RunTurn(30) on gen 1, got {other:?}"),
    };

    // Drain all 3 permits cleanly.
    let _ = host.step(ReloadEvent::TurnFinished { permit: permit_10 }).expect("finish 10");
    let _ = host.step(ReloadEvent::TurnFinished { permit: p20 }).expect("finish 20");
    let _ = host.step(ReloadEvent::TurnFinished { permit: p30 }).expect("finish 30");
    assert_eq!(host.in_flight(), 0);
    assert_eq!(host.current(), g1);
}

// ------------------------------------------------------------------------------------------------
// Rule 43 Planted-Bug DST Controls (All 9 `StatePlant` Variants)
// ------------------------------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum StateBroken {
    VfsSuperblockNeverAdvancesUnverified,
    NoMigrationWithInFlightTurn,
    ZeroLostEventsAcrossReload,
    AtomicRollbackPreservesV1StateAndCode,
    NoLossyAutoMigration,
    UnknownFieldsSurviveRollbackRoundTrip,
    SynthesizedMigrationMustBeDeterministic,
    MonotonicVfsGenerationsOnly,
    EveryReloadedStateMatchesRealGitCommit,
    HarnessError { context: &'static str, error: Option<StateError> },
}

impl fmt::Display for StateBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            StateBroken::VfsSuperblockNeverAdvancesUnverified => {
                f.write_str("VfsTxGate emitted AtomicCommitAndFlipVfs before code check & migration verification passed")
            }
            StateBroken::NoMigrationWithInFlightTurn => {
                f.write_str("ReloadHost entered Migrating while in-flight turns were still executing")
            }
            StateBroken::ZeroLostEventsAcrossReload => {
                f.write_str("ReloadHost dropped or reordered buffered AppEvents across reload swap")
            }
            StateBroken::AtomicRollbackPreservesV1StateAndCode => {
                f.write_str("ReloadHost failed to atomically roll back to V1 state and code on migration error")
            }
            StateBroken::NoLossyAutoMigration => {
                f.write_str("diff_schemas classified a narrowing conversion as AutoMigratable")
            }
            StateBroken::UnknownFieldsSurviveRollbackRoundTrip => {
                f.write_str("migrate_auto dropped removed field instead of preserving it in preserved_unknown")
            }
            StateBroken::SynthesizedMigrationMustBeDeterministic => {
                f.write_str("verify_synthesized_migration accepted a non-deterministic migration function")
            }
            StateBroken::MonotonicVfsGenerationsOnly => {
                f.write_str("ReloadHost accepted a stale or equal VFS generation")
            }
            StateBroken::EveryReloadedStateMatchesRealGitCommit => {
                f.write_str("ReloadHost committed a swap without valid real Git commit_b3/commit_oid provenance")
            }
            StateBroken::HarnessError { context, error: Some(err) } => {
                write!(f, "harness error ({context}): {err}")
            }
            StateBroken::HarnessError { context, error: None } => {
                write!(f, "harness error ({context})")
            }
        }
    }
}

fn harness_err(context: &'static str, err: StateError) -> Broken<StateBroken> {
    Broken::Oracle(StateBroken::HarnessError { context, error: Some(err) })
}

fn harness_msg(context: &'static str) -> Broken<StateBroken> {
    Broken::Oracle(StateBroken::HarnessError { context, error: None })
}

blaze_sim::plants! {
    impl StatePlant breaks StateBroken {
        None,
        FlipVfsBeforeCheck => StateBroken::VfsSuperblockNeverAdvancesUnverified,
        SwapBeforeQuiesce => StateBroken::NoMigrationWithInFlightTurn,
        DropQueuedEventOnReload => StateBroken::ZeroLostEventsAcrossReload,
        SkipRollbackOnMigrateErr => StateBroken::AtomicRollbackPreservesV1StateAndCode,
        AllowNarrowingAsAuto => StateBroken::NoLossyAutoMigration,
        SkipUnknownPreserve => StateBroken::UnknownFieldsSurviveRollbackRoundTrip,
        SkipCborDeterminismCheck => StateBroken::SynthesizedMigrationMustBeDeterministic,
        IgnoreStaleVfsGeneration => StateBroken::MonotonicVfsGenerationsOnly,
        SkipCommitProvenance => StateBroken::EveryReloadedStateMatchesRealGitCommit,
    }
}

fn run_state_dst(tape: &Tape, plant: StatePlant) -> Result<(), Broken<StateBroken>> {
    let h = heap();
    let alloc = h.alloc();

    // Draw all randomized test parameters upfront so every draw varies across cases.
    let narrow_pair = tape.int_in(0usize..=4, "narrow_pair");
    let legacy_val = tape.int_in(1u32..=50_000, "legacy_val");
    let synth_counter = tape.int_in(1u32..=1_000, "synth_counter");
    let tx_code_ok = tape.bool("tx_code_ok");
    let in_flight_count = tape.int_in(1usize..=4, "in_flight_count");
    let queued_count = tape.int_in(1usize..=5, "queued_count");
    let migrate_succeeds = tape.bool("migrate_succeeds");
    let stale_offset = tape.int_in(0u64..=1, "stale_offset");
    let gen_step = tape.int_in(1u64..=3, "gen_step");

    // ------------------------------------------------------------------------
    // 1. Invariant: `NoLossyAutoMigration` (plant: `AllowNarrowingAsAuto`)
    // ------------------------------------------------------------------------
    let (old_prim, new_prim) = match narrow_pair {
        0 => (PrimTy::U64, PrimTy::U32),
        1 => (PrimTy::I64, PrimTy::I32),
        2 => (PrimTy::U32, PrimTy::I32),
        3 => (PrimTy::I32, PrimTy::U32),
        _ => (PrimTy::F64, PrimTy::F32),
    };
    let mut nf1 = OwnVec::new_in(alloc);
    nf1.push(field("val", TypeDesc::Prim(old_prim), None, None, alloc));
    let ns1 = mk_schema("NarrowTest", 1, nf1, alloc);

    let mut nf2 = OwnVec::new_in(alloc);
    nf2.push(field("val", TypeDesc::Prim(new_prim), None, None, alloc));
    let ns2 = mk_schema("NarrowTest", 2, nf2, alloc);

    let narrow_plan = diff_schemas_planted(&ns1, &ns2, alloc, plant)
        .map_err(|e| harness_err("diff_schemas failed", e))?;
    match narrow_plan {
        MigrationPlan::NeedsSynthesizedMigration { report, .. }
            if report.breaking.iter().any(|b| matches!(
                b,
                BreakingDelta::NarrowingConversion { old_prim: o, new_prim: n, .. }
                    if *o == old_prim && *n == new_prim
            )) => {}
        _ => return Err(Broken::Oracle(StateBroken::NoLossyAutoMigration)),
    }

    // ------------------------------------------------------------------------
    // 2. Invariant: `UnknownFieldsSurviveRollbackRoundTrip` (plant: `SkipUnknownPreserve`)
    // ------------------------------------------------------------------------
    let s1 = AppStateV1::schema_desc(alloc).map_err(|e| harness_err("v1 schema", e))?;
    let s2 = AppStateV2::schema_desc(alloc).map_err(|e| harness_err("v2 schema", e))?;
    let auto_plan = match diff_schemas(&s1, &s2, alloc)
        .map_err(|e| harness_err("diff v1->v2", e))?
    {
        MigrationPlan::AutoMigratable(p) => p,
        _ => return Err(harness_msg("expected AutoMigratable for AppStateV1->V2")),
    };

    let mut v1_state = sample_v1();
    v1_state.legacy_tag = legacy_val;
    let v1_snap = StateRoot::new(v1_state, 1, alloc)
        .snapshot_cbor(CborLimits::SHIPPED)
        .map_err(|e| harness_err("v1 snap", e))?;

    let mig = migrate_auto_planted(v1_snap.cbor.as_slice(), &auto_plan, CborLimits::SHIPPED, alloc, plant)
        .map_err(|e| harness_err("migrate_auto", e))?;
    if mig.snapshot.preserved_unknown.get("legacy_tag")
        != Some(&Value::Int(Int::from_u64(u64::from(legacy_val))))
    {
        return Err(Broken::Oracle(StateBroken::UnknownFieldsSurviveRollbackRoundTrip));
    }

    // ------------------------------------------------------------------------
    // 3. Invariant: `SynthesizedMigrationMustBeDeterministic` (plant: `SkipCborDeterminismCheck`)
    // ------------------------------------------------------------------------
    let simple_v1_snap = StateRoot::new(
        SimpleV1 { counter: synth_counter, legacy: 1 },
        1,
        alloc,
    )
    .snapshot_cbor(CborLimits::SHIPPED)
    .map_err(|e| harness_err("simple snap", e))?;

    let mut nondet_nonce = 0u64;
    let nondet_res = verify_synthesized_migration_planted::<SimpleV2, _>(
        simple_v1_snap.cbor.as_slice(),
        |bytes, a| {
            nondet_nonce += 1;
            let r1 = StateRoot::<SimpleV1, _>::restore_cbor(bytes, CborLimits::SHIPPED, a)?;
            let c = u64::from(r1.get().counter) + nondet_nonce;
            let r2 = StateRoot::new(SimpleV2 { counter: c, doubled: c * 2 }, r1.generation(), a);
            Ok(r2.snapshot_cbor(CborLimits::SHIPPED)?.cbor)
        },
        CborLimits::SHIPPED,
        alloc,
        plant,
    );
    if !matches!(nondet_res, Err(StateError::NonDeterministicMigration { .. })) {
        return Err(Broken::Oracle(StateBroken::SynthesizedMigrationMustBeDeterministic));
    }

    // ------------------------------------------------------------------------
    // 4. Invariant: `VfsSuperblockNeverAdvancesUnverified` (plant: `FlipVfsBeforeCheck`)
    // ------------------------------------------------------------------------
    let base_gen = mk_committed(1, 20);
    let next_gen = mk_committed(2, 21);
    let sample_val = StateRoot::new(sample_v1(), 1, alloc)
        .query(StateQuery::Root)
        .map_err(|e| harness_err("sample val", e))?;
    let mut gate = VfsTxGate::new(
        1,
        Some(base_gen),
        s1.clone(),
        sample_val,
        next_gen.work_tree_b3,
        4,
        alloc,
    );

    let mut code_check_passed = false;
    let mut migration_check_passed = false;
    let mut next_ev = Some(VfsTxEvent::BeginVerify);
    while let Some(ev) = next_ev.take() {
        let eff = gate
            .step_planted(ev, plant)
            .map_err(|e| harness_err("gate step", e))?;
        let Some(effect) = eff else { break };
        match effect {
            VfsTxEffect::RunBlazeCheck { .. } => {
                if tx_code_ok {
                    code_check_passed = true;
                    next_ev = Some(VfsTxEvent::BlazeCheckDone { result: Ok(()) });
                } else {
                    next_ev = Some(VfsTxEvent::BlazeCheckDone {
                        result: Err(StateError::code_check_failed("type error")),
                    });
                }
            }
            VfsTxEffect::ExtractStateSchema { .. } => {
                next_ev = Some(VfsTxEvent::SchemaExtracted { result: Ok(s2.clone()) });
            }
            VfsTxEffect::DryRunAutoMigration { plan } => {
                migration_check_passed = true;
                next_ev = Some(VfsTxEvent::AutoDryRunDone { result: Ok(plan.plan_digest) });
            }
            VfsTxEffect::RequestLlmMigration { .. } => {
                next_ev = Some(VfsTxEvent::SynthesizedSourceReady {
                    source_rust: OwnString::from_str_in("fn migrate() {}", alloc),
                });
            }
            VfsTxEffect::CompileAndVerifyMigration { v2, .. } => {
                migration_check_passed = true;
                next_ev = Some(VfsTxEvent::SynthesizedVerifyDone { result: Ok(v2.0) });
            }
            VfsTxEffect::AtomicCommitAndFlipVfs { lease, .. } => {
                let _ = lease.commit();
                if !code_check_passed || !migration_check_passed || !tx_code_ok {
                    return Err(Broken::Oracle(StateBroken::VfsSuperblockNeverAdvancesUnverified));
                }
                next_ev = Some(VfsTxEvent::CommitAndFlipDone { result: Ok(next_gen) });
            }
            VfsTxEffect::AbortTx { lease, .. } => {
                let _ = lease.abort();
                if gate.phase() != VfsTxPhase::RolledBack {
                    return Err(Broken::Oracle(StateBroken::VfsSuperblockNeverAdvancesUnverified));
                }
            }
        }
    }

    // ------------------------------------------------------------------------
    // 5. Invariants on `ReloadHost`:
    //    - `MonotonicVfsGenerationsOnly` (plant: `IgnoreStaleVfsGeneration`)
    //    - `NoMigrationWithInFlightTurn` (plant: `SwapBeforeQuiesce`)
    //    - `ZeroLostEventsAcrossReload` (plant: `DropQueuedEventOnReload`)
    //    - `AtomicRollbackPreservesV1StateAndCode` (plant: `SkipRollbackOnMigrateErr`)
    //    - `EveryReloadedStateMatchesRealGitCommit` (plant: `SkipCommitProvenance`)
    // ------------------------------------------------------------------------
    let init_gen = mk_committed(2, 40);
    let mut host = ReloadHost::<u32, _>::new(init_gen, s1.hash, ReloadLimits::SHIPPED, alloc);

    // 5a. Stale VFS generation must ALWAYS be refused.
    let stale_gen = mk_committed(init_gen.generation - stale_offset, 41);
    let stale_res = host.step_planted(
        ReloadEvent::VfsFlipped {
            target: stale_gen,
            new_schema: s2.clone(),
            plan: MigrationPlan::AutoMigratable(auto_plan.clone()),
            synthesized_code: None,
        },
        plant,
    );
    if !matches!(stale_res, Err(StateError::StaleGeneration { .. })) {
        return Err(Broken::Oracle(StateBroken::MonotonicVfsGenerationsOnly));
    }

    // 5b. Launch `in_flight_count` active turns on V1.
    let mut active_permits = OwnVec::new_in(alloc);
    let mut submitted_events = OwnVec::new_in(alloc);
    let mut executed_events = OwnVec::new_in(alloc);
    let mut next_ev_id = 1u32;

    for _ in 0..in_flight_count {
        let ev_id = next_ev_id;
        next_ev_id += 1;
        submitted_events.push(ev_id);
        let effs = host
            .step_planted(ReloadEvent::AppEvent(ev_id), plant)
            .map_err(|e| harness_err("app event", e))?;
        for eff in effs {
            match eff {
                ReloadEffect::RunTurn { permit, event } => {
                    executed_events.push(event);
                    active_permits.push(permit);
                }
                other => other.discard(),
            }
        }
    }

    // 5c. Observe strictly newer real Git commit generation.
    let target_gen = mk_committed(init_gen.generation + gen_step, 42);
    let stage_effs = host
        .step_planted(
            ReloadEvent::VfsFlipped {
                target: target_gen,
                new_schema: s2.clone(),
                plan: MigrationPlan::AutoMigratable(auto_plan.clone()),
                synthesized_code: None,
            },
            plant,
        )
        .map_err(|e| harness_err("vfs flip", e))?;
    if !matches!(stage_effs.first(), Some(ReloadEffect::StageJit { target, .. }) if *target == target_gen)
    {
        return Err(harness_msg("expected StageJit effect"));
    }

    // 5d. JIT staging completes while `in_flight_count >= 1` turns are still in flight.
    let staged_effs = host
        .step_planted(ReloadEvent::JitStaged { txn_id: 500 }, plant)
        .map_err(|e| harness_err("jit staged", e))?;
    let mut premature_migrate_on_stage = false;
    for eff in staged_effs {
        if matches!(eff, ReloadEffect::ExecuteMigration { .. }) && !active_permits.is_empty() {
            premature_migrate_on_stage = true;
        }
        eff.discard();
    }
    if premature_migrate_on_stage {
        return Err(Broken::Oracle(StateBroken::NoMigrationWithInFlightTurn));
    }

    // 5e. Buffer `queued_count` incoming AppEvents during Quiescing.
    for _ in 0..queued_count {
        let ev_id = next_ev_id;
        next_ev_id += 1;
        submitted_events.push(ev_id);
        let effs = host
            .step_planted(ReloadEvent::AppEvent(ev_id), plant)
            .map_err(|e| harness_err("queued app event", e))?;
        if !effs.is_empty() {
            return Err(Broken::Oracle(StateBroken::NoMigrationWithInFlightTurn));
        }
    }

    // 5f. Drain all in-flight V1 turns cleanly -> triggers `ExecuteMigration` ONLY on the last one.
    let mut saw_execute_migration = false;
    while let Some(permit) = active_permits.pop() {
        let remaining = active_permits.len();
        let effs = host
            .step_planted(ReloadEvent::TurnFinished { permit }, plant)
            .map_err(|e| harness_err("turn finished", e))?;
        let mut premature_migrate_on_drain = false;
        for eff in effs {
            if matches!(eff, ReloadEffect::ExecuteMigration { .. }) {
                if remaining > 0 {
                    premature_migrate_on_drain = true;
                }
                saw_execute_migration = true;
            }
            eff.discard();
        }
        if premature_migrate_on_drain {
            return Err(Broken::Oracle(StateBroken::NoMigrationWithInFlightTurn));
        }
    }
    if !saw_execute_migration {
        return Err(harness_msg("expected ExecuteMigration at quiescence"));
    }

    // 5g. Deliver MigrationDone (Ok or Err) and check rollback / provenance / zero-lost-events.
    let mig_result = if migrate_succeeds {
        Ok(mig.snapshot)
    } else {
        Err(StateError::invariant("simulated synthesized migration failure"))
    };

    let done_effs = host
        .step_planted(ReloadEvent::MigrationDone { result: mig_result }, plant)
        .map_err(|e| harness_err("migration done", e))?;

    let mut saw_commit = false;
    let mut saw_rollback = false;
    for eff in done_effs {
        match eff {
            ReloadEffect::CommitSwap { token, new_committed, v2_snapshot } => {
                let _ = token.commit();
                saw_commit = true;
                if !migrate_succeeds {
                    return Err(Broken::Oracle(StateBroken::AtomicRollbackPreservesV1StateAndCode));
                }
                if !new_committed.has_real_commit()
                    || new_committed != target_gen
                    || v2_snapshot.committed != Some(target_gen)
                    || host.current() != target_gen
                {
                    return Err(Broken::Oracle(StateBroken::EveryReloadedStateMatchesRealGitCommit));
                }
            }
            ReloadEffect::Rollback { token, kept, .. } => {
                if let Some(tok) = token {
                    let _ = tok.abort();
                }
                saw_rollback = true;
                if kept != init_gen || host.current() != init_gen {
                    return Err(Broken::Oracle(StateBroken::AtomicRollbackPreservesV1StateAndCode));
                }
            }
            ReloadEffect::RunTurn { permit, event } => {
                let expected_gen = if migrate_succeeds {
                    target_gen.generation
                } else {
                    init_gen.generation
                };
                if permit.generation() != expected_gen {
                    let _ = permit.finish();
                    return Err(Broken::Oracle(StateBroken::AtomicRollbackPreservesV1StateAndCode));
                }
                executed_events.push(event);
                active_permits.push(permit);
            }
            ReloadEffect::StageJit { .. } | ReloadEffect::ExecuteMigration { .. } => {
                return Err(harness_msg("unexpected effect after MigrationDone"));
            }
        }
    }

    if migrate_succeeds && !saw_commit {
        return Err(harness_msg("expected CommitSwap on Ok migration"));
    }
    if !migrate_succeeds && (!saw_rollback || host.current() != init_gen) {
        return Err(Broken::Oracle(StateBroken::AtomicRollbackPreservesV1StateAndCode));
    }

    // Drain flushed turns cleanly.
    while let Some(permit) = active_permits.pop() {
        let _ = host
            .step_planted(ReloadEvent::TurnFinished { permit }, plant)
            .map_err(|e| harness_err("drain flushed turn", e))?;
    }

    // Verify zero lost events & exact FIFO ordering across reload/rollback!
    if executed_events.as_slice() != submitted_events.as_slice() {
        return Err(Broken::Oracle(StateBroken::ZeroLostEventsAcrossReload));
    }

    Ok(())
}

/// Rule 43 (`dst-not-review`): proves unplanted `blaze-state` passes every randomized scenario
/// and all 9 planted bugs deterministically trip their exact oracle invariant.
#[test]
fn dst_controls_catch_all_nine_state_plants() {
    blaze_sim::controls(Config::cases(128), run_state_dst);
}
