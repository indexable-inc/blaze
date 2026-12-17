//! Unit tests and `blaze-sim` planted-bug DSTs proving all 9 `StatePlant` controls
//! (rule 43 `dst-not-review`).

use core::alloc::Allocator;
use core::fmt;

use blaze_cbor::Limits as CborLimits;
use blaze_data::pointer::PathLimits;
use blaze_data::{Cursor, Int, Map, Value, merge_unknown_into};
use blaze_format_core::{Part, SchemaHash, schema_of};
use blaze_ids::ContentId;
use blaze_machine::{CompiledMachine, DriveOpts, Handler, Perform, drive};
use blaze_own::testing::heap;
use blaze_own::{
    Alloc, DropWith, FixedString, FixedVec, LinearGuard, String as OwnString, cap,
};
use blaze_sim::{Broken, Config, Tape};

use crate::{
    StateFieldType, StateValueCodec,
    AlignmentPolicy, AssetId, AutoOp, BlobUpdate, BreakingDelta, CodePageState, CommittedGen,
    ConverterEntry, ConverterSlice, EnumDesc, EnumVariantDesc, FieldDesc, FieldFlags, FieldId,
    FnPatch, FnSigHash, GenEpoch, HotPatchLimits, HotPatchPlant, HotPatchSession, HotReloadRefused,
    HotState, HotStateSlot, LayoutFieldDesc, LayoutFlags, MigrationPlan, NoConverters, PatchAction,
    PrimTy, RawEnumLayout, RawMigrationHooks, RawStructLayout, RawVariantSpec,
    ReflectedFieldInfo, ReflectedSchemaField, ReloadDelta, ReloadEffect, ReloadError, ReloadEvent, ReloadHost,
    ReloadLimits, ReloadPhase, SchemaDesc, SlotId, StateBytes, StateError, StateId,
    StateLayoutUpdate, StatePlant, StateQuery, StateRoot, StateSchema, TypeDesc, TypeLayoutId,
    ValueDiffKind, VfsTxEffect, VfsTxEvent, VfsTxGate, VfsTxPhase, WideningCast,
    build_migration_prompt_tab, diff_raw_layout, diff_raw_layout_planted, diff_raw_layout_strict,
    diff_schemas, diff_schemas_planted, diff_state_values, diff_state_values_tab, migrate_auto,
    migrate_auto_planted, migrate_raw_layout, migrate_raw_layout_planted,
    verify_synthesized_migration, verify_synthesized_migration_planted,
};

// State fixtures use the production reflected-field builder and strict cursor readers.
const fn named_id(name: &str) -> Part<'static> {
    let [a, b, c, d] = FieldId::const_from_name(name).0.to_le_bytes();
    Part::U64(u64::from_le_bytes([a, b, c, d, 0, 0, 0, 0]))
}

fn reflected<T: StateFieldType + StateValueCodec, A: Allocator + Copy>(
    name: &'static str,
    id: Option<FieldId>,
    default: Option<T>,
    renamed_from: Option<&'static str>,
    alloc: A,
) -> Result<ReflectedSchemaField<A>, StateError> {
    let default = match default {
        Some(value) => Some(value.encode_state_value(alloc)?),
        None => None,
    };
    Ok(ReflectedSchemaField { name, id, ty: T::type_desc(alloc)?, default, renamed_from })
}

fn encode_field<T: StateValueCodec, A: Allocator + Copy>(
    map: &mut Map<A>,
    name: &str,
    value: &T,
    alloc: A,
) -> Result<(), StateError> {
    let key = OwnString::try_from_str_in(name, alloc)?;
    let _ = map.insert(key, value.encode_state_value(alloc)?);
    Ok(())
}

pub(crate) struct Sample {
    pub(crate) ratio: f32,
}

impl StateSchema for Sample {
    const SCHEMA_HASH: SchemaHash = schema_of(&[
        Part::Str("state_struct"), Part::Str("Sample"), Part::U64(1),
        Part::Str("ratio"), named_id("ratio"), Part::Schema(<f32 as StateFieldType>::TYPE_HASH),
    ]);

    fn schema_desc<A: Allocator + Copy>(alloc: A) -> Result<SchemaDesc<A>, StateError> {
        let fields = [
            reflected::<f32, A>("ratio", None, Some(0.1), None, alloc)?,
        ];
        SchemaDesc::from_reflected_fields("Sample", 1, &fields, alloc)
    }

    fn to_state_value<A: Allocator + Copy>(&self, alloc: A) -> Result<Value<A>, StateError> {
        let mut map = Map::new_in(alloc);
        encode_field(&mut map, "ratio", &self.ratio, alloc)?;
        Ok(Value::Map(map))
    }

    fn from_state_value<A: Allocator + Copy>(cursor: &Cursor<'_, '_, A>) -> Result<Self, StateError> {
        cursor.fields(|f| -> Result<Self, StateError> {
            Ok(Self {
                ratio: StateValueCodec::decode_state_value(&f.cursor("ratio")?)?,
            })
        })
    }
}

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

impl StateSchema for AppStateV1 {
    const SCHEMA_HASH: SchemaHash = schema_of(&[
        Part::Str("state_struct"), Part::Str("AppStateV1"), Part::U64(1),
        Part::Str("tick"), named_id("tick"), Part::Schema(<u64 as StateFieldType>::TYPE_HASH),
        Part::Str("score"), named_id("score"), Part::Schema(<u32 as StateFieldType>::TYPE_HASH),
        Part::Str("hp"), Part::U64(10), Part::Schema(<u16 as StateFieldType>::TYPE_HASH),
        Part::Str("legacy_tag"), named_id("legacy_tag"), Part::Schema(<u32 as StateFieldType>::TYPE_HASH),
        Part::Str("name"), named_id("name"), Part::Schema(<FixedString<64> as StateFieldType>::TYPE_HASH),
        Part::Str("ratio"), named_id("ratio"), Part::Schema(<f32 as StateFieldType>::TYPE_HASH),
        Part::Str("big"), named_id("big"), Part::Schema(<u128 as StateFieldType>::TYPE_HASH),
        Part::Str("note"), named_id("note"), Part::Schema(<Option<u32> as StateFieldType>::TYPE_HASH),
        Part::Str("items"), named_id("items"), Part::Schema(<FixedVec<u32, 8> as StateFieldType>::TYPE_HASH),
        Part::Str("raw"), named_id("raw"), Part::Schema(<StateBytes<16> as StateFieldType>::TYPE_HASH),
    ]);

    fn schema_desc<A: Allocator + Copy>(alloc: A) -> Result<SchemaDesc<A>, StateError> {
        let fields = [
            reflected::<u64, A>("tick", None, None, None, alloc)?,
            reflected::<u32, A>("score", None, Some(0u32), None, alloc)?,
            reflected::<u16, A>("hp", Some(FieldId(10)), Some(100u16), None, alloc)?,
            reflected::<u32, A>("legacy_tag", None, None, None, alloc)?,
            reflected::<FixedString<64>, A>("name", None, None, None, alloc)?,
            reflected::<f32, A>("ratio", None, None, None, alloc)?,
            reflected::<u128, A>("big", None, None, None, alloc)?,
            reflected::<Option<u32>, A>("note", None, None, None, alloc)?,
            reflected::<FixedVec<u32, 8>, A>("items", None, None, None, alloc)?,
            reflected::<StateBytes<16>, A>("raw", None, None, None, alloc)?,
        ];
        SchemaDesc::from_reflected_fields("AppStateV1", 1, &fields, alloc)
    }

    fn to_state_value<A: Allocator + Copy>(&self, alloc: A) -> Result<Value<A>, StateError> {
        let mut map = Map::new_in(alloc);
        encode_field(&mut map, "tick", &self.tick, alloc)?;
        encode_field(&mut map, "score", &self.score, alloc)?;
        encode_field(&mut map, "hp", &self.hp, alloc)?;
        encode_field(&mut map, "legacy_tag", &self.legacy_tag, alloc)?;
        encode_field(&mut map, "name", &self.name, alloc)?;
        encode_field(&mut map, "ratio", &self.ratio, alloc)?;
        encode_field(&mut map, "big", &self.big, alloc)?;
        encode_field(&mut map, "note", &self.note, alloc)?;
        encode_field(&mut map, "items", &self.items, alloc)?;
        encode_field(&mut map, "raw", &self.raw, alloc)?;
        Ok(Value::Map(map))
    }

    fn from_state_value<A: Allocator + Copy>(cursor: &Cursor<'_, '_, A>) -> Result<Self, StateError> {
        cursor.fields(|f| -> Result<Self, StateError> {
            Ok(Self {
                tick: StateValueCodec::decode_state_value(&f.cursor("tick")?)?,
                score: StateValueCodec::decode_state_value(&f.cursor("score")?)?,
                hp: StateValueCodec::decode_state_value(&f.cursor("hp")?)?,
                legacy_tag: StateValueCodec::decode_state_value(&f.cursor("legacy_tag")?)?,
                name: StateValueCodec::decode_state_value(&f.cursor("name")?)?,
                ratio: StateValueCodec::decode_state_value(&f.cursor("ratio")?)?,
                big: StateValueCodec::decode_state_value(&f.cursor("big")?)?,
                note: StateValueCodec::decode_state_value(&f.cursor("note")?)?,
                items: StateValueCodec::decode_state_value(&f.cursor("items")?)?,
                raw: StateValueCodec::decode_state_value(&f.cursor("raw")?)?,
            })
        })
    }

    fn check_invariants(&self) -> Result<(), StateError> {
        if self.score > 1_000_000 {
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

impl StateSchema for AppStateV2 {
    const SCHEMA_HASH: SchemaHash = schema_of(&[
        Part::Str("state_struct"), Part::Str("AppStateV2"), Part::U64(2),
        Part::Str("name"), named_id("name"), Part::Schema(<FixedString<64> as StateFieldType>::TYPE_HASH),
        Part::Str("tick"), named_id("tick"), Part::Schema(<u64 as StateFieldType>::TYPE_HASH),
        Part::Str("health"), Part::U64(10), Part::Schema(<u64 as StateFieldType>::TYPE_HASH),
        Part::Str("score"), named_id("score"), Part::Schema(<Option<u64> as StateFieldType>::TYPE_HASH),
        Part::Str("ratio"), named_id("ratio"), Part::Schema(<f64 as StateFieldType>::TYPE_HASH),
        Part::Str("big"), named_id("big"), Part::Schema(<u128 as StateFieldType>::TYPE_HASH),
        Part::Str("note"), named_id("note"), Part::Schema(<Option<u32> as StateFieldType>::TYPE_HASH),
        Part::Str("items"), named_id("items"), Part::Schema(<FixedVec<u32, 8> as StateFieldType>::TYPE_HASH),
        Part::Str("raw"), named_id("raw"), Part::Schema(<StateBytes<16> as StateFieldType>::TYPE_HASH),
        Part::Str("bonus"), named_id("bonus"), Part::Schema(<u32 as StateFieldType>::TYPE_HASH),
        Part::Str("opt_flag"), named_id("opt_flag"), Part::Schema(<Option<bool> as StateFieldType>::TYPE_HASH),
    ]);

    fn schema_desc<A: Allocator + Copy>(alloc: A) -> Result<SchemaDesc<A>, StateError> {
        let fields = [
            reflected::<FixedString<64>, A>("name", None, None, None, alloc)?,
            reflected::<u64, A>("tick", None, None, None, alloc)?,
            reflected::<u64, A>("health", Some(FieldId(10)), Some(100u64), Some("hp"), alloc)?,
            reflected::<Option<u64>, A>("score", None, None, None, alloc)?,
            reflected::<f64, A>("ratio", None, None, None, alloc)?,
            reflected::<u128, A>("big", None, None, None, alloc)?,
            reflected::<Option<u32>, A>("note", None, None, None, alloc)?,
            reflected::<FixedVec<u32, 8>, A>("items", None, None, None, alloc)?,
            reflected::<StateBytes<16>, A>("raw", None, None, None, alloc)?,
            reflected::<u32, A>("bonus", None, Some(77u32), None, alloc)?,
            reflected::<Option<bool>, A>("opt_flag", None, None, None, alloc)?,
        ];
        SchemaDesc::from_reflected_fields("AppStateV2", 2, &fields, alloc)
    }

    fn to_state_value<A: Allocator + Copy>(&self, alloc: A) -> Result<Value<A>, StateError> {
        let mut map = Map::new_in(alloc);
        encode_field(&mut map, "name", &self.name, alloc)?;
        encode_field(&mut map, "tick", &self.tick, alloc)?;
        encode_field(&mut map, "health", &self.health, alloc)?;
        encode_field(&mut map, "score", &self.score, alloc)?;
        encode_field(&mut map, "ratio", &self.ratio, alloc)?;
        encode_field(&mut map, "big", &self.big, alloc)?;
        encode_field(&mut map, "note", &self.note, alloc)?;
        encode_field(&mut map, "items", &self.items, alloc)?;
        encode_field(&mut map, "raw", &self.raw, alloc)?;
        encode_field(&mut map, "bonus", &self.bonus, alloc)?;
        encode_field(&mut map, "opt_flag", &self.opt_flag, alloc)?;
        Ok(Value::Map(map))
    }

    fn from_state_value<A: Allocator + Copy>(cursor: &Cursor<'_, '_, A>) -> Result<Self, StateError> {
        cursor.fields(|f| -> Result<Self, StateError> {
            Ok(Self {
                name: StateValueCodec::decode_state_value(&f.cursor("name")?)?,
                tick: StateValueCodec::decode_state_value(&f.cursor("tick")?)?,
                health: StateValueCodec::decode_state_value(&f.cursor("health")?)?,
                score: StateValueCodec::decode_state_value(&f.cursor("score")?)?,
                ratio: StateValueCodec::decode_state_value(&f.cursor("ratio")?)?,
                big: StateValueCodec::decode_state_value(&f.cursor("big")?)?,
                note: StateValueCodec::decode_state_value(&f.cursor("note")?)?,
                items: StateValueCodec::decode_state_value(&f.cursor("items")?)?,
                raw: StateValueCodec::decode_state_value(&f.cursor("raw")?)?,
                bonus: StateValueCodec::decode_state_value(&f.cursor("bonus")?)?,
                opt_flag: StateValueCodec::decode_state_value(&f.cursor("opt_flag")?)?,
            })
        })
    }

    fn check_invariants(&self) -> Result<(), StateError> {
        if self.health == 0 {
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

impl StateSchema for SimpleV1 {
    const SCHEMA_HASH: SchemaHash = schema_of(&[
        Part::Str("state_struct"), Part::Str("SimpleV1"), Part::U64(1),
        Part::Str("counter"), named_id("counter"), Part::Schema(<u32 as StateFieldType>::TYPE_HASH),
        Part::Str("legacy"), named_id("legacy"), Part::Schema(<u32 as StateFieldType>::TYPE_HASH),
    ]);

    fn schema_desc<A: Allocator + Copy>(alloc: A) -> Result<SchemaDesc<A>, StateError> {
        let fields = [
            reflected::<u32, A>("counter", None, None, None, alloc)?,
            reflected::<u32, A>("legacy", None, None, None, alloc)?,
        ];
        SchemaDesc::from_reflected_fields("SimpleV1", 1, &fields, alloc)
    }

    fn to_state_value<A: Allocator + Copy>(&self, alloc: A) -> Result<Value<A>, StateError> {
        let mut map = Map::new_in(alloc);
        encode_field(&mut map, "counter", &self.counter, alloc)?;
        encode_field(&mut map, "legacy", &self.legacy, alloc)?;
        Ok(Value::Map(map))
    }

    fn from_state_value<A: Allocator + Copy>(cursor: &Cursor<'_, '_, A>) -> Result<Self, StateError> {
        cursor.fields(|f| -> Result<Self, StateError> {
            Ok(Self {
                counter: StateValueCodec::decode_state_value(&f.cursor("counter")?)?,
                legacy: StateValueCodec::decode_state_value(&f.cursor("legacy")?)?,
            })
        })
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
struct SimpleV2 {
    counter: u64,
    doubled: u64,
}

impl StateSchema for SimpleV2 {
    const SCHEMA_HASH: SchemaHash = schema_of(&[
        Part::Str("state_struct"), Part::Str("SimpleV2"), Part::U64(2),
        Part::Str("counter"), named_id("counter"), Part::Schema(<u64 as StateFieldType>::TYPE_HASH),
        Part::Str("doubled"), named_id("doubled"), Part::Schema(<u64 as StateFieldType>::TYPE_HASH),
    ]);

    fn schema_desc<A: Allocator + Copy>(alloc: A) -> Result<SchemaDesc<A>, StateError> {
        let fields = [
            reflected::<u64, A>("counter", None, None, None, alloc)?,
            reflected::<u64, A>("doubled", None, None, None, alloc)?,
        ];
        SchemaDesc::from_reflected_fields("SimpleV2", 2, &fields, alloc)
    }

    fn to_state_value<A: Allocator + Copy>(&self, alloc: A) -> Result<Value<A>, StateError> {
        let mut map = Map::new_in(alloc);
        encode_field(&mut map, "counter", &self.counter, alloc)?;
        encode_field(&mut map, "doubled", &self.doubled, alloc)?;
        Ok(Value::Map(map))
    }

    fn from_state_value<A: Allocator + Copy>(cursor: &Cursor<'_, '_, A>) -> Result<Self, StateError> {
        cursor.fields(|f| -> Result<Self, StateError> {
            Ok(Self {
                counter: StateValueCodec::decode_state_value(&f.cursor("counter")?)?,
                doubled: StateValueCodec::decode_state_value(&f.cursor("doubled")?)?,
            })
        })
    }

    fn check_invariants(&self) -> Result<(), StateError> {
        if self.doubled != self.counter.saturating_mul(2) {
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
    FieldDesc::new(FieldId::from_name(name), name, ty, default, renamed_from, alloc)
        .expect("field creation succeeds")
}

fn mk_schema<A: Allocator + Copy>(
    name: &str,
    version: u32,
    fields: impl IntoIterator<Item = FieldDesc<A>>,
    alloc: A,
) -> SchemaDesc<A> {
    SchemaDesc::new(name, version, fields, alloc)
        .expect("schema creation succeeds")
}

// ------------------------------------------------------------------------------------------------
// M1 Unit Tests: StateSchema, StateRoot, Queries, CBOR Snapshot/Restore, Diff & Auto-Migration
// ------------------------------------------------------------------------------------------------

#[test]
fn nested_component_clone_survives_source_drop_and_depth_rejection() {
    let h = heap();
    let alloc = h.alloc();
    let component = AppStateV1::schema_desc(alloc).expect("component");
    let components = crate::ComponentSchemas::new([component], alloc).expect("world");
    let world = TypeDesc::EcsWorld { components };
    let map = TypeDesc::Map {
        key: PrimTy::Str,
        value: crate::NestedType::new(world, alloc).expect("map value"),
    };
    let mut steps = 0;
    let hash = crate::schema::compute_type_hash(&map, &mut steps, alloc).expect("world hash");
    let mut copy = map.clone();
    assert_eq!(map, copy);
    drop(map);
    let mut steps = 0;
    assert_eq!(crate::schema::compute_type_hash(&copy, &mut steps, alloc), Ok(hash));
    for _ in 0..65 {
        copy = TypeDesc::List(crate::NestedType::new(copy, alloc).expect("list edge"));
    }
    let mut steps = 0;
    assert_eq!(
        crate::schema::compute_type_hash(&copy, &mut steps, alloc),
        Err(StateError::WalkLimitExceeded { limit: 64 })
    );
}

#[test]
fn state_schema_hash_matches_runtime_and_root_queries_roundtrip() {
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
    let tab = with alloc = alloc { root.query_tab(StateQuery::Root) }.expect("query_tab");
    assert!(tab.as_str().contains("blaze-node"));
    assert!(tab.as_str().contains("hp:85"));
    tab.drop_with(alloc);

    // Canonical CBOR snapshot + verified restore.
    let snap = root.snapshot_cbor(CborLimits::SHIPPED).expect("snapshot");
    assert_eq!(snap.schema_hash, AppStateV1::SCHEMA_HASH);
    assert_eq!(snap.committed, Some(cg));

    let restored = StateRoot::<AppStateV1, _>::restore_cbor_verified(
        snap.cbor(),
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
            snap.cbor(),
            ContentId([0xff; 32]),
            CborLimits::SHIPPED,
            alloc,
        ),
        Err(StateError::DigestMismatch { .. })
    ));

    // Wrong target schema is strictly refused.
    assert!(matches!(
        StateRoot::<AppStateV2, _>::restore_cbor(snap.cbor(), CborLimits::SHIPPED, alloc),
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
    with alloc = alloc {
        let empty = diff_state_values(&val_a, &val_a, 0, alloc).expect("equal");
        assert!(empty.is_empty());
        empty.drop_with_alloc_elems(alloc);
        let limited = diff_state_values(&val_a, &val_b, 0, alloc);
        match limited {
            Ok(unexpected) => {
                unexpected.drop_with_alloc_elems(alloc);
                panic!("diff should have reached the entry limit");
            }
            Err(error) => assert_eq!(error, StateError::DiffLimitExceeded { limit: 0 }),
        }
        let entries = diff_state_values(&val_a, &val_b, 64, alloc).expect("diff");
        assert_eq!(entries.len(), 1);
        let entry = entries.as_slice().first().expect("score difference");
        assert_eq!(entry.path.as_str(), "/score");
        assert_eq!(entry.kind, ValueDiffKind::Changed);
        let diff_tab = diff_state_values_tab(entries.as_slice(), alloc).expect("diff tab");
        assert!(diff_tab.as_str().contains("/score"));
        diff_tab.free();
        entries.drop_with_alloc_elems(alloc);
    }
}

#[test]
fn archive_collision_leaves_the_original_generation_restorable() {
    let h = heap();
    let alloc = h.alloc();
    let s1 = AppStateV1::schema_desc(alloc).expect("v1");
    let s2 = AppStateV2::schema_desc(alloc).expect("v2");
    let MigrationPlan::AutoMigratable(plan) = diff_schemas(&s1, &s2, alloc).expect("diff") else {
        panic!("expected automatic migration");
    };
    let mut root = StateRoot::with_committed(sample_v1(), mk_committed(7, 2), alloc);
    // The final drop cannot archive the live tag over a different, older tag.
    let _ = root.preserved_unknown_mut().insert(
        OwnString::from_str_in("legacy_tag", alloc),
        Value::Int(Int::from_u64(42)),
    );
    let snap = root.snapshot_cbor(CborLimits::SHIPPED).expect("v1 snapshot");
    assert_eq!(
        migrate_auto(snap.cbor(), &plan, CborLimits::SHIPPED, alloc).expect_err("occupied"),
        StateError::migration_failed("legacy_tag", "archive slot occupied"),
    );
    let restored = StateRoot::<AppStateV1, _>::restore_cbor_verified(
        snap.cbor(), snap.digest, CborLimits::SHIPPED, alloc,
    ).expect("restore original after failed migration");
    assert_eq!(restored.generation(), 7);
    assert_eq!(restored.committed(), root.committed());
    assert_eq!(restored.get(), root.get());
    assert_eq!(restored.preserved_unknown(), root.preserved_unknown());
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
    assert!(auto.ops().iter().any(|op| matches!(
        op,
        AutoOp::RenameField { from, to, widen: Some(WideningCast::IntWiden { from: PrimTy::U16, to: PrimTy::U64 }), .. }
            if from.as_str() == "hp" && to.as_str() == "health"
    )));
    assert!(auto.ops().iter().any(|op| matches!(
        op,
        AutoOp::DropField { name, preserve_in_unknown: true, .. } if name.as_str() == "legacy_tag"
    )));

    // 3. Execute `migrate_auto` on real CBOR snapshot and strictly decode as V2!
    let root_v1 = StateRoot::with_committed(sample_v1(), mk_committed(1, 2), alloc);
    let snap_v1 = root_v1.snapshot_cbor(CborLimits::SHIPPED).expect("snap v1");
    let migrated = migrate_auto(snap_v1.cbor(), &auto, CborLimits::SHIPPED, alloc)
        .expect("migrate_auto");
    assert_eq!(migrated.preserved_unknown_count, 1);
    assert_eq!(
        migrated.snapshot.preserved_unknown.get("legacy_tag"),
        Some(&Value::Int(Int::from_u64(9001)))
    );

    let root_v2 = StateRoot::<AppStateV2, _>::restore_cbor(
        migrated.snapshot.cbor(),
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

    let mut altered = auto.clone();
    while let Some(op) = altered.ops.pop() {
        op.drop_with(alloc);
    }
    assert!(matches!(
        migrate_auto(snap_v1.cbor(), &altered, CborLimits::SHIPPED, alloc),
        Err(StateError::DigestMismatch { .. })
    ));

    // Renaming hp over legacy_tag would replace its value before the drop archives it.
    let targets = [
        field("legacy_tag", TypeDesc::Prim(PrimTy::U32), None, Some("hp"), alloc),
    ];
    let collision = mk_schema("Player", 2, targets, alloc);
    assert!(matches!(
        diff_schemas(&s1, &collision, alloc).expect("rename collision"),
        MigrationPlan::NeedsSynthesizedMigration { report, .. }
            if report.breaking().iter().any(|d| matches!(d, BreakingDelta::AmbiguousRenameOrSplit { .. }))
    ));

    // 4. Lossless `uN -> iM` for M > N allowed; `u32 -> i32` and `i32 -> u32` refused!
    let f_u16 = [
        field("x", TypeDesc::Prim(PrimTy::U16), None, None, alloc),
    ];
    let s_u16 = mk_schema("Num", 1, f_u16, alloc);

    let f_i32 = [
        field("x", TypeDesc::Prim(PrimTy::I32), None, None, alloc),
    ];
    let s_i32 = mk_schema("Num", 2, f_i32, alloc);
    assert!(matches!(
        diff_schemas(&s_u16, &s_i32, alloc).expect("u16->i32"),
        MigrationPlan::AutoMigratable(_)
    ));

    let f_u32 = [
        field("x", TypeDesc::Prim(PrimTy::U32), None, None, alloc),
    ];
    let s_u32 = mk_schema("Num", 1, f_u32, alloc);
    assert!(matches!(
        diff_schemas(&s_u32, &s_i32, alloc).expect("u32->i32"),
        MigrationPlan::NeedsSynthesizedMigration { report, .. }
            if report.breaking().iter().any(|b| matches!(b, BreakingDelta::NarrowingConversion { .. }))
    ));

    // 5. Missing default on added required field refused.
    let f_add = [
        field("x", TypeDesc::Prim(PrimTy::U32), None, None, alloc),
        field("req_new", TypeDesc::Prim(PrimTy::Bool), None, None, alloc),
    ];
    let s_add = mk_schema("Num", 2, f_add, alloc);
    assert!(matches!(
        diff_schemas(&s_u32, &s_add, alloc).expect("missing default"),
        MigrationPlan::NeedsSynthesizedMigration { report, .. }
            if report.breaking().iter().any(|b| matches!(b, BreakingDelta::AddedRequiredFieldNoDefault { .. }))
    ));

    // 6. Ambiguous rename/split refused.
    let f_split = [
        field("x_lo", TypeDesc::Prim(PrimTy::U16), None, None, alloc),
        field("x_hi", TypeDesc::Prim(PrimTy::U16), None, None, alloc),
    ];
    let s_split = mk_schema("Num", 2, f_split, alloc);
    assert!(matches!(
        diff_schemas(&s_u32, &s_split, alloc).expect("split"),
        MigrationPlan::NeedsSynthesizedMigration { report, .. }
            if report.breaking().iter().any(|b| matches!(b, BreakingDelta::AmbiguousRenameOrSplit { .. }))
    ));

    // 7. Additive enum variant allowed; removed enum variant refused!
    let mk_enum_schema = |variants: &[&str], ver: u32| {
        let variants = variants.iter().enumerate().map(|(i, &vn)| {
            EnumVariantDesc::new(vn, i64::try_from(i).expect("variant index"), [], alloc)
                .expect("variant")
        });
        let mode = EnumDesc::new("Mode", variants, alloc).expect("enum");
        mk_schema("WithEnum", ver, [field("mode", TypeDesc::Enum(mode), None, None, alloc)], alloc)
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
            if report.breaking().iter().any(|b| matches!(b, BreakingDelta::RemovedEnumVariant { .. }))
    ));

    let renumbered = mk_enum_schema(&["Active", "Idle"], 2);
    assert!(matches!(
        diff_schemas(&e_v1, &renumbered, alloc).expect("renumbered tags"),
        MigrationPlan::NeedsSynthesizedMigration { .. }
    ));

    // 8. `Option<T> -> T` incompatible type refused.
    let inner = crate::NestedType::new(TypeDesc::Prim(PrimTy::U32), alloc).expect("nested type");
    let f_opt = [field("x", TypeDesc::Option(inner), None, None, alloc)];
    let s_opt = mk_schema("Num", 1, f_opt, alloc);
    assert!(matches!(
        diff_schemas(&s_opt, &s_u32, alloc).expect("opt->t"),
        MigrationPlan::NeedsSynthesizedMigration { report, .. }
            if report.breaking().iter().any(|b| matches!(b, BreakingDelta::IncompatibleTypeChange { .. }))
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
    let prompt_tab = with alloc = alloc {
        build_migration_prompt_tab(&prompt_spec, &sample, 4, alloc)
    }.expect("prompt tab");
    assert!(prompt_tab.as_str().contains("SimpleV1"));
    assert!(prompt_tab.as_str().contains("SimpleV2"));
    assert!(prompt_tab.as_str().contains("breaking_deltas"));
    prompt_tab.drop_with(alloc);

    let snap_v1 = root_v1.snapshot_cbor(CborLimits::SHIPPED).expect("snap v1");

    // 1. Valid deterministic synthesized migration passes all checks.
    let verified = verify_synthesized_migration::<SimpleV2, _>(
        snap_v1.cbor(),
        |v1_bytes, a| {
            let r1 = StateRoot::<SimpleV1, _>::restore_cbor(v1_bytes, CborLimits::SHIPPED, a)?;
            let c = u64::from(r1.get().counter);
            let r2 = StateRoot::new(SimpleV2 { counter: c, doubled: c * 2 }, r1.generation(), a);
            r2.snapshot_cbor(CborLimits::SHIPPED)
        },
        CborLimits::SHIPPED,
        alloc,
    )
    .expect("valid synthesized migration");
    assert_eq!(verified.state, SimpleV2 { counter: 21, doubled: 42 });

    // 2. Migration violating V2::check_invariants() is strictly rejected.
    let inv_err = verify_synthesized_migration::<SimpleV2, _>(
        snap_v1.cbor(),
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
                CborLimits::SHIPPED,
                a,
            )?;
            Ok(snap)
        },
        CborLimits::SHIPPED,
        alloc,
    );
    assert!(matches!(inv_err, Err(StateError::InvariantViolation { .. })));

    // 3. Non-deterministic synthesized migration is strictly rejected.
    let mut call_count = 0u64;
    let nondet_err = verify_synthesized_migration::<SimpleV2, _>(
        snap_v1.cbor(),
        |v1_bytes, a| {
            call_count += 1;
            let r1 = StateRoot::<SimpleV1, _>::restore_cbor(v1_bytes, CborLimits::SHIPPED, a)?;
            let c = u64::from(r1.get().counter) + call_count;
            let r2 = StateRoot::new(SimpleV2 { counter: c, doubled: c * 2 }, r1.generation(), a);
            r2.snapshot_cbor(CborLimits::SHIPPED)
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

    fn discard(
        &mut self,
        #[blaze::consumes] request: VfsTxEffect<Alloc<'a>>,
    ) -> Result<(), Self::Error> {
        match request {
            VfsTxEffect::RequestLlmMigration { prompt_tab, .. } => prompt_tab.drop_with(self.alloc),
            VfsTxEffect::CompileAndVerifyMigration { source_rust, .. } => source_rust.drop_with(self.alloc),
            VfsTxEffect::AtomicCommitAndFlipVfs { lease, .. } | VfsTxEffect::AbortTx { lease, .. } => {
                let _ = lease.abort();
                self.aborted_count += 1;
            }
            VfsTxEffect::RunBlazeCheck { .. }
            | VfsTxEffect::ExtractStateSchema { .. }
            | VfsTxEffect::DryRunAutoMigration { .. } => {}
        }
        Ok(())
    }

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: VfsTxEffect<Alloc<'a>>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<VfsTxEvent<'_, Alloc<'a>>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let ev = match request {
            VfsTxEffect::RunBlazeCheck { .. } => VfsTxEvent::BlazeCheckDone { result: Ok(()) },
            VfsTxEffect::ExtractStateSchema { .. } => {
                VfsTxEvent::SchemaExtracted { result: Ok(self.next_schema.clone()) }
            }
            VfsTxEffect::DryRunAutoMigration { plan } => {
                VfsTxEvent::AutoDryRunDone { result: Ok(plan.plan_digest) }
            }
            VfsTxEffect::RequestLlmMigration { prompt_tab, .. } => {
                prompt_tab.drop_with(self.alloc);
                VfsTxEvent::SynthesizedSourceReady { source_rust: "fn migrate(v: V1) -> V2 { .. }" }
            }
            VfsTxEffect::CompileAndVerifyMigration { source_rust, v2, .. } => {
                source_rust.drop_with(self.alloc);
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
fn exhausted_generation_aborts_the_lease_exactly_once() {
    let h = heap();
    let alloc = h.alloc();
    let base = mk_committed(u64::MAX, 5);
    let next = mk_committed(u64::MAX, 6);
    let schema = AppStateV1::schema_desc(alloc).expect("v1");
    let sample = sample_v1().to_state_value(alloc).expect("sample");
    let gate = VfsTxGate::new(100, Some(base), schema, sample, next.work_tree_b3, 4, alloc);
    let mut driver = MockTxDriver {
        alloc,
        next_schema: AppStateV2::schema_desc(alloc).expect("v2"),
        next_gen: next,
        committed_count: 0,
        aborted_count: 0,
    };
    let result = drive(
        &mut driver,
        &mut (),
        CompiledMachine::new(gate),
        DriveOpts { max_steps: 32 },
    ).expect("abort acknowledged");
    assert!(matches!(result, Err(StateError::InvalidCommitProvenance { .. })));
    assert_eq!(driver.committed_count, 0);
    assert_eq!(driver.aborted_count, 1);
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

    // A permit from another host can have the exact same generation and turn ID.
    let mut foreign = ReloadHost::<u32, _>::new(g1, s1.hash, limits, alloc);
    let turns = foreign.step(ReloadEvent::AppEvent(11)).expect("foreign turn");
    let Some(ReloadEffect::RunTurn { permit, .. }) = turns.into_iter().next() else {
        panic!("missing foreign turn");
    };
    let Err(ReloadError::RejectedTurn(permit)) = host.step(ReloadEvent::TurnFinished { permit })
    else {
        panic!("expected intact foreign permit");
    };
    assert_eq!(host.in_flight(), 1);
    assert_eq!(foreign.in_flight(), 1);
    let finished = foreign.step(ReloadEvent::TurnFinished { permit }).expect("finish foreign turn");
    assert!(finished.is_empty());
    assert_eq!(foreign.in_flight(), 0);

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
    assert!(matches!(
        host.step(ReloadEvent::AppEvent(40)),
        Err(ReloadError::State(StateError::EventQueueFull { limit: 2 }))
    ));

    // Monotonic clock tick reaches timeout -> Rollback with StagedJitToken + drains 20 & 30 on V1.
    let mut rolled_it = host.step(ReloadEvent::Tick { now_ns: 100 }).expect("timeout tick");
    assert_eq!(rolled_it.len(), 3);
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
    assert_eq!(rolled_it.len(), 2);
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

    assert!(rolled_it.is_empty());
    assert!(rolled_it.next().is_none());

    // Drain all 3 permits cleanly.
    let _ = host.step(ReloadEvent::TurnFinished { permit: permit_10 }).expect("finish 10");
    let _ = host.step(ReloadEvent::TurnFinished { permit: p20 }).expect("finish 20");
    let _ = host.step(ReloadEvent::TurnFinished { permit: p30 }).expect("finish 30");
    assert_eq!(host.in_flight(), 0);
    assert_eq!(host.current(), g1);
}

#[test]
fn reload_rejects_inconsistent_synthesis_prompt_before_staging() {
    let h = heap();
    let alloc = h.alloc();
    let current = mk_committed(1, 10);
    let target = mk_committed(2, 11);
    let from = SimpleV1::schema_desc(alloc).expect("v1");
    let to = SimpleV2::schema_desc(alloc).expect("v2");
    let mut host = ReloadHost::<u32, _>::new(current, from.hash, ReloadLimits::SHIPPED, alloc);
    for change_count in [true, false] {
        let mut plan = diff_schemas(&from, &to, alloc).expect("schema diff");
        let MigrationPlan::NeedsSynthesizedMigration { prompt_spec, .. } = &mut plan else {
            panic!("expected synthesized migration");
        };
        if change_count {
            prompt_spec.auto_ops_count += 1;
        } else {
            prompt_spec.breaking.pop().expect("breaking change").drop_with(alloc);
        }
        assert!(matches!(
            host.step(ReloadEvent::VfsFlipped {
                target,
                new_schema: to.clone(),
                plan,
                synthesized_code: Some(ContentId([1; 32])),
            }),
            Err(ReloadError::State(StateError::InvariantViolation { .. }))
        ));
        assert!(matches!(host.phase(), ReloadPhase::Running { .. }));
        assert_eq!(host.current(), current);
    }
}

#[test]
fn reload_only_completes_the_active_transaction_once() {
    let h = heap();
    let alloc = h.alloc();
    let current = mk_committed(2, 20);
    let target = mk_committed(3, 21);
    let schema = SimpleV1::schema_desc(alloc).expect("schema");
    let mut host = ReloadHost::<u32, _>::new(current, schema.hash, ReloadLimits::SHIPPED, alloc);
    let snapshot = || StateRoot::with_committed(SimpleV1 { counter: 3, legacy: 1 }, current, alloc)
        .snapshot_cbor(CborLimits::SHIPPED)
        .expect("snapshot");
    let _ = host
        .step(ReloadEvent::VfsFlipped {
            target,
            plan: MigrationPlan::Trivial { schema_hash: schema.hash },
            new_schema: schema,
            synthesized_code: None,
        })
        .expect("vfs flip");
    let staged = host.step(ReloadEvent::JitStaged { txn_id: 7 }).expect("jit staged");
    let Some(ReloadEffect::ExecuteMigration { txn_id, .. }) = staged.first() else {
        panic!("expected migration");
    };
    let txn_id = *txn_id;
    assert_eq!(txn_id, 7);
    let active = host.phase();
    assert!(matches!(
        host.step(ReloadEvent::MigrationDone { txn_id: 6, result: Ok(snapshot()) }),
        Err(ReloadError::State(StateError::InvalidPhase { .. }))
    ));
    assert_eq!(host.phase(), active);
    assert_eq!(host.current(), current);
    let effects = host
        .step(ReloadEvent::MigrationDone { txn_id, result: Ok(snapshot()) })
        .expect("active completion");
    let Some(ReloadEffect::CommitSwap { token, .. }) = effects.into_iter().next() else {
        panic!("expected commit");
    };
    assert_eq!(token.commit(), (txn_id, target));
    assert!(matches!(
        host.step(ReloadEvent::MigrationDone { txn_id, result: Ok(snapshot()) }),
        Err(ReloadError::State(StateError::InvalidPhase { .. }))
    ));
    assert_eq!(host.current(), target);
}

#[test]
fn reload_rejects_unrelated_uncommitted_snapshot() {
    let h = heap();
    let alloc = h.alloc();
    let current = mk_committed(2, 20);
    let target = mk_committed(3, 21);
    let schema = SimpleV1::schema_desc(alloc).expect("schema");
    let mut host = ReloadHost::<u32, _>::new(current, schema.hash, ReloadLimits::SHIPPED, alloc);
    let _ = host
        .step(ReloadEvent::VfsFlipped {
            target,
            plan: MigrationPlan::Trivial { schema_hash: schema.hash },
            new_schema: schema,
            synthesized_code: None,
        })
        .expect("vfs flip");
    let _ = host.step(ReloadEvent::JitStaged { txn_id: 7 }).expect("jit staged");
    let stale = StateRoot::new(SimpleV1 { counter: 3, legacy: 1 }, 1, alloc)
        .snapshot_cbor(CborLimits::SHIPPED)
        .expect("stale snapshot");
    let effects = host
        .step(ReloadEvent::MigrationDone { txn_id: 7, result: Ok(stale) })
        .expect("migration rollback");
    assert_eq!(effects.len(), 1);
    let Some(ReloadEffect::Rollback {
        token: Some(token),
        kept,
        reason: StateError::InvalidCommitProvenance { .. },
    }) = effects.into_iter().next() else {
        panic!("expected invalid provenance rollback");
    };
    assert_eq!(token.abort(), 7);
    assert_eq!(kept, current);
    assert_eq!(host.current(), current);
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

fn reload_harness_err<A: Allocator>(
    context: &'static str,
    err: ReloadError<A>,
) -> Broken<StateBroken> {
    match err {
        ReloadError::State(error) => harness_err(context, error),
        ReloadError::RejectedTurn(permit) => {
            let _ = permit.finish();
            harness_err(context, StateError::invalid_phase("issuing host rejected its turn"))
        }
    }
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
    let nf1 = [
        field("val", TypeDesc::Prim(old_prim), None, None, alloc),
    ];
    let ns1 = mk_schema("NarrowTest", 1, nf1, alloc);

    let nf2 = [
        field("val", TypeDesc::Prim(new_prim), None, None, alloc),
    ];
    let ns2 = mk_schema("NarrowTest", 2, nf2, alloc);

    let narrow_plan = diff_schemas_planted(&ns1, &ns2, alloc, plant)
        .map_err(|e| harness_err("diff_schemas failed", e))?;
    match narrow_plan {
        MigrationPlan::NeedsSynthesizedMigration { report, .. }
            if report.breaking().iter().any(|b| matches!(
                b,
                BreakingDelta::NarrowingConversion { old_prim: o, new_prim: n, .. }
                    if *o == old_prim && *n == new_prim
            )) => {}
        MigrationPlan::Trivial { .. }
        | MigrationPlan::AutoMigratable(_)
        | MigrationPlan::NeedsSynthesizedMigration { .. } => {
            return Err(Broken::Oracle(StateBroken::NoLossyAutoMigration));
        }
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
        MigrationPlan::Trivial { .. } | MigrationPlan::NeedsSynthesizedMigration { .. } => {
            return Err(harness_msg("expected AutoMigratable for AppStateV1->V2"));
        }
    };

    let mut v1_state = sample_v1();
    v1_state.legacy_tag = legacy_val;
    let init_gen = mk_committed(2, 40);
    let v1_snap = StateRoot::new(v1_state, init_gen.generation, alloc)
        .snapshot_cbor(CborLimits::SHIPPED)
        .map_err(|e| harness_err("v1 snap", e))?;

    let mig = migrate_auto_planted(v1_snap.cbor(), &auto_plan, CborLimits::SHIPPED, alloc, plant)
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
        simple_v1_snap.cbor(),
        |bytes, a| {
            nondet_nonce += 1;
            let r1 = StateRoot::<SimpleV1, _>::restore_cbor(bytes, CborLimits::SHIPPED, a)?;
            let c = u64::from(r1.get().counter) + nondet_nonce;
            let r2 = StateRoot::new(SimpleV2 { counter: c, doubled: c * 2 }, r1.generation(), a);
            r2.snapshot_cbor(CborLimits::SHIPPED)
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
            VfsTxEffect::RequestLlmMigration { prompt_tab, .. } => {
                prompt_tab.drop_with(alloc);
                next_ev = Some(VfsTxEvent::SynthesizedSourceReady {
                    source_rust: "fn migrate() {}",
                });
            }
            VfsTxEffect::CompileAndVerifyMigration { source_rust, v2, .. } => {
                source_rust.drop_with(alloc);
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
    if !matches!(stale_res, Err(ReloadError::State(StateError::StaleGeneration { .. }))) {
        return Err(Broken::Oracle(StateBroken::MonotonicVfsGenerationsOnly));
    }

    // 5b. Launch `in_flight_count` active turns on V1.
    let mut active_permits = LinearGuard::new(
        cap::Vec::<crate::TurnPermit<Alloc<'_>>>::new(),
        move |permits| permits.drop_with_fn(&alloc, |permit| {
            permit.finish();
        }),
    );
    let mut submitted_events = crate::scratch(alloc);
    let mut executed_events = crate::scratch(alloc);
    // No growth can unwind between receiving a linear permit and guarding it.
    with alloc = alloc {
        active_permits.reserve(in_flight_count.max(queued_count));
        executed_events.reserve(in_flight_count + queued_count);
    }
    let mut next_ev_id = 1u32;

    for _ in 0..in_flight_count {
        let ev_id = next_ev_id;
        next_ev_id += 1;
        with alloc = alloc { submitted_events.push(ev_id) };
        let effs = host
            .step_planted(ReloadEvent::AppEvent(ev_id), plant)
            .map_err(|e| reload_harness_err("app event", e))?;
        for eff in effs {
            match eff {
                ReloadEffect::RunTurn { permit, event } => {
                    with alloc = alloc {
                        executed_events.push(event);
                        active_permits.push(permit);
                    }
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
        .map_err(|e| reload_harness_err("vfs flip", e))?;
    if !matches!(stage_effs.first(), Some(ReloadEffect::StageJit { target, .. }) if *target == target_gen)
    {
        return Err(harness_msg("expected StageJit effect"));
    }

    // 5d. JIT staging completes while `in_flight_count >= 1` turns are still in flight.
    let staged_effs = host
        .step_planted(ReloadEvent::JitStaged { txn_id: 500 }, plant)
        .map_err(|e| reload_harness_err("jit staged", e))?;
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
        with alloc = alloc { submitted_events.push(ev_id) };
        let effs = host
            .step_planted(ReloadEvent::AppEvent(ev_id), plant)
            .map_err(|e| reload_harness_err("queued app event", e))?;
        if !effs.is_empty() {
            return Err(Broken::Oracle(StateBroken::NoMigrationWithInFlightTurn));
        }
    }

    // 5f. Drain all in-flight V1 turns cleanly -> triggers `ExecuteMigration` ONLY on the last one.
    let mut migration_txn = None;
    while let Some(permit) = active_permits.pop() {
        let remaining = active_permits.len();
        let effs = host
            .step_planted(ReloadEvent::TurnFinished { permit }, plant)
            .map_err(|e| reload_harness_err("turn finished", e))?;
        let mut premature_migrate_on_drain = false;
        for eff in effs {
            if let ReloadEffect::ExecuteMigration { txn_id, .. } = &eff {
                if remaining > 0 {
                    premature_migrate_on_drain = true;
                }
                migration_txn = Some(*txn_id);
            }
            eff.discard();
        }
        if premature_migrate_on_drain {
            return Err(Broken::Oracle(StateBroken::NoMigrationWithInFlightTurn));
        }
    }
    let Some(txn_id) = migration_txn else {
        return Err(harness_msg("expected ExecuteMigration at quiescence"));
    };

    // A late failure cannot roll back this edit or flush its queue before the real result.
    let active = host.phase();
    let late = ReloadEvent::MigrationDone {
        txn_id: 499,
        result: Err(StateError::invariant("late migration failure")),
    };
    if txn_id != 500
        || !matches!(
            host.step_planted(late, plant),
            Err(ReloadError::State(StateError::InvalidPhase { .. }))
        )
        || host.phase() != active
        || host.current() != init_gen
    {
        return Err(Broken::Oracle(StateBroken::AtomicRollbackPreservesV1StateAndCode));
    }

    // 5g. Deliver MigrationDone (Ok or Err) and check rollback / provenance / zero-lost-events.
    let mig_result = if migrate_succeeds {
        Ok(mig.snapshot)
    } else {
        Err(StateError::invariant("simulated synthesized migration failure"))
    };

    let done_effs = host
        .step_planted(ReloadEvent::MigrationDone { txn_id, result: mig_result }, plant)
        .map_err(|e| reload_harness_err("migration done", e))?;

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
                with alloc = alloc {
                    executed_events.push(event);
                    active_permits.push(permit);
                }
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
            .map_err(|e| reload_harness_err("drain flushed turn", e))?;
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

// ------------------------------------------------------------------------------------------------
// Comptime Reflection Bridge, Raw-Layout Migration & Atomic Slot-Patch Unit Tests
// ------------------------------------------------------------------------------------------------

#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct ReflectedStateV1 {
    tick: u64,
    score: u32,
    active: u8,
}

impl HotState for ReflectedStateV1 {
    const TYPE_NAME: &'static str = "ReflectedState";
    const LAYOUT_FLAGS: LayoutFlags = LayoutFlags::POD;
    const REFLECTED_FIELDS: &'static [ReflectedFieldInfo] = &[
        ReflectedFieldInfo::of_prim::<u64>(
            "tick",
            0,
            core::mem::offset_of!(ReflectedStateV1, tick),
            PrimTy::U64,
            FieldFlags::POD,
        ),
        ReflectedFieldInfo::of_prim::<u32>(
            "score",
            1,
            core::mem::offset_of!(ReflectedStateV1, score),
            PrimTy::U32,
            FieldFlags::POD,
        ),
        ReflectedFieldInfo::of_prim::<u8>(
            "active",
            2,
            core::mem::offset_of!(ReflectedStateV1, active),
            PrimTy::U8,
            FieldFlags::POD,
        ),
    ];
}

#[repr(align(16))]
struct AlignedBuf<const N: usize>([u8; N]);

fn raw_field(
    name: &'static str,
    type_id: TypeLayoutId,
    offset: usize,
    size: usize,
    align: usize,
    flags: FieldFlags,
) -> LayoutFieldDesc {
    LayoutFieldDesc {
        name,
        type_id,
        offset,
        size,
        align,
        flags,
    }
}

fn align_up(offset: usize, align: usize) -> usize {
    let rem = offset % align;
    if rem == 0 { offset } else { offset + (align - rem) }
}

fn pack_raw_layout<A: Allocator + Copy>(
    name: &str,
    flags: LayoutFlags,
    specs: &[(&'static str, TypeLayoutId, usize, usize, FieldFlags)],
    alloc: A,
) -> RawStructLayout<A> {
    let mut max_align = 1usize;
    let mut cursor = 0usize;
    let erased = blaze_own::Erased::new(alloc);
    let mut fields = crate::scratch(erased.handle());
    for &(fname, type_id, size, align, fflags) in specs {
        if align > max_align {
            max_align = align;
        }
        cursor = align_up(cursor, align);
        with alloc = erased.handle() {
            fields.push(raw_field(fname, type_id, cursor, size, align, fflags));
        }
        cursor += size;
    }
    let total_size = align_up(cursor, max_align);
    RawStructLayout::try_new(name, total_size, max_align, flags, fields.as_slice(), alloc)
        .expect("packed raw layout valid")
}

#[test]
fn comptime_reflection_bridge_builds_schema_and_raw_layout() {
    let h = heap();
    let alloc = h.alloc();

    // 1. `HotState::raw_layout` builds verified layout from `ReflectedFieldInfo`.
    let raw = ReflectedStateV1::raw_layout(alloc).expect("raw_layout");
    assert_eq!(raw.name(), "ReflectedState");
    assert_eq!(raw.size, core::mem::size_of::<ReflectedStateV1>());
    assert_eq!(raw.align, core::mem::align_of::<ReflectedStateV1>());
    assert_eq!(raw.fields().len(), 3);
    assert_eq!(raw.fields()[0].offset, core::mem::offset_of!(ReflectedStateV1, tick));
    assert_eq!(raw.fields()[1].offset, core::mem::offset_of!(ReflectedStateV1, score));
    assert_eq!(raw.fields()[2].offset, core::mem::offset_of!(ReflectedStateV1, active));

    // Deterministic layout_id across repeated builds.
    let raw2 = ReflectedStateV1::raw_layout(alloc).expect("raw_layout 2");
    assert_eq!(raw.layout_id, raw2.layout_id);

    // 2. `HotStateSlot<T>` enforces active borrow guard before replacement.
    let mut slot = HotStateSlot::new(
        ReflectedStateV1 { tick: 1, score: 10, active: 1 },
        GenEpoch(1),
    );
    slot.acquire_borrow();
    assert!(matches!(
        slot.replace_at_epoch(ReflectedStateV1 { tick: 2, score: 20, active: 1 }, GenEpoch(2)),
        Err(HotReloadRefused::ActiveBorrowConflict { active_borrows: 1, .. })
    ));
    slot.release_borrow();
    let prev = slot
        .replace_at_epoch(ReflectedStateV1 { tick: 2, score: 20, active: 1 }, GenEpoch(2))
        .expect("replace succeeds");
    assert_eq!(prev.tick, 1);
    assert_eq!(slot.get().tick, 2);
    assert_eq!(slot.epoch(), GenEpoch(2));

    // 3. The runtime builder agrees with the independently framed compile-time hash.
    let reflected_simple = [
        ReflectedSchemaField {
            name: "counter",
            id: None,
            ty: TypeDesc::Prim(PrimTy::U32),
            default: None,
            renamed_from: None,
        },
        ReflectedSchemaField {
            name: "legacy",
            id: None,
            ty: TypeDesc::Prim(PrimTy::U32),
            default: None,
            renamed_from: None,
        },
    ];
    let from_reflect = SchemaDesc::from_reflected_fields("SimpleV1", 1, &reflected_simple, alloc)
        .expect("from_reflected_fields");
    assert_eq!(from_reflect.hash, SimpleV1::SCHEMA_HASH);

    // 4. `RawEnumLayout::try_new` validates discriminant & variants and hashes deterministically.
    let running_fields = [ReflectedFieldInfo::of_prim::<f32>("speed", 0, 4, PrimTy::F32, FieldFlags::POD)];
    let variants = [
        RawVariantSpec { name: "Idle", discriminant: 0, payload_offset: 0, fields: &[] },
        RawVariantSpec { name: "Running", discriminant: 1, payload_offset: 4, fields: &running_fields },
    ];
    let erased = blaze_own::Erased::new(&alloc);
    let storage = erased.handle();
    with alloc = storage {
        let enum_layout =
            RawEnumLayout::try_new("AnimState", 8, 4, 0, 1, &variants).expect("enum layout");
        let enum_layout = LinearGuard::new(enum_layout, move |layout| layout.drop_with(storage));
        assert_ne!(enum_layout.layout_id.0, 0);
        let mut variant = *enum_layout.variants.first().expect("idle variant");
        assert_eq!(enum_layout.variant_name(&variant).expect("name"), "Idle");
        assert!(enum_layout.variant_fields(&variant).expect("fields").is_empty());
        variant.name_end = usize::MAX;
        variant.fields_end = usize::MAX;
        assert!(enum_layout.variant_name(&variant).is_err());
        assert!(enum_layout.variant_fields(&variant).is_err());
        for width in [3, 1] {
            if let Ok(unexpected) = RawEnumLayout::try_new("Empty", 8, 4, 0, width, &[]) {
                unexpected.free();
                panic!("empty enum accepted");
            }
        }
    }

    // 5. Malformed layouts refused loudly up front.
    assert!(matches!(
        RawStructLayout::try_new(
            "BadAlign",
            8,
            3,
            LayoutFlags::NONE,
            &[],
            alloc,
        ),
        Err(HotReloadRefused::AlignmentUnsupported { align: 3, .. })
    ));

    let dup_fields = [
        raw_field("x", TypeLayoutId::of_prim(PrimTy::U32), 0, 4, 4, FieldFlags::POD),
        raw_field("x", TypeLayoutId::of_prim(PrimTy::U32), 4, 4, 4, FieldFlags::POD),
    ];
    assert!(matches!(
        RawStructLayout::try_new(
            "Dup",
            8,
            4,
            LayoutFlags::NONE,
            &dup_fields,
            alloc,
        ),
        Err(HotReloadRefused::DuplicateFieldName { .. })
    ));

    let overlap_fields = [
        raw_field("a", TypeLayoutId::of_prim(PrimTy::U64), 0, 8, 8, FieldFlags::POD),
        raw_field("b", TypeLayoutId::of_prim(PrimTy::U32), 4, 4, 4, FieldFlags::POD),
    ];
    assert!(matches!(
        RawStructLayout::try_new(
            "Overlap",
            8,
            8,
            LayoutFlags::NONE,
            &overlap_fields,
            alloc,
        ),
        Err(HotReloadRefused::OverlappingFields { .. })
    ));

    let oob_fields = [
        raw_field("big", TypeLayoutId::of_prim(PrimTy::U64), 4, 8, 4, FieldFlags::POD),
    ];
    assert!(matches!(
        RawStructLayout::try_new(
            "Oob",
            8,
            8,
            LayoutFlags::NONE,
            &oob_fields,
            alloc,
        ),
        Err(HotReloadRefused::FieldOutOfBounds { end: 12, struct_size: 8, .. })
    ));
}

struct TrackingHooks {
    default_fill: u8,
    fail_on_init_idx: Option<u32>,
    init_calls: usize,
    convert_calls: usize,
    rollback_calls: usize,
    drop_calls: usize,
    dropped_bytes_sum: u64,
}

impl TrackingHooks {
    fn new(default_fill: u8) -> Self {
        Self {
            default_fill,
            fail_on_init_idx: None,
            init_calls: 0,
            convert_calls: 0,
            rollback_calls: 0,
            drop_calls: 0,
            dropped_bytes_sum: 0,
        }
    }
}

impl RawMigrationHooks for TrackingHooks {
    fn default_init(
        &mut self,
        init_idx: u32,
        field_name: &str,
        dst: &mut [u8],
    ) -> Result<(), HotReloadRefused> {
        self.init_calls += 1;
        if self.fail_on_init_idx == Some(init_idx) {
            return Err(HotReloadRefused::init_hook_failed(
                "TestStruct",
                field_name,
                "injected init failure",
            ));
        }
        dst.fill(self.default_fill.wrapping_add(u8::try_from(init_idx & 0xff).unwrap_or(0)));
        Ok(())
    }

    fn convert_field(
        &mut self,
        converter_idx: u32,
        field_name: &str,
        src: &[u8],
        dst: &mut [u8],
    ) -> Result<(), HotReloadRefused> {
        self.convert_calls += 1;
        if converter_idx == 1 && src.len() == 4 && dst.len() == 8 {
            let v = u32::from_le_bytes([src[0], src[1], src[2], src[3]]);
            dst.copy_from_slice(&u64::from(v).to_le_bytes());
            Ok(())
        } else {
            Err(HotReloadRefused::convert_hook_failed(
                "TestStruct",
                field_name,
                "unsupported converter",
            ))
        }
    }

    fn rollback_new_field(&mut self, _field_name: &str, dst: &mut [u8]) {
        self.rollback_calls += 1;
        dst.fill(0);
    }

    fn drop_removed(&mut self, _drop_idx: u32, _field_name: &str, src: &[u8]) {
        self.drop_calls += 1;
        for &b in src {
            self.dropped_bytes_sum = self.dropped_bytes_sum.wrapping_add(u64::from(b));
        }
    }
}

#[test]
fn raw_layout_migration_handles_reorder_padding_converters_and_rollback() {
    let h = heap();
    let alloc = h.alloc();

    let ty_u32 = TypeLayoutId::of_prim(PrimTy::U32);
    let ty_u64 = TypeLayoutId::of_prim(PrimTy::U64);
    let ty_u8 = TypeLayoutId::of_prim(PrimTy::U8);
    let ty_handle = TypeLayoutId::const_from_name("OwnedHandle");
    let ty_nonnull = TypeLayoutId::const_from_name("NonNull<u8>");

    // V1: { a: u8, b: u64, c: u32, old_owned: OwnedHandle(NEEDS_DROP) }
    let old = pack_raw_layout(
        "Player",
        LayoutFlags::NONE,
        &[
            ("a", ty_u8, 1, 1, FieldFlags::POD),
            ("b", ty_u64, 8, 8, FieldFlags::POD),
            ("c", ty_u32, 4, 4, FieldFlags::POD),
            ("old_owned", ty_handle, 8, 8, FieldFlags::NEEDS_DROP),
        ],
        alloc,
    );
    // V2: reordered, c converted u32 -> u64, added zeroable `z: u32`, added `def_h: OwnedHandle(HAS_DEFAULT|NEEDS_DROP)`, dropped `old_owned`.
    let new = pack_raw_layout(
        "Player",
        LayoutFlags::NONE,
        &[
            ("b", ty_u64, 8, 8, FieldFlags::POD),
            ("c", ty_u64, 8, 8, FieldFlags::POD),
            ("a", ty_u8, 1, 1, FieldFlags::POD),
            ("z", ty_u32, 4, 4, FieldFlags::ZEROABLE),
            ("def_h", ty_handle, 8, 8, FieldFlags::HAS_DEFAULT.union(FieldFlags::NEEDS_DROP)),
        ],
        alloc,
    );

    // Without converter: strictly refused with FieldTypeChanged!
    assert!(matches!(
        diff_raw_layout_strict(&old, &new, alloc),
        Err(HotReloadRefused::FieldTypeChanged { old_type, new_type, .. })
            if old_type == ty_u32 && new_type == ty_u64
    ));

    // With explicit converter (u32 -> u64): plan succeeds!
    let convs = ConverterSlice {
        entries: &[ConverterEntry { old_type: ty_u32, new_type: ty_u64, converter_idx: 1 }],
    };
    let plan = diff_raw_layout(&old, &new, &convs, alloc).expect("diff with converter");
    assert!(!plan.is_noop);

    let mut old_aligned = AlignedBuf([0u8; 64]);
    {
        let old_init = &mut old_aligned.0[..old.size];
        old_init[old.fields()[0].offset] = 0xAB;
        old_init[old.fields()[1].offset..old.fields()[1].offset + 8]
            .copy_from_slice(&0x1122_3344_5566_7788u64.to_le_bytes());
        old_init[old.fields()[2].offset..old.fields()[2].offset + 4]
            .copy_from_slice(&12345u32.to_le_bytes());
        old_init[old.fields()[3].offset..old.fields()[3].offset + 8].copy_from_slice(&[7u8; 8]);
    }
    let old_buf = &old_aligned.0[..old.size];

    // Strict alignment check catches misaligned destination slice!
    let mut unaligned_raw = [0u8; 65];
    let mis_dst = &mut unaligned_raw[1..1 + new.size];
    let mut hooks = TrackingHooks::new(0x55);
    assert!(matches!(
        migrate_raw_layout(old_buf, mis_dst, &plan, AlignmentPolicy::Strict, &mut hooks, alloc),
        Err(HotReloadRefused::BufferAlignmentMismatch { .. })
    ));
    assert_eq!(hooks.drop_calls, 0);

    // Execute cleanly on properly aligned buffers.
    let mut new_aligned = AlignedBuf([0xFFu8; 64]);
    let new_buf = &mut new_aligned.0[..new.size];
    let rep = migrate_raw_layout(
        old_buf,
        new_buf,
        &plan,
        AlignmentPolicy::Strict,
        &mut hooks,
        alloc,
    )
    .expect("migrate succeeds");
    assert_eq!(rep.copied_fields, 2);
    assert_eq!(rep.converted_fields, 1);
    assert_eq!(rep.zero_inited_fields, 1);
    assert_eq!(rep.default_inited_fields, 1);
    assert_eq!(rep.dropped_fields, 1);
    assert_eq!(hooks.drop_calls, 1);
    assert_eq!(hooks.dropped_bytes_sum, 56); // 8 * 7
    assert_eq!(
        &new_buf[new.fields()[0].offset..new.fields()[0].offset + 8],
        &0x1122_3344_5566_7788u64.to_le_bytes()
    );
    assert_eq!(
        &new_buf[new.fields()[1].offset..new.fields()[1].offset + 8],
        &12345u64.to_le_bytes()
    );
    assert_eq!(new_buf[new.fields()[2].offset], 0xAB);
    assert_eq!(&new_buf[new.fields()[3].offset..new.fields()[3].offset + 4], &[0u8; 4]);
    assert_eq!(&new_buf[new.fields()[4].offset..new.fields()[4].offset + 8], &[0x55u8; 8]);

    // Added non-zeroable field without HAS_DEFAULT -> refused loudly!
    let bad_add = pack_raw_layout(
        "Player",
        LayoutFlags::NONE,
        &[
            ("a", ty_u8, 1, 1, FieldFlags::POD),
            ("ptr", ty_nonnull, 8, 8, FieldFlags::NONE),
        ],
        alloc,
    );
    assert!(matches!(
        diff_raw_layout_strict(&old, &bad_add, alloc),
        Err(HotReloadRefused::AddedFieldNeedsDefault { .. })
    ));

    // Immovable struct: no-op allowed, layout change refused loudly!
    let immov_v1 = pack_raw_layout(
        "Pinned",
        LayoutFlags::IMMOVABLE,
        &[("x", ty_u64, 8, 8, FieldFlags::POD)],
        alloc,
    );
    let immov_v2 = pack_raw_layout(
        "Pinned",
        LayoutFlags::IMMOVABLE,
        &[
            ("x", ty_u64, 8, 8, FieldFlags::POD),
            ("y", ty_u32, 4, 4, FieldFlags::POD),
        ],
        alloc,
    );
    assert!(diff_raw_layout_strict(&immov_v1, &immov_v1, alloc).expect("noop").is_noop);
    assert!(matches!(
        diff_raw_layout_strict(&immov_v1, &immov_v2, alloc),
        Err(HotReloadRefused::ImmovableTypeChanged { .. })
    ));

    // Rollback on failing second init hook: first newly constructed NEEDS_DROP field rolled back,
    // 0 DropRemoved invoked on old_buf, old_buf untouched!
    let two_inits = pack_raw_layout(
        "Player",
        LayoutFlags::NONE,
        &[
            ("a", ty_u8, 1, 1, FieldFlags::POD),
            ("h1", ty_handle, 8, 8, FieldFlags::HAS_DEFAULT.union(FieldFlags::NEEDS_DROP)),
            ("h2", ty_handle, 8, 8, FieldFlags::HAS_DEFAULT.union(FieldFlags::NEEDS_DROP)),
        ],
        alloc,
    );
    let rb_plan = diff_raw_layout_strict(&old, &two_inits, alloc).expect("rb plan");
    let mut rb_hooks = TrackingHooks::new(0x33);
    rb_hooks.fail_on_init_idx = Some(1);
    let mut rb_dst = AlignedBuf([0xEEu8; 64]);
    let old_snapshot = old_aligned.0;
    let err = migrate_raw_layout(
        old_buf,
        &mut rb_dst.0[..two_inits.size],
        &rb_plan,
        AlignmentPolicy::Strict,
        &mut rb_hooks,
        alloc,
    );
    assert!(matches!(err, Err(HotReloadRefused::InitHookFailed { .. })));
    assert_eq!(rb_hooks.rollback_calls, 1);
    assert_eq!(rb_hooks.drop_calls, 0);
    assert_eq!(old_aligned.0, old_snapshot);
    assert!(rb_dst.0[..two_inits.size].iter().all(|&b| b == 0));
}

#[test]
fn staged_migrations_rollback_across_states_before_any_drop() {
    let h = heap();
    let alloc = h.alloc();
    let mut session = HotPatchSession::new(HotPatchLimits::SHIPPED, alloc);
    let mut delta = ReloadDelta::new_in(alloc);
    let ty = TypeLayoutId::const_from_name("Handle");
    let flags = FieldFlags::HAS_DEFAULT.union(FieldFlags::NEEDS_DROP);
    let fields = [("a", ty, 8, 8, flags), ("b", ty, 8, 8, flags)];
    for (index, name) in ["First", "Second"].iter().enumerate() {
        let state_id = StateId(u32::try_from(index).expect("small index"));
        let old = pack_raw_layout(
            name, LayoutFlags::NONE, &[("old", ty, 8, 8, FieldFlags::NEEDS_DROP)], alloc,
        );
        session.register_state(state_id, old).expect("register");
        let new_layout = pack_raw_layout(name, LayoutFlags::NONE, &fields[..=index], alloc);
        delta.push_state_update(StateLayoutUpdate { state_id, new_layout }).expect("state update");
    }
    let mut hooks = TrackingHooks::new(1);
    hooks.fail_on_init_idx = Some(1);
    let mut first = [9; 8];
    let mut second = [9; 8];
    let mut a = [7; 8];
    let mut b = [7; 16];
    let mut buffers: [(StateId, &mut [u8], &mut [u8]); 2] = [
        (StateId(0), &mut first, &mut a),
        (StateId(1), &mut second, &mut b),
    ];
    let staged = session.prepare_reload(&delta, &NoConverters, alloc).expect("stage");
    session.acquire_state_borrow(StateId(1)).expect("late borrow");
    let policy = AlignmentPolicy::UnalignedSlice;
    assert!(matches!(
        session.commit_staged_with_migrations(staged, &mut buffers, policy, &mut hooks, alloc),
        Err(HotReloadRefused::ActiveBorrowConflict { .. })
    ));
    assert_eq!(hooks.init_calls, 0);
    session.release_state_borrow(StateId(1)).expect("release");
    let staged = session.prepare_reload(&delta, &NoConverters, alloc).expect("restage");
    assert!(matches!(
        session.commit_staged_with_migrations(staged, &mut buffers, policy, &mut hooks, alloc),
        Err(HotReloadRefused::InitHookFailed { .. })
    ));
    assert_eq!(hooks.rollback_calls, 2);
    assert_eq!(hooks.drop_calls, 0);
    assert_eq!(a, [0; 8]);
    assert_eq!(b, [0; 16]);
    assert_eq!(session.current_epoch(), GenEpoch(0));
}

#[test]
fn hot_patch_session_transactional_slots_inlining_and_epoch_retirement() {
    let h = heap();
    let alloc = h.alloc();

    let ty_u32 = TypeLayoutId::of_prim(PrimTy::U32);
    let ty_u64 = TypeLayoutId::of_prim(PrimTy::U64);
    let sig_leaf = FnSigHash::from_types("Rust", &[ty_u32], ty_u32, false);
    let sig_leaf_bad = FnSigHash::from_types("Rust", &[ty_u64], ty_u32, false);
    let sig_caller = FnSigHash::from_types("Rust", &[ty_u32, ty_u32], ty_u64, false);

    let mut session = HotPatchSession::new(HotPatchLimits::SHIPPED, alloc);
    let leaf_page0 = session
        .register_slot(SlotId(1), "leaf_fn", sig_leaf, ContentId([1u8; 32]), 64, &[])
        .expect("reg leaf");
    let caller_page0 = session
        .register_slot(
            SlotId(2),
            "caller_fn",
            sig_caller,
            ContentId([2u8; 32]),
            128,
            &[SlotId(1)],
        )
        .expect("reg caller");

    let st_v1 = pack_raw_layout(
        "SimState",
        LayoutFlags::NONE,
        &[("tick", ty_u64, 8, 8, FieldFlags::POD)],
        alloc,
    );
    let st_v2 = pack_raw_layout(
        "SimState",
        LayoutFlags::NONE,
        &[
            ("tick", ty_u64, 8, 8, FieldFlags::POD),
            ("bonus", ty_u32, 4, 4, FieldFlags::POD),
        ],
        alloc,
    );
    session.register_state(StateId(0), st_v1).expect("reg state");
    session
        .register_asset(AssetId(10), "pbr.wgsl", ContentId([0x10; 32]))
        .expect("reg asset");

    // 1. ABI signature mismatch refused loudly; session unchanged!
    let mut bad_sig = ReloadDelta::new_in(alloc);
    bad_sig
        .push_fn_patch(SlotId(1), "leaf_fn", sig_leaf_bad, ContentId([9u8; 32]), 64, &[])
        .expect("push");
    assert!(matches!(
        session.plan_reload(&bad_sig, &NoConverters, alloc),
        Err(HotReloadRefused::SignatureChanged { .. })
    ));
    assert_eq!(session.current_epoch(), GenEpoch(0));
    assert_eq!(session.slot(SlotId(1)).expect("slot 1").code_hash, ContentId([1u8; 32]));

    // 2. Editing `leaf_fn` WITHOUT updating inlining `caller_fn` refused with StaleInlinedCaller!
    let mut stale_inliner = ReloadDelta::new_in(alloc);
    stale_inliner
        .push_fn_patch(SlotId(1), "leaf_fn", sig_leaf, ContentId([3u8; 32]), 80, &[])
        .expect("push");
    assert!(matches!(
        session.plan_reload(&stale_inliner, &NoConverters, alloc),
        Err(HotReloadRefused::StaleInlinedCaller { callee_slot: SlotId(1), .. })
    ));
    assert_eq!(session.current_epoch(), GenEpoch(0));

    // 3. Pin an active frame on `leaf_page0`, then perform valid atomic reload of both fns + state + shader!
    let frame = session.enter_slot_frame(SlotId(1)).expect("enter frame");
    assert_eq!(frame.page_id(), leaf_page0);

    let mut good = ReloadDelta::new_in(alloc);
    good.push_fn_patch(SlotId(1), "leaf_fn", sig_leaf, ContentId([3u8; 32]), 80, &[])
        .expect("push");
    good.push_fn_patch(
        SlotId(2),
        "caller_fn",
        sig_caller,
        ContentId([4u8; 32]),
        144,
        &[SlotId(1)],
    )
    .expect("push");
    good.push_state_update(StateLayoutUpdate { state_id: StateId(0), new_layout: st_v2 })
        .expect("state update");
    good.push_blob_update(BlobUpdate {
        asset_id: AssetId(10),
        new_hash: ContentId([0x20; 32]),
    }).expect("blob update");

    let mut caller = *good.fn_patches().last().expect("caller patch");
    assert_eq!(good.fn_patch_name(&caller).expect("patch name"), "caller_fn");
    assert_eq!(good.fn_patch_callees(&caller).expect("callees"), &[SlotId(1)]);
    caller.name_end = usize::MAX;
    caller.callees_end = usize::MAX;
    assert!(good.fn_patch_name(&caller).is_err());
    assert!(good.fn_patch_callees(&caller).is_err());

    let staged = session.prepare_reload(&good, &NoConverters, alloc).expect("prepare");
    let mut old = [7u8; 8];
    let mut new = [1u8; 16];
    let batch = session.commit_staged_with_migrations(
        staged,
        &mut [(StateId(0), &mut old, &mut new)],
        AlignmentPolicy::UnalignedSlice,
        &mut crate::PodOnlyHooks,
        alloc,
    ).expect("valid reload");
    assert_eq!(&new[..8], &old);
    assert_eq!(&new[8..], &[0; 8]);
    assert_eq!(batch.telemetry.generation, GenEpoch(1));
    assert_eq!(batch.telemetry.fns_swapped, 2);
    assert_eq!(batch.telemetry.states_migrated, 1);
    assert_eq!(batch.telemetry.blobs_updated, 1);
    // `caller_page0` has 0 callers -> retired immediately; `leaf_page0` has 1 active caller -> NOT retired!
    assert_eq!(batch.telemetry.retired_pages, 1);
    assert_eq!(session.page(caller_page0).expect("caller page").state, CodePageState::Retired);
    assert_eq!(session.page(leaf_page0).expect("leaf page").state, CodePageState::PendingRetire);

    // Verify strict action ordering: MapCodePage -> MigrateState -> SwapSlotAtomic* -> UpdateComptimeBlob -> RetireCodePage.
    assert!(matches!(batch.actions()[0], PatchAction::MapCodePage { .. }));
    assert!(matches!(batch.actions()[1], PatchAction::MigrateState { state_id: StateId(0), .. }));
    assert!(matches!(batch.actions()[2], PatchAction::SwapSlotAtomic { slot_id: SlotId(1), .. }));
    assert!(matches!(batch.actions()[3], PatchAction::SwapSlotAtomic { slot_id: SlotId(2), .. }));
    assert!(matches!(batch.actions()[4], PatchAction::UpdateComptimeBlob { asset_id: AssetId(10), .. }));
    assert!(matches!(
        batch.actions()[5],
        PatchAction::RetireCodePage { page_id, .. } if page_id == caller_page0
    ));

    // Reclaiming while frame is still active yields 0 retired pages.
    assert!(session.reclaim_quiescent_pages(alloc).expect("reclaim").actions().is_empty());

    // Once active frame exits, `leaf_page0` cleanly retires!
    let mut foreign = HotPatchSession::new(HotPatchLimits::SHIPPED, alloc);
    assert!(foreign.prepare_reload(&ReloadDelta::new_in(alloc), &NoConverters, alloc).is_err());
    foreign.register_slot(SlotId(1), "leaf_fn", sig_leaf, ContentId([1; 32]), 64, &[])
        .expect("same slot in a different session");
    let (_, frame) = foreign.exit_frame(frame).expect_err("foreign frame");
    assert_eq!(session.page(leaf_page0).expect("pinned page").active_callers, 1);
    session.exit_frame(frame).expect("exit frame");
    let reclaimed = session.reclaim_quiescent_pages(alloc).expect("reclaim 2");
    assert_eq!(reclaimed.actions().len(), 1);
    assert!(matches!(
        reclaimed.actions()[0],
        PatchAction::RetireCodePage { page_id, .. } if page_id == leaf_page0
    ));
    assert_eq!(session.page(leaf_page0).expect("leaf page").state, CodePageState::Retired);
}

// ------------------------------------------------------------------------------------------------
// Rule 43 Planted-Bug 256-Seed DST for Raw Layout Migration & Atomic Slot-Patch Session
// ------------------------------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum HotPatchBroken {
    FnSigMismatchMustBeRefused,
    ExactDropCountNoLeaks,
    RollbackMustNotDropOldFields,
    ImmovableTypeMustBeRefused,
    AddedNonZeroableNeedsDefault,
    NoRetireWhileCallerActive,
    InlinedCallerMustBeInvalidated,
    FailedReloadLeavesLiveSlotsUntouched,
    SurvivingFieldBytesMustMatchModel,
    HarnessError { context: &'static str, error: Option<HotReloadRefused> },
}

impl fmt::Display for HotPatchBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            HotPatchBroken::FnSigMismatchMustBeRefused => {
                f.write_str("HotPatchSession accepted an ABI-mismatched FnSigHash")
            }
            HotPatchBroken::ExactDropCountNoLeaks => {
                f.write_str("migrate_raw_layout drop count diverged from removed NEEDS_DROP field count")
            }
            HotPatchBroken::RollbackMustNotDropOldFields => {
                f.write_str("migrate_raw_layout dropped removed old fields before init/convert rollback completed")
            }
            HotPatchBroken::ImmovableTypeMustBeRefused => {
                f.write_str("diff_raw_layout permitted relocating an IMMOVABLE struct or field")
            }
            HotPatchBroken::AddedNonZeroableNeedsDefault => {
                f.write_str("diff_raw_layout zero-initialized an added non-zeroable field lacking HAS_DEFAULT")
            }
            HotPatchBroken::NoRetireWhileCallerActive => {
                f.write_str("HotPatchSession emitted RetireCodePage while active_callers > 0")
            }
            HotPatchBroken::InlinedCallerMustBeInvalidated => {
                f.write_str("HotPatchSession swapped edited callee without updating its inlining caller")
            }
            HotPatchBroken::FailedReloadLeavesLiveSlotsUntouched => {
                f.write_str("HotPatchSession mutated live slots despite a refused reload batch")
            }
            HotPatchBroken::SurvivingFieldBytesMustMatchModel => {
                f.write_str("migrated raw buffer bytes diverged from pure reference model")
            }
            HotPatchBroken::HarnessError { context, error: Some(err) } => {
                write!(f, "hot-patch DST harness error ({context}): {err}")
            }
            HotPatchBroken::HarnessError { context, error: None } => {
                write!(f, "hot-patch DST harness error ({context})")
            }
        }
    }
}

blaze_sim::plants! {
    impl HotPatchPlant breaks HotPatchBroken {
        None,
        SkipFnSigCheck => HotPatchBroken::FnSigMismatchMustBeRefused,
        SkipDropRemoved => HotPatchBroken::ExactDropCountNoLeaks,
        DropRemovedBeforeInit => HotPatchBroken::RollbackMustNotDropOldFields,
        AllowImmovableMigration => HotPatchBroken::ImmovableTypeMustBeRefused,
        ZeroInitNonZeroable => HotPatchBroken::AddedNonZeroableNeedsDefault,
        RetireActiveCodePage => HotPatchBroken::NoRetireWhileCallerActive,
        SkipInlinedCallerCheck => HotPatchBroken::InlinedCallerMustBeInvalidated,
        MutateSlotsOnFailedReload => HotPatchBroken::FailedReloadLeavesLiveSlotsUntouched,
    }
}

const DST_FIELD_NAMES: [&str; 12] = [
    "f0", "f1", "f2", "f3", "f4", "f5", "f6", "f7", "f8", "f9", "f10", "f11",
];

#[derive(Clone, Copy)]
struct ModelField {
    name_idx: usize,
    type_id: TypeLayoutId,
    size: usize,
    align: usize,
    flags: FieldFlags,
    bytes: [u8; 8],
}

fn field_type_for_size(size: usize, needs_drop: bool) -> (TypeLayoutId, usize) {
    match (size, needs_drop) {
        (1, false) => (TypeLayoutId::of_prim(PrimTy::U8), 1),
        (2, false) => (TypeLayoutId::of_prim(PrimTy::U16), 2),
        (4, false) => (TypeLayoutId::of_prim(PrimTy::U32), 4),
        (8, false) => (TypeLayoutId::of_prim(PrimTy::U64), 8),
        (4, true) => (TypeLayoutId::const_from_name("Owned4"), 4),
        _ => (TypeLayoutId::const_from_name("Owned8"), 8),
    }
}

fn build_model_layout<'a>(
    name: &str,
    fields: &[ModelField],
    alloc: Alloc<'a>,
) -> RawStructLayout<Alloc<'a>> {
    let mut specs = crate::scratch(alloc);
    with alloc = alloc {
        for mf in fields {
            specs.push((DST_FIELD_NAMES[mf.name_idx], mf.type_id, mf.size, mf.align, mf.flags));
        }
    }
    pack_raw_layout(name, LayoutFlags::NONE, specs.as_slice(), alloc)
}

fn fill_model_buf<A: Allocator>(layout: &RawStructLayout<A>, fields: &[ModelField], buf: &mut [u8]) {
    buf.fill(0);
    for (lf, mf) in layout.fields().iter().zip(fields.iter()) {
        buf[lf.offset..lf.offset + lf.size].copy_from_slice(&mf.bytes[..mf.size]);
    }
}

fn run_hot_patch_dst(tape: &Tape, plant: HotPatchPlant) -> Result<(), Broken<HotPatchBroken>> {
    let h = heap();
    let alloc = h.alloc();

    let generations = tape.int_in(20usize..=26, "generations");
    let seed_fill = tape.int_in(1u8..=200, "seed_fill");
    let active_frames_to_hold = tape.int_in(1usize..=3, "active_frames");
    let immovable_at_field = tape.bool("immovable_at_field");

    // ------------------------------------------------------------------------
    // Part A: 20+ Generation Raw-Layout Evolution against Pure Reference Model
    // Proves: surviving bytes exact, exact DropRemoved count (0 leaks, 0 double-drops).
    // ------------------------------------------------------------------------
    let mut model = crate::scratch::<ModelField>(alloc);
    // Start with 4 deterministic fields (mix of POD + NEEDS_DROP).
    for idx in 0..4usize {
        let needs_drop = idx % 2 == 1;
        let size = if needs_drop { 8 } else { 1usize << (idx % 4) };
        let (type_id, align) = field_type_for_size(size, needs_drop);
        let flags = if needs_drop {
            FieldFlags::HAS_DEFAULT.union(FieldFlags::NEEDS_DROP)
        } else {
            FieldFlags::POD
        };
        let mut bytes = [0u8; 8];
        for (bi, slot) in bytes[..size].iter_mut().enumerate() {
            *slot = seed_fill.wrapping_add(u8::try_from((idx * 13 + bi * 7) & 0xff).unwrap_or(1));
        }
        with alloc = alloc {
            model.push(ModelField { name_idx: idx, type_id, size, align, flags, bytes });
        }
    }

    let mut cur_layout = build_model_layout("EvolvingState", model.as_slice(), alloc);
    let mut cur_storage = AlignedBuf([0u8; 256]);
    fill_model_buf(&cur_layout, model.as_slice(), &mut cur_storage.0[..cur_layout.size]);

    let mut expected_total_drops = 0usize;
    let mut actual_total_drops = 0usize;

    for gen_idx in 0..generations {
        let mut next_model = crate::scratch::<ModelField>(alloc);
        let mut removed_needs_drop = 0usize;

        // Decide which existing fields survive vs get removed (keep at least 1 field).
        for (i, mf) in model.as_slice().iter().enumerate() {
            let remove = model.len() > 2 && tape.int_in(0u8..=4, "remove_field") == 0;
            if remove && (i > 0 || !next_model.is_empty()) {
                if mf.flags.needs_drop() {
                    removed_needs_drop += 1;
                }
            } else {
                with alloc = alloc { next_model.push(*mf) };
            }
        }

        // Possibly add 1..=2 new fields not currently in `next_model`.
        let add_count = tape.int_in(0usize..=2, "add_count");
        for _ in 0..add_count {
            if next_model.len() >= DST_FIELD_NAMES.len() {
                break;
            }
            let cand_idx = tape.int_in(0usize..=(DST_FIELD_NAMES.len() - 1), "add_name_idx");
            if model.as_slice().iter().any(|f| f.name_idx == cand_idx)
                || next_model.as_slice().iter().any(|f| f.name_idx == cand_idx)
            {
                continue;
            }
            let is_default = tape.bool("add_has_default");
            let needs_drop = is_default && tape.bool("add_needs_drop");
            let size_choice = tape.int_in(0usize..=3, "add_size");
            let size = if needs_drop {
                if size_choice % 2 == 0 { 4 } else { 8 }
            } else {
                1usize << size_choice
            };
            let (type_id, align) = field_type_for_size(size, needs_drop);
            let flags = if is_default {
                if needs_drop {
                    FieldFlags::HAS_DEFAULT.union(FieldFlags::NEEDS_DROP)
                } else {
                    FieldFlags::HAS_DEFAULT
                }
            } else {
                FieldFlags::POD
            };
            let field = ModelField {
                name_idx: cand_idx,
                type_id,
                size,
                align,
                flags,
                bytes: [0u8; 8],
            };
            with alloc = alloc { next_model.push(field) };
        }

        // Shuffle field declaration order to exercise arbitrary reorderings & padding shifts!
        if next_model.len() >= 2 {
            let swaps = tape.int_in(1usize..=next_model.len(), "reorder_swaps");
            for _ in 0..swaps {
                let a = tape.int_in(0usize..=(next_model.len() - 1), "swap_a");
                let b = tape.int_in(0usize..=(next_model.len() - 1), "swap_b");
                next_model.as_mut_slice().swap(a, b);
            }
        }

        let next_layout = build_model_layout("EvolvingState", next_model.as_slice(), alloc);
        let plan = diff_raw_layout_planted(&cur_layout, &next_layout, &NoConverters, alloc, plant)
            .map_err(|e| Broken::Oracle(HotPatchBroken::HarnessError { context: "diff", error: Some(e) }))?;

        // Update expected bytes in `next_model` for added fields matching `TrackingHooks` / zero-init.
        let fill_byte = seed_fill.wrapping_add(u8::try_from(gen_idx & 0xff).unwrap_or(0));
        let mut init_cursor = 0u32;
        for mf in next_model.as_mut_slice() {
            let existed = model.as_slice().iter().any(|old_f| old_f.name_idx == mf.name_idx);
            if !existed {
                if mf.flags.has_default() {
                    let b = fill_byte.wrapping_add(u8::try_from(init_cursor & 0xff).unwrap_or(0));
                    mf.bytes[..mf.size].fill(b);
                    init_cursor += 1;
                } else {
                    mf.bytes[..mf.size].fill(0);
                }
            }
        }

        let mut next_storage = AlignedBuf([0xCCu8; 256]);
        let mut hooks = TrackingHooks::new(fill_byte);
        let report = migrate_raw_layout_planted(
            &cur_storage.0[..cur_layout.size],
            &mut next_storage.0[..next_layout.size],
            &plan,
            AlignmentPolicy::Strict,
            &mut hooks,
            alloc,
            plant,
        )
        .map_err(|e| Broken::Oracle(HotPatchBroken::HarnessError { context: "migrate", error: Some(e) }))?;

        expected_total_drops += removed_needs_drop;
        actual_total_drops += hooks.drop_calls;

        if hooks.drop_calls != removed_needs_drop || report.dropped_fields != removed_needs_drop {
            return Err(Broken::Oracle(HotPatchBroken::ExactDropCountNoLeaks));
        }

        // Verify EVERY field's exact bytes in `next_storage` match `next_model`!
        for (lf, mf) in next_layout.fields().iter().zip(next_model.as_slice().iter()) {
            if &next_storage.0[lf.offset..lf.offset + lf.size] != &mf.bytes[..mf.size] {
                return Err(Broken::Oracle(HotPatchBroken::SurvivingFieldBytesMustMatchModel));
            }
        }

        cur_layout = next_layout;
        cur_storage = next_storage;
        model = next_model;
    }

    if actual_total_drops != expected_total_drops {
        return Err(Broken::Oracle(HotPatchBroken::ExactDropCountNoLeaks));
    }

    // ------------------------------------------------------------------------
    // Part B: Failing Init Hook Rollback Invariant (catches `DropRemovedBeforeInit`)
    // ------------------------------------------------------------------------
    let ty_owned = TypeLayoutId::const_from_name("Owned8");
    let ty_u32 = TypeLayoutId::of_prim(PrimTy::U32);
    let rb_old = pack_raw_layout(
        "RbState",
        LayoutFlags::NONE,
        &[
            ("keep", ty_u32, 4, 4, FieldFlags::POD),
            ("drop_me", ty_owned, 8, 8, FieldFlags::NEEDS_DROP),
        ],
        alloc,
    );
    let rb_new = pack_raw_layout(
        "RbState",
        LayoutFlags::NONE,
        &[
            ("keep", ty_u32, 4, 4, FieldFlags::POD),
            ("new_ok", ty_owned, 8, 8, FieldFlags::HAS_DEFAULT.union(FieldFlags::NEEDS_DROP)),
            ("new_fail", ty_owned, 8, 8, FieldFlags::HAS_DEFAULT.union(FieldFlags::NEEDS_DROP)),
        ],
        alloc,
    );
    let rb_plan = diff_raw_layout_planted(&rb_old, &rb_new, &NoConverters, alloc, plant)
        .map_err(|e| Broken::Oracle(HotPatchBroken::HarnessError { context: "rb_diff", error: Some(e) }))?;
    let rb_old_buf = AlignedBuf([0x42u8; 64]);
    let mut rb_new_buf = AlignedBuf([0x99u8; 64]);
    let mut rb_hooks = TrackingHooks::new(0x11);
    rb_hooks.fail_on_init_idx = Some(1);
    let rb_res = migrate_raw_layout_planted(
        &rb_old_buf.0[..rb_old.size],
        &mut rb_new_buf.0[..rb_new.size],
        &rb_plan,
        AlignmentPolicy::Strict,
        &mut rb_hooks,
        alloc,
        plant,
    );
    if !matches!(rb_res, Err(HotReloadRefused::InitHookFailed { .. }))
        || rb_hooks.drop_calls != 0
        || rb_hooks.rollback_calls != 1
    {
        return Err(Broken::Oracle(HotPatchBroken::RollbackMustNotDropOldFields));
    }

    // ------------------------------------------------------------------------
    // Part C: Adversarial Incompatible Mutations (catches `AllowImmovableMigration`, `ZeroInitNonZeroable`)
    // ------------------------------------------------------------------------
    let (im_struct_flags, im_field_flags) = if immovable_at_field {
        (LayoutFlags::NONE, FieldFlags::IMMOVABLE)
    } else {
        (LayoutFlags::IMMOVABLE, FieldFlags::POD)
    };
    let im_old = pack_raw_layout(
        "Immov",
        im_struct_flags,
        &[("pin", ty_owned, 8, 8, im_field_flags)],
        alloc,
    );
    let im_new = pack_raw_layout(
        "Immov",
        im_struct_flags,
        &[
            ("pin", ty_owned, 8, 8, im_field_flags),
            ("extra", ty_u32, 4, 4, FieldFlags::POD),
        ],
        alloc,
    );
    let im_res = diff_raw_layout_planted(&im_old, &im_new, &NoConverters, alloc, plant);
    if !matches!(im_res, Err(HotReloadRefused::ImmovableTypeChanged { .. })) {
        return Err(Broken::Oracle(HotPatchBroken::ImmovableTypeMustBeRefused));
    }

    let nz_old = pack_raw_layout("NonZeroTest", LayoutFlags::NONE, &[("x", ty_u32, 4, 4, FieldFlags::POD)], alloc);
    let nz_new = pack_raw_layout(
        "NonZeroTest",
        LayoutFlags::NONE,
        &[
            ("x", ty_u32, 4, 4, FieldFlags::POD),
            ("nn", TypeLayoutId::const_from_name("NonNull<u8>"), 8, 8, FieldFlags::NONE),
        ],
        alloc,
    );
    let nz_res = diff_raw_layout_planted(&nz_old, &nz_new, &NoConverters, alloc, plant);
    if !matches!(nz_res, Err(HotReloadRefused::AddedFieldNeedsDefault { .. })) {
        return Err(Broken::Oracle(HotPatchBroken::AddedNonZeroableNeedsDefault));
    }

    // ------------------------------------------------------------------------
    // Part D: `HotPatchSession` Slot-Patch, FnSigHash, Inlining & Code-Page Quiescence
    // Catches: `SkipFnSigCheck`, `SkipInlinedCallerCheck`, `MutateSlotsOnFailedReload`, `RetireActiveCodePage`
    // ------------------------------------------------------------------------
    let ty_u64 = TypeLayoutId::of_prim(PrimTy::U64);
    let sig_a = FnSigHash::from_types("Rust", &[ty_u32], ty_u32, false);
    let sig_a_bad = FnSigHash::from_types("Rust", &[ty_u64], ty_u32, false);
    let sig_b = FnSigHash::from_types("Rust", &[ty_u32], ty_u64, false);

    let mut session = HotPatchSession::new(HotPatchLimits::SHIPPED, alloc);
    let page_a0 = session
        .register_slot(SlotId(1), "fn_a", sig_a, ContentId([1u8; 32]), 64, &[])
        .map_err(|e| Broken::Oracle(HotPatchBroken::HarnessError { context: "reg a", error: Some(e) }))?;
    let _page_b0 = session
        .register_slot(SlotId(2), "fn_b", sig_b, ContentId([2u8; 32]), 96, &[SlotId(1)])
        .map_err(|e| Broken::Oracle(HotPatchBroken::HarnessError { context: "reg b", error: Some(e) }))?;
    session
        .register_state(StateId(1), nz_old)
        .map_err(|e| Broken::Oracle(HotPatchBroken::HarnessError { context: "reg st", error: Some(e) }))?;

    // D1. FnSigHash mismatch MUST be refused.
    let mut bad_sig_delta = ReloadDelta::new_in(alloc);
    bad_sig_delta
        .push_fn_patch(SlotId(1), "fn_a", sig_a_bad, ContentId([0xAA; 32]), 64, &[])
        .map_err(|e| Broken::Oracle(HotPatchBroken::HarnessError { context: "push bad_sig", error: Some(e) }))?;
    if !matches!(
        session.plan_reload_planted(&bad_sig_delta, &NoConverters, alloc, plant),
        Err(HotReloadRefused::SignatureChanged { .. })
    ) {
        return Err(Broken::Oracle(HotPatchBroken::FnSigMismatchMustBeRefused));
    }

    // D2. Editing `fn_a` without invalidating inliner `fn_b` MUST be refused.
    let mut stale_caller_delta = ReloadDelta::new_in(alloc);
    stale_caller_delta
        .push_fn_patch(SlotId(1), "fn_a", sig_a, ContentId([0xBB; 32]), 64, &[])
        .map_err(|e| Broken::Oracle(HotPatchBroken::HarnessError { context: "push stale", error: Some(e) }))?;
    if !matches!(
        session.plan_reload_planted(&stale_caller_delta, &NoConverters, alloc, plant),
        Err(HotReloadRefused::StaleInlinedCaller { .. })
    ) {
        return Err(Broken::Oracle(HotPatchBroken::InlinedCallerMustBeInvalidated));
    }

    // D3. Valid fn patches paired with a failing state update MUST leave live slots 100% untouched!
    let mut partial_fail = ReloadDelta::new_in(alloc);
    partial_fail
        .push_fn_patch(SlotId(1), "fn_a", sig_a, ContentId([0xCC; 32]), 64, &[])
        .map_err(|e| Broken::Oracle(HotPatchBroken::HarnessError { context: "push p1", error: Some(e) }))?;
    partial_fail
        .push_fn_patch(SlotId(2), "fn_b", sig_b, ContentId([0xDD; 32]), 96, &[SlotId(1)])
        .map_err(|e| Broken::Oracle(HotPatchBroken::HarnessError { context: "push p2", error: Some(e) }))?;
    // Type change on `x` (u32 -> u64) with NoConverters -> refused!
    let bad_state = pack_raw_layout(
        "NonZeroTest",
        LayoutFlags::NONE,
        &[("x", ty_u64, 8, 8, FieldFlags::POD)],
        alloc,
    );
    partial_fail
        .push_state_update(StateLayoutUpdate { state_id: StateId(1), new_layout: bad_state })
        .map_err(|e| Broken::Oracle(HotPatchBroken::HarnessError {
            context: "state update",
            error: Some(e),
        }))?;
    let fail_res = session.plan_reload_planted(&partial_fail, &NoConverters, alloc, plant);
    if fail_res.is_ok()
        || session.slot(SlotId(1)).map(|s| s.code_hash) != Some(ContentId([1u8; 32]))
        || session.slot(SlotId(2)).map(|s| s.code_hash) != Some(ContentId([2u8; 32]))
        || session.current_epoch() != GenEpoch(0)
    {
        return Err(Broken::Oracle(HotPatchBroken::FailedReloadLeavesLiveSlotsUntouched));
    }

    // D4. Active caller frames prevent premature code-page retirement!
    // Keep the issuing session available to release outstanding pins on any oracle failure.
    let mut pinned = LinearGuard::new(
        (&mut session, cap::Vec::<crate::CallerFrameToken<Alloc<'_>>>::new()),
        move |(session, frames)| frames.drop_with_fn(&alloc, |token| {
            session.exit_frame(token).expect("release pinned frame");
        }),
    );
    let (session, held_frames) = &mut *pinned;
    // Reserve before acquiring any pins so a failed growth cannot strand a token.
    with alloc = alloc { held_frames.reserve(active_frames_to_hold) };
    for _ in 0..active_frames_to_hold {
        let tok = session
            .enter_slot_frame(SlotId(1))
            .map_err(|e| Broken::Oracle(HotPatchBroken::HarnessError { context: "enter", error: Some(e) }))?;
        with alloc = alloc { held_frames.push(tok) };
    }

    let mut ok_delta = ReloadDelta::new_in(alloc);
    ok_delta
        .push_fn_patch(SlotId(1), "fn_a", sig_a, ContentId([0x11; 32]), 72, &[])
        .map_err(|e| Broken::Oracle(HotPatchBroken::HarnessError { context: "push ok1", error: Some(e) }))?;
    ok_delta
        .push_fn_patch(SlotId(2), "fn_b", sig_b, ContentId([0x22; 32]), 100, &[SlotId(1)])
        .map_err(|e| Broken::Oracle(HotPatchBroken::HarnessError { context: "push ok2", error: Some(e) }))?;
    let batch = session
        .plan_reload_planted(&ok_delta, &NoConverters, alloc, plant)
        .map_err(|e| Broken::Oracle(HotPatchBroken::HarnessError { context: "ok_reload", error: Some(e) }))?;

    // Check `page_a0` was NOT retired while `held_frames` are still active!
    let retired_a0_early = batch.actions().iter().any(|act| {
        matches!(act, PatchAction::RetireCodePage { page_id, .. } if *page_id == page_a0)
    });
    if retired_a0_early {
        return Err(Broken::Oracle(HotPatchBroken::NoRetireWhileCallerActive));
    }

    // Drain frames one by one; only after the LAST frame exits may `page_a0` retire!
    while let Some(tok) = held_frames.pop() {
        let remaining = held_frames.len();
        session
            .exit_frame(tok)
            .map_err(|(e, _token)| Broken::Oracle(HotPatchBroken::HarnessError {
                context: "exit",
                error: Some(e),
            }))?;
        let reclaimed = session
            .reclaim_quiescent_pages_planted(alloc, plant)
            .map_err(|e| Broken::Oracle(HotPatchBroken::HarnessError { context: "reclaim", error: Some(e) }))?;
        let retired_now = reclaimed.actions().iter().any(|act| {
            matches!(act, PatchAction::RetireCodePage { page_id, .. } if *page_id == page_a0)
        });
        if remaining > 0 && retired_now {
            return Err(Broken::Oracle(HotPatchBroken::NoRetireWhileCallerActive));
        }
        if remaining == 0 && !retired_now {
            return Err(Broken::Oracle(HotPatchBroken::HarnessError {
                context: "expected page_a0 to retire once active_callers reached 0",
                error: None,
            }));
        }
    }

    Ok(())
}

/// Rule 43 (`dst-not-review`): 256-seed DST proving raw-layout multi-generation migration,
/// rollback-safe drops, ABI `FnSigHash` checks, inlined-caller invalidation, and code-page
/// epoch quiescence across all 8 planted bugs.
#[test]
fn dst_controls_catch_all_eight_hot_patch_plants() {
    blaze_sim::controls(Config::cases(256), run_hot_patch_dst);
}

#[test]
fn raw_layout_from_type_reflect_derives_zero_copy_v1_to_v2_migration() {
    use blaze_data::{FieldDesc as ReflectFieldDesc, TypeReflect, TypeTag};

    #[repr(C)]
    struct TenantSliceV1 {
        tick: u64,
        score: u32,
        active: bool,
    }

    #[repr(C)]
    struct TenantSliceV2 {
        active: bool,
        score: u32,
        tick: u64,
        bonus: u32,
    }

    const TR_V1: TypeReflect = TypeReflect::of::<TenantSliceV1>(
        "TenantSlice",
        0,
        &[
            ReflectFieldDesc::of::<u64>("tick", 0, core::mem::offset_of!(TenantSliceV1, tick), "u64", TypeTag::U64),
            ReflectFieldDesc::of::<u32>("score", 1, core::mem::offset_of!(TenantSliceV1, score), "u32", TypeTag::U32),
            ReflectFieldDesc::of::<bool>("active", 2, core::mem::offset_of!(TenantSliceV1, active), "bool", TypeTag::Bool),
        ],
    );
    const TR_V2: TypeReflect = TypeReflect::of::<TenantSliceV2>(
        "TenantSlice",
        0,
        &[
            ReflectFieldDesc::of::<bool>("active", 0, core::mem::offset_of!(TenantSliceV2, active), "bool", TypeTag::Bool),
            ReflectFieldDesc::of::<u32>("score", 1, core::mem::offset_of!(TenantSliceV2, score), "u32", TypeTag::U32),
            ReflectFieldDesc::of::<u64>("tick", 2, core::mem::offset_of!(TenantSliceV2, tick), "u64", TypeTag::U64),
            ReflectFieldDesc::of::<u32>("bonus", 3, core::mem::offset_of!(TenantSliceV2, bonus), "u32", TypeTag::U32),
        ],
    );

    let h = heap();
    let a = h.alloc();
    let v1 = RawStructLayout::from_type_reflect(&TR_V1, LayoutFlags::POD, FieldFlags::POD.union(FieldFlags::ZEROABLE), a)
        .expect("v1 layout");
    let v2 = RawStructLayout::from_type_reflect(&TR_V2, LayoutFlags::POD, FieldFlags::POD.union(FieldFlags::ZEROABLE), a)
        .expect("v2 layout");

    let plan = diff_raw_layout(&v1, &v2, &NoConverters, a).expect("v1 -> v2 raw plan");
    assert_eq!(plan.ops().len(), 4);
}
