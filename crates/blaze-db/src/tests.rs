//! Comprehensive unit, integration, causal index, time-travel, differential-oracle, and
//! crash/torn-write DST tests (with `blaze-sim` planted-bug controls) for `blaze-db`.

use core::fmt;

use blaze_own::planted::NoPlant;
use blaze_own::testing::TestHeap;
use blaze_own::{Box, Vec};
use blaze_sim::{Broken, Config, Tape, check, controls, plants};
use blaze_sql::desc::{Storage, ValueRef};
use blaze_sql::schema::{Column, Schema, Table};
use bstd::storage::{
    BatchDone, Block4K, BlockBatchReq, BlockDriver, BlockSyncReq, BlockTrimReq, IoOp, Lba,
    SimBlockVol, StorageError,
};

use crate::btree::{self, KeyBound};
use crate::error::DbError;
use crate::pager::{DriverRef, PageRef, Pager, PagerCommitPhase, PagerPlant, TimeTravelVolume};
use crate::plan::{AccessKind, JoinStrategy};
use crate::record::{
    Value, cmp_value_ref_total, decode_sort_key, encode_composite_index_key, encode_sort_key,
    f64_to_i64, i64_to_f64, split_composite_index_key,
};
use crate::{Database, ParamBind, TxState};

// ============================================================================
// Test Schemas (Reusing `blaze-sql::schema` directly)
// ============================================================================

fn users_table() -> Table<'static> {
    Table {
        name: "users",
        columns: &[
            Column {
                name: "id",
                storage: Storage::Integer,
                rust: Storage::Integer.plain(),
                nullable: false,
                primary_key: true,
            },
            Column {
                name: "name",
                storage: Storage::Text,
                rust: Storage::Text.plain(),
                nullable: false,
                primary_key: false,
            },
            Column {
                name: "dept",
                storage: Storage::Text,
                rust: Storage::Text.plain(),
                nullable: true,
                primary_key: false,
            },
            Column {
                name: "score",
                storage: Storage::Integer,
                rust: Storage::Integer.plain(),
                nullable: false,
                primary_key: false,
            },
            Column {
                name: "active",
                storage: Storage::Boolean,
                rust: Storage::Boolean.plain(),
                nullable: false,
                primary_key: false,
            },
        ],
    }
}

fn orders_table() -> Table<'static> {
    Table {
        name: "orders",
        columns: &[
            Column {
                name: "id",
                storage: Storage::Integer,
                rust: Storage::Integer.plain(),
                nullable: false,
                primary_key: true,
            },
            Column {
                name: "user_id",
                storage: Storage::Integer,
                rust: Storage::Integer.plain(),
                nullable: false,
                primary_key: false,
            },
            Column {
                name: "amount",
                storage: Storage::Real,
                rust: Storage::Real.plain(),
                nullable: false,
                primary_key: false,
            },
            Column {
                name: "tag",
                storage: Storage::Blob,
                rust: Storage::Blob.plain(),
                nullable: true,
                primary_key: false,
            },
        ],
    }
}

fn with_shop_schema<R>(f: impl FnOnce(&Schema<'_>) -> R) -> R {
    let u = users_table();
    let o = orders_table();
    let tables = [&u, &o];
    let schema = Schema { tables: &tables };
    f(&schema)
}

fn boxed_sim<const BLOCKS: usize, const UNSYNCED: usize>(
    alloc: TestHeap,
) -> Box<SimBlockVol<BLOCKS, UNSYNCED>, TestHeap> {
    Box::new_in(SimBlockVol::<BLOCKS, UNSYNCED>::new(), alloc)
}

// ============================================================================
// 1. Order-Preserving Sort Keys & Exact Numeric Conversions
// ============================================================================

#[test]
fn sort_key_roundtrip_and_total_order() {
    let alloc = TestHeap;

    let samples: &[ValueRef<'static>] = &[
        ValueRef::Null,
        ValueRef::Boolean(false),
        ValueRef::Boolean(true),
        ValueRef::Integer(i64::MIN),
        ValueRef::Integer(-1_000_000),
        ValueRef::Integer(-1),
        ValueRef::Integer(0),
        ValueRef::Integer(1),
        ValueRef::Integer(1_000_000),
        ValueRef::Integer(i64::MAX),
        ValueRef::Real(-1.0e100),
        ValueRef::Real(-1.5),
        ValueRef::Real(-f64::from_bits(1)),
        ValueRef::Real(-0.0),
        ValueRef::Real(0.0),
        ValueRef::Real(f64::from_bits(1)),
        ValueRef::Real(1.5),
        ValueRef::Real(1.0e100),
        ValueRef::Text(""),
        ValueRef::Text("\0"),
        ValueRef::Text("\0a"),
        ValueRef::Text("a"),
        ValueRef::Text("a\0"),
        ValueRef::Text("a\0b"),
        ValueRef::Text("ab"),
        ValueRef::Text("b"),
        ValueRef::Text("αβγ"),
        ValueRef::Blob(&[]),
        ValueRef::Blob(&[0]),
        ValueRef::Blob(&[0, 0]),
        ValueRef::Blob(&[0, 1]),
        ValueRef::Blob(&[1]),
        ValueRef::Blob(&[0xFF]),
    ];

    let mut encoded = Vec::with_capacity_in(samples.len(), alloc);
    for &s in samples {
        let key = encode_sort_key(s, alloc).expect("encode_sort_key");
        let back = decode_sort_key(key.as_slice(), alloc).expect("decode_sort_key");
        assert_eq!(
            cmp_value_ref_total(back.as_value_ref(), s),
            core::cmp::Ordering::Equal,
            "roundtrip mismatch for {s:?}"
        );
        encoded.push(key);
    }

    // Verify byte-lexicographic order equals SQL total order for every pair!
    for i in 0..samples.len() {
        for j in 0..samples.len() {
            let expected = cmp_value_ref_total(samples[i], samples[j]);
            let actual = encoded[i].as_slice().cmp(encoded[j].as_slice());
            assert_eq!(
                actual, expected,
                "order mismatch between {:?} and {:?}",
                samples[i], samples[j]
            );
        }
    }

    // Verify NaN is rejected loudly.
    assert_eq!(encode_sort_key(ValueRef::Real(f64::NAN), alloc), Err(DbError::NonFiniteReal));

    // Verify composite key prefix-free splitting & ordering.
    let k1 = encode_composite_index_key(ValueRef::Text("a\0"), ValueRef::Integer(1), alloc)
        .expect("k1");
    let k2 = encode_composite_index_key(ValueRef::Text("a\0"), ValueRef::Integer(2), alloc)
        .expect("k2");
    let k3 = encode_composite_index_key(ValueRef::Text("a\0b"), ValueRef::Integer(0), alloc)
        .expect("k3");
    assert!(k1.as_slice() < k2.as_slice());
    assert!(k2.as_slice() < k3.as_slice());
    let (_, pk_suffix) = split_composite_index_key(k2.as_slice()).expect("split");
    assert_eq!(decode_sort_key(pk_suffix, alloc).expect("pk"), Value::Int(2));
    let mut malformed = encode_composite_index_key(
        ValueRef::Text("a\0b"), ValueRef::Boolean(true), alloc,
    ).expect("boolean suffix");
    *malformed.as_mut_slice().last_mut().expect("bool") = 2;
    assert!(split_composite_index_key(malformed.as_slice()).is_err());

    // Verify zero-as-cast i64 <-> f64 conversions.
    for v in [i64::MIN, -1_000_000_000_000, -42, -1, 0, 1, 42, (1i64 << 53) - 1, 1i64 << 53] {
        let f = i64_to_f64(v);
        let back = f64_to_i64(f).expect("f64_to_i64");
        assert_eq!(back, v, "exact roundtrip failed for {v}");
    }
    assert_eq!(f64_to_i64(-3.9).expect("trunc"), -3);
    assert_eq!(f64_to_i64(3.9).expect("trunc"), 3);
    assert!(f64_to_i64(f64::NAN).is_err());
    assert!(f64_to_i64(f64::INFINITY).is_err());
}

// ============================================================================
// 2. CoW B+Tree Splits, Coalescing, Range Scans & Persistence
// ============================================================================

#[test]
fn btree_cow_insert_split_delete_coalesce_and_scan() {
    let alloc = TestHeap;
    let mut sim = boxed_sim::<256, 128>(alloc);
    let mut pager = Pager::format(DriverRef(&mut *sim), alloc).expect("format pager");
    pager.begin_tx().expect("begin");

    let mut root = PageRef::EMPTY;
    // Insert 120 rows with ~64-byte values to trigger multi-level leaf + internal splits.
    for i in 0i64..120 {
        let key = encode_sort_key(ValueRef::Integer(i), alloc).expect("key");
        let mut val = Vec::with_capacity_in(64, alloc);
        for b in 0u8..64 {
            val.push(b.wrapping_add(u8::try_from(i % 251).unwrap_or(0)));
        }
        let out = btree::insert(&mut pager, root, key.as_slice(), val.as_slice()).expect("insert");
        assert!(!out.replaced);
        root = out.root_pba;
    }
    assert_eq!(btree::count(&mut pager, root).expect("count"), 120);

    // Range scan [25, 40) -> exact 15 keys 25..=39.
    let lo = encode_sort_key(ValueRef::Integer(25), alloc).expect("lo");
    let hi = encode_sort_key(ValueRef::Integer(40), alloc).expect("hi");
    let ranged = btree::scan_range(
        &mut pager,
        root,
        KeyBound::Included(lo.as_slice()),
        KeyBound::Excluded(hi.as_slice()),
    )
    .expect("scan_range");
    assert_eq!(ranged.len(), 15);
    for (idx, (k, _)) in ranged.iter().enumerate() {
        let expected = 25 + i64::try_from(idx).unwrap_or(0);
        assert_eq!(decode_sort_key(k.as_slice(), alloc).expect("k"), Value::Int(expected));
    }

    // Delete 110 of 120 keys to force underflow coalescing & root collapse!
    for i in 0i64..120 {
        if i % 12 != 0 {
            let key = encode_sort_key(ValueRef::Integer(i), alloc).expect("key");
            let del = btree::delete(&mut pager, root, key.as_slice()).expect("delete");
            assert!(del.deleted);
            root = del.root_pba;
        }
    }
    assert_eq!(btree::count(&mut pager, root).expect("count"), 10);

    // Commit and verify remaining 10 keys survive!
    let _ = pager.commit_tx().expect("commit");
    let remaining = btree::scan_all(&mut pager, root).expect("scan_all");
    assert_eq!(remaining.len(), 10);
    for (idx, (k, _)) in remaining.iter().enumerate() {
        let expected = i64::try_from(idx * 12).unwrap_or(0);
        assert_eq!(decode_sort_key(k.as_slice(), alloc).expect("k"), Value::Int(expected));
    }
}

#[test]
fn internal_splits_and_root_collapse_preserve_the_untouched_leaf_across_reopen() {
    let mut sim = boxed_sim::<64, 32>(TestHeap);
    let mut pager = Pager::format(DriverRef(&mut *sim), TestHeap).expect("format");
    pager.begin_tx().expect("begin");
    // One row per leaf and at most three separators per internal node.
    let mut root = PageRef::EMPTY;
    for i in 0u8..10 {
        root = btree::insert(&mut pager, root, &[i; 1024], &[i; 2500]).expect("insert").root_pba;
    }
    pager.commit_tx().expect("publish splits");
    drop(pager);

    let mut pager = Pager::open(DriverRef(&mut *sim), false, TestHeap).expect("open split tree");
    assert_eq!(btree::count(&mut pager, root).expect("walk all children"), 10);
    let mut survivor = root;
    for _ in 0..2 {
        let node = pager.read_ref(survivor).expect("internal node");
        assert_eq!(node.as_bytes()[4], 2);
        survivor = PageRef::decode(&node.as_bytes()[32..]).expect("leftmost child");
    }
    assert_eq!(pager.read_ref(survivor).expect("leaf").as_bytes()[4], 1);

    pager.begin_tx().expect("begin deletes");
    for i in (1u8..10).rev() {
        let result = btree::delete(&mut pager, root, &[i; 1024]).expect("delete");
        assert!(result.deleted);
        root = result.root_pba;
        assert_eq!(btree::count(&mut pager, root).expect("remaining"), u64::from(i));
    }
    assert_eq!(root, survivor);
    let published = pager.commit_tx().expect("publish collapse");
    assert!(root.txg < published);
    drop(pager);

    let mut pager = Pager::open(DriverRef(&mut *sim), false, TestHeap).expect("open collapsed tree");
    let pages = btree::collect_pages(&mut pager, root).expect("one leaf");
    assert_eq!(pages.as_slice(), &[survivor.pba]);
    let row = btree::get(&mut pager, root, &[0; 1024]).expect("lookup").expect("survivor");
    assert_eq!(row.as_slice(), &[0; 2500]);
}

#[test]
fn interior_leaf_split_and_failed_path_copy_require_atomic_publication() {
    let mut sim = boxed_sim::<8, 16>(TestHeap);
    let mut pager = Pager::format_with_cache(DriverRef(&mut *sim), 1, TestHeap).expect("format");
    pager.begin_tx().expect("begin");
    let left = btree::insert(&mut pager, PageRef::EMPTY, b"a", &[1; 1800]).expect("left");
    let pair = btree::insert(&mut pager, left.root_pba, b"c", &[3; 1800]).expect("right");
    // Neither neighbor fits on a page with b. The new tree needs three leaves and a root.
    let root = btree::insert(&mut pager, pair.root_pba, b"b", &[2; 3000]).expect("split").root_pba;
    pager.commit_tx().expect("commit");
    let middle = btree::scan_range(
        &mut pager, root, KeyBound::Excluded(b"a"), KeyBound::Excluded(b"c"),
    ).expect("exclusive bounds");
    assert_eq!(middle.len(), 1);
    assert_eq!(middle[0].0.as_slice(), b"b");

    // Only one free page remains. The leaf copy succeeds but its parent cannot be staged.
    pager.begin_tx().expect("begin replacement");
    let err = btree::insert(&mut pager, root, b"b", &[4; 3000]).expect_err("parent full");
    assert!(matches!(err, DbError::OutOfSpace { .. }));
    assert_eq!(pager.commit_tx(), Err(err));
    pager.rollback_tx().expect("discard copied leaf");
    assert_eq!(btree::get(&mut pager, root, b"b").unwrap().unwrap().as_slice(), &[2; 3000]);
}

// ============================================================================
// 3. Full SQL CRUD, JOINs, GROUP BY / HAVING, ORDER BY / LIMIT, RETURNING & Reopen
// ============================================================================

#[test]
fn full_sql_crud_joins_aggregates_returning_and_reopen() {
    let alloc = TestHeap;
    let mut sim = boxed_sim::<128, 64>(alloc);

    with_shop_schema(|schema| {
        {
            let mut db = Database::create(DriverRef(&mut *sim), alloc).expect("create db");
            db.create_schema(schema).expect("create_schema");
            db.verify_schema(schema).expect("verify_schema");

            // Multi-row INSERT with RETURNING + escaped quotes & blob hex literals.
            let ins = db
                .query_sql(
                    schema,
                    "insert into users (id, name, dept, score, active) values \
                     (1, 'Alice', 'eng', 95, true), \
                     (2, 'Bob''s', 'eng', 80, true), \
                     (3, 'Cara', 'sales', 90, false), \
                     (4, 'Dan', null, 70, true) \
                     returning id, upper(name) as uname",
                    &[],
                )
                .expect("insert users");
            assert_eq!(ins.changed_rows, 4);
            assert_eq!(ins.rows.len(), 4);
            assert_eq!(
                ins.rows[1].get(1).expect("col1").as_value_ref(),
                ValueRef::Text("BOB'S")
            );

            // Duplicate PK refused loudly!
            let dup = db.query_sql(
                schema,
                "insert into users (id, name, dept, score, active) values (1, 'Dup', 'eng', 1, true)",
                &[],
            );
            assert_eq!(dup.unwrap_err(), DbError::DuplicatePrimaryKey);

            // Insert orders (including blob hex literal x'deadbeef').
            let ins_ord = db
                .query_sql(
                    schema,
                    "insert into orders (id, user_id, amount, tag) values \
                     (10, 1, 100.5, x'deadbeef'), \
                     (11, 1, 49.5, null), \
                     (12, 2, 25.0, x'0102')",
                    &[],
                )
                .expect("insert orders");
            assert_eq!(ins_ord.changed_rows, 3);

            // INNER JOIN (equi-join -> HashJoin!).
            let joined = db
                .query_sql(
                    schema,
                    "select u.name, o.amount from users as u \
                     inner join orders as o on u.id = o.user_id \
                     where o.amount >= 40.0 \
                     order by o.amount desc",
                    &[],
                )
                .expect("inner join");
            assert_eq!(joined.plan.join_strategy, JoinStrategy::HashJoin);
            assert_eq!(joined.rows.len(), 2);
            assert_eq!(joined.rows[0].get(0).unwrap().as_value_ref(), ValueRef::Text("Alice"));
            assert_eq!(joined.rows[0].get(1).unwrap().as_value_ref(), ValueRef::Real(100.5));
            assert_eq!(joined.rows[1].get(1).unwrap().as_value_ref(), ValueRef::Real(49.5));

            // LEFT JOIN preserves unmatched users with NULL amount!
            let left = db
                .query_sql(
                    schema,
                    "select u.id, coalesce(o.amount, 0.0) as amt from users as u \
                     left join orders as o on u.id = o.user_id \
                     where u.id >= 3 \
                     order by u.id asc",
                    &[],
                )
                .expect("left join");
            assert_eq!(left.rows.len(), 2);
            assert_eq!(left.rows[0].get(0).unwrap().as_value_ref(), ValueRef::Integer(3));
            assert_eq!(left.rows[0].get(1).unwrap().as_value_ref(), ValueRef::Real(0.0));
            assert_eq!(left.rows[1].get(0).unwrap().as_value_ref(), ValueRef::Integer(4));
            assert_eq!(left.rows[1].get(1).unwrap().as_value_ref(), ValueRef::Real(0.0));

            // GROUP BY + COUNT / SUM / AVG / MIN / MAX + HAVING + ORDER BY!
            let grouped = db
                .query_sql(
                    schema,
                    "select dept, count(*) as n, sum(score) as total, avg(score) as mean, \
                     min(score) as lo, max(score) as hi \
                     from users \
                     where dept is not null \
                     group by dept \
                     having count(*) >= 2 \
                     order by total desc",
                    &[],
                )
                .expect("group by");
            assert_eq!(grouped.rows.len(), 1);
            assert_eq!(grouped.rows[0].get(0).unwrap().as_value_ref(), ValueRef::Text("eng"));
            assert_eq!(grouped.rows[0].get(1).unwrap().as_value_ref(), ValueRef::Integer(2));
            assert_eq!(grouped.rows[0].get(2).unwrap().as_value_ref(), ValueRef::Integer(175));
            assert_eq!(grouped.rows[0].get(3).unwrap().as_value_ref(), ValueRef::Real(87.5));
            assert_eq!(grouped.rows[0].get(4).unwrap().as_value_ref(), ValueRef::Integer(80));
            assert_eq!(grouped.rows[0].get(5).unwrap().as_value_ref(), ValueRef::Integer(95));

            // Parameterized IN $ids + LIKE + DISTINCT + LIMIT/OFFSET.
            let ids = [ValueRef::Integer(1), ValueRef::Integer(3), ValueRef::Integer(4)];
            let q = db
                .query_sql(
                    schema,
                    "select distinct name from users \
                     where id in $ids and name like $pat \
                     order by name asc limit 2 offset 0",
                    &[ParamBind::list("ids", &ids), ParamBind::scalar("pat", ValueRef::Text("%a%"))],
                )
                .expect("in param + like");
            assert_eq!(q.rows.len(), 2);
            assert_eq!(q.rows[0].get(0).unwrap().as_value_ref(), ValueRef::Text("Cara"));
            assert_eq!(q.rows[1].get(0).unwrap().as_value_ref(), ValueRef::Text("Dan"));

            // UPDATE ... RETURNING + DELETE ... RETURNING.
            let upd = db
                .query_sql(
                    schema,
                    "update users set score = score + 5 where id = 2 returning id, score",
                    &[],
                )
                .expect("update");
            assert_eq!(upd.changed_rows, 1);
            assert_eq!(upd.plan.uses_index, true);
            assert_eq!(upd.plan.access, AccessKind::PkPointGet);
            assert_eq!(upd.rows[0].get(1).unwrap().as_value_ref(), ValueRef::Integer(85));

            let del = db
                .query_sql(schema, "delete from users where id = 4 returning id", &[])
                .expect("delete");
            assert_eq!(del.changed_rows, 1);
            assert_eq!(del.rows[0].get(0).unwrap().as_value_ref(), ValueRef::Integer(4));
        }

        // Reopen on the exact same SimBlockVol and verify durable state!
        let mut reopened = Database::open(DriverRef(&mut *sim), alloc).expect("reopen db");
        reopened.verify_schema(schema).expect("verify_schema after reopen");
        let after = reopened
            .query_sql(schema, "select id, score from users order by id asc", &[])
            .expect("select after reopen");
        assert_eq!(after.rows.len(), 3);
        assert_eq!(after.rows[0].get(0).unwrap().as_value_ref(), ValueRef::Integer(1));
        assert_eq!(after.rows[1].get(1).unwrap().as_value_ref(), ValueRef::Integer(85));
        assert_eq!(after.rows[2].get(0).unwrap().as_value_ref(), ValueRef::Integer(3));
    });
}

// ============================================================================
// 4. Secondary Index Seek Causal Assertion (Rule 23!)
// ============================================================================

#[test]
fn secondary_index_seek_causal_assertion() {
    let alloc = TestHeap;
    let mut sim = boxed_sim::<256, 64>(alloc);

    with_shop_schema(|schema| {
        let mut db = Database::create(DriverRef(&mut *sim), alloc).expect("create db");
        db.create_schema(schema).expect("create_schema");

        // Populate 60 rows inside one CoW transaction.
        {
            let mut tx = db.begin().expect("begin");
            for i in 1i64..=60 {
                let name = if i % 2 == 0 { "even" } else { "odd" };
                let _ = tx
                    .query_sql(
                        schema,
                        "insert into users (id, name, dept, score, active) values ($id, $name, 'eng', $score, true)",
                        &[
                            ParamBind::scalar("id", ValueRef::Integer(i)),
                            ParamBind::scalar("name", ValueRef::Text(name)),
                            ParamBind::scalar("score", ValueRef::Integer(i * 10)),
                        ],
                    )
                    .expect("insert");
            }
            let _ = tx.commit().expect("commit 60 rows");
        }

        // Before creating secondary index: query on `score` MUST use SeqScan and scan all 60 rows.
        let before = db
            .query_sql(schema, "select id from users where score = 350", &[])
            .expect("seq scan");
        assert!(!before.plan.uses_index);
        assert_eq!(before.plan.access, AccessKind::SeqScan);
        assert_eq!(before.stats.rows_scanned, 60);
        assert_eq!(before.rows.len(), 1);
        assert_eq!(before.rows[0].get(0).unwrap().as_value_ref(), ValueRef::Integer(35));

        // Create & backfill secondary index on `users(score)`.
        db.create_index("idx_users_score", "users", "score", false)
            .expect("create_index");

        // Point get through secondary index: plan.uses_index == true AND rows_scanned == 1!
        let pt = db
            .query_sql(schema, "select id from users where score = 350", &[])
            .expect("index point get");
        assert!(pt.plan.uses_index, "expected secondary index to be used");
        assert!(!pt.plan.uses_pk);
        assert_eq!(pt.plan.access, AccessKind::IndexPointGet);
        assert_eq!(pt.stats.rows_scanned, 1);
        assert_eq!(pt.rows.len(), 1);
        assert_eq!(pt.rows[0].get(0).unwrap().as_value_ref(), ValueRef::Integer(35));

        // Range scan through secondary index: score BETWEEN 200 AND 240 -> 5 rows scanned (not 60!).
        let rng = db
            .query_sql(
                schema,
                "select id, score from users where score between 200 and 240 order by score asc",
                &[],
            )
            .expect("index range scan");
        assert!(rng.plan.uses_index);
        assert_eq!(rng.plan.access, AccessKind::IndexRangeScan);
        assert_eq!(rng.stats.rows_scanned, 5);
        assert_eq!(rng.rows.len(), 5);
        assert_eq!(rng.rows[0].get(0).unwrap().as_value_ref(), ValueRef::Integer(20));
        assert_eq!(rng.rows[4].get(0).unwrap().as_value_ref(), ValueRef::Integer(24));

        // Verify secondary index stays in sync on UPDATE & DELETE!
        let _ = db
            .query_sql(schema, "update users set score = 9999 where id = 35", &[])
            .expect("update indexed col");
        let old_lookup = db
            .query_sql(schema, "select id from users where score = 350", &[])
            .expect("old lookup");
        assert!(old_lookup.plan.uses_index);
        assert!(old_lookup.rows.is_empty());
        let new_lookup = db
            .query_sql(schema, "select id from users where score = 9999", &[])
            .expect("new lookup");
        assert!(new_lookup.plan.uses_index);
        assert_eq!(new_lookup.rows.len(), 1);
        assert_eq!(new_lookup.rows[0].get(0).unwrap().as_value_ref(), ValueRef::Integer(35));
    });
}

// ============================================================================
// 5. Transaction Rollback & CoW Time-Travel Historical SQL Snapshots
// ============================================================================

#[test]
fn rollback_and_time_travel_sql_snapshots() {
    let alloc = TestHeap;
    let mut backing = boxed_sim::<256, 64>(alloc);
    let mut vol =
        TimeTravelVolume::format(DriverRef(&mut *backing), 64).ok().expect("time travel vol");

    with_shop_schema(|schema| {
        let snap1;
        let snap2;
        {
            let mut db = Database::create(DriverRef(&mut vol), alloc).expect("create db");
            db.create_schema(schema).expect("create_schema");
            let _ = db
                .query_sql(
                    schema,
                    "insert into users (id, name, dept, score, active) values (1, 'v1', 'eng', 10, true)",
                    &[],
                )
                .expect("insert v1");

            // Rollback leaves database completely unchanged.
            {
                let mut tx = db.begin().expect("begin");
                let _ = tx
                    .query_sql(schema, "update users set name = 'aborted', score = 999 where id = 1", &[])
                    .expect("uncommitted update");
                tx.rollback().expect("rollback");
            }
            let check1 = db
                .query_sql(schema, "select name, score from users where id = 1", &[])
                .expect("select after rollback");
            assert_eq!(check1.rows[0].get(0).unwrap().as_value_ref(), ValueRef::Text("v1"));
            assert_eq!(check1.rows[0].get(1).unwrap().as_value_ref(), ValueRef::Integer(10));
        }

        // Capture O(1) historical snapshot 1 on the canonical `bstd::storage::TimeTravelVolume`.
        snap1 = vol.checkpoint(b"v1", 1_000, 0).ok().expect("snapshot 1");

        // Mutate in generation 2 and capture snapshot 2.
        {
            let mut db = Database::open(DriverRef(&mut vol), alloc).expect("open v2");
            let _ = db
                .query_sql(
                    schema,
                    "update users set name = 'v2', score = 200 where id = 1",
                    &[],
                )
                .expect("update v2");
            let _ = db
                .query_sql(
                    schema,
                    "insert into users (id, name, dept, score, active) values (2, 'new', 'ops', 50, false)",
                    &[],
                )
                .expect("insert 2");
        }
        snap2 = vol.checkpoint(b"v2", 2_000, 0).ok().expect("snapshot 2");

        // Time-travel read-only SQL queries against BOTH historical snapshots!
        let view1 = vol.open_at(snap1).ok().expect("open snap1");
        let mut db_t1 = Database::open_readonly(view1, alloc).expect("open_readonly snap1");
        let r1 = db_t1
            .query_sql(schema, "select id, name, score from users order by id asc", &[])
            .expect("query snap1");
        assert_eq!(r1.rows.len(), 1);
        assert_eq!(r1.rows[0].get(1).unwrap().as_value_ref(), ValueRef::Text("v1"));
        assert_eq!(r1.rows[0].get(2).unwrap().as_value_ref(), ValueRef::Integer(10));

        // Writes against read-only time-travel snapshot are loudly refused!
        let write_err = db_t1.query_sql(schema, "delete from users where id = 1", &[]);
        assert_eq!(write_err.unwrap_err(), DbError::ReadOnlyVolume);

        let view2 = vol.open_at(snap2).ok().expect("open snap2");
        let mut db_t2 = Database::open_readonly(view2, alloc).expect("open_readonly snap2");
        let r2 = db_t2
            .query_sql(schema, "select id, name, score from users order by id asc", &[])
            .expect("query snap2");
        assert_eq!(r2.rows.len(), 2);
        assert_eq!(r2.rows[0].get(1).unwrap().as_value_ref(), ValueRef::Text("v2"));
        assert_eq!(r2.rows[1].get(1).unwrap().as_value_ref(), ValueRef::Text("new"));
    });
}

// ============================================================================
// 6. Differential Oracle Test (`Database<SimBlockVol>` vs Independent `RefDb`)
// ============================================================================

#[derive(Clone, PartialEq, Eq, Debug)]
struct RefUser {
    id: i64,
    name: &'static str,
    dept: Option<&'static str>,
    score: i64,
    active: bool,
}

/// Independent pure in-memory reference table evaluator (zero shared pager/B+Tree/planner code).
struct RefUsers {
    rows: Vec<RefUser, TestHeap>,
}

impl RefUsers {
    fn new(alloc: TestHeap) -> Self {
        Self { rows: Vec::new_in(alloc) }
    }

    fn insert(&mut self, row: RefUser) -> bool {
        if self.rows.iter().any(|r| r.id == row.id) {
            return false;
        }
        self.rows.push(row);
        true
    }

    fn update_score(&mut self, id: i64, new_score: i64) -> u64 {
        let mut n = 0u64;
        for r in self.rows.as_mut_slice() {
            if r.id == id {
                r.score = new_score;
                n += 1;
            }
        }
        n
    }

    fn delete_id(&mut self, id: i64) -> u64 {
        let before = self.rows.len();
        self.rows.retain(|r| r.id != id);
        u64::try_from(before - self.rows.len()).unwrap_or(0)
    }

    fn select_score_range(
        &self,
        lo: i64,
        hi: i64,
        alloc: TestHeap,
    ) -> Vec<(i64, &'static str, Option<&'static str>, i64), TestHeap> {
        let mut out = Vec::new_in(alloc);
        for r in self.rows.as_slice() {
            if r.score >= lo && r.score <= hi {
                out.push((r.id, r.name, r.dept, r.score));
            }
        }
        out.as_mut_slice().sort_unstable_by(|a, b| a.3.cmp(&b.3).then_with(|| a.0.cmp(&b.0)));
        out
    }

    fn sum_active_score(&self) -> (i64, Option<i64>) {
        let mut cnt = 0i64;
        let mut sum = 0i64;
        for r in self.rows.as_slice() {
            if r.active {
                cnt += 1;
                sum += r.score;
            }
        }
        if cnt == 0 { (0, None) } else { (cnt, Some(sum)) }
    }
}

#[derive(Debug)]
enum OracleBroken {
    Mismatch(&'static str),
}

impl fmt::Display for OracleBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            OracleBroken::Mismatch(msg) => f.write_str(msg),
        }
    }
}

#[test]
fn differential_oracle_randomized_sql_workload() {
    let names = ["alice", "bob", "cara", "dan"];
    let depts = [Some("eng"), Some("sales"), None];

    check(Config::cases(32), |tape: &Tape| -> Result<(), Broken<OracleBroken>> {
        let alloc = TestHeap;
        let mut sim = boxed_sim::<128, 64>(alloc);
        let mut ref_db = RefUsers::new(alloc);

        with_shop_schema(|schema| {
            {
                let mut db = Database::create(DriverRef(&mut *sim), alloc)
                    .map_err(|_| Broken::Oracle(OracleBroken::Mismatch("create failed")))?;
                db.create_schema(schema)
                    .map_err(|_| Broken::Oracle(OracleBroken::Mismatch("create_schema failed")))?;
                db.create_index("idx_score", "users", "score", false)
                    .map_err(|_| Broken::Oracle(OracleBroken::Mismatch("create_index failed")))?;

                let steps = 6 + usize::try_from(tape.below(18, "steps")).unwrap_or(0);
                for _ in 0..steps {
                    let op = tape.below(5, "op");
                    let id = i64::try_from(1 + tape.below(12, "id")).unwrap_or(1);
                    match op {
                        0 | 1 => {
                            // INSERT
                            let name = names[tape.index(names.len(), "name")];
                            let dept = depts[tape.index(depts.len(), "dept")];
                            let score = i64::try_from(tape.below(50, "score")).unwrap_or(0);
                            let active = tape.coin("active");
                            let dept_ref = match dept {
                                Some(d) => ValueRef::Text(d),
                                None => ValueRef::Null,
                            };
                            let db_res = db.query_sql(
                                schema,
                                "insert into users (id, name, dept, score, active) \
                                 values ($id, $name, $dept, $score, $active)",
                                &[
                                    ParamBind::scalar("id", ValueRef::Integer(id)),
                                    ParamBind::scalar("name", ValueRef::Text(name)),
                                    ParamBind::scalar("dept", dept_ref),
                                    ParamBind::scalar("score", ValueRef::Integer(score)),
                                    ParamBind::scalar("active", ValueRef::Boolean(active)),
                                ],
                            );
                            let ref_ok = ref_db.insert(RefUser { id, name, dept, score, active });
                            match (db_res, ref_ok) {
                                (Ok(r), true) if r.changed_rows == 1 => {}
                                (Err(DbError::DuplicatePrimaryKey), false) => {}
                                (Ok(_), _) | (Err(_), _) => {
                                    return Err(Broken::Oracle(OracleBroken::Mismatch(
                                        "INSERT diverged from reference oracle",
                                    )));
                                }
                            }
                        }
                        2 => {
                            // UPDATE score by PK
                            let new_score = i64::try_from(tape.below(50, "new_score")).unwrap_or(0);
                            let db_res = db
                                .query_sql(
                                    schema,
                                    "update users set score = $s where id = $id",
                                    &[
                                        ParamBind::scalar("s", ValueRef::Integer(new_score)),
                                        ParamBind::scalar("id", ValueRef::Integer(id)),
                                    ],
                                )
                                .map_err(|_| {
                                    Broken::Oracle(OracleBroken::Mismatch("UPDATE error"))
                                })?;
                            let ref_changed = ref_db.update_score(id, new_score);
                            if db_res.changed_rows != ref_changed {
                                return Err(Broken::Oracle(OracleBroken::Mismatch(
                                    "UPDATE changed_rows diverged",
                                )));
                            }
                        }
                        3 => {
                            // DELETE by PK
                            let db_res = db
                                .query_sql(
                                    schema,
                                    "delete from users where id = $id",
                                    &[ParamBind::scalar("id", ValueRef::Integer(id))],
                                )
                                .map_err(|_| {
                                    Broken::Oracle(OracleBroken::Mismatch("DELETE error"))
                                })?;
                            let ref_changed = ref_db.delete_id(id);
                            if db_res.changed_rows != ref_changed {
                                return Err(Broken::Oracle(OracleBroken::Mismatch(
                                    "DELETE changed_rows diverged",
                                )));
                            }
                        }
                        _ => {
                            // Indexed range SELECT + aggregate parity check
                            let a = i64::try_from(tape.below(50, "lo")).unwrap_or(0);
                            let b = i64::try_from(tape.below(50, "hi")).unwrap_or(0);
                            let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
                            let db_res = db
                                .query_sql(
                                    schema,
                                    "select id, name, dept, score from users \
                                     where score between $lo and $hi \
                                     order by score asc, id asc",
                                    &[
                                        ParamBind::scalar("lo", ValueRef::Integer(lo)),
                                        ParamBind::scalar("hi", ValueRef::Integer(hi)),
                                    ],
                                )
                                .map_err(|_| {
                                    Broken::Oracle(OracleBroken::Mismatch("SELECT range error"))
                                })?;
                            if !db_res.plan.uses_index {
                                return Err(Broken::Oracle(OracleBroken::Mismatch(
                                    "expected secondary index on score BETWEEN",
                                )));
                            }
                            let expected = ref_db.select_score_range(lo, hi, alloc);
                            if db_res.rows.len() != expected.len() {
                                return Err(Broken::Oracle(OracleBroken::Mismatch(
                                    "SELECT range row count diverged",
                                )));
                            }
                            for (row, &(eid, ename, edept, escore)) in
                                db_res.rows.as_slice().iter().zip(expected.as_slice().iter())
                            {
                                let edept_ref = match edept {
                                    Some(d) => ValueRef::Text(d),
                                    None => ValueRef::Null,
                                };
                                if row.get(0).map(Value::as_value_ref)
                                    != Some(ValueRef::Integer(eid))
                                    || row.get(1).map(Value::as_value_ref)
                                        != Some(ValueRef::Text(ename))
                                    || row.get(2).map(Value::as_value_ref) != Some(edept_ref)
                                    || row.get(3).map(Value::as_value_ref)
                                        != Some(ValueRef::Integer(escore))
                                {
                                    return Err(Broken::Oracle(OracleBroken::Mismatch(
                                        "SELECT range row value diverged",
                                    )));
                                }
                            }
                        }
                    }
                }
            }

            // Reopen from SimBlockVol and verify aggregate parity with RefUsers!
            let mut reopened = Database::open(DriverRef(&mut *sim), alloc)
                .map_err(|_| Broken::Oracle(OracleBroken::Mismatch("reopen failed")))?;
            let agg = reopened
                .query_sql(
                    schema,
                    "select count(*), sum(score) from users where active = true",
                    &[],
                )
                .map_err(|_| Broken::Oracle(OracleBroken::Mismatch("agg select failed")))?;
            let (exp_cnt, exp_sum) = ref_db.sum_active_score();
            let got_cnt = agg.rows.first().and_then(|r| r.get(0)).map(Value::as_value_ref);
            let got_sum = agg.rows.first().and_then(|r| r.get(1)).map(Value::as_value_ref);
            let exp_sum_ref = match exp_sum {
                Some(s) => ValueRef::Integer(s),
                None => ValueRef::Null,
            };
            if got_cnt != Some(ValueRef::Integer(exp_cnt)) || got_sum != Some(exp_sum_ref) {
                return Err(Broken::Oracle(OracleBroken::Mismatch(
                    "aggregate parity diverged after reopen",
                )));
            }
            Ok(())
        })
    });
}

// ============================================================================
// 7. Crash & Torn-Write Recovery DST + Planted-Bug Control (Rule 43)
// ============================================================================

#[derive(Debug)]
enum CrashBroken {
    CorruptionAfterCrash { step: usize, detail: &'static str },
    AtomicityViolated { step: usize },
}

impl fmt::Display for CrashBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            CrashBroken::CorruptionAfterCrash { step, detail } => {
                write!(f, "corruption after crash at step {step}: {detail}")
            }
            CrashBroken::AtomicityViolated { step } => {
                write!(f, "atomicity violated after crash at step {step}")
            }
        }
    }
}

plants! {
    impl PagerPlant breaks CrashBroken {
        None,
        SkipPreSuperblockSync => CrashBroken::CorruptionAfterCrash { .. },
    }
}

fn read_all_scores<D: BlockDriver>(
    db: &mut Database<D, TestHeap>,
    schema: &Schema<'_>,
) -> Result<Vec<(i64, i64), TestHeap>, DbError> {
    let alloc = TestHeap;
    let res = db.query_sql(schema, "select id, score from users order by id asc", &[])?;
    let mut out = Vec::with_capacity_in(res.rows.len(), alloc);
    for row in res.rows.as_slice() {
        let Some(Value::Int(id)) = row.get(0) else {
            return Err(DbError::CorruptRecord { reason: "expected int id" });
        };
        let Some(Value::Int(score)) = row.get(1) else {
            return Err(DbError::CorruptRecord { reason: "expected int score" });
        };
        out.push((*id, *score));
    }
    Ok(out)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Fault {
    None,
    DataWrite,
    SuperblockWrite,
    Sync(u8),
    Trim,
}

struct FaultInjectDriver<D> {
    inner: D,
    fault: Fault,
}

impl<D: BlockDriver> BlockDriver for FaultInjectDriver<D> {
    fn capacity_blocks(&self) -> u64 {
        self.inner.capacity_blocks()
    }

    fn read_block(&self, lba: Lba, dst: &mut Block4K) -> Result<(), StorageError> {
        self.inner.read_block(lba, dst)
    }

    fn execute_batch<const CAP: usize>(
        &mut self,
        req: BlockBatchReq<CAP>,
        slots: &mut [Block4K],
    ) -> Result<BatchDone, StorageError> {
        let mut superblock = false;
        let mut has_data_write = false;
        for op in req.batch().as_slice() {
            match op {
                IoOp::Write { lba, .. } if *lba == Lba(0) || *lba == Lba(1) => superblock = true,
                IoOp::Write { .. } => has_data_write = true,
                IoOp::Read { .. } | IoOp::Trim { .. } => {}
            }
        }
        if superblock && self.fault == Fault::SuperblockWrite {
            let _ = req.into_batch();
            return Err(StorageError::OutOfSpace);
        }
        // Fail after staging the data to exercise rollback with outstanding writes.
        let done = self.inner.execute_batch(req, slots)?;
        if has_data_write && self.fault == Fault::DataWrite {
            return Err(StorageError::OutOfSpace);
        }
        Ok(done)
    }

    fn execute_sync(&mut self, req: BlockSyncReq) -> Result<(), StorageError> {
        if let Fault::Sync(n) = self.fault {
            if n <= 1 {
                req.consume();
                return Err(StorageError::OutOfSpace);
            }
            self.fault = Fault::Sync(n - 1);
        }
        self.inner.execute_sync(req)
    }

    fn execute_trim(&mut self, req: BlockTrimReq) -> Result<u32, StorageError> {
        if self.fault == Fault::Trim {
            let _ = req.into_parts();
            return Err(StorageError::OutOfSpace);
        }
        self.inner.execute_trim(req)
    }
}

const INSERT_SECOND: &str =
    "insert into users (id, name, dept, score, active) values (2, 'b', 'eng', 20, true)";

fn seeded_db<D: BlockDriver>(
    driver: D,
    schema: &Schema<'_>,
) -> Database<FaultInjectDriver<D>, TestHeap> {
    let driver = FaultInjectDriver { inner: driver, fault: Fault::None };
    let mut db = Database::create(driver, TestHeap).expect("format");
    db.create_schema(schema).expect("schema");
    db.query_sql(
        schema,
        "insert into users (id, name, dept, score, active) values (1, 'a', 'eng', 10, true)",
        &[],
    )
    .expect("seed");
    db
}

// Replace just one durable page, keeping its original checksum and the entire
// current parent path intact. Always reopen afterwards to bypass warm caches.
fn replay_page(
    sim: &mut SimBlockVol<12, 16>,
    old: PageRef,
    saved: &Block4K,
    live: PageRef,
) -> DbError {
    assert_eq!(old.pba, live.pba);
    assert!(old.txg < live.txg);
    sim.write_unsynced(Lba(live.pba), saved).map_err(DbError::from).expect("replay");
    sim.sync_platter().map_err(DbError::from).expect("persist replay");
    DbError::CorruptGeneration { page: live.pba, expected: live.txg, actual: old.txg }
}

#[derive(Clone, Copy, Debug)]
enum ReplayTarget {
    Table,
    Index,
    Catalog,
    Continuation,
    Bitmap,
}

impl ReplayTarget {
    fn reference<D: BlockDriver>(self, db: &mut Database<D, TestHeap>) -> PageRef {
        let sb = db.pager.committed_superblock();
        match self {
            Self::Table => db.catalog().find_table("users").expect("users").1.root_pba,
            Self::Index => db.catalog().indexes[0].root_pba,
            Self::Catalog => sb.catalog_root_pba,
            Self::Continuation => {
                let head = db.pager.read_ref(sb.catalog_root_pba).expect("catalog head");
                let next = PageRef::decode(&head.as_bytes()[32..]).expect("chain link");
                assert_ne!(next, PageRef::EMPTY);
                next
            }
            Self::Bitmap => sb.free_bitmap_pba,
        }
    }
}

#[test]
fn v2_superblock_preserves_full_width_references_and_rejects_v1() {
    let txg = u64::from(u32::MAX) + 5;
    let mut sb = crate::Superblock {
        version: crate::SUPERBLOCK_VERSION,
        txg,
        catalog_root_pba: PageRef { pba: 3, txg: txg - 1, tag: u64::MAX },
        free_bitmap_pba: PageRef { pba: 2, txg, tag: 1234 },
        next_page: 4,
        schema_hash: [7; 32],
        page_count: 12,
    };
    assert_eq!(sb.version, 2);
    assert_eq!(crate::Superblock::verify_and_decode(txg & 1, &sb.encode()), Ok(sb));
    sb.version = 1;
    assert!(matches!(
        crate::Superblock::verify_and_decode(txg & 1, &sb.encode()),
        Err(DbError::CorruptSuperblock { reason: "unsupported superblock version", .. }),
    ));
}

#[test]
fn same_lba_replay_of_catalog_chain_bitmap_table_and_secondary_index_roots() {
    with_shop_schema(|schema| {
        for target in [
            ReplayTarget::Table,
            ReplayTarget::Index,
            ReplayTarget::Catalog,
            ReplayTarget::Continuation,
            ReplayTarget::Bitmap,
        ] {
            // Two superblocks and two sets of five pages. A long index name
            // puts the index root in the second catalog page. Each UPDATE
            // rewrites all five pages, forcing reuse after two commits.
            let mut sim = boxed_sim::<12, 16>(TestHeap);
            let mut db = seeded_db(DriverRef(&mut *sim), schema);
            let name = [b'i'; 4020];
            db.create_index(core::str::from_utf8(&name).unwrap(), "users", "score", false)
                .expect("index");
            let update = "update users set score = $score where id = 1";
            let set_score = |score| ParamBind::scalar("score", ValueRef::Integer(score));
            db.query_sql(schema, update, &[set_score(11)]).expect("first full rewrite");
            let old = target.reference(&mut db);
            let saved = db.pager.read_ref(old).expect("save committed image");
            db.query_sql(schema, update, &[set_score(12)]).expect("retire old pages");
            db.query_sql(schema, update, &[set_score(13)]).expect("reuse old pages");
            let live = target.reference(&mut db);
            let lookup = "select id from users where score = 13";
            let result = db.query_sql(schema, lookup, &[]).expect("clean lookup");
            assert_eq!(result.plan.access, AccessKind::IndexPointGet);
            assert_eq!(result.rows.len(), 1);
            drop(db);

            let expected = replay_page(&mut *sim, old, &saved, live);
            let reopened = Database::open(DriverRef(&mut *sim), TestHeap);
            let actual = match target {
                ReplayTarget::Catalog | ReplayTarget::Continuation | ReplayTarget::Bitmap => {
                    reopened.err()
                }
                ReplayTarget::Table | ReplayTarget::Index => {
                    let mut db = reopened.expect("intact metadata");
                    db.query_sql(schema, lookup, &[]).err()
                }
            };
            assert_eq!(actual, Some(expected), "{target:?}");
        }
    });
}

#[test]
fn same_lba_child_replay_rejected_on_lookup_scan_and_path_copy() {
    let mut sim = boxed_sim::<12, 16>(TestHeap);
    let mut pager = Pager::format(DriverRef(&mut *sim), TestHeap).expect("format");
    pager.begin_tx().expect("begin");
    let leaf = btree::insert(&mut pager, PageRef::EMPTY, b"a", &[0; 2500]).expect("left");
    let mut root = btree::insert(&mut pager, leaf.root_pba, b"b", &[1; 2500])
        .expect("split")
        .root_pba;
    pager.commit_tx().expect("publish split");

    // Only the left path changes. The right child must remain readable
    // with its original, older generation throughout.
    let mut replace_left = |value: u8| {
        pager.begin_tx().expect("begin update");
        root = btree::insert(&mut pager, root, b"a", &[value; 2500]).expect("update").root_pba;
        pager.commit_tx().expect("publish path");
        let parent = pager.read_ref(root).expect("internal node");
        let child = PageRef::decode(&parent.as_bytes()[32..]).expect("left child");
        let image = pager.read_ref(child).expect("child image");
        (child, image)
    };
    let (old, saved) = replace_left(2);
    replace_left(3);
    let (live, _) = replace_left(4);
    assert_eq!(btree::count(&mut pager, root).unwrap(), 2);
    drop(pager);

    let expected = replay_page(&mut *sim, old, &saved, live);
    let mut pager = Pager::open(DriverRef(&mut *sim), false, TestHeap).expect("reopen");
    assert_eq!(btree::get(&mut pager, root, b"b").unwrap().unwrap().as_slice(), &[1; 2500]);
    assert_eq!(btree::get(&mut pager, root, b"a").err(), Some(expected));
    assert_eq!(btree::scan_all(&mut pager, root).err(), Some(expected));
    assert_eq!(btree::count(&mut pager, root).err(), Some(expected));
    pager.begin_tx().expect("begin path copy");
    assert_eq!(btree::insert(&mut pager, root, b"a", b"new").err(), Some(expected));
    assert_eq!(pager.commit_tx(), Err(expected));
    pager.rollback_tx().expect("discard failed path");
    pager.begin_tx().expect("begin delete");
    assert_eq!(btree::delete(&mut pager, root, b"a").err(), Some(expected));
    pager.rollback_tx().expect("discard failed delete");
}

#[test]
fn dirty_leaf_swap_removal_reuse_and_rollback_preserve_page_identity() {
    let mut sim = boxed_sim::<8, 16>(TestHeap);
    let mut pager = Pager::format(DriverRef(&mut *sim), TestHeap).expect("format");
    pager.begin_tx().expect("begin");
    let first = btree::insert(&mut pager, PageRef::EMPTY, b"k", b"first").unwrap().root_pba;
    let middle = btree::insert(&mut pager, PageRef::EMPTY, b"k", b"middle").unwrap().root_pba;
    let tail = btree::insert(&mut pager, PageRef::EMPTY, b"k", b"tail").unwrap().root_pba;

    // Retiring the middle singleton moves the tail into its dirty slot.
    let deleted = btree::delete(&mut pager, middle, b"k").expect("delete singleton");
    assert!(deleted.deleted);
    assert_eq!(deleted.root_pba, PageRef::EMPTY);
    assert_eq!(btree::get(&mut pager, tail, b"k").unwrap().unwrap().as_slice(), b"tail");
    let reused = btree::insert(&mut pager, PageRef::EMPTY, b"k", b"new").unwrap().root_pba;
    assert_eq!((reused.pba, reused.txg), (middle.pba, middle.txg));
    assert_ne!(reused.tag, middle.tag);
    assert_eq!(
        btree::get(&mut pager, middle, b"k").err(),
        Some(DbError::CorruptPage { page: middle.pba, reason: "parent BLAKE3 tag mismatch" }),
    );
    assert_eq!(btree::get(&mut pager, first, b"k").unwrap().unwrap().as_slice(), b"first");
    assert_eq!(btree::get(&mut pager, tail, b"k").unwrap().unwrap().as_slice(), b"tail");
    assert_eq!(btree::get(&mut pager, reused, b"k").unwrap().unwrap().as_slice(), b"new");
    pager.rollback_tx().expect("discard all dirty slots");

    pager.begin_tx().expect("restart");
    let page = pager.alloc_page().expect("reserve without writing");
    assert_eq!(page, first.pba);
    for stale in [first, tail, reused] {
        assert!(matches!(pager.read_ref(stale), Err(DbError::CorruptPage { .. })));
    }
    assert_eq!(
        pager.prepare_commit().err(),
        Some(DbError::CorruptPage { page, reason: "unwritten allocation" }),
    );
    pager.rollback_tx().expect("discard reservation");
    pager.begin_tx().expect("retry");
    let live = btree::insert(&mut pager, PageRef::EMPTY, b"k", b"live").unwrap().root_pba;
    assert_eq!(live.pba, page);
    pager.commit_tx().expect("publish");
    drop(pager);
    let mut pager = Pager::open(DriverRef(&mut *sim), false, TestHeap).expect("reopen");
    assert_eq!(btree::get(&mut pager, live, b"k").unwrap().unwrap().as_slice(), b"live");

    // The committed image is cached and pinned for rollback, but the active
    // tree must reject its retired reference even before the next publication.
    pager.begin_tx().expect("begin replacement");
    let replacement = btree::insert(&mut pager, live, b"k", b"replacement").unwrap().root_pba;
    assert_eq!(
        btree::get(&mut pager, live, b"k").err(),
        Some(DbError::CorruptPage { page: live.pba, reason: "retired page" })
    );
    assert_eq!(
        btree::get(&mut pager, replacement, b"k").unwrap().unwrap().as_slice(),
        b"replacement"
    );
    pager.rollback_tx().expect("restore original root");
    assert_eq!(btree::get(&mut pager, live, b"k").unwrap().unwrap().as_slice(), b"live");
}

#[test]
fn synced_but_unpublished_page_cannot_replace_same_generation_retry() {
    let mut sim = boxed_sim::<12, 16>(TestHeap);
    let mut pager = Pager::format(DriverRef(&mut *sim), TestHeap).expect("format");
    pager.begin_tx().expect("begin");
    let abandoned = btree::insert(&mut pager, PageRef::EMPTY, b"a", b"old").unwrap().root_pba;
    pager.prepare_commit().expect("freeze");
    assert_eq!(pager.step_commit_phase(NoPlant), Ok(PagerCommitPhase::SyncDataBarrier));
    assert_eq!(pager.step_commit_phase(NoPlant), Ok(PagerCommitPhase::WriteSuperblock));
    drop(pager); // Lost power after data sync, before publishing the superblock.
    let mut saved = Block4K::ZERO;
    sim.read_block(Lba(abandoned.pba), &mut saved).map_err(DbError::from).expect("save");
    let mut pager = Pager::open(DriverRef(&mut *sim), false, TestHeap).expect("recover");
    pager.begin_tx().expect("retry");
    let live = btree::insert(&mut pager, PageRef::EMPTY, b"a", b"new").unwrap().root_pba;
    pager.commit_tx().expect("publish retry");
    assert_eq!((abandoned.pba, abandoned.txg), (live.pba, live.txg));
    assert_ne!(abandoned.tag, live.tag);
    drop(pager);
    sim.write_unsynced(Lba(live.pba), &saved).map_err(DbError::from).expect("replay");
    sim.sync_platter().map_err(DbError::from).expect("persist");
    let mut pager = Pager::open(DriverRef(&mut *sim), false, TestHeap).expect("reopen");
    assert_eq!(
        btree::get(&mut pager, live, b"a").err(),
        Some(DbError::CorruptPage { page: live.pba, reason: "parent BLAKE3 tag mismatch" }),
    );
}

#[test]
fn primary_conflict_probes_refuse_malformed_rows() {
    with_shop_schema(|schema| {
        let mut sim = boxed_sim::<64, 32>(TestHeap);
        let mut db = seeded_db(DriverRef(&mut *sim), schema);
        for sql in [
            INSERT_SECOND,
            "insert into users (name, score, active) values ('b', 20, true)",
            "update users set id = 2 where id = 1",
        ] {
            db.begin_raw().expect("begin");
            let (_, table) = db.catalog.find_table_mut("users").expect("users");
            let key = encode_sort_key(ValueRef::Integer(2), TestHeap).expect("key");
            table.root_pba = btree::insert(&mut db.pager, table.root_pba, key.as_slice(), b"x")
                .expect("plant truncated row").root_pba;
            assert!(matches!(
                db.query_sql_in_raw_tx(schema, sql, &[]),
                Err(DbError::CorruptRecord { .. }),
            ));
        }
    });
}

#[test]
fn unique_scan_refuses_repeated_non_null_prefixes() {
    with_shop_schema(|schema| {
        let mut sim = boxed_sim::<64, 32>(TestHeap);
        let mut db = seeded_db(DriverRef(&mut *sim), schema);
        db.query_sql(schema, INSERT_SECOND, &[]).expect("insert");
        db.query_sql(schema, "update users set score = 10 where id = 2", &[]).expect("update");
        db.create_index("scores", "users", "score", false).expect("index");
        for sql in [
            "select id from users where score = 10",
            "delete from users where id = 1",
        ] {
            db.catalog.indexes[0].unique = true;
            assert_eq!(
                db.query_sql(schema, sql, &[]).err(),
                Some(DbError::CorruptRecord { reason: "duplicate unique index prefix" }),
            );
        }
    });
}

#[test]
fn authenticated_index_cells_must_be_empty_and_reference_real_rows() {
    with_shop_schema(|schema| {
        let mut sim = boxed_sim::<64, 32>(TestHeap);
        let mut db = seeded_db(DriverRef(&mut *sim), schema);
        db.create_index("unique_score", "users", "score", true).expect("index");
        db.begin_raw().expect("begin");
        let ix = &mut db.catalog.indexes[0];
        for (score, id, payload) in [(10, 1, &b"x"[..]), (20, 9, &b""[..])] {
            let key = encode_composite_index_key(
                ValueRef::Integer(score), ValueRef::Integer(id), TestHeap,
            ).expect("key");
            ix.root_pba = btree::insert(&mut db.pager, ix.root_pba, key.as_slice(), payload)
                .expect("plant malformed entry").root_pba;
        }
        let old = db.pager.catalog_root_pba();
        db.catalog.save(&mut db.pager, old).expect("save");
        db.commit_planted(NoPlant).expect("publish");
        drop(db);
        let mut db = Database::open(DriverRef(&mut *sim), TestHeap).expect("open");
        for sql in [
            "select id from users where score = 10",
            "select id from users where score between 9 and 11",
            "delete from users where id = 1",
        ] {
            assert_eq!(
                db.query_sql(schema, sql, &[]).err(),
                Some(DbError::CorruptRecord { reason: "unexpected secondary index payload" }),
            );
        }
        assert_eq!(
            db.query_sql(schema, INSERT_SECOND, &[]).err(),
            Some(DbError::CorruptRecord { reason: "secondary index references a missing primary key" }),
        );
    });
}

#[test]
fn failed_mutations_cannot_publish_partial_rows_or_indexes() {
    with_shop_schema(|schema| {
        let mut sim = boxed_sim::<64, 32>(TestHeap);
        let mut db = seeded_db(DriverRef(&mut *sim), schema);
        let txg = db.txg();
        let mut tx = db.begin().expect("begin");
        tx.create_index("unique_score", "users", "score", true).expect("index");
        let err = tx.query_sql(
            schema,
            "insert into users (name, score, active) values ('b', 20, true), ('c', 10, false)",
            &[],
        ).expect_err("second row conflicts");
        assert_eq!(err, DbError::DuplicateUniqueIndex);
        assert_eq!(tx.commit(), Err(DbError::NoActiveTransaction));
        assert_eq!(db.txg(), txg);
        assert!(db.catalog().indexes.is_empty());
        assert_eq!(read_all_scores(&mut db, schema).unwrap().as_slice(), &[(1, 10)]);

        let mut tx = db.begin().expect("retry");
        tx.query_sql(schema, INSERT_SECOND, &[]).expect("insert");
        tx.query_sql(schema, "update users set score = 10 where id = 2", &[]).expect("update");
        assert_eq!(
            tx.create_index("unique_score", "users", "score", true),
            Err(DbError::DuplicateUniqueIndex),
        );
        assert_eq!(tx.commit(), Err(DbError::NoActiveTransaction));
        db.query_sql(
            schema, "insert into users (name, score, active) values ('b', 20, true)", &[],
        ).expect("generated key after rollback");
        drop(db);
        let mut reopened = Database::open(DriverRef(&mut *sim), TestHeap).expect("reopen");
        assert!(reopened.catalog().indexes.is_empty());
        assert_eq!(read_all_scores(&mut reopened, schema).unwrap().as_slice(), &[(1, 10), (2, 20)]);
    });
}

#[test]
fn reopen_rejects_a_checksummed_superblock_with_the_wrong_schema() {
    with_shop_schema(|schema| {
        let mut sim = boxed_sim::<32, 16>(TestHeap);
        let db = seeded_db(DriverRef(&mut *sim), schema);
        let mut sb = db.pager.committed_superblock();
        drop(db);
        sb.schema_hash[0] ^= 1;
        sim.write_unsynced(Lba(sb.txg & 1), &sb.encode()).map_err(DbError::from).expect("slot");
        sim.sync_platter().map_err(DbError::from).expect("persist");
        assert!(matches!(
            Database::open(DriverRef(&mut *sim), TestHeap),
            Err(DbError::CorruptCatalog { reason: "catalog schema hash mismatch" }),
        ));
    });
}

#[test]
fn open_or_create_preserves_data_after_zeroed_superblocks() {
    let mut sim = boxed_sim::<32, 16>(TestHeap);
    let mut block = Block4K::ZERO;
    block.as_bytes_mut()[0] = 1;
    sim.write_unsynced(Lba(2), &block).map_err(DbError::from).expect("data");
    sim.sync_platter().map_err(DbError::from).expect("persist");
    assert!(Database::open_or_create(DriverRef(&mut *sim), TestHeap).is_err());
    let mut after = Block4K::ZERO;
    sim.read_block(Lba(2), &mut after).map_err(DbError::from).expect("read");
    assert_eq!(after.as_bytes(), block.as_bytes());
}

#[test]
fn trim_failure_keeps_published_pages_and_catalog_through_next_commit_and_crash() {
    with_shop_schema(|schema| {
        for explicit in [false, true] {
            let mut sim = boxed_sim::<32, 16>(TestHeap);
            let mut db = seeded_db(DriverRef(&mut *sim), schema);
            let txg = db.txg() + 1;
            let stats = db.pager_stats();
            db.driver_mut().fault = Fault::Trim;
            let err = if explicit {
                let mut tx = db.begin().expect("begin");
                tx.query_sql(schema, INSERT_SECOND, &[]).expect("insert");
                tx.commit().expect_err("trim")
            } else {
                db.query_sql(schema, INSERT_SECOND, &[]).expect_err("trim")
            };
            assert_eq!(err, DbError::CommittedWithTrimError {
                txg,
                source: StorageError::OutOfSpace,
            });
            assert_eq!(db.txg(), txg);
            assert_eq!(db.pager_stats().commits, stats.commits + 1);
            assert_eq!(db.pager_stats().rollbacks, stats.rollbacks);
            assert!(!db.pager.can_rollback());
            assert!(!db.pager.is_in_tx());
            assert_eq!(db.rollback_raw(), Err(DbError::NoActiveTransaction));
            assert!(matches!(db.pager.tx_state(), TxState::Published { txg: g } if *g == txg));
            let root = db.catalog().find_table("users").expect("users").1.root_pba;
            assert_eq!(db.committed_catalog.find_table("users").expect("users").1.root_pba, root);
            assert_eq!(read_all_scores(&mut db, schema).unwrap().as_slice(), &[(1, 10), (2, 20)]);

            db.driver_mut().fault = Fault::None;
            let sb = db.pager.committed_superblock();
            db.begin_raw().expect("begin next");
            db.query_sql_in_raw_tx(
                schema,
                "insert into users (id, name, dept, score, active) values (3, 'c', 'eng', 30, true)",
                &[],
            )
            .expect("insert third");
            // This fixture has one leaf, one catalog page and one bitmap. All stay pinned.
            let plan = db.prepare_commit().expect("prepare next");
            for &(pba, _) in plan.pages_to_write() {
                let pinned = [root.pba, sb.catalog_root_pba.pba, sb.free_bitmap_pba.pba];
                assert!(!pinned.contains(&pba));
            }
            for phase in [
                PagerCommitPhase::SyncDataBarrier,
                PagerCommitPhase::WriteSuperblock,
                PagerCommitPhase::SyncSuperblock,
                PagerCommitPhase::TrimRetired,
            ] {
                assert_eq!(db.rollback_raw(), Err(DbError::CommitInProgress));
                assert_eq!(db.txg(), txg);
                assert_eq!(db.step_commit_phase(NoPlant), Ok(phase));
            }
            assert_eq!(db.txg(), txg + 1);
            assert_eq!(db.rollback_raw(), Err(DbError::CommitInProgress));
            let next_root = db.catalog().find_table("users").expect("users").1.root_pba;
            assert_ne!(next_root.pba, root.pba);
            assert_eq!(
                db.committed_catalog.find_table("users").expect("users").1.root_pba,
                next_root
            );
            assert_eq!(db.step_commit_phase(NoPlant), Ok(PagerCommitPhase::Done));
            let mut tx = db.begin().expect("begin rollback");
            tx.query_sql(schema, "delete from users where id = 2", &[]).expect("delete");
            tx.rollback().expect("rollback");
            let expected = [(1, 10), (2, 20), (3, 30)];
            assert_eq!(read_all_scores(&mut db, schema).unwrap().as_slice(), &expected);
            drop(db);
            let _ = sim.crash(7);
            let mut db = Database::open(DriverRef(&mut *sim), TestHeap).expect("reopen");
            assert_eq!(db.txg(), txg + 1);
            assert_eq!(read_all_scores(&mut db, schema).unwrap().as_slice(), &expected);
        }
    });
}

#[test]
fn ambiguous_superblock_failure_requires_reopen() {
    with_shop_schema(|schema| {
        // The second sync leaves one pending superblock. Seeds 0 and 2 drop and persist it.
        for (fault, seed, published) in [
            (Fault::SuperblockWrite, 0, false),
            (Fault::Sync(2), 0, false),
            (Fault::Sync(2), 2, true),
        ] {
            let mut sim = boxed_sim::<32, 16>(TestHeap);
            let mut db = seeded_db(DriverRef(&mut *sim), schema);
            let txg = db.txg();
            db.driver_mut().fault = fault;
            let err = db.query_sql(schema, INSERT_SECOND, &[]).expect_err("publication fault");
            assert_eq!(err, DbError::Storage(StorageError::OutOfSpace));
            assert!(matches!(db.pager.tx_state(), TxState::ReopenRequired));
            assert!(!db.pager.can_rollback());
            assert!(db.pager.requires_reopen());
            let refused = DbError::ReopenRequired;
            assert_eq!(db.rollback_raw(), Err(refused));
            assert_eq!(db.begin_raw(), Err(refused));
            assert_eq!(db.verify_schema(schema), Err(refused));
            assert_eq!(read_all_scores(&mut db, schema).err(), Some(refused));
            assert_eq!(db.query_sql(schema, INSERT_SECOND, &[]).err(), Some(refused));
            assert_eq!(db.pager.set_catalog_root(PageRef::EMPTY, [0; 32]), Err(refused));
            assert_eq!(db.pager.alloc_page(), Err(refused));
            assert_eq!(db.pager.retire_page(2), Err(refused));
            assert_eq!(db.pager.write_page(PageRef::EMPTY, Block4K::ZERO), Err(refused));
            assert_eq!(db.pager.read_ref(PageRef::EMPTY).err(), Some(refused));
            assert_eq!(db.prepare_commit().err(), Some(refused));
            assert_eq!(db.step_commit_phase(NoPlant), Err(refused));
            assert_eq!(db.commit_planted(NoPlant), Err(refused));
            drop(db);
            let report = sim.crash(seed);
            assert_eq!(report.persisted, usize::from(published));
            let mut db = Database::open(DriverRef(&mut *sim), TestHeap).expect("reopen");
            assert_eq!(db.txg(), txg + u64::from(published));
            let rows = read_all_scores(&mut db, schema).expect("atomic recovery");
            if published {
                assert_eq!(rows.as_slice(), &[(1, 10), (2, 20)]);
            } else {
                assert_eq!(rows.as_slice(), &[(1, 10)]);
            }
        }

        // Reopen without an intervening crash after a failed superblock sync must flush the
        // selected generation durably so a subsequent power loss cannot lose it.
        let mut sim = boxed_sim::<32, 16>(TestHeap);
        let mut db = seeded_db(DriverRef(&mut *sim), schema);
        let txg = db.txg();
        db.driver_mut().fault = Fault::Sync(2);
        assert_eq!(
            db.query_sql(schema, INSERT_SECOND, &[]).expect_err("sync fault"),
            DbError::Storage(StorageError::OutOfSpace)
        );
        assert!(db.pager.requires_reopen());
        drop(db);
        let mut reopened = Database::open(DriverRef(&mut *sim), TestHeap).expect("reopen sync");
        let reopened_txg = reopened.txg();
        let reopened_rows = read_all_scores(&mut reopened, schema).expect("reopened rows");
        drop(reopened);
        let report = sim.crash(0);
        assert_eq!(report.dropped, 0);
        assert_eq!(report.torn, 0);
        let mut after_crash = Database::open(DriverRef(&mut *sim), TestHeap).expect("post-crash");
        assert_eq!(after_crash.txg(), reopened_txg);
        assert_eq!(after_crash.txg(), txg + 1);
        assert_eq!(
            read_all_scores(&mut after_crash, schema).expect("durable rows").as_slice(),
            reopened_rows.as_slice()
        );
    });
}

#[test]
fn data_write_and_barrier_failures_leave_transaction_rollback_safe() {
    with_shop_schema(|schema| {
        for fault in [Fault::DataWrite, Fault::Sync(1)] {
            let mut sim = boxed_sim::<32, 16>(TestHeap);
            let mut db = seeded_db(DriverRef(&mut *sim), schema);
            let txg = db.txg();
            db.driver_mut().fault = fault;
            db.begin_raw().expect("begin");
            assert_eq!(db.step_commit_phase(NoPlant), Err(DbError::CommitNotPrepared));
            db.query_sql_in_raw_tx(schema, INSERT_SECOND, &[]).expect("insert");
            assert_eq!(db.commit_planted(NoPlant), Err(DbError::Storage(StorageError::OutOfSpace)));
            assert!(matches!(db.pager.tx_state(), TxState::Active));
            assert!(db.pager.can_rollback());
            db.rollback_raw().expect("rollback");
            assert!(matches!(db.pager.tx_state(), TxState::Idle));
            assert_eq!(db.txg(), txg);
            assert_eq!(read_all_scores(&mut db, schema).unwrap().as_slice(), &[(1, 10)]);
            db.driver_mut().fault = Fault::None;
            db.query_sql(schema, INSERT_SECOND, &[]).expect("retry");
            assert_eq!(db.txg(), txg + 1);
            assert_eq!(read_all_scores(&mut db, schema).unwrap().as_slice(), &[(1, 10), (2, 20)]);
        }
    });
}

#[test]
fn crash_and_torn_write_recovery_dst_with_planted_control() {
    controls::<CrashBroken, PagerPlant>(Config::cases(48), |tape: &Tape, plant: PagerPlant| {
        let alloc = TestHeap;
        let mut sim = boxed_sim::<96, 64>(alloc);
        let mut oracle_rows: Vec<(i64, i64), TestHeap> = Vec::new_in(alloc);

        with_shop_schema(|schema| {
            // Format & create schema cleanly first.
            {
                let mut db = Database::create(DriverRef(&mut *sim), alloc).map_err(|_| {
                    Broken::Oracle(CrashBroken::CorruptionAfterCrash {
                        step: 0,
                        detail: "format failed",
                    })
                })?;
                db.create_schema(schema).map_err(|_| {
                    Broken::Oracle(CrashBroken::CorruptionAfterCrash {
                        step: 0,
                        detail: "create_schema failed",
                    })
                })?;
            }

            let tx_count = 4 + usize::try_from(tape.below(8, "tx_count")).unwrap_or(0);
            for step in 0..tx_count {
                let id = i64::try_from(1 + tape.below(6, "row_id")).unwrap_or(1);
                let score = i64::try_from(tape.below(500, "score")).unwrap_or(0);
                // 0 = clean commit, 1 = crash mid-data-batch, 2 = crash pre-barrier,
                // 3 = crash mid-superblock-write (reordering window!), 4 = crash post-sb-pre-trim.
                let mode = tape.below(5, "crash_mode");
                let crash_seed = tape.below(u64::MAX, "crash_seed");

                let prev_oracle = Vec::from_slice_in(oracle_rows.as_slice(), alloc);
                let mut next_oracle = Vec::from_slice_in(oracle_rows.as_slice(), alloc);
                let exists = next_oracle.iter().any(|(k, _)| *k == id);
                if exists {
                    for (k, s) in next_oracle.as_mut_slice() {
                        if *k == id {
                            *s = score;
                        }
                    }
                } else {
                    next_oracle.push((id, score));
                    next_oracle.as_mut_slice().sort_unstable_by_key(|(k, _)| *k);
                }

                // Stage SQL transaction in a raw CoW transaction.
                {
                    let mut db = Database::open(DriverRef(&mut *sim), alloc).map_err(|_| {
                        Broken::Oracle(CrashBroken::CorruptionAfterCrash {
                            step,
                            detail: "open before tx failed",
                        })
                    })?;
                    db.begin_raw().map_err(|_| {
                        Broken::Oracle(CrashBroken::CorruptionAfterCrash {
                            step,
                            detail: "begin_raw failed",
                        })
                    })?;
                    if exists {
                        let _ = db
                            .query_sql_in_raw_tx(
                                schema,
                                "update users set score = $s where id = $id",
                                &[
                                    ParamBind::scalar("s", ValueRef::Integer(score)),
                                    ParamBind::scalar("id", ValueRef::Integer(id)),
                                ],
                            )
                            .map_err(|_| {
                                Broken::Oracle(CrashBroken::CorruptionAfterCrash {
                                    step,
                                    detail: "update in raw tx failed",
                                })
                            })?;
                    } else {
                        let _ = db
                            .query_sql_in_raw_tx(
                                schema,
                                "insert into users (id, name, dept, score, active) \
                                 values ($id, 'u', 'eng', $s, true)",
                                &[
                                    ParamBind::scalar("id", ValueRef::Integer(id)),
                                    ParamBind::scalar("s", ValueRef::Integer(score)),
                                ],
                            )
                            .map_err(|_| {
                                Broken::Oracle(CrashBroken::CorruptionAfterCrash {
                                    step,
                                    detail: "insert in raw tx failed",
                                })
                            })?;
                    }

                    match mode {
                        0 => {
                            let _ = db.commit_planted(plant).map_err(|_| {
                                Broken::Oracle(CrashBroken::CorruptionAfterCrash {
                                    step,
                                    detail: "clean commit failed",
                                })
                            })?;
                        }
                        1 => {
                            // Mid-data-batch partial write + power loss.
                            let prepared = db.prepare_commit().map_err(|_| {
                                Broken::Oracle(CrashBroken::CorruptionAfterCrash {
                                    step,
                                    detail: "prepare failed",
                                })
                            })?;
                            let first = prepared.pages_to_write().first().copied();
                            if let Some((pba, blk)) = first {
                                db.driver_mut().0.write_unsynced(Lba(pba), &blk).map_err(|_| {
                                    Broken::Oracle(CrashBroken::CorruptionAfterCrash {
                                        step,
                                        detail: "partial write_unsynced failed",
                                    })
                                })?;
                            }
                            let _ = db.driver_mut().0.crash(crash_seed);
                        }
                        2 => {
                            // Full data pages written to volatile cache, NO sync, power loss.
                            db.prepare_commit().map_err(|_| {
                                Broken::Oracle(CrashBroken::CorruptionAfterCrash {
                                    step,
                                    detail: "prepare failed",
                                })
                            })?;
                            let _ = db.step_commit_phase(plant).map_err(|_| {
                                Broken::Oracle(CrashBroken::CorruptionAfterCrash {
                                    step,
                                    detail: "phase 1 failed",
                                })
                            })?;
                            let _ = db.driver_mut().0.crash(crash_seed);
                        }
                        3 => {
                            // Data written -> sync barrier (SKIPPED when plant active!) ->
                            // superblock written to volatile cache -> POWER LOSS!
                            db.prepare_commit().map_err(|_| {
                                Broken::Oracle(CrashBroken::CorruptionAfterCrash {
                                    step,
                                    detail: "prepare failed",
                                })
                            })?;
                            let p1 = db.step_commit_phase(plant).map_err(|_| {
                                Broken::Oracle(CrashBroken::CorruptionAfterCrash {
                                    step,
                                    detail: "phase 1 failed",
                                })
                            })?;
                            assert_eq!(p1, PagerCommitPhase::SyncDataBarrier);
                            let p2 = db.step_commit_phase(plant).map_err(|_| {
                                Broken::Oracle(CrashBroken::CorruptionAfterCrash {
                                    step,
                                    detail: "phase 2 failed",
                                })
                            })?;
                            assert_eq!(p2, PagerCommitPhase::WriteSuperblock);
                            let p3 = db.step_commit_phase(plant).map_err(|_| {
                                Broken::Oracle(CrashBroken::CorruptionAfterCrash {
                                    step,
                                    detail: "phase 3 failed",
                                })
                            })?;
                            assert_eq!(p3, PagerCommitPhase::SyncSuperblock);
                            let _ = db.driver_mut().0.crash(crash_seed);
                        }
                        _ => {
                            // Superblock durable -> crash BEFORE trim! MUST recover next_oracle.
                            db.prepare_commit().map_err(|_| {
                                Broken::Oracle(CrashBroken::CorruptionAfterCrash {
                                    step,
                                    detail: "prepare failed",
                                })
                            })?;
                            for _ in 0..4 {
                                let _ = db.step_commit_phase(plant).map_err(|_| {
                                    Broken::Oracle(CrashBroken::CorruptionAfterCrash {
                                        step,
                                        detail: "phase 1..4 failed",
                                    })
                                })?;
                            }
                            let _ = db.driver_mut().0.crash(crash_seed);
                        }
                    }
                }

                // Recover from SimBlockVol after crash and verify full integrity + atomicity!
                let mut recovered = Database::open(DriverRef(&mut *sim), alloc).map_err(|_| {
                    Broken::Oracle(CrashBroken::CorruptionAfterCrash {
                        step,
                        detail: "reopen after crash failed (corrupt superblock/bitmap/catalog)",
                    })
                })?;
                let got_rows = read_all_scores(&mut recovered, schema).map_err(|_| {
                    Broken::Oracle(CrashBroken::CorruptionAfterCrash {
                        step,
                        detail: "B+Tree page corruption detected on scan after crash",
                    })
                })?;

                match mode {
                    0 | 4 => {
                        if got_rows.as_slice() != next_oracle.as_slice() {
                            return Err(Broken::Oracle(CrashBroken::AtomicityViolated { step }));
                        }
                        oracle_rows = next_oracle;
                    }
                    1 | 2 => {
                        if got_rows.as_slice() != prev_oracle.as_slice() {
                            return Err(Broken::Oracle(CrashBroken::AtomicityViolated { step }));
                        }
                        oracle_rows = prev_oracle;
                    }
                    _ => {
                        // Mode 3: mid-superblock-write crash MUST equal either exact prev OR exact next!
                        if got_rows.as_slice() == next_oracle.as_slice() {
                            oracle_rows = next_oracle;
                        } else if got_rows.as_slice() == prev_oracle.as_slice() {
                            oracle_rows = prev_oracle;
                        } else {
                            return Err(Broken::Oracle(CrashBroken::AtomicityViolated { step }));
                        }
                    }
                }
            }
            Ok(())
        })
    });
}
