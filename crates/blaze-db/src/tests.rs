//! Comprehensive unit, integration, causal index, time-travel, differential-oracle, and
//! crash/torn-write DST tests (with `blaze-sim` planted-bug controls) for `blaze-db`.

use core::fmt;

use blaze_own::planted::NoPlant;
use blaze_own::testing::{TestHeap, heap};
use blaze_own::{Alloc, DropWith, LinearGuard, cap, swap_linear};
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
use crate::{Database, ParamBind, TxState, must_err, must_ok, must_some};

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

fn boxed_sim<const BLOCKS: usize, const UNSYNCED: usize>()
    -> cap::Box<SimBlockVol<BLOCKS, UNSYNCED>> using alloc: Alloc<'_> {
    cap::Box::new(SimBlockVol::<BLOCKS, UNSYNCED>::new())
}

// ============================================================================
// 1. Order-Preserving Sort Keys & Exact Numeric Conversions
// ============================================================================

#[test]
fn sort_key_roundtrip_and_total_order() {
    with alloc = heap().alloc() {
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

        let mut encoded = LinearGuard::new(cap::Vec::new(), |keys: cap::Vec<cap::Vec<u8>>| {
            keys.drop_with_alloc_elems(heap().alloc());
        });
        encoded.reserve_exact(samples.len());
        for &s in samples {
            let key = must_ok(encode_sort_key(s), "encode_sort_key");
            let back = must_ok(decode_sort_key(key.as_slice(), TestHeap), "decode_sort_key");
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
        assert!(matches!(encode_sort_key(ValueRef::Real(f64::NAN)), Err(DbError::NonFiniteReal)));

        // Verify composite key prefix-free splitting & ordering.
        let k1 = must_ok(
            encode_composite_index_key(ValueRef::Text("a\0"), ValueRef::Integer(1)),
            "k1",
        );
        let k2 = must_ok(
            encode_composite_index_key(ValueRef::Text("a\0"), ValueRef::Integer(2)),
            "k2",
        );
        let k3 = must_ok(
            encode_composite_index_key(ValueRef::Text("a\0b"), ValueRef::Integer(0)),
            "k3",
        );
        assert!(k1.as_slice() < k2.as_slice());
        assert!(k2.as_slice() < k3.as_slice());
        let (_, pk_suffix) = must_ok(split_composite_index_key(k2.as_slice()), "split");
        assert_eq!(must_ok(decode_sort_key(pk_suffix, TestHeap), "pk"), Value::<TestHeap>::Int(2));
        let mut malformed = must_ok(
            encode_composite_index_key(
                ValueRef::Text("a\0b"), ValueRef::Boolean(true),
            ),
            "boolean suffix",
        );
        *must_some(malformed.as_mut_slice().last_mut(), "bool") = 2;
        assert!(split_composite_index_key(malformed.as_slice()).is_err());

        // Verify zero-as-cast i64 <-> f64 conversions.
        for v in [i64::MIN, -1_000_000_000_000, -42, -1, 0, 1, 42, (1i64 << 53) - 1, 1i64 << 53] {
            let f = i64_to_f64(v);
            let back = must_ok(f64_to_i64(f), "f64_to_i64");
            assert_eq!(back, v, "exact roundtrip failed for {v}");
        }
        assert_eq!(must_ok(f64_to_i64(-3.9), "trunc"), -3);
        assert_eq!(must_ok(f64_to_i64(3.9), "trunc"), 3);
        assert!(f64_to_i64(f64::NAN).is_err());
        assert!(f64_to_i64(f64::INFINITY).is_err());
    }
}

// ============================================================================
// 2. CoW B+Tree Splits, Coalescing, Range Scans & Persistence
// ============================================================================

#[test]
fn btree_cow_insert_split_delete_coalesce_and_scan() {
    with alloc = heap().alloc() {
        let mut sim = boxed_sim::<256, 128>();
        let mut pager = must_ok(Pager::format(DriverRef(&mut *sim), TestHeap), "format pager");
        must_ok(pager.begin_tx(), "begin");

        let mut root = PageRef::EMPTY;
        // Insert 120 rows with ~64-byte values to trigger multi-level leaf + internal splits.
        for i in 0i64..120 {
            let key = must_ok(encode_sort_key(ValueRef::Integer(i)), "key");
            let mut val = [0u8; 64];
            for (b, byte) in (0u8..64).zip(val.iter_mut()) {
                *byte = b.wrapping_add(u8::try_from(i % 251).unwrap_or(0));
            }
            let out = must_ok(btree::insert(&mut pager, root, key.as_slice(), &val), "insert");
            assert!(!out.replaced);
            root = out.root_pba;
        }
        assert_eq!(must_ok(btree::count(&mut pager, root), "count"), 120);

        // Range scan [25, 40) -> exact 15 keys 25..=39.
        let lo = must_ok(encode_sort_key(ValueRef::Integer(25)), "lo");
        let hi = must_ok(encode_sort_key(ValueRef::Integer(40)), "hi");
        let ranged = must_ok(
            btree::scan_range(
                &mut pager,
                root,
                KeyBound::Included(lo.as_slice()),
                KeyBound::Excluded(hi.as_slice()),
            ),
            "scan_range",
        );
        assert_eq!(ranged.len(), 15);
        for (idx, (k, _)) in ranged.iter().enumerate() {
            let expected = 25 + i64::try_from(idx).unwrap_or(0);
            assert_eq!(must_ok(decode_sort_key(k.as_slice(), TestHeap), "k"), Value::<TestHeap>::Int(expected));
        }

        drop(ranged);
        // Delete 110 of 120 keys to force underflow coalescing & root collapse!
        for i in 0i64..120 {
            if i % 12 != 0 {
                let key = must_ok(encode_sort_key(ValueRef::Integer(i)), "key");
                let del = must_ok(btree::delete(&mut pager, root, key.as_slice()), "delete");
                assert!(del.deleted);
                root = del.root_pba;
            }
        }
        assert_eq!(must_ok(btree::count(&mut pager, root), "count"), 10);

        // Commit and verify remaining 10 keys survive!
        must_ok(pager.commit_tx(), "commit");
        let remaining = must_ok(btree::scan_all(&mut pager, root), "scan_all");
        assert_eq!(remaining.len(), 10);
        for (idx, (k, _)) in remaining.iter().enumerate() {
            let expected = i64::try_from(idx * 12).unwrap_or(0);
            assert_eq!(must_ok(decode_sort_key(k.as_slice(), TestHeap), "k"), Value::<TestHeap>::Int(expected));
        }
    }
}

#[test]
fn internal_splits_and_root_collapse_preserve_the_untouched_leaf_across_reopen() {
    with alloc = heap().alloc() {
        let mut sim = boxed_sim::<64, 32>();
        let mut pager = must_ok(Pager::format(DriverRef(&mut *sim), TestHeap), "format");
        must_ok(pager.begin_tx(), "begin");
        // One row per leaf and at most three separators per internal node.
        let mut root = PageRef::EMPTY;
        for i in 0u8..10 {
            root = must_ok(btree::insert(&mut pager, root, &[i; 1024], &[i; 2500]), "insert").root_pba;
        }
        must_ok(pager.commit_tx(), "publish splits");
        drop(pager);

        let mut pager = must_ok(Pager::open(DriverRef(&mut *sim), false, TestHeap), "open split tree");
        assert_eq!(must_ok(btree::count(&mut pager, root), "walk all children"), 10);
        let mut survivor = root;
        for _ in 0..2 {
            let node = must_ok(pager.read_ref(survivor), "internal node");
            assert_eq!(node.as_bytes()[4], 2);
            survivor = must_ok(PageRef::decode(&node.as_bytes()[32..]), "leftmost child");
        }
        assert_eq!(must_ok(pager.read_ref(survivor), "leaf").as_bytes()[4], 1);

        must_ok(pager.begin_tx(), "begin deletes");
        for i in (1u8..10).rev() {
            let result = must_ok(btree::delete(&mut pager, root, &[i; 1024]), "delete");
            assert!(result.deleted);
            root = result.root_pba;
            assert_eq!(must_ok(btree::count(&mut pager, root), "remaining"), u64::from(i));
        }
        assert_eq!(root, survivor);
        let published = must_ok(pager.commit_tx(), "publish collapse");
        assert!(root.txg < published);
        drop(pager);

        let mut pager = must_ok(Pager::open(DriverRef(&mut *sim), false, TestHeap), "open collapsed tree");
        let pages = must_ok(btree::collect_pages(&mut pager, root), "one leaf");
        assert_eq!(pages.as_slice(), &[survivor.pba]);
        let row = must_some(must_ok(btree::get(&mut pager, root, &[0; 1024]), "lookup"), "survivor");
        assert_eq!(row.as_slice(), &[0; 2500]);
    }
}

#[test]
fn interior_leaf_split_and_failed_path_copy_require_atomic_publication() {
    with alloc = heap().alloc() {
        let mut sim = boxed_sim::<8, 16>();
        let mut pager = must_ok(Pager::format_with_cache(DriverRef(&mut *sim), 1, TestHeap), "format");
        must_ok(pager.begin_tx(), "begin");
        let left = must_ok(btree::insert(&mut pager, PageRef::EMPTY, b"a", &[1; 1800]), "left");
        let pair = must_ok(btree::insert(&mut pager, left.root_pba, b"c", &[3; 1800]), "right");
        // Neither neighbor fits on a page with b. The new tree needs three leaves and a root.
        let root = must_ok(btree::insert(&mut pager, pair.root_pba, b"b", &[2; 3000]), "split").root_pba;
        must_ok(pager.commit_tx(), "commit");
        let middle = must_ok(
            btree::scan_range(
                &mut pager, root, KeyBound::Excluded(b"a"), KeyBound::Excluded(b"c"),
            ),
            "exclusive bounds",
        );
        assert_eq!(middle.len(), 1);
        assert_eq!(middle[0].0.as_slice(), b"b");
        drop(middle);

        // Only one free page remains. The leaf copy succeeds but its parent cannot be staged.
        must_ok(pager.begin_tx(), "begin replacement");
        let err = must_err(btree::insert(&mut pager, root, b"b", &[4; 3000]), "parent full");
        assert!(matches!(err, DbError::OutOfSpace { .. }));
        assert_eq!(pager.commit_tx(), Err(err));
        must_ok(pager.rollback_tx(), "discard copied leaf");
        let row = must_some(must_ok(btree::get(&mut pager, root, b"b"), "get"), "row");
        assert_eq!(row.as_slice(), &[2; 3000]);
    }
}

#[test]
fn packed_rows_reject_truncation_excess_counts_and_length_overflow() {
    let valid = b"BZRW01\x02\x00\x04\x01\x00\x00\x00x\x01\x01";
    let row = must_ok(crate::record::decode_row(valid, TestHeap), "text and boolean");
    assert_eq!(row.get(0).map(Value::as_value_ref), Some(ValueRef::Text("x")));
    for end in 0..valid.len() {
        let prefix = must_some(valid.get(..end), "prefix");
        assert!(matches!(
            crate::record::decode_row(prefix, TestHeap),
            Err(DbError::CorruptRecord { .. })
        ));
    }
    for bytes in [
        &b"BZRW01\xff\xff\x00"[..],
        &b"BZRW01\x01\x00\x04\xff\xff\xff\xff"[..],
        &b"BZRW01\x01\x00\x05\xff\xff\xff\xff"[..],
        &b"BZRW01\x01\x00\x00\x00"[..],
    ] {
        assert!(matches!(
            crate::record::decode_row(bytes, TestHeap),
            Err(DbError::CorruptRecord { .. })
        ));
    }
}

#[test]
fn checksummed_tree_rejects_self_edges_and_unbounded_cells() {
    with alloc = heap().alloc() {
        let mut sim = boxed_sim::<16, 16>();
        let mut pager = must_ok(Pager::format(DriverRef(&mut *sim), TestHeap), "format");
        for (kind, count) in [(2, 1), (1, u16::MAX), (1, 1)] {
            must_ok(pager.begin_tx(), "begin");
            let pba = must_ok(pager.alloc_page(), "reserve");
            let txg = pager.active_txg();
            let mut image = Block4K::ZERO;
            let raw = image.as_bytes_mut();
            if kind == 2 {
                // The address cycle must be detected before following the bogus child tag.
                let child = PageRef { pba, txg, tag: 1 };
                must_some(raw.get_mut(32..56), "left child").copy_from_slice(&child.to_le_bytes());
            } else {
                must_some(raw.get_mut(32..36), "cell lengths").fill(0xff);
            }
            let root = btree::finalize_btree_page(&mut image, kind, count, pba, txg);
            must_ok(pager.write_page(root, image), "stage authenticated corruption");
            let err = must_err(btree::count(&mut pager, root), "invalid tree");
            assert!(matches!(err, DbError::CorruptPage { page, .. } if page == pba));
            if kind == 2 {
                assert_eq!(err, DbError::CorruptPage { page: pba, reason: "invalid internal child" });
            }
            assert_eq!(btree::get(&mut pager, root, b"k").err(), Some(err));
            assert_eq!(btree::insert(&mut pager, root, b"k", b"v").err(), Some(err));
            assert_eq!(pager.commit_tx(), Err(err));
            must_ok(pager.rollback_tx(), "discard");
        }
    }
}

#[test]
fn valid_local_separators_cannot_extend_a_lookup_beyond_the_height_limit() {
    with alloc = heap().alloc() {
        let mut sim = boxed_sim::<80, 8>();
        let mut pager = must_ok(Pager::format(DriverRef(&mut *sim), TestHeap), "format");
        must_ok(pager.begin_tx(), "begin");
        let mut root = must_ok(btree::insert(&mut pager, PageRef::EMPTY, &[0], b"x"), "leaf").root_pba;
        for key in 1u8..=32 {
            let right = must_ok(btree::insert(&mut pager, PageRef::EMPTY, &[key], b"y"), "sibling");
            let pba = must_ok(pager.alloc_page(), "reserve");
            let mut image = Block4K::ZERO;
            let raw = image.as_bytes_mut();
            must_some(raw.get_mut(32..56), "left").copy_from_slice(&root.to_le_bytes());
            must_some(raw.get_mut(56..58), "length").copy_from_slice(&1u16.to_le_bytes());
            must_some(raw.get_mut(58..82), "right").copy_from_slice(&right.root_pba.to_le_bytes());
            *must_some(raw.get_mut(82), "separator") = key;
            root = btree::finalize_btree_page(&mut image, 2, 1, pba, pager.active_txg());
            must_ok(pager.write_page(root, image), "stage");
        }
        assert!(matches!(
            btree::get(&mut pager, root, &[0]),
            Err(DbError::CorruptPage { reason: "excessive B+Tree depth", .. })
        ));
        must_ok(pager.rollback_tx(), "discard");
    }
}

// ============================================================================
// 3. Full SQL CRUD, JOINs, GROUP BY / HAVING, ORDER BY / LIMIT, RETURNING & Reopen
// ============================================================================

#[test]
fn full_sql_crud_joins_aggregates_returning_and_reopen() {
    with_shop_schema(|schema| with alloc = heap().alloc() {
        let mut sim = boxed_sim::<128, 64>();

        {
            let mut db = must_ok(Database::create(DriverRef(&mut *sim), TestHeap), "create db");
            must_ok(db.create_schema(schema), "create_schema");
            must_ok(db.verify_schema(schema), "verify_schema");

            // Multi-row INSERT with RETURNING + escaped quotes & blob hex literals.
            let ins = must_ok(
                db.query_sql(
                    schema,
                    "insert into users (id, name, dept, score, active) values \
                     (1, 'Alice', 'eng', 95, true), \
                     (2, 'Bob''s', 'eng', 80, true), \
                     (3, 'Cara', 'sales', 90, false), \
                     (4, 'Dan', null, 70, true) \
                     returning id, upper(name) as uname",
                    &[],
                ),
                "insert users",
            );
            assert_eq!(ins.changed_rows, 4);
            assert_eq!(ins.rows().len(), 4);
            assert_eq!(
                must_some(ins.rows()[1].get(1), "col1").as_value_ref(),
                ValueRef::Text("BOB'S")
            );

            // Duplicate PK refused loudly!
            let dup = db.query_sql(
                schema,
                "insert into users (id, name, dept, score, active) values (1, 'Dup', 'eng', 1, true)",
                &[],
            );
            assert_eq!(must_err(dup, "duplicate key"), DbError::DuplicatePrimaryKey);

            // Insert orders (including blob hex literal x'deadbeef').
            let ins_ord = must_ok(
                db.query_sql(
                    schema,
                    "insert into orders (id, user_id, amount, tag) values \
                     (10, 1, 100.5, x'deadbeef'), \
                     (11, 1, 49.5, null), \
                     (12, 2, 25.0, x'0102')",
                    &[],
                ),
                "insert orders",
            );
            assert_eq!(ins_ord.changed_rows, 3);

            // INNER JOIN (equi-join -> HashJoin!).
            let joined = must_ok(
                db.query_sql(
                    schema,
                    "select u.name, o.amount from users as u \
                     inner join orders as o on u.id = o.user_id \
                     where o.amount >= 40.0 \
                     order by o.amount desc",
                    &[],
                ),
                "inner join",
            );
            assert_eq!(joined.plan.join_strategy, JoinStrategy::HashJoin);
            assert_eq!(joined.rows().len(), 2);
            assert_eq!(
                must_some(joined.rows()[0].get(0), "column 0").as_value_ref(),
                ValueRef::Text("Alice"),
            );
            assert_eq!(
                must_some(joined.rows()[0].get(1), "column 1").as_value_ref(),
                ValueRef::Real(100.5),
            );
            assert_eq!(
                must_some(joined.rows()[1].get(1), "column 1").as_value_ref(),
                ValueRef::Real(49.5),
            );

            // The second join can use the previous join's alias on the left.
            let chained = must_ok(
                db.query_sql(
                    schema,
                    "select buyer.name from users as first_user \
                     inner join orders as o on first_user.id = o.user_id \
                     inner join users as buyer on buyer.id = o.user_id \
                     where o.id = 12",
                    &[],
                ),
                "join through an earlier alias",
            );
            assert_eq!(chained.plan.join_strategy, JoinStrategy::HashJoin);
            assert_eq!(chained.rows().len(), 1);
            assert_eq!(
                must_some(chained.rows()[0].get(0), "user name").as_value_ref(),
                ValueRef::Text("Bob's"),
            );

            // LEFT JOIN preserves unmatched users with NULL amount!
            let left = must_ok(
                db.query_sql(
                    schema,
                    "select u.id, coalesce(o.amount, 0.0) as amt from users as u \
                     left join orders as o on u.id = o.user_id \
                     where u.id >= 3 \
                     order by u.id asc",
                    &[],
                ),
                "left join",
            );
            assert_eq!(left.rows().len(), 2);
            assert_eq!(
                must_some(left.rows()[0].get(0), "column 0").as_value_ref(),
                ValueRef::Integer(3),
            );
            assert_eq!(
                must_some(left.rows()[0].get(1), "column 1").as_value_ref(),
                ValueRef::Real(0.0),
            );
            assert_eq!(
                must_some(left.rows()[1].get(0), "column 0").as_value_ref(),
                ValueRef::Integer(4),
            );
            assert_eq!(
                must_some(left.rows()[1].get(1), "column 1").as_value_ref(),
                ValueRef::Real(0.0),
            );

            // GROUP BY + COUNT / SUM / AVG / MIN / MAX + HAVING + ORDER BY!
            let grouped = must_ok(
                db.query_sql(
                    schema,
                    "select dept, count(*) as n, sum(score) as total, avg(score) as mean, \
                     min(score) as lo, max(score) as hi \
                     from users \
                     where dept is not null \
                     group by dept \
                     having count(*) >= 2 \
                     order by total desc",
                    &[],
                ),
                "group by",
            );
            assert_eq!(grouped.rows().len(), 1);
            assert_eq!(
                must_some(grouped.rows()[0].get(0), "column 0").as_value_ref(),
                ValueRef::Text("eng"),
            );
            assert_eq!(
                must_some(grouped.rows()[0].get(1), "column 1").as_value_ref(),
                ValueRef::Integer(2),
            );
            assert_eq!(
                must_some(grouped.rows()[0].get(2), "column 2").as_value_ref(),
                ValueRef::Integer(175),
            );
            assert_eq!(
                must_some(grouped.rows()[0].get(3), "column 3").as_value_ref(),
                ValueRef::Real(87.5),
            );
            assert_eq!(
                must_some(grouped.rows()[0].get(4), "column 4").as_value_ref(),
                ValueRef::Integer(80),
            );
            assert_eq!(
                must_some(grouped.rows()[0].get(5), "column 5").as_value_ref(),
                ValueRef::Integer(95),
            );

            // Parameterized IN $ids + LIKE + DISTINCT + LIMIT/OFFSET.
            let ids = [ValueRef::Integer(1), ValueRef::Integer(3), ValueRef::Integer(4)];
            let q = must_ok(
                db.query_sql(
                    schema,
                    "select distinct name from users \
                     where id in $ids and name like $pat \
                     order by name asc limit 2 offset 0",
                    &[ParamBind::list("ids", &ids), ParamBind::scalar("pat", ValueRef::Text("%a%"))],
                ),
                "in param + like",
            );
            assert_eq!(q.rows().len(), 2);
            assert_eq!(
                must_some(q.rows()[0].get(0), "column 0").as_value_ref(),
                ValueRef::Text("Cara"),
            );
            assert_eq!(must_some(q.rows()[1].get(0), "column 0").as_value_ref(), ValueRef::Text("Dan"));

            // UPDATE ... RETURNING + DELETE ... RETURNING.
            let upd = must_ok(
                db.query_sql(
                    schema,
                    "update users set score = score + 5 where id = 2 returning id, score",
                    &[],
                ),
                "update",
            );
            assert_eq!(upd.changed_rows, 1);
            assert_eq!(upd.plan.uses_index, true);
            assert_eq!(upd.plan.access, AccessKind::PkPointGet);
            assert_eq!(
                must_some(upd.rows()[0].get(1), "column 1").as_value_ref(),
                ValueRef::Integer(85),
            );

            let del = must_ok(
                db.query_sql(schema, "delete from users where id = 4 returning id", &[]),
                "delete",
            );
            assert_eq!(del.changed_rows, 1);
            assert_eq!(
                must_some(del.rows()[0].get(0), "column 0").as_value_ref(),
                ValueRef::Integer(4),
            );
        }

        // Reopen on the exact same SimBlockVol and verify durable state!
        let mut reopened = must_ok(Database::open(DriverRef(&mut *sim), TestHeap), "reopen db");
        must_ok(reopened.verify_schema(schema), "verify_schema after reopen");
        let after = must_ok(
            reopened.query_sql(schema, "select id, score from users order by id asc", &[]),
            "select after reopen",
        );
        assert_eq!(after.rows().len(), 3);
        assert_eq!(must_some(after.rows()[0].get(0), "column 0").as_value_ref(), ValueRef::Integer(1));
        assert_eq!(must_some(after.rows()[1].get(1), "column 1").as_value_ref(), ValueRef::Integer(85));
        assert_eq!(must_some(after.rows()[2].get(0), "column 0").as_value_ref(), ValueRef::Integer(3));
    });
}

// ============================================================================
// 4. Secondary Index Seek Causal Assertion (Rule 23!)
// ============================================================================

#[test]
fn secondary_index_seek_causal_assertion() {
    with_shop_schema(|schema| with alloc = heap().alloc() {
        let mut sim = boxed_sim::<256, 64>();

        let mut db = must_ok(Database::create(DriverRef(&mut *sim), TestHeap), "create db");
        must_ok(db.create_schema(schema), "create_schema");

        // Populate 60 rows inside one CoW transaction.
        {
            let mut tx = must_ok(db.begin(), "begin");
            for i in 1i64..=60 {
                let name = if i % 2 == 0 { "even" } else { "odd" };
                must_ok(
                    tx.query_sql(
                        schema,
                        "insert into users (id, name, dept, score, active) values ($id, $name, 'eng', $score, true)",
                        &[
                            ParamBind::scalar("id", ValueRef::Integer(i)),
                            ParamBind::scalar("name", ValueRef::Text(name)),
                            ParamBind::scalar("score", ValueRef::Integer(i * 10)),
                        ],
                    ),
                    "insert",
                );
            }
            must_ok(tx.commit(), "commit 60 rows");
        }

        // Before creating secondary index: query on `score` MUST use SeqScan and scan all 60 rows.
        let before = must_ok(
            db.query_sql(schema, "select id from users where score = 350", &[]),
            "seq scan",
        );
        assert!(!before.plan.uses_index);
        assert_eq!(before.plan.access, AccessKind::SeqScan);
        assert_eq!(before.stats.rows_scanned, 60);
        assert_eq!(before.rows().len(), 1);
        assert_eq!(
            must_some(before.rows()[0].get(0), "column 0").as_value_ref(),
            ValueRef::Integer(35),
        );

        // Create & backfill secondary index on `users(score)`.
        must_ok(db.create_index("idx_users_score", "users", "score", false), "create_index");

        // Point get through secondary index: plan.uses_index == true AND rows_scanned == 1!
        let pt = must_ok(
            db.query_sql(schema, "select id from users where score = 350", &[]),
            "index point get",
        );
        assert!(pt.plan.uses_index, "expected secondary index to be used");
        assert!(!pt.plan.uses_pk);
        assert_eq!(pt.plan.access, AccessKind::IndexPointGet);
        assert_eq!(pt.stats.rows_scanned, 1);
        assert_eq!(pt.rows().len(), 1);
        assert_eq!(must_some(pt.rows()[0].get(0), "column 0").as_value_ref(), ValueRef::Integer(35));

        // Range scan through secondary index: score BETWEEN 200 AND 240 -> 5 rows scanned (not 60!).
        let rng = must_ok(
            db.query_sql(
                schema,
                "select id, score from users where score between 200 and 240 order by score asc",
                &[],
            ),
            "index range scan",
        );
        assert!(rng.plan.uses_index);
        assert_eq!(rng.plan.access, AccessKind::IndexRangeScan);
        assert_eq!(rng.stats.rows_scanned, 5);
        assert_eq!(rng.rows().len(), 5);
        assert_eq!(must_some(rng.rows()[0].get(0), "column 0").as_value_ref(), ValueRef::Integer(20));
        assert_eq!(must_some(rng.rows()[4].get(0), "column 0").as_value_ref(), ValueRef::Integer(24));

        // Verify secondary index stays in sync on UPDATE & DELETE!
        must_ok(
            db.query_sql(schema, "update users set score = 9999 where id = 35", &[]),
            "update indexed col",
        );
        let old_lookup = must_ok(
            db.query_sql(schema, "select id from users where score = 350", &[]),
            "old lookup",
        );
        assert!(old_lookup.plan.uses_index);
        assert!(old_lookup.rows().is_empty());
        let new_lookup = must_ok(
            db.query_sql(schema, "select id from users where score = 9999", &[]),
            "new lookup",
        );
        assert!(new_lookup.plan.uses_index);
        assert_eq!(new_lookup.rows().len(), 1);
        assert_eq!(
            must_some(new_lookup.rows()[0].get(0), "column 0").as_value_ref(),
            ValueRef::Integer(35),
        );
    });
}

// ============================================================================
// 5. Transaction Rollback & CoW Time-Travel Historical SQL Snapshots
// ============================================================================

#[test]
fn rollback_and_time_travel_sql_snapshots() {
    with_shop_schema(|schema| with alloc = heap().alloc() {
        let mut backing = boxed_sim::<256, 64>();
        // TimeTravelError implements Debug only in bstd's own tests.
        let error_kind = |err: bstd::storage::TimeTravelError| core::mem::discriminant(&err);
        let mut vol = must_ok(
            TimeTravelVolume::format(DriverRef(&mut *backing), 64).map_err(error_kind),
            "time travel vol",
        );

        let snap1;
        let snap2;
        {
            let mut db = must_ok(Database::create(DriverRef(&mut vol), TestHeap), "create db");
            must_ok(db.create_schema(schema), "create_schema");
            must_ok(
                db.query_sql(
                    schema,
                    "insert into users (id, name, dept, score, active) values (1, 'v1', 'eng', 10, true)",
                    &[],
                ),
                "insert v1",
            );

            // Rollback leaves database completely unchanged.
            {
                let mut tx = must_ok(db.begin(), "begin");
                must_ok(
                    tx.query_sql(schema, "update users set name = 'aborted', score = 999 where id = 1", &[]),
                    "uncommitted update",
                );
                must_ok(tx.rollback(), "rollback");
            }
            let check1 = must_ok(
                db.query_sql(schema, "select name, score from users where id = 1", &[]),
                "select after rollback",
            );
            assert_eq!(
                must_some(check1.rows()[0].get(0), "column 0").as_value_ref(),
                ValueRef::Text("v1"),
            );
            assert_eq!(
                must_some(check1.rows()[0].get(1), "column 1").as_value_ref(),
                ValueRef::Integer(10),
            );
        }

        // Capture O(1) historical snapshot 1 on the canonical `bstd::storage::TimeTravelVolume`.
        snap1 = must_ok(
            vol.checkpoint(b"v1", 1_000, 0).map_err(error_kind),
            "snapshot 1",
        );

        // Mutate in generation 2 and capture snapshot 2.
        {
            let mut db = must_ok(Database::open(DriverRef(&mut vol), TestHeap), "open v2");
            must_ok(
                db.query_sql(
                    schema,
                    "update users set name = 'v2', score = 200 where id = 1",
                    &[],
                ),
                "update v2",
            );
            must_ok(
                db.query_sql(
                    schema,
                    "insert into users (id, name, dept, score, active) values (2, 'new', 'ops', 50, false)",
                    &[],
                ),
                "insert 2",
            );
        }
        snap2 = must_ok(
            vol.checkpoint(b"v2", 2_000, 0).map_err(error_kind),
            "snapshot 2",
        );

        // Time-travel read-only SQL queries against BOTH historical snapshots!
        let view1 = must_ok(
            vol.open_at(snap1).map_err(error_kind),
            "open snap1",
        );
        let mut db_t1 = must_ok(Database::open_readonly(view1, TestHeap), "open_readonly snap1");
        let r1 = must_ok(
            db_t1.query_sql(schema, "select id, name, score from users order by id asc", &[]),
            "query snap1",
        );
        assert_eq!(r1.rows().len(), 1);
        assert_eq!(must_some(r1.rows()[0].get(1), "column 1").as_value_ref(), ValueRef::Text("v1"));
        assert_eq!(must_some(r1.rows()[0].get(2), "column 2").as_value_ref(), ValueRef::Integer(10));

        // Writes against read-only time-travel snapshot are loudly refused!
        let write_err = db_t1.query_sql(schema, "delete from users where id = 1", &[]);
        assert_eq!(must_err(write_err, "read-only write"), DbError::ReadOnlyVolume);

        let view2 = must_ok(
            vol.open_at(snap2).map_err(error_kind),
            "open snap2",
        );
        let mut db_t2 = must_ok(Database::open_readonly(view2, TestHeap), "open_readonly snap2");
        let r2 = must_ok(
            db_t2.query_sql(schema, "select id, name, score from users order by id asc", &[]),
            "query snap2",
        );
        assert_eq!(r2.rows().len(), 2);
        assert_eq!(must_some(r2.rows()[0].get(1), "column 1").as_value_ref(), ValueRef::Text("v2"));
        assert_eq!(must_some(r2.rows()[1].get(1), "column 1").as_value_ref(), ValueRef::Text("new"));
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
#[blaze::linear]
struct RefUsers {
    rows: cap::Vec<RefUser>,
}

impl<'a> DropWith<Alloc<'a>> for RefUsers {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.rows.drop_with(alloc);
    }
}

impl RefUsers {
    fn new() -> Self {
        Self { rows: cap::Vec::new() }
    }

    fn insert(&mut self, row: RefUser) -> bool using alloc: Alloc<'_> {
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
        self.rows.retain_mut(|r| r.id != id);
        u64::try_from(before - self.rows.len()).unwrap_or(0)
    }

    fn select_score_range(
        &self,
        lo: i64,
        hi: i64,
    ) -> cap::Vec<(i64, &'static str, Option<&'static str>, i64)> using alloc: Alloc<'_> {
        let mut out = cap::Vec::new();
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
    Database { operation: &'static str, source: DbError },
    Mismatch(&'static str),
}

fn query_error(operation: &'static str) -> impl FnOnce(DbError) -> Broken<OracleBroken> {
    move |source| Broken::Oracle(OracleBroken::Database { operation, source })
}

impl fmt::Display for OracleBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            OracleBroken::Database { operation, source } => write!(f, "{operation}: {source}"),
            OracleBroken::Mismatch(msg) => f.write_str(msg),
        }
    }
}

#[test]
fn differential_oracle_randomized_sql_workload() {
    let names = ["alice", "bob", "cara", "dan"];
    let depts = [Some("eng"), Some("sales"), None];

    check(Config::cases(32), |tape: &Tape| -> Result<(), Broken<OracleBroken>> {
        with_shop_schema(|schema| with alloc = heap().alloc() {
            let mut sim = boxed_sim::<128, 64>();
            let mut ref_db = RefUsers::new();

            {
                let mut db = Database::create(DriverRef(&mut *sim), TestHeap)
                    .map_err(query_error("create failed"))?;
                db.create_schema(schema)
                    .map_err(query_error("create_schema failed"))?;
                db.create_index("idx_score", "users", "score", false)
                    .map_err(query_error("create_index failed"))?;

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
                                (Err(source), _) => return Err(query_error("INSERT error")(source)),
                                (Ok(_), _) => {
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
                                .map_err(query_error("UPDATE error"))?;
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
                                .map_err(query_error("DELETE error"))?;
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
                                .map_err(query_error("SELECT range error"))?;
                            if !db_res.plan.uses_index {
                                return Err(Broken::Oracle(OracleBroken::Mismatch(
                                    "expected secondary index on score BETWEEN",
                                )));
                            }
                            let expected = ref_db.select_score_range(lo, hi);
                            if db_res.rows().len() != expected.len() {
                                return Err(Broken::Oracle(OracleBroken::Mismatch(
                                    "SELECT range row count diverged",
                                )));
                            }
                            for (row, &(eid, ename, edept, escore)) in
                                db_res.rows().iter().zip(expected.as_slice().iter())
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
            let mut reopened = Database::open(DriverRef(&mut *sim), TestHeap)
                .map_err(query_error("reopen failed"))?;
            let agg = reopened
                .query_sql(
                    schema,
                    "select count(*), sum(score) from users where active = true",
                    &[],
                )
                .map_err(query_error("agg select failed"))?;
            let (exp_cnt, exp_sum) = ref_db.sum_active_score();
            let got_cnt = agg.rows().first().and_then(|r| r.get(0)).map(Value::as_value_ref);
            let got_sum = agg.rows().first().and_then(|r| r.get(1)).map(Value::as_value_ref);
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
    CorruptionAfterCrash { step: usize, detail: &'static str, source: DbError },
    AtomicityViolated { step: usize },
}

fn crash_error(step: usize, detail: &'static str) -> impl FnOnce(DbError) -> Broken<CrashBroken> {
    move |source| Broken::Oracle(CrashBroken::CorruptionAfterCrash { step, detail, source })
}

impl fmt::Display for CrashBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            CrashBroken::CorruptionAfterCrash { step, detail, source } => {
                write!(f, "crash scenario step {step}: {detail}: {source}")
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
) -> Result<cap::Vec<(i64, i64)>, DbError> using alloc: Alloc<'_> {
    let res = db.query_sql(schema, "select id, score from users order by id asc", &[])?;
    let mut out = cap::Vec::new();
    out.try_reserve_exact(res.rows().len())?;
    for row in res.rows() {
        let Some(Value::Int(id)) = row.get(0) else {
            return Err(DbError::CorruptRecord { reason: "expected int id" });
        };
        let Some(Value::Int(score)) = row.get(1) else {
            return Err(DbError::CorruptRecord { reason: "expected int score" });
        };
        out.try_push((*id, *score))?;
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
    let mut db = must_ok(Database::create(driver, TestHeap), "format");
    must_ok(db.create_schema(schema), "schema");
    must_ok(
        db.query_sql(
            schema,
            "insert into users (id, name, dept, score, active) values (1, 'a', 'eng', 10, true)",
            &[],
        ),
        "seed",
    );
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
    must_ok(sim.write_unsynced(Lba(live.pba), saved).map_err(DbError::from), "replay");
    must_ok(sim.sync_platter().map_err(DbError::from), "persist replay");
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
            Self::Table => must_some(db.catalog().find_table("users"), "users").1.root_pba,
            Self::Index => db.catalog().indexes[0].root_pba,
            Self::Catalog => sb.catalog_root_pba,
            Self::Continuation => {
                let head = must_ok(db.pager.read_ref(sb.catalog_root_pba), "catalog head");
                let next = must_ok(PageRef::decode(&head.as_bytes()[32..]), "chain link");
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
    with_shop_schema(|schema| with alloc = heap().alloc() {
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
            let mut sim = boxed_sim::<12, 16>();
            let mut db = seeded_db(DriverRef(&mut *sim), schema);
            let name = [b'i'; 4020];
            let name = must_ok(core::str::from_utf8(&name), "index name");
            must_ok(db.create_index(name, "users", "score", false), "index");
            let update = "update users set score = $score where id = 1";
            let set_score = |score| ParamBind::scalar("score", ValueRef::Integer(score));
            must_ok(db.query_sql(schema, update, &[set_score(11)]), "first full rewrite");
            let old = target.reference(&mut db);
            let saved = must_ok(db.pager.read_ref(old), "save committed image");
            must_ok(db.query_sql(schema, update, &[set_score(12)]), "retire old pages");
            must_ok(db.query_sql(schema, update, &[set_score(13)]), "reuse old pages");
            let live = target.reference(&mut db);
            let lookup = "select id from users where score = 13";
            let result = must_ok(db.query_sql(schema, lookup, &[]), "clean lookup");
            assert_eq!(result.plan.access, AccessKind::IndexPointGet);
            assert_eq!(result.rows().len(), 1);
            drop(db);

            let expected = replay_page(&mut *sim, old, &saved, live);
            let reopened = Database::open(DriverRef(&mut *sim), TestHeap);
            let actual = match target {
                ReplayTarget::Catalog | ReplayTarget::Continuation | ReplayTarget::Bitmap => {
                    reopened.err()
                }
                ReplayTarget::Table | ReplayTarget::Index => {
                    let mut db = must_ok(reopened, "intact metadata");
                    db.query_sql(schema, lookup, &[]).err()
                }
            };
            assert_eq!(actual, Some(expected), "{target:?}");
        }
    });
}

#[test]
fn same_lba_child_replay_rejected_on_lookup_scan_and_path_copy() {
    with alloc = heap().alloc() {
        let mut sim = boxed_sim::<12, 16>();
        let mut pager = must_ok(Pager::format(DriverRef(&mut *sim), TestHeap), "format");
        must_ok(pager.begin_tx(), "begin");
        let leaf = must_ok(btree::insert(&mut pager, PageRef::EMPTY, b"a", &[0; 2500]), "left");
        let mut root = must_ok(btree::insert(&mut pager, leaf.root_pba, b"b", &[1; 2500]), "split")
            .root_pba;
        must_ok(pager.commit_tx(), "publish split");

        // Only the left path changes. The right child must remain readable
        // with its original, older generation throughout.
        let mut replace_left = |value: u8| {
            must_ok(pager.begin_tx(), "begin update");
            root = must_ok(btree::insert(&mut pager, root, b"a", &[value; 2500]), "update").root_pba;
            must_ok(pager.commit_tx(), "publish path");
            let parent = must_ok(pager.read_ref(root), "internal node");
            let child = must_ok(PageRef::decode(&parent.as_bytes()[32..]), "left child");
            let image = must_ok(pager.read_ref(child), "child image");
            (child, image)
        };
        let (old, saved) = replace_left(2);
        replace_left(3);
        let (live, _) = replace_left(4);
        assert_eq!(must_ok(btree::count(&mut pager, root), "count"), 2);
        drop(pager);

        let expected = replay_page(&mut *sim, old, &saved, live);
        let mut pager = must_ok(Pager::open(DriverRef(&mut *sim), false, TestHeap), "reopen");
        let row = must_some(must_ok(btree::get(&mut pager, root, b"b"), "get"), "row");
        assert_eq!(row.as_slice(), &[1; 2500]);
        assert!(matches!(btree::get(&mut pager, root, b"a"), Err(err) if err == expected));
        assert_eq!(btree::scan_all(&mut pager, root).err(), Some(expected));
        assert_eq!(btree::count(&mut pager, root).err(), Some(expected));
        must_ok(pager.begin_tx(), "begin path copy");
        assert_eq!(btree::insert(&mut pager, root, b"a", b"new").err(), Some(expected));
        assert_eq!(pager.commit_tx(), Err(expected));
        must_ok(pager.rollback_tx(), "discard failed path");
        must_ok(pager.begin_tx(), "begin delete");
        assert_eq!(btree::delete(&mut pager, root, b"a").err(), Some(expected));
        must_ok(pager.rollback_tx(), "discard failed delete");
    }
}

#[test]
fn dirty_leaf_swap_removal_reuse_and_rollback_preserve_page_identity() {
    with alloc = heap().alloc() {
        let mut sim = boxed_sim::<8, 16>();
        let mut pager = must_ok(Pager::format(DriverRef(&mut *sim), TestHeap), "format");
        must_ok(pager.begin_tx(), "begin");
        let first = must_ok(btree::insert(&mut pager, PageRef::EMPTY, b"k", b"first"), "insert").root_pba;
        let middle = must_ok(btree::insert(&mut pager, PageRef::EMPTY, b"k", b"middle"), "insert").root_pba;
        let tail = must_ok(btree::insert(&mut pager, PageRef::EMPTY, b"k", b"tail"), "insert").root_pba;

        // Retiring the middle singleton moves the tail into its dirty slot.
        let deleted = must_ok(btree::delete(&mut pager, middle, b"k"), "delete singleton");
        assert!(deleted.deleted);
        assert_eq!(deleted.root_pba, PageRef::EMPTY);
        let row = must_some(must_ok(btree::get(&mut pager, tail, b"k"), "get"), "row");
        assert_eq!(row.as_slice(), b"tail");
        let reused = must_ok(btree::insert(&mut pager, PageRef::EMPTY, b"k", b"new"), "insert").root_pba;
        assert_eq!((reused.pba, reused.txg), (middle.pba, middle.txg));
        assert_ne!(reused.tag, middle.tag);
        assert!(matches!(
            btree::get(&mut pager, middle, b"k"),
            Err(DbError::CorruptPage { page, reason: "parent BLAKE3 tag mismatch" }) if page == middle.pba
        ));
        let row = must_some(must_ok(btree::get(&mut pager, first, b"k"), "get"), "row");
        assert_eq!(row.as_slice(), b"first");
        let row = must_some(must_ok(btree::get(&mut pager, tail, b"k"), "get"), "row");
        assert_eq!(row.as_slice(), b"tail");
        let row = must_some(must_ok(btree::get(&mut pager, reused, b"k"), "get"), "row");
        assert_eq!(row.as_slice(), b"new");
        must_ok(pager.rollback_tx(), "discard all dirty slots");

        must_ok(pager.begin_tx(), "restart");
        let page = must_ok(pager.alloc_page(), "reserve without writing");
        assert_eq!(page, first.pba);
        for stale in [first, tail, reused] {
            assert!(matches!(pager.read_ref(stale), Err(DbError::CorruptPage { .. })));
        }
        assert_eq!(
            pager.prepare_commit().err(),
            Some(DbError::CorruptPage { page, reason: "unwritten allocation" }),
        );
        must_ok(pager.rollback_tx(), "discard reservation");
        must_ok(pager.begin_tx(), "retry");
        let live = must_ok(btree::insert(&mut pager, PageRef::EMPTY, b"k", b"live"), "insert").root_pba;
        assert_eq!(live.pba, page);
        must_ok(pager.commit_tx(), "publish");
        drop(pager);
        let mut pager = must_ok(Pager::open(DriverRef(&mut *sim), false, TestHeap), "reopen");
        let row = must_some(must_ok(btree::get(&mut pager, live, b"k"), "get"), "row");
        assert_eq!(row.as_slice(), b"live");

        // The committed image is cached and pinned for rollback, but the active
        // tree must reject its retired reference even before the next publication.
        must_ok(pager.begin_tx(), "begin replacement");
        let replacement = must_ok(btree::insert(&mut pager, live, b"k", b"replacement"), "insert").root_pba;
        assert!(matches!(
            btree::get(&mut pager, live, b"k"),
            Err(DbError::CorruptPage { page, reason: "retired page" }) if page == live.pba
        ));
        let row = must_some(must_ok(btree::get(&mut pager, replacement, b"k"), "get"), "row");
        assert_eq!(row.as_slice(), b"replacement");
        must_ok(pager.rollback_tx(), "restore original root");
        let row = must_some(must_ok(btree::get(&mut pager, live, b"k"), "get"), "row");
        assert_eq!(row.as_slice(), b"live");
    }
}

#[test]
fn synced_but_unpublished_page_cannot_replace_same_generation_retry() {
    with alloc = heap().alloc() {
        let mut sim = boxed_sim::<12, 16>();
        let mut pager = must_ok(Pager::format(DriverRef(&mut *sim), TestHeap), "format");
        must_ok(pager.begin_tx(), "begin");
        let abandoned = must_ok(btree::insert(&mut pager, PageRef::EMPTY, b"a", b"old"), "insert").root_pba;
        must_ok(pager.prepare_commit(), "freeze");
        assert_eq!(pager.step_commit_phase(NoPlant), Ok(PagerCommitPhase::SyncDataBarrier));
        assert_eq!(pager.step_commit_phase(NoPlant), Ok(PagerCommitPhase::WriteSuperblock));
        drop(pager); // Lost power after data sync, before publishing the superblock.
        let mut saved = Block4K::ZERO;
        must_ok(sim.read_block(Lba(abandoned.pba), &mut saved).map_err(DbError::from), "save");
        let mut pager = must_ok(Pager::open(DriverRef(&mut *sim), false, TestHeap), "recover");
        must_ok(pager.begin_tx(), "retry");
        let live = must_ok(btree::insert(&mut pager, PageRef::EMPTY, b"a", b"new"), "insert").root_pba;
        must_ok(pager.commit_tx(), "publish retry");
        assert_eq!((abandoned.pba, abandoned.txg), (live.pba, live.txg));
        assert_ne!(abandoned.tag, live.tag);
        drop(pager);
        must_ok(sim.write_unsynced(Lba(live.pba), &saved).map_err(DbError::from), "replay");
        must_ok(sim.sync_platter().map_err(DbError::from), "persist");
        let mut pager = must_ok(Pager::open(DriverRef(&mut *sim), false, TestHeap), "reopen");
        assert!(matches!(
            btree::get(&mut pager, live, b"a"),
            Err(DbError::CorruptPage { page, reason: "parent BLAKE3 tag mismatch" }) if page == live.pba
        ));
    }
}

#[test]
fn primary_conflict_probes_refuse_malformed_rows() {
    with_shop_schema(|schema| with alloc = heap().alloc() {
        let mut sim = boxed_sim::<64, 32>();
        let mut db = seeded_db(DriverRef(&mut *sim), schema);
        for sql in [
            INSERT_SECOND,
            "insert into users (name, score, active) values ('b', 20, true)",
            "update users set id = 2 where id = 1",
        ] {
            must_ok(db.begin_raw(), "begin");
            let (_, table) = must_some(db.catalog.find_table_mut("users"), "users");
            let key = must_ok(encode_sort_key(ValueRef::Integer(2)), "key");
            table.root_pba = must_ok(
                btree::insert(&mut db.pager, table.root_pba, key.as_slice(), b"x"),
                "plant truncated row",
            ).root_pba;
            assert!(matches!(
                db.query_sql_in_raw_tx(schema, sql, &[]),
                Err(DbError::CorruptRecord { .. }),
            ));
        }
    });
}

#[test]
fn unique_scan_refuses_repeated_non_null_prefixes() {
    with_shop_schema(|schema| with alloc = heap().alloc() {
        let mut sim = boxed_sim::<64, 32>();
        let mut db = seeded_db(DriverRef(&mut *sim), schema);
        must_ok(db.query_sql(schema, INSERT_SECOND, &[]), "insert");
        must_ok(db.query_sql(schema, "update users set score = 10 where id = 2", &[]), "update");
        must_ok(db.create_index("scores", "users", "score", false), "index");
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
    with_shop_schema(|schema| with alloc = heap().alloc() {
        let mut sim = boxed_sim::<64, 32>();
        let mut db = seeded_db(DriverRef(&mut *sim), schema);
        must_ok(db.create_index("unique_score", "users", "score", true), "index");
        must_ok(db.begin_raw(), "begin");
        let ix = &mut db.catalog.indexes[0];
        for (score, id, payload) in [(10, 1, &b"x"[..]), (20, 9, &b""[..])] {
            let key = must_ok(
                encode_composite_index_key(
                    ValueRef::Integer(score), ValueRef::Integer(id),
                ),
                "key",
            );
            ix.root_pba = must_ok(
                btree::insert(&mut db.pager, ix.root_pba, key.as_slice(), payload),
                "plant malformed entry",
            ).root_pba;
        }
        let old = db.pager.catalog_root_pba();
        must_ok(db.catalog.save(&mut db.pager, old), "save");
        must_ok(db.commit_planted(NoPlant), "publish");
        drop(db);
        let mut db = must_ok(Database::open(DriverRef(&mut *sim), TestHeap), "open");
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
fn failed_raw_backfill_cannot_commit_unreachable_pages() {
    with_shop_schema(|schema| with alloc = heap().alloc() {
        let mut sim = boxed_sim::<64, 32>();
        let mut db = seeded_db(DriverRef(&mut *sim), schema);
        must_ok(db.query_sql(schema, INSERT_SECOND, &[]), "insert");
        must_ok(db.query_sql(schema, "update users set score = 10 where id = 2", &[]), "duplicate");
        let txg = db.txg();
        must_ok(db.begin_raw(), "begin");
        let idx = must_ok(
            db.catalog.create_index("scores", "users", "score", true, TestHeap),
            "register",
        );
        assert_eq!(
            crate::exec::backfill_index(&mut db.pager, &mut db.catalog, idx),
            Err(DbError::DuplicateUniqueIndex),
        );
        assert_eq!(db.commit_planted(NoPlant), Err(DbError::DuplicateUniqueIndex));
        must_ok(db.rollback_raw(), "rollback");
        assert_eq!(db.txg(), txg);
        assert!(db.catalog().indexes.is_empty());
    });
}

#[test]
fn backfill_refuses_to_replace_a_live_index_root() {
    with_shop_schema(|schema| with alloc = heap().alloc() {
        let mut sim = boxed_sim::<64, 32>();
        let mut db = seeded_db(DriverRef(&mut *sim), schema);
        must_ok(db.create_index("scores", "users", "score", false), "index");
        let root = db.catalog().indexes[0].root_pba;
        must_ok(db.begin_raw(), "begin");
        assert_eq!(
            crate::exec::backfill_index(&mut db.pager, &mut db.catalog, 0),
            Err(DbError::IndexAlreadyExists),
        );
        assert_eq!(db.catalog.indexes[0].root_pba, root);
        must_ok(db.rollback_raw(), "rollback");
    });
}

#[test]
fn failed_mutations_cannot_publish_partial_rows_or_indexes() {
    with_shop_schema(|schema| with alloc = heap().alloc() {
        let mut sim = boxed_sim::<64, 32>();
        let mut db = seeded_db(DriverRef(&mut *sim), schema);
        let txg = db.txg();
        let mut tx = must_ok(db.begin(), "begin");
        must_ok(tx.create_index("unique_score", "users", "score", true), "index");
        let err = must_err(
            tx.query_sql(
                schema,
                "insert into users (name, score, active) values ('b', 20, true), ('c', 10, false)",
                &[],
            ),
            "second row conflicts",
        );
        assert_eq!(err, DbError::DuplicateUniqueIndex);
        assert_eq!(tx.commit(), Err(DbError::NoActiveTransaction));
        assert_eq!(db.txg(), txg);
        assert!(db.catalog().indexes.is_empty());
        let scores = must_ok(read_all_scores(&mut db, schema), "read scores");
        assert_eq!(scores.as_slice(), &[(1, 10)]);

        let mut tx = must_ok(db.begin(), "retry");
        must_ok(tx.query_sql(schema, INSERT_SECOND, &[]), "insert");
        must_ok(tx.query_sql(schema, "update users set score = 10 where id = 2", &[]), "update");
        assert_eq!(
            tx.create_index("unique_score", "users", "score", true),
            Err(DbError::DuplicateUniqueIndex),
        );
        assert_eq!(tx.commit(), Err(DbError::NoActiveTransaction));
        must_ok(
            db.query_sql(
                schema, "insert into users (name, score, active) values ('b', 20, true)", &[],
            ),
            "generated key after rollback",
        );
        drop(db);
        let mut reopened = must_ok(Database::open(DriverRef(&mut *sim), TestHeap), "reopen");
        assert!(reopened.catalog().indexes.is_empty());
        let scores = must_ok(read_all_scores(&mut reopened, schema), "read scores");
        assert_eq!(scores.as_slice(), &[(1, 10), (2, 20)]);
    });
}

#[test]
fn reopen_rejects_a_checksummed_superblock_with_the_wrong_schema() {
    with_shop_schema(|schema| with alloc = heap().alloc() {
        let mut sim = boxed_sim::<32, 16>();
        let db = seeded_db(DriverRef(&mut *sim), schema);
        let mut sb = db.pager.committed_superblock();
        drop(db);
        sb.schema_hash[0] ^= 1;
        must_ok(sim.write_unsynced(Lba(sb.txg & 1), &sb.encode()).map_err(DbError::from), "slot");
        must_ok(sim.sync_platter().map_err(DbError::from), "persist");
        assert!(matches!(
            Database::open(DriverRef(&mut *sim), TestHeap),
            Err(DbError::CorruptCatalog { reason: "catalog schema hash mismatch" }),
        ));
    });
}

#[test]
fn open_or_create_preserves_data_after_zeroed_superblocks() {
    with alloc = heap().alloc() {
        let mut sim = boxed_sim::<32, 16>();
        let mut block = Block4K::ZERO;
        block.as_bytes_mut()[0] = 1;
        must_ok(sim.write_unsynced(Lba(2), &block).map_err(DbError::from), "data");
        must_ok(sim.sync_platter().map_err(DbError::from), "persist");
        assert!(Database::open_or_create(DriverRef(&mut *sim), TestHeap).is_err());
        let mut after = Block4K::ZERO;
        must_ok(sim.read_block(Lba(2), &mut after).map_err(DbError::from), "read");
        assert_eq!(after.as_bytes(), block.as_bytes());
    }
}

#[test]
fn trim_failure_keeps_published_pages_and_catalog_through_next_commit_and_crash() {
    with_shop_schema(|schema| with alloc = heap().alloc() {
        for explicit in [false, true] {
            let mut sim = boxed_sim::<32, 16>();
            let mut db = seeded_db(DriverRef(&mut *sim), schema);
            let txg = db.txg() + 1;
            let stats = db.pager_stats();
            db.driver_mut().fault = Fault::Trim;
            let err = if explicit {
                let mut tx = must_ok(db.begin(), "begin");
                must_ok(tx.query_sql(schema, INSERT_SECOND, &[]), "insert");
                must_err(tx.commit(), "trim")
            } else {
                must_err(db.query_sql(schema, INSERT_SECOND, &[]), "trim")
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
            let root = must_some(db.catalog().find_table("users"), "users").1.root_pba;
            assert!(db.rollback_catalog.is_none());
            assert_eq!(must_some(db.catalog.find_table("users"), "users").1.root_pba, root);
            let scores = must_ok(read_all_scores(&mut db, schema), "read scores");
            assert_eq!(scores.as_slice(), &[(1, 10), (2, 20)]);

            db.driver_mut().fault = Fault::None;
            let sb = db.pager.committed_superblock();
            must_ok(db.begin_raw(), "begin next");
            must_ok(
                db.query_sql_in_raw_tx(
                    schema,
                    "insert into users (id, name, dept, score, active) values (3, 'c', 'eng', 30, true)",
                    &[],
                ),
                "insert third",
            );
            // This fixture has one leaf, one catalog page and one bitmap. All stay pinned.
            let plan = must_ok(db.prepare_commit(), "prepare next");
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
            let next_root = must_some(db.catalog().find_table("users"), "users").1.root_pba;
            assert_ne!(next_root.pba, root.pba);
            assert!(db.rollback_catalog.is_none());
            assert_eq!(
                must_some(db.catalog.find_table("users"), "users").1.root_pba,
                next_root
            );
            assert_eq!(db.step_commit_phase(NoPlant), Ok(PagerCommitPhase::Done));
            let mut tx = must_ok(db.begin(), "begin rollback");
            must_ok(tx.query_sql(schema, "delete from users where id = 2", &[]), "delete");
            must_ok(tx.rollback(), "rollback");
            let expected = [(1, 10), (2, 20), (3, 30)];
            let scores = must_ok(read_all_scores(&mut db, schema), "read scores");
            assert_eq!(scores.as_slice(), &expected);
            drop(db);
            let _ = sim.crash(7);
            let mut db = must_ok(Database::open(DriverRef(&mut *sim), TestHeap), "reopen");
            assert_eq!(db.txg(), txg + 1);
            let scores = must_ok(read_all_scores(&mut db, schema), "read scores");
            assert_eq!(scores.as_slice(), &expected);
        }
    });
}

#[test]
fn snapshot_allocation_failure_leaves_idle_and_rollback_never_allocates() {
    with alloc = heap().alloc() {
        let mut sim = boxed_sim::<32, 16>();
        let fail = blaze_own::testing::FailAt::never(TestHeap);
        let mut db = must_ok(Database::create(DriverRef(&mut *sim), &fail), "format");
        must_ok(db.create_table(&users_table()), "seed");
        let generation = db.txg();
        fail.fail_at(fail.seen());
        assert!(matches!(db.begin_raw(), Err(DbError::AllocFailed(_))));
        assert!(matches!(db.pager.tx_state(), TxState::Idle));
        assert!(db.rollback_catalog.is_none());
        let mut tx = must_ok(db.begin(), "retry");
        must_ok(tx.create_table(&orders_table()), "stage table");
        let before = fail.seen();
        fail.fail_at(before);
        must_ok(tx.rollback(), "restore");
        assert_eq!(fail.seen(), before);
        assert_eq!(db.txg(), generation);
        assert!(db.catalog().find_table("users").is_some());
        assert!(db.catalog().find_table("orders").is_none());
    }
}

#[test]
fn torn_alternate_slot_after_data_sync_recovers_previous_catalog_and_rows() {
    with_shop_schema(|schema| with alloc = heap().alloc() {
        let mut sim = boxed_sim::<32, 16>();
        let mut db = seeded_db(DriverRef(&mut *sim), schema);
        let generation = db.txg();
        let root = db.pager.catalog_root_pba();
        must_ok(db.begin_raw(), "begin");
        must_ok(db.query_sql_in_raw_tx(schema, INSERT_SECOND, &[]), "stage");
        let next = must_ok(db.prepare_commit(), "prepare").next_superblock();
        assert_eq!(db.step_commit_phase(NoPlant), Ok(PagerCommitPhase::SyncDataBarrier));
        assert_eq!(db.step_commit_phase(NoPlant), Ok(PagerCommitPhase::WriteSuperblock));
        assert_eq!(db.txg(), generation);
        drop(db);

        // The device persisted the new header and digest but left the previous trailer.
        let slot = Lba(next.txg & 1);
        let mut torn = Block4K::ZERO;
        must_ok(sim.read_block(slot, &mut torn).map_err(DbError::from), "old alternate");
        let complete = next.encode();
        must_some(torn.as_bytes_mut().get_mut(..160), "header")
            .copy_from_slice(must_some(complete.as_bytes().get(..160), "new header"));
        assert!(crate::Superblock::verify_and_decode(next.txg & 1, &torn).is_err());
        must_ok(sim.write_unsynced(slot, &torn).map_err(DbError::from), "tear");
        must_ok(sim.sync_platter().map_err(DbError::from), "persist prefix");
        let _ = sim.crash(0);
        let mut recovered = must_ok(Database::open(DriverRef(&mut *sim), TestHeap), "recover");
        assert_eq!(recovered.txg(), generation);
        assert_eq!(recovered.pager.catalog_root_pba(), root);
        let rows = must_ok(read_all_scores(&mut recovered, schema), "previous rows");
        assert_eq!(rows.as_slice(), &[(1, 10)]);
        must_ok(recovered.query_sql(schema, INSERT_SECOND, &[]), "overwrite torn slot");
        assert_eq!(recovered.txg(), next.txg);
    });
}

#[test]
fn mutable_driver_access_requires_reopen_at_every_publication_phase() {
    with_shop_schema(|schema| with alloc = heap().alloc() {
        for steps in 0..=4 {
            let mut sim = boxed_sim::<32, 16>();
            let mut db = seeded_db(DriverRef(&mut *sim), schema);
            must_ok(db.begin_raw(), "begin");
            must_ok(db.query_sql_in_raw_tx(schema, INSERT_SECOND, &[]), "stage");
            must_ok(db.prepare_commit(), "prepare");
            for _ in 0..steps {
                must_ok(db.step_commit_phase(NoPlant), "advance publication");
            }
            let _ = db.driver_mut();
            let refused = DbError::ReopenRequired;
            assert_eq!(db.step_commit_phase(NoPlant), Err(refused));
            assert_eq!(db.rollback_raw(), Err(refused));
            assert_eq!(db.begin_raw(), Err(refused));
        }
    });
}

#[test]
fn ambiguous_superblock_failure_requires_reopen() {
    with_shop_schema(|schema| with alloc = heap().alloc() {
        // The second sync leaves one pending superblock. Seeds 0 and 2 drop and persist it.
        for (fault, seed, published) in [
            (Fault::SuperblockWrite, 0, false),
            (Fault::Sync(2), 0, false),
            (Fault::Sync(2), 2, true),
        ] {
            let mut sim = boxed_sim::<32, 16>();
            let mut db = seeded_db(DriverRef(&mut *sim), schema);
            let txg = db.txg();
            db.driver_mut().fault = fault;
            let err = must_err(db.query_sql(schema, INSERT_SECOND, &[]), "publication fault");
            assert_eq!(err, DbError::Storage(StorageError::OutOfSpace));
            assert!(matches!(db.pager.tx_state(), TxState::ReopenRequired));
            assert!(!db.pager.can_rollback());
            assert!(db.pager.requires_reopen());
            let refused = DbError::ReopenRequired;
            assert_eq!(db.rollback_raw(), Err(refused));
            assert_eq!(db.begin_raw(), Err(refused));
            assert_eq!(db.verify_schema(schema), Err(refused));
            assert!(matches!(read_all_scores(&mut db, schema), Err(err) if err == refused));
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
            let mut db = must_ok(Database::open(DriverRef(&mut *sim), TestHeap), "reopen");
            assert_eq!(db.txg(), txg + u64::from(published));
            let rows = must_ok(read_all_scores(&mut db, schema), "atomic recovery");
            if published {
                assert_eq!(rows.as_slice(), &[(1, 10), (2, 20)]);
            } else {
                assert_eq!(rows.as_slice(), &[(1, 10)]);
            }
        }

        // Reopen without an intervening crash after a failed superblock sync must flush the
        // selected generation durably so a subsequent power loss cannot lose it.
        let mut sim = boxed_sim::<32, 16>();
        let mut db = seeded_db(DriverRef(&mut *sim), schema);
        let txg = db.txg();
        db.driver_mut().fault = Fault::Sync(2);
        assert_eq!(
            must_err(db.query_sql(schema, INSERT_SECOND, &[]), "sync fault"),
            DbError::Storage(StorageError::OutOfSpace)
        );
        assert!(db.pager.requires_reopen());
        drop(db);
        let mut reopened = must_ok(Database::open(DriverRef(&mut *sim), TestHeap), "reopen sync");
        let reopened_txg = reopened.txg();
        let reopened_rows = must_ok(read_all_scores(&mut reopened, schema), "reopened rows");
        drop(reopened);
        let report = sim.crash(0);
        assert_eq!(report.dropped, 0);
        assert_eq!(report.torn, 0);
        let mut after_crash = must_ok(Database::open(DriverRef(&mut *sim), TestHeap), "post-crash");
        assert_eq!(after_crash.txg(), reopened_txg);
        assert_eq!(after_crash.txg(), txg + 1);
        let scores = must_ok(read_all_scores(&mut after_crash, schema), "durable rows");
        assert_eq!(scores.as_slice(), reopened_rows.as_slice());
    });
}

#[test]
fn data_write_and_barrier_failures_leave_transaction_rollback_safe() {
    with_shop_schema(|schema| with alloc = heap().alloc() {
        for fault in [Fault::DataWrite, Fault::Sync(1)] {
            let mut sim = boxed_sim::<32, 16>();
            let mut db = seeded_db(DriverRef(&mut *sim), schema);
            let txg = db.txg();
            db.driver_mut().fault = fault;
            must_ok(db.begin_raw(), "begin");
            assert_eq!(db.step_commit_phase(NoPlant), Err(DbError::CommitNotPrepared));
            must_ok(db.query_sql_in_raw_tx(schema, INSERT_SECOND, &[]), "insert");
            assert_eq!(db.commit_planted(NoPlant), Err(DbError::Storage(StorageError::OutOfSpace)));
            assert!(matches!(db.pager.tx_state(), TxState::Active));
            assert!(db.pager.can_rollback());
            must_ok(db.rollback_raw(), "rollback");
            assert!(matches!(db.pager.tx_state(), TxState::Idle));
            assert_eq!(db.txg(), txg);
            let scores = must_ok(read_all_scores(&mut db, schema), "read scores");
            assert_eq!(scores.as_slice(), &[(1, 10)]);
            db.driver_mut().fault = Fault::None;
            must_ok(db.query_sql(schema, INSERT_SECOND, &[]), "retry");
            assert_eq!(db.txg(), txg + 1);
            let scores = must_ok(read_all_scores(&mut db, schema), "read scores");
            assert_eq!(scores.as_slice(), &[(1, 10), (2, 20)]);
        }
    });
}

#[test]
fn crash_and_torn_write_recovery_dst_with_planted_control() {
    controls::<CrashBroken, PagerPlant>(Config::cases(48), |tape: &Tape, plant: PagerPlant| {
        with_shop_schema(|schema| with alloc = heap().alloc() {
            let mut sim = boxed_sim::<96, 64>();
            let mut oracle_rows = cap::Vec::<(i64, i64)>::new();
            let mut next_oracle = cap::Vec::<(i64, i64)>::new();

            // Format & create schema cleanly first.
            {
                let mut db = Database::create(DriverRef(&mut *sim), TestHeap)
                    .map_err(crash_error(0, "format failed"))?;
                db.create_schema(schema).map_err(crash_error(0, "create_schema failed"))?;
            }

            let tx_count = 4 + usize::try_from(tape.below(8, "tx_count")).unwrap_or(0);
            for step in 0..tx_count {
                let id = i64::try_from(1 + tape.below(6, "row_id")).unwrap_or(1);
                let score = i64::try_from(tape.below(500, "score")).unwrap_or(0);
                // 0 = clean commit, 1 = crash mid-data-batch, 2 = crash pre-barrier,
                // 3 = crash mid-superblock-write (reordering window!), 4 = crash post-sb-pre-trim.
                let mode = tape.below(5, "crash_mode");
                let crash_seed = tape.below(u64::MAX, "crash_seed");

                next_oracle.clear();
                next_oracle.extend_from_slice(oracle_rows.as_slice());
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
                    let mut db = Database::open(DriverRef(&mut *sim), TestHeap)
                        .map_err(crash_error(step, "open before tx failed"))?;
                    db.begin_raw().map_err(crash_error(step, "begin_raw failed"))?;
                    if exists {
                        db
                            .query_sql_in_raw_tx(
                                schema,
                                "update users set score = $s where id = $id",
                                &[
                                    ParamBind::scalar("s", ValueRef::Integer(score)),
                                    ParamBind::scalar("id", ValueRef::Integer(id)),
                                ],
                            )
                            .map_err(crash_error(step, "update in raw tx failed"))?;
                    } else {
                        db
                            .query_sql_in_raw_tx(
                                schema,
                                "insert into users (id, name, dept, score, active) \
                                 values ($id, 'u', 'eng', $s, true)",
                                &[
                                    ParamBind::scalar("id", ValueRef::Integer(id)),
                                    ParamBind::scalar("s", ValueRef::Integer(score)),
                                ],
                            )
                            .map_err(crash_error(step, "insert in raw tx failed"))?;
                    }

                    match mode {
                        0 => {
                            db.commit_planted(plant)
                                .map_err(crash_error(step, "clean commit failed"))?;
                        }
                        1 => {
                            // Mid-data-batch partial write + power loss.
                            let prepared = db.prepare_commit()
                                .map_err(crash_error(step, "prepare failed"))?;
                            let first = prepared.pages_to_write().first().copied();
                            if let Some((pba, blk)) = first {
                                db.driver_mut().0.write_unsynced(Lba(pba), &blk)
                                    .map_err(DbError::from)
                                    .map_err(crash_error(step, "partial write_unsynced failed"))?;
                            }
                            let _ = db.driver_mut().0.crash(crash_seed);
                        }
                        2 => {
                            // Full data pages written to volatile cache, NO sync, power loss.
                            db.prepare_commit()
                                .map_err(crash_error(step, "prepare failed"))?;
                            db.step_commit_phase(plant)
                                .map_err(crash_error(step, "phase 1 failed"))?;
                            let _ = db.driver_mut().0.crash(crash_seed);
                        }
                        3 => {
                            // Data written -> sync barrier (SKIPPED when plant active!) ->
                            // superblock written to volatile cache -> POWER LOSS!
                            db.prepare_commit()
                                .map_err(crash_error(step, "prepare failed"))?;
                            let p1 = db.step_commit_phase(plant)
                                .map_err(crash_error(step, "phase 1 failed"))?;
                            assert_eq!(p1, PagerCommitPhase::SyncDataBarrier);
                            let p2 = db.step_commit_phase(plant)
                                .map_err(crash_error(step, "phase 2 failed"))?;
                            assert_eq!(p2, PagerCommitPhase::WriteSuperblock);
                            let p3 = db.step_commit_phase(plant)
                                .map_err(crash_error(step, "phase 3 failed"))?;
                            assert_eq!(p3, PagerCommitPhase::SyncSuperblock);
                            let _ = db.driver_mut().0.crash(crash_seed);
                        }
                        _ => {
                            // Superblock durable -> crash BEFORE trim! MUST recover next_oracle.
                            db.prepare_commit()
                                .map_err(crash_error(step, "prepare failed"))?;
                            for _ in 0..4 {
                                db.step_commit_phase(plant)
                                    .map_err(crash_error(step, "phase 1..4 failed"))?;
                            }
                            let _ = db.driver_mut().0.crash(crash_seed);
                        }
                    }
                }

                // Recover from SimBlockVol after crash and verify full integrity + atomicity!
                let mut recovered = Database::open(DriverRef(&mut *sim), TestHeap)
                    .map_err(crash_error(step, "reopen after crash failed (corrupt superblock/bitmap/catalog)"))?;
                let got_rows = read_all_scores(&mut recovered, schema)
                    .map_err(crash_error(step, "B+Tree page corruption detected on scan after crash"))?;

                match mode {
                    0 | 4 => {
                        if got_rows.as_slice() != next_oracle.as_slice() {
                            return Err(Broken::Oracle(CrashBroken::AtomicityViolated { step }));
                        }
                        swap_linear(&mut oracle_rows, &mut next_oracle);
                    }
                    1 | 2 => {
                        if got_rows.as_slice() != oracle_rows.as_slice() {
                            return Err(Broken::Oracle(CrashBroken::AtomicityViolated { step }));
                        }
                    }
                    _ => {
                        // Mode 3: mid-superblock-write crash MUST equal either exact prev OR exact next!
                        if got_rows.as_slice() == next_oracle.as_slice() {
                            swap_linear(&mut oracle_rows, &mut next_oracle);
                        } else if got_rows.as_slice() != oracle_rows.as_slice() {
                            return Err(Broken::Oracle(CrashBroken::AtomicityViolated { step }));
                        }
                    }
                }
            }
            Ok(())
        })
    });
}
