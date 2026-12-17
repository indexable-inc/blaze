//! Bind test reachability records to the CLI checkout identity and store roots.

use blaze_cas::Key as CasKey;
use blaze_cas::plain::Lent;
#[cfg(test)]
use blaze_cas::plain::LentError;
use blaze_core::Driver;
use blaze_ids::ContentId;
use blaze_own::Alloc;

use crate::store::plain_place::StoreAlloc;
use crate::store::roots;
use crate::test_cache::{CacheError, CheckoutHash};

#[expect(unused_imports, reason = "expose the complete cone API through the CLI module")]
pub(crate) use blaze_cli_test_cone::{
    AffectReason, AffectedDecision, AffectedPlan, CONE_MAGIC, CONE_VERSION, ConeCodecError,
    ConfigDigest, ItemDigest, PassDigest, ReverseEdgeCsr, TestConeBuilder, TestConeEntry,
    TestPassState, TestReachabilityMap, compute_test_pass_digest, cone_record_key, cone_root_id,
    moved_postings, save_suite_cone_unrooted, skipped_unaffected,
};
#[cfg(test)]
pub(crate) use blaze_cli_test_cone::{
    AffectedPlant, compute_affected_tests_with_plant as compute_affected_tests,
};

#[cfg(test)]
pub(crate) fn cone_ptr_key(suite_id: ContentId, checkout: CheckoutHash) -> CasKey {
    blaze_cli_test_cone::cone_ptr_key(suite_id, checkout.0)
}

#[cfg(test)]
pub(crate) fn load_suite_cone<'a, D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    suite_id: ContentId,
    checkout: CheckoutHash,
    alloc: Alloc<'a>,
) -> Result<Option<TestReachabilityMap<'a>>, LentError> {
    blaze_cli_test_cone::load_suite_cone(lent, suite_id, checkout.0, alloc)
}

pub(crate) fn save_suite_cone<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    suite_id: ContentId,
    checkout: CheckoutHash,
    map: &TestReachabilityMap<'_>,
    alloc: Alloc<'_>,
) -> Result<CasKey, CacheError> {
    let keys = save_suite_cone_unrooted(lent, suite_id, checkout.0, map, alloc)
        .map_err(CacheError::Store)?;
    let root_id = cone_root_id(suite_id, checkout.0);
    roots::keep_test_suite(lent, &root_id, &keys).map_err(CacheError::Root)?;
    let [_, record_key] = keys;
    Ok(record_key)
}

#[cfg(test)]
mod tests {
    use blaze_cas::plain::Namespace;
    use blaze_ids::Hasher;
    use blaze_keyed::kind::{Kind as _, TestIndex};
    use blaze_run::TestId;
    use blaze_typeck::ItemKey;

    use super::{
        CasKey, CheckoutHash, ConfigDigest, ContentId, ItemDigest, LentError, TestConeBuilder,
        TestConeEntry, TestPassState, compute_test_pass_digest, cone_ptr_key, cone_record_key,
        load_suite_cone, save_suite_cone, save_suite_cone_unrooted,
    };

    /// Regression + Rule-21/23 planted-bug control for post-test reachability cone writeback
    /// (`TestIndex::TAG`, kind 20):
    /// 1. Saving mutated cones across edits, pass/fail flips, and reversed insertion order under
    ///    the same `(suite_id, checkout)` MUST NEVER trigger Rule-21 `StoreError::TwoValues`.
    /// 2. `load_suite_cone` MUST hit the latest cone after edits AND survive `Liveness::Reached`
    ///    GC compaction cycles (pinned via `roots::keep_test_suite`).
    /// 3. Planted control (pre-fix direct `cone_ptr_key` put without content-addressed record +
    ///    pointer): MUST fail with `StoreError::TwoValues` on `TestIndex::TAG` (kind 20).
    #[test]
    fn suite_cone_writeback_prevents_rule21_two_values_hits_across_edits_and_survives_gc() {
        use core::time::Duration;

        use blaze_cas::plain::{GRACE_NS, LEASE_NS, Liveness, Settings as StoreSettings};
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};

        use crate::store::plain_place::{Facts, after_answer, config, open, test_cx};

        let alloc = blaze_own::testing::heap().alloc();
        let open_proc = |sim: Sim, nonce: u64| {
            let mut cfg = config(
                FileName::new("store").unwrap_or_else(|| panic!("dir")),
                &StoreSettings::default(),
                Facts { boot: Some(1), nonce },
                alloc,
            );
            cfg.liveness = Liveness::Reached;
            open(sim, cfg, alloc).unwrap_or_else(|e| panic!("open store: {e:?}"))
        };

        let make_digest = |seed: u64| {
            ItemDigest(Hasher::new("test item digest").part(&seed.to_le_bytes()).finish().0)
        };
        let build_cone = |cfg_seed: u64, digest_seed: u64, passed: bool, reversed: bool| {
            let cfg = ConfigDigest(Hasher::new("test config digest").part(&cfg_seed.to_le_bytes()).finish().0);
            let mut builder = TestConeBuilder::new(alloc);
            let anchor = ItemKey(2);
            let t0 = ItemKey(11);
            let t1 = ItemKey(12);
            let d_anchor = make_digest(digest_seed);
            let d_anchor_alt = make_digest(digest_seed + 50);
            let d0 = make_digest(digest_seed + 1);
            let d1 = make_digest(digest_seed + 2);
            // Insert duplicate `anchor` keys with distinct digests in opposite order to directly
            // exercise `TestConeBuilder::build`'s total-order digest tie-breaker.
            if reversed {
                builder.add_item(anchor, d_anchor_alt);
                builder.add_item(t1, d1);
                builder.add_item(t0, d0);
                builder.add_item(anchor, d_anchor);
                builder.add_edge(t1, anchor);
                builder.add_edge(t0, anchor);
            } else {
                builder.add_item(anchor, d_anchor);
                builder.add_item(t0, d0);
                builder.add_item(t1, d1);
                builder.add_item(anchor, d_anchor_alt);
                builder.add_edge(t0, anchor);
                builder.add_edge(t1, anchor);
            }
            let canonical_anchor = (anchor, d_anchor.min(d_anchor_alt));
            let make_entry = |item, digest, row_idx: u32| {
                let state = if passed {
                    TestPassState::Passed {
                        pass_digest: compute_test_pass_digest(item, cfg, &[canonical_anchor, (item, digest)]),
                    }
                } else {
                    TestPassState::Failed
                };
                TestConeEntry {
                    test_item: item,
                    test_id: TestId(Hasher::new("test id").part(&row_idx.to_le_bytes()).finish().0),
                    suite_idx: 0,
                    row_idx,
                    last_state: state,
                }
            };
            if reversed {
                builder.add_test(make_entry(t1, d1, 1));
                builder.add_test(make_entry(t0, d0, 0));
            } else {
                builder.add_test(make_entry(t0, d0, 0));
                builder.add_test(make_entry(t1, d1, 1));
            }
            builder.build(cfg, alloc)
        };

        let suite_id = ContentId::of("test cone suite", b"ix-core/lib");
        let unrooted_suite_id = ContentId::of("test cone suite unrooted", b"ix-core/unrooted");
        let checkout = CheckoutHash(ContentId::of("test cone checkout", b"/ws/ix"));

        // 1. Save passing cone v1, commit, and verify warm load hit.
        let sim = Sim::new(42, Faults::default());
        let lent1 = open_proc(sim, 1);
        let cone_v1 = build_cone(1, 100, true, false);
        let key_v1 = save_suite_cone(&lent1, suite_id, checkout, &cone_v1, alloc)
            .unwrap_or_else(|e| panic!("save cone v1: {e:?}"));
        after_answer(&test_cx(), &lent1, 0).unwrap_or_else(|e| panic!("commit v1: {e:?}"));
        let sim = lent1.into_store().into_driver();

        // 2. Reopen, verify load hits v1, then write mutated failing cone v2 under the SAME
        //    `(suite_id, checkout)` — must NEVER hit Rule-21 `TwoValues`!
        let lent2 = open_proc(sim, 2);
        let loaded_v1 = load_suite_cone(&lent2, suite_id, checkout, alloc)
            .unwrap_or_else(|e| panic!("load v1: {e:?}"))
            .unwrap_or_else(|| panic!("v1 cone must hit after commit"));
        with alloc = alloc {
            assert_eq!(loaded_v1.encode().as_slice(), cone_v1.encode().as_slice());
        }

        let cone_v2 = build_cone(2, 200, false, false);
        let key_v2 = save_suite_cone(&lent2, suite_id, checkout, &cone_v2, alloc)
            .unwrap_or_else(|e| panic!("mutated cone v2 under same (suite_id, checkout) must never hit Rule-21 TwoValues: {e:?}"));
        assert_ne!(key_v1, key_v2, "distinct cone payloads must produce distinct content-addressed record keys");

        // Re-saving logically identical v2 with reversed insertion order (including duplicate
        // `ItemKey` with differing digests) must yield identical key & canonical bytes.
        let cone_v2_rev = build_cone(2, 200, false, true);
        let key_v2_rev = save_suite_cone(&lent2, suite_id, checkout, &cone_v2_rev, alloc)
            .unwrap_or_else(|e| panic!("canonical re-save must succeed as Put::Same: {e:?}"));
        assert_eq!(key_v2, key_v2_rev, "TestConeBuilder must produce insertion-order-independent canonical bytes");

        // Unrooted control (Rule 23): write an identical-shape cone WITHOUT `roots::keep_test_suite`
        // so we prove GC compaction actually sweeps unrooted cones while keeping the rooted one alive.
        let unrooted_cone = build_cone(9, 900, true, false);
        let unrooted_bytes = with alloc = alloc { unrooted_cone.encode() };
        let keys = save_suite_cone_unrooted(&lent2, unrooted_suite_id, checkout.0, &unrooted_cone, alloc)
            .unwrap_or_else(|e| panic!("save unrooted cone: {e:?}"));
        assert_eq!(keys, [cone_ptr_key(unrooted_suite_id, checkout), cone_record_key(unrooted_bytes.as_slice())]);

        after_answer(&test_cx(), &lent2, 0).unwrap_or_else(|e| panic!("commit v2: {e:?}"));
        let mut sim = lent2.into_store().into_driver();

        // 3. Run two full `Liveness::Reached` GC compaction rounds past lease + grace and prove
        //    the rooted cone survives while the unrooted control is swept.
        sim.advance(Duration::from_nanos(LEASE_NS.max(GRACE_NS)) + Duration::from_secs(60));
        let gc1 = open_proc(sim, 3);
        let _ = gc1.compact_foreground(32).unwrap_or_else(|e| panic!("gc1: {e:?}"));
        let mut sim = gc1.into_store().into_driver();
        sim.advance(Duration::from_nanos(GRACE_NS) + Duration::from_secs(60));
        let gc2 = open_proc(sim, 4);
        let _ = gc2.compact_foreground(32).unwrap_or_else(|e| panic!("gc2: {e:?}"));
        let sim = gc2.into_store().into_driver();

        let lent3 = open_proc(sim, 5);
        let loaded_v2 = load_suite_cone(&lent3, suite_id, checkout, alloc)
            .unwrap_or_else(|e| panic!("load v2 after GC: {e:?}"))
            .unwrap_or_else(|| panic!("latest rooted suite cone must survive Liveness::Reached GC compaction"));
        with alloc = alloc {
            assert_eq!(loaded_v2.encode().as_slice(), cone_v2.encode().as_slice());
        }
        assert!(
            load_suite_cone(&lent3, unrooted_suite_id, checkout, alloc)
                .unwrap_or_else(|e| panic!("load unrooted control after GC: {e:?}"))
                .is_none(),
            "unrooted control cone must be swept by Liveness::Reached GC (proving roots::keep_test_suite is load-bearing)",
        );

        // 4. Planted-bug control (Rule 23): writing two different cone payloads across runs
        //    directly under a static `(suite_id, checkout)` key (pre-fix design) MUST fail with
        //    Rule-21 `TwoValues` on `TestIndex::TAG` (kind 20).
        let direct_key = CasKey(Hasher::new("planted direct cone key").id(&suite_id).id(&checkout.0).finish());
        let bytes_v1 = with alloc = alloc { cone_v1.encode() };
        let bytes_v2 = with alloc = alloc { cone_v2.encode() };
        lent3
            .put(&direct_key, Namespace::LOCAL, TestIndex::TAG, bytes_v1.as_slice())
            .unwrap_or_else(|e| panic!("initial direct put: {e:?}"));
        after_answer(&test_cx(), &lent3, 0).unwrap_or_else(|e| panic!("commit planted v1: {e:?}"));
        let sim = lent3.into_store().into_driver();
        let lent4 = open_proc(sim, 6);
        let conflict = lent4.put(&direct_key, Namespace::LOCAL, TestIndex::TAG, bytes_v2.as_slice());
        match conflict {
            Err(LentError::TwoValues { two, .. }) => {
                assert_eq!(two.tag, TestIndex::TAG, "planted conflict must report TestIndex::TAG (kind 20)");
            }
            other => panic!("planted direct-key control must fail with Rule-21 TwoValues on kind 20, got {other:?}"),
        }
    }
}
