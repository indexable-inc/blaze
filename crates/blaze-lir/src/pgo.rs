//! PGO site and body weight tables for [`crate::inline::inline_guided`] and [`crate::lto`].
//!
//! Pure sans-IO, `#![forbid(unsafe_code)]`, explicit allocator only.

use core::alloc::Allocator;

use blaze_own::{Alloc, Erased, LinearGuard, SharedAlloc, cap::Vec};
use crate::guard_vec;
use blaze_portable_pgo::table::{ParallelStaticProfile, StaticProfile};
pub use blaze_portable_pgo::table::{
    BodyIdentity, BodyWeight, IndirectSiteEntry, IndirectTargetCount, MAX_INDIRECT_TARGETS,
    MAX_PGO_BODIES, MAX_PGO_IDENTITIES, MAX_PGO_INDIRECT_SITES, MAX_PGO_SITES, MatchConfidence,
    PGO_MAGIC, PGO_VERSION, PgoBodyMatch, PgoRecordError, PgoSiteTable, PgoTier, SiteEntry,
    StaleMatchPolicy, StaleMatchStats,
};

use crate::{
    Block, Op, View,
    body::BodyId,
    func::BlockKind,
    inline::SiteWeights,
    lto::ModuleBody,
    op::CallKind,
    summary::FnSummary,
};

/// Hash domain for deterministic structural CFG shape digests ([`cfg_shape_digest_of`]).
const CFG_SHAPE_DOMAIN: &str = "blaze v2 lir cfg shape 1";

/// Computes a deterministic, zero-allocation structural CFG shape digest over `view`: hashes
/// block count, per-block [`BlockKind`], terminator opcode, ordered successor topology, and
/// direct/indirect call-site counts while ignoring intra-block constants, arithmetic tweaks, and
/// local edits that leave CFG structure intact.
pub fn cfg_shape_digest_of(view: View<'_>) -> [u8; 32] {
    let mut h = blaze_ids::Hasher::new(CFG_SHAPE_DOMAIN);
    let blocks = view.blocks();
    let blocks_u32 = u32::try_from(blocks).unwrap_or(u32::MAX);
    h.update(&blocks_u32.to_le_bytes());
    for b_u32 in 0..blocks_u32 {
        let block = Block(b_u32);
        let kind_tag: u8 = match view.block_kind(block) {
            BlockKind::Normal => 0,
            BlockKind::Cold => 1,
            BlockKind::Cleanup => 2,
            BlockKind::Catch => 3,
            BlockKind::Terminate => 4,
        };
        let range = view.block(block);
        let term_op: u8 = if range.is_empty() {
            0
        } else {
            view.ops.get(range.end.saturating_sub(1)).copied().unwrap_or(0)
        };
        h.update(&[kind_tag, term_op]);
        let mut direct_calls: u32 = 0;
        let mut indirect_calls: u32 = 0;
        for at in range {
            match view.op(at).call_kind() {
                CallKind::DirectCall | CallKind::DirectInvoke | CallKind::DirectTailCall => {
                    direct_calls = direct_calls.saturating_add(1);
                }
                CallKind::IndirectCall | CallKind::IndirectInvoke | CallKind::IndirectTailCall => {
                    indirect_calls = indirect_calls.saturating_add(1);
                }
                CallKind::None => {}
            }
        }
        h.update(&direct_calls.to_le_bytes());
        h.update(&indirect_calls.to_le_bytes());
        crate::cfg::for_each_succ(&view, b_u32, |succ| {
            h.update(&succ.to_le_bytes());
        });
        h.update(&u32::MAX.to_le_bytes());
    }
    h.finish().0
}

impl<A: Allocator + Copy> StaticProfile<A> for ModuleBody<A> {
    fn estimate(module: &[Self], alloc: A) -> PgoSiteTable<A> {
        let arena = Erased::new(alloc);
        let scratch = arena.handle();
        let mut raw_sites = guard_vec(Vec::new(), scratch);
        let mut raw_bodies = crate::scratch_vec(module.len(), scratch);
        for mb in module {
            let view = mb.func.view();
            let summary = FnSummary::compute(view, &alloc);
            let is_cold = summary.is_cold;
            let body_w = if is_cold {
                0
            } else if summary.has_loops {
                100
            } else {
                10
            };
            raw_bodies.push(BodyWeight { body: mb.id, weight: body_w });

            for b in 0..summary.blocks {
                let block = Block(b);
                let kind = view.block_kind(block);
                let site_w = if is_cold || kind != BlockKind::Normal {
                    0
                } else if summary.has_loops {
                    100
                } else {
                    10
                };
                for at in view.block(block) {
                    if view.op(at) == Op::Call {
                        raw_sites.push(SiteEntry {
                            caller: mb.id,
                            site_inst: u32::try_from(at).unwrap_or(u32::MAX),
                            weight: site_w,
                        });
                    }
                }
            }
        }
        PgoSiteTable::new_in(&raw_sites, &raw_bodies, 1, alloc)
    }
}

impl<R: crate::lto::LtoRunner> ParallelStaticProfile<R> for ModuleBody<SharedAlloc<'static>> {
    type Error = crate::simplify::SimplifyError;

    fn estimate_parallel(
        module: &[Self],
        alloc: SharedAlloc<'static>,
        runner: &R,
    ) -> Result<PgoSiteTable<SharedAlloc<'static>>, Self::Error> {
        let per_body = runner.par_map(module.len(), alloc, |idx, scratch| {
            let mb = module.get(idx).ok_or(crate::summary::MalformedView {
                inst: 0,
                what: "PGO runner returned an invalid module index",
            })?;
            let view = mb.func.view();
            let summary = FnSummary::try_compute(view, &scratch)?;
            let is_cold = summary.is_cold;
            let body_w = if is_cold {
                0
            } else if summary.has_loops {
                100
            } else {
                10
            };
            let body_entry = BodyWeight { body: mb.id, weight: body_w };
            let mut sites = LinearGuard::new(Vec::new(), move |v: Vec<SiteEntry>| {
                with alloc = Alloc::from(alloc) { v.free() }
            });
            for b in 0..summary.blocks {
                let block = Block(b);
                let kind = view.block_kind(block);
                let site_w = if is_cold || kind != BlockKind::Normal {
                    0
                } else if summary.has_loops {
                    100
                } else {
                    10
                };
                for at in view.block(block) {
                    if view.op(at) == Op::Call {
                        let Ok(site_inst) = u32::try_from(at) else {
                            return Err(crate::summary::MalformedView {
                                inst: at,
                                what: "PGO call site outside the instruction domain",
                            });
                        };
                        with alloc = Alloc::from(alloc) {
                            sites.push(SiteEntry { caller: mb.id, site_inst, weight: site_w })
                        }
                    }
                }
            }
            Ok::<_, crate::summary::MalformedView>((body_entry, sites))
        })?;
        let mut total_sites = 0usize;
        for result in per_body.iter() {
            let (_, sites) = result.as_ref().map_err(|error| *error)?;
            total_sites = total_sites.checked_add(sites.len()).ok_or(crate::summary::MalformedView {
                inst: 0,
                what: "PGO site count overflow",
            })?;
        }
        let scratch = Alloc::from(alloc);
        let Ok(buffer) = (with alloc = scratch { Vec::try_with_capacity(total_sites) }) else {
            return Err(crate::summary::MalformedView { inst: 0, what: "PGO site allocation failed" }.into());
        };
        let mut raw_sites = guard_vec(buffer, scratch);
        let mut raw_bodies = crate::scratch_vec(module.len(), scratch);
        for result in per_body {
            let (body_entry, sites) = result?;
            raw_bodies.push(body_entry);
            raw_sites.extend_from_slice(sites.as_slice());
        }
        Ok(PgoSiteTable::new_in(&raw_sites, &raw_bodies, 1, alloc))
    }
}

impl<A: Allocator> SiteWeights for PgoSiteTable<A> {
    #[inline]
    fn weight(&self, caller: BodyId, site_inst: u32) -> u64 {
        self.site_weight(caller, site_inst)
    }
}

impl<A: Allocator + Copy> crate::lto::IndirectProfiles for PgoSiteTable<A> {
    #[inline]
    fn indirect_sites(&self, body: BodyId) -> &[IndirectSiteEntry] {
        self.indirect_sites_for(body)
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;

    use super::{
        BlockKind, BodyId, BodyIdentity, BodyWeight, IndirectSiteEntry, IndirectTargetCount,
        Op, PgoSiteTable, SiteEntry, SiteWeights, StaleMatchPolicy, cfg_shape_digest_of,
    };
    use crate::tests::{must_ok_msg, must_some_msg};
    use crate::builder::{Param, Variadic};
    use crate::func::Conv;
    use crate::{Builder, Flags, Full, IntCond, Ty};

    fn make_straight_fn(const_val: u128) -> crate::Func<TestHeap> {
        let mut b = Builder::<_, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let k = b.iconst(Ty::I64, const_val);
        let y = b.binary(Op::Add, Flags::NONE, x, k);
        b.ret(&[y]);
        must_ok_msg(b.finish_checked(), "valid straight fn")
    }

    fn make_branch_fn(const_val: u128) -> crate::Func<TestHeap> {
        let mut b = Builder::<_, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let then_blk = b.create_block(BlockKind::Normal);
        let else_blk = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let cond = b.icmp(IntCond::Eq, x, zero);
        b.br(Flags::NONE, cond, (then_blk, &[]), (else_blk, &[]));
        b.begin(then_blk);
        let k = b.iconst(Ty::I64, const_val);
        b.ret(&[k]);
        b.begin(else_blk);
        b.ret(&[x]);
        must_ok_msg(b.finish_checked(), "valid branch fn")
    }

    #[test]
    fn cfg_shape_digest_survives_body_edit_and_changes_on_cfg_edit() {
        let v1 = make_straight_fn(1);
        let v2 = make_straight_fn(42);
        let branched = make_branch_fn(1);

        let shape_v1 = cfg_shape_digest_of(v1.view());
        let shape_v2 = cfg_shape_digest_of(v2.view());
        let shape_br = cfg_shape_digest_of(branched.view());

        assert_eq!(shape_v1, shape_v2, "1-line constant edit must preserve CFG shape digest");
        assert_ne!(shape_v1, shape_br, "adding a branch must change CFG shape digest");
    }

    #[test]
    fn pgo_site_table_two_tier_stale_matching_decay_and_exact_precedence() {
        let foo_v1 = BodyId([0x01; 32]);
        let foo_v2 = BodyId([0x11; 32]);
        let bar_stale = BodyId([0x02; 32]);
        let bar_exact = BodyId([0x22; 32]);
        let baz_v1 = BodyId([0x03; 32]);
        let baz_v2 = BodyId([0x33; 32]);
        let untouched = BodyId([0x77; 32]);

        let sym_foo = [0xA1; 32];
        let sym_bar = [0xB2; 32];
        let sym_baz = [0xC3; 32];
        let shape_foo = [0x51; 32];
        let shape_bar = [0x52; 32];
        let shape_baz_old = [0x53; 32];
        let shape_baz_new = [0x54; 32];

        let table = PgoSiteTable::new_with_identities_in(
            &[SiteEntry { caller: foo_v1, site_inst: 4, weight: 800 }],
            &[
                BodyWeight { body: foo_v1, weight: 1000 },
                BodyWeight { body: bar_stale, weight: 5000 },
                BodyWeight { body: bar_exact, weight: 300 },
                BodyWeight { body: baz_v1, weight: 600 },
                BodyWeight { body: untouched, weight: 900 },
            ],
            &[IndirectSiteEntry::monomorphic(foo_v1, 9, bar_exact, 400, 400)],
            &[
                BodyIdentity {
                    body: foo_v1,
                    item_path_hash: sym_foo,
                    cfg_shape_digest: shape_foo,
                },
                BodyIdentity {
                    body: bar_stale,
                    item_path_hash: sym_bar,
                    cfg_shape_digest: shape_bar,
                },
                BodyIdentity {
                    body: bar_exact,
                    item_path_hash: sym_bar,
                    cfg_shape_digest: shape_bar,
                },
                BodyIdentity {
                    body: baz_v1,
                    item_path_hash: sym_baz,
                    cfg_shape_digest: shape_baz_old,
                },
            ],
            1,
            TestHeap,
        );

        // Encode -> decode round-trip preserves BodyIdentity metadata across restarts.
        let encoded = table.encode(TestHeap);
        let decoded = must_ok_msg(PgoSiteTable::decode(encoded.as_slice(), TestHeap), "decode v3 BPG1");
        assert_eq!(decoded.identity_entries().len(), 4);
        assert_eq!(decoded.identity_of(foo_v1).map(|i| i.cfg_shape_digest), Some(shape_foo));

        let (resolved, stats) = decoded.resolve_for_identities_in(
            &[
                // 1-line edit: BodyId changed, (sym_foo, shape_foo) preserved -> StaleShapeExact (75%).
                BodyIdentity {
                    body: foo_v2,
                    item_path_hash: sym_foo,
                    cfg_shape_digest: shape_foo,
                },
                // Exact match: MUST win over 5000-weight bar_stale at 100% (300).
                BodyIdentity {
                    body: bar_exact,
                    item_path_hash: sym_bar,
                    cfg_shape_digest: shape_bar,
                },
                // CFG edited: BodyId + shape changed, sym_baz preserved -> StaleSymbol (50%).
                BodyIdentity {
                    body: baz_v2,
                    item_path_hash: sym_baz,
                    cfg_shape_digest: shape_baz_new,
                },
                // Brand new unknown function -> Miss.
                BodyIdentity {
                    body: BodyId([0x99; 32]),
                    item_path_hash: [0xEE; 32],
                    cfg_shape_digest: [0xFF; 32],
                },
            ],
            StaleMatchPolicy::DEFAULT,
            TestHeap,
        );

        assert_eq!(stats.exact_hits, 1);
        assert_eq!(stats.stale_shape_hits, 1);
        assert_eq!(stats.stale_symbol_hits, 1);
        assert_eq!(stats.misses, 1);

        assert_eq!(resolved.body_weight(foo_v2), 750, "75% of 1000");
        assert_eq!(resolved.body_weight(bar_exact), 300, "exact match must win over hotter stale");
        assert_eq!(resolved.body_weight(baz_v2), 300, "50% of 600");
        assert_eq!(resolved.body_weight(untouched), 900, "untouched bodies must be preserved");
        assert_eq!(SiteWeights::weight(&resolved, foo_v2, 4), 600, "direct site decays 75% of 800");
        assert_eq!(
            resolved.indirect_site(foo_v2, 9).map(|e| e.total_count),
            Some(300),
            "indirect site decays 75% of 400"
        );
    }

    #[test]
    fn rank_indirect_targets_before_scaling_the_whole_site() {
        let caller = BodyId([1; 32]);
        let row = |id| IndirectSiteEntry::monomorphic(caller, 2, BodyId([id; 32]), u64::MAX, u64::MAX);
        let mut rows = [row(4), row(3), row(2), row(4)];
        let table = PgoSiteTable::new_with_indirect_in(&[], &[], &rows, 0, TestHeap);
        let entry = must_some_msg(table.indirect_site(caller, 2), "merged site");
        assert!(entry.is_canonical());
        assert_eq!(entry.top_targets[0], IndirectTargetCount { target: BodyId([4; 32]), count: u64::MAX / 2 });
        assert_eq!(entry.top_targets[1], IndirectTargetCount { target: BodyId([2; 32]), count: u64::MAX / 4 });
        rows.rotate_left(1);
        let rotated = PgoSiteTable::new_with_indirect_in(&[], &[], &rows, 0, TestHeap);
        assert_eq!(rotated.indirect_site_entries(), table.indirect_site_entries());
    }

    #[test]
    fn full_width_counts_survive_merge_identity_decay_and_wire_round_trip() {
        let caller = BodyId([1; 32]);
        let table = PgoSiteTable::new_with_indirect_in(
            &[SiteEntry { caller, site_inst: 1, weight: u64::MAX }],
            &[BodyWeight { body: caller, weight: u64::MAX }],
            &[
                IndirectSiteEntry::monomorphic(caller, 2, BodyId([2; 32]), u64::MAX, u64::MAX),
                IndirectSiteEntry::monomorphic(caller, 2, BodyId([3; 32]), u64::MAX, u64::MAX),
            ],
            0,
            TestHeap,
        );
        let merged = must_some_msg(table.indirect_site(caller, 2), "merged indirect site");
        assert!(merged.is_canonical());
        assert_eq!(merged.top_targets[1].count, u64::MAX / 2);
        assert_eq!(merged.top_targets[0].count, u64::MAX / 2 + 1);
        let empty = PgoSiteTable::new_in(&[], &[], 0, TestHeap);
        let decayed = table.merge_decayed(&empty, 1_000, 1_000, TestHeap);
        let bytes = decayed.encode(TestHeap);
        let decoded = must_ok_msg(PgoSiteTable::decode(&bytes, TestHeap), "canonical BPG1");
        assert_eq!(decoded.indirect_site_entries(), table.indirect_site_entries());
        assert_eq!(decoded.site_entries(), table.site_entries());
        assert_eq!(decoded.body_entries(), table.body_entries());
    }
}
