//! Project exporter records and data into the folding core and dispatch hash jobs.

pub use crate::icf_core::{DataDedupPlan, IcfPlan, IcfStats, ParamMergeGroup};
use crate::icf_core::{
    Datum, Digest, Entry, FoldError, HashJobs, Node, Records, RefinementWork, Source, fold_records,
};
pub(crate) use crate::icf_core::dedup_readonly_data;
use blaze_code::record::{Space, Symbol, Target};
use blaze_own::Alloc;
use blaze_tier::record::RelocKind;

use crate::error::ExportError;
use crate::input::{Data, DataPlace};
use crate::layout::{Member, reloc_kind_tag};
use crate::par::ExportRunner;
use crate::plant::{Plant, Planted};

struct Inputs<'a, 'r> {
    members: &'a [Member<'r>],
    data: &'a [Data<'r>],
}

impl Source for Inputs<'_, '_> {
    fn members(&self) -> usize { self.members.len() }
    fn member(&self, index: usize) -> Option<Node<'_>> {
        let member = self.members.get(index)?;
        Some(Node { symbol: member.symbol, record: member.record })
    }
    fn data_len(&self) -> usize { self.data.len() }
    fn target(&self, index: usize) -> Option<Target> { self.data.get(index).map(|data| data.target) }
    fn tag(&self, kind: RelocKind) -> u64 { reloc_kind_tag(kind) }
}

impl From<FoldError> for ExportError {
    fn from(error: FoldError) -> Self {
        match error {
            FoldError::Allocation { what, cause } => Self::Allocation { what, cause },
            FoldError::Integer { what, len, cause } => Self::Integer { what, len, cause },
            FoldError::Limit(what, len) => Self::TooLarge { what, len },
            FoldError::Incomplete(what) => Self::IncompleteWorker { what },
        }
    }
}

struct Jobs<'a, R>(&'a R);

impl<R: ExportRunner> HashJobs for Jobs<'_, R> {
    type Error = ExportError;

    fn dispatch(
        &self, entries: &mut [Entry], job: impl Fn(&mut [Entry]) + Sync,
    ) -> Result<(), ExportError> {
        self.0.try_for_each_chunk_mut(entries, 128, |_, chunk| job(chunk))
            .map_err(|error| ExportError::Runner { what: "ICF hashing", error })
    }
}

pub(crate) fn fold_records_fixed_point_par<R: ExportRunner>(
    members: &[Member<'_>],
    order: &[u32],
    by_symbol: &[u32],
    data: &[Data<'_>],
    by_target: &[u32],
    data_dedup: Option<&DataDedupPlan>,
    pinned_symbols: &[Symbol],
    is_x86_64: bool,
    runner: &R,
    plant: impl Planted<Plant>,
) -> Result<IcfPlan, ExportError> using alloc: Alloc<'_> {
    let records = Records { source: Inputs { members, data }, order, by_symbol, by_target, data_dedup };
    fold_records(&records, pinned_symbols, is_x86_64, &Jobs(runner),
        !plant.has(Plant::MergeNonIdenticalIcf), &mut RefinementWork::default())
}

impl Datum for Data<'_> {
    fn align(&self) -> u32 { self.align }
    fn byte_len(&self) -> usize { self.bytes.len() }

    fn candidate(&self) -> Option<Symbol> {
        // Named statics retain allocation identity even when their read-only bytes match.
        if self.place == DataPlace::ReadOnly && self.target.space == Space::Vtable && !self.bytes.is_empty() {
            Some(self.target.symbol)
        } else {
            None
        }
    }

    fn digest(&self) -> Digest {
        let mut hash = Digest::new();
        hash.space(self.target.space);
        hash.bytes(self.bytes);
        hash.len(self.words.len());
        for word in self.words {
            hash.word(u64::from(word.at));
            hash.word(u64::from_le_bytes(word.addend.to_le_bytes()));
            hash.word(u64::from(word.target.is_some()));
            if let Some(target) = word.target {
                hash.target(target);
            }
        }
        hash.len(self.outside.len());
        for (symbol, name) in self.outside {
            hash.bytes(&symbol.0);
            hash.bytes(name.as_bytes());
        }
        hash
    }

    fn same_data(&self, other: &Self) -> bool {
        self.target.space == other.target.space
            && self.bytes == other.bytes
            && self.words == other.words
            && self.outside == other.outside
    }
}

#[cfg(test)]
pub(crate) use crate::icf_core::VerifyError;

#[cfg(test)]
pub(crate) fn verify_icf_soundness(
    members: &[Member<'_>],
    order: &[u32],
    by_symbol: &[u32],
    data: &[Data<'_>],
    by_target: &[u32],
    data_dedup: Option<&DataDedupPlan>,
    rep: &[u32],
) -> Result<(), VerifyError> {
    let records = Records { source: Inputs { members, data }, order, by_symbol, by_target, data_dedup };
    with alloc = blaze_own::testing::heap().alloc() {
        crate::icf_core::verify(&records, rep)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        FoldError, Inputs, Jobs, Member, Records, RefinementWork, Space, Symbol, Target,
        VerifyError, fold_records, verify_icf_soundness,
    };
    use blaze_own::{DropWith, LinearGuard, cap::Vec as CapVec};
    use crate::par::SequentialExportRunner;
    use blaze_tier::record::{
        Declare, DeclaredKind, Declares, Emitted, Reloc, RelocKind, declare, encoded, read, seal,
    };

    #[track_caller]
    fn must_ok<T, E: core::fmt::Debug>(result: Result<T, E>) -> T {
        match result {
            Ok(value) => value,
            Err(error) => panic!("ICF test failed: {error:?}"),
        }
    }

    struct Functions;

    impl Declares for Functions {
        fn declared(&self, _: Target) -> Option<Declare<'_>> {
            Some(Declare { kind: DeclaredKind::Instance, item: 1, name: b"function" })
        }
    }

    fn symbol(p: usize) -> Symbol {
        let mut bytes = [0; 32];
        bytes[..4].copy_from_slice(&must_ok(u32::try_from(p + 1)).to_be_bytes());
        Symbol(bytes)
    }

    fn check_graph(
        count: usize,
        calls: impl Fn(usize) -> [Option<usize>; 2],
        check: impl FnOnce(&[u32]),
    ) -> usize {
        check_graph_in_order(count, calls, None, |rep, _| check(rep))
    }

    fn check_graph_in_order(
        count: usize,
        calls: impl Fn(usize) -> [Option<usize>; 2],
        order: Option<&[u32]>,
        check: impl FnOnce(&[u32], u32),
    ) -> usize {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut bytes = LinearGuard::new(CapVec::with_capacity(count), move |v| v.drop_with(alloc));
            for p in 0..count {
                let mut emitted = Emitted::new_in(alloc);
                for q in calls(p).into_iter().flatten() {
                    let at = must_ok(u32::try_from(emitted.code.len()));
                    emitted.code.extend_from_slice(&0x9400_0000u32.to_le_bytes());
                    let target = emitted.target(Target { space: Space::Func, symbol: symbol(q) });
                    emitted.relocs.push(Reloc {
                        at, in_relro: false, kind: RelocKind::Branch26, target, addend: 0,
                    });
                }
                emitted.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes());
                must_ok(declare(&mut emitted, &Functions));
                bytes.push(encoded(&must_ok(seal(emitted)), alloc));
            }
            let mut members = LinearGuard::new(CapVec::with_capacity(count), move |v| v.drop_with(alloc));
            let mut by_symbol = LinearGuard::new(CapVec::with_capacity(count), move |v| v.drop_with(alloc));
            for (p, record) in bytes.iter().enumerate() {
                members.push(Member {
                    symbol: symbol(p), record: must_ok(read(record.as_slice())), tier: None,
                });
                by_symbol.push(must_ok(u32::try_from(p)));
            }
            // Big-endian symbols stay sorted by member number for every layout.
            let by_symbol = by_symbol.as_slice();
            let records = Records {
                source: Inputs { members: members.as_slice(), data: &[] },
                order: order.unwrap_or(by_symbol), by_symbol, by_target: &[], data_dedup: None,
            };
            let mut work = RefinementWork::default();
            let plan = LinearGuard::new(
                must_ok(fold_records(&records, &[], false, &Jobs(&SequentialExportRunner), true, &mut work)),
                move |v| with alloc = alloc { v.free() },
            );
            assert_eq!(verify_icf_soundness(
                records.source.members, records.order, records.by_symbol, &[], &[], None, plan.rep.as_slice(),
            ), Ok(()));
            check(plan.rep.as_slice(), plan.stats.icf_rounds);
            work.touches
        }
    }

    #[test]
    fn invalid_indices_fail_before_record_access() {
        assert_eq!(
            verify_icf_soundness(&[], &[u32::MAX], &[], &[], &[], None, &[]),
            Err(VerifyError::Length { expected: 1, actual: 0 }),
        );
        assert_eq!(
            verify_icf_soundness(&[], &[u32::MAX], &[], &[], &[], None, &[0]),
            Err(VerifyError::Setup(FoldError::Limit("ICF member index", u64::from(u32::MAX)))),
        );
        assert_eq!(
            verify_icf_soundness(&[], &[], &[0], &[], &[], None, &[]),
            Err(VerifyError::Setup(FoldError::Incomplete("ICF symbol index"))),
        );
    }

    #[test]
    fn permutations_preserve_folded_pairs_and_rounds() {
        // Splitters 1 and 2 distinguish 5/6 at the same site. Both 5/6 and
        // 7/8 are queued too, so mutating either mid-wave can skip a round.
        let calls = [
            [None, None],
            [Some(0), None], [Some(1), None], [Some(3), None], [Some(4), None],
            [Some(1), Some(0)], [Some(2), Some(0)],
            [Some(5), Some(1)], [Some(6), Some(1)],
            [Some(7), Some(0)], [Some(8), Some(0)], [Some(7), Some(0)],
        ];
        let classes = [0usize, 1, 2, 3, 3, 5, 6, 7, 8, 9, 10, 9];
        for order in [
            [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
            [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
            [2, 8, 4, 6, 0, 11, 5, 10, 3, 1, 9, 7],
        ] {
            check_graph_in_order(calls.len(), |p| calls[p], Some(&order), |rep, rounds| {
                let mut first = [u32::MAX; 12];
                for (p, &member) in order.iter().enumerate() {
                    let class = classes[must_ok(usize::try_from(member))];
                    first[class] = first[class].min(must_ok(u32::try_from(p)));
                    assert_eq!(rep[p], first[class], "member {member} in {order:?}");
                }
                // Initial partition, three successive splits, then the final drain.
                assert_eq!(rounds, 5, "order {order:?}");
            });
        }
    }

    #[test]
    fn twin_wrapper_chains_scale_with_affected_calls() {
        let chain = |n: usize| check_graph(
            2 * n,
            |p| [((p + 1) % n != 0).then_some(p + 1), None],
            |rep| {
                for i in 0..n {
                    let expected = must_ok(u32::try_from(i));
                    assert_eq!(rep[i], expected);
                    assert_eq!(rep[n + i], expected);
                }
            },
        );
        let small = chain(64);
        let large = chain(512);
        assert!(small > 0 && large > 0);
        assert!(large <= 16 * small, "reverse-edge touches grew from {small} to {large}");
    }

    #[test]
    fn swapped_call_sites_distinguish_round_one_children() {
        // a calls itself, b calls a. Only round one distinguishes their targets.
        let calls = [
            [Some(2), Some(3)], [Some(3), Some(2)], [Some(2), None], [Some(2), None],
        ];
        let touches = check_graph(calls.len(), |p| calls[p], |rep| {
            assert_ne!(rep[2], rep[3]);
            assert_ne!(rep[0], rep[1]);
        });
        assert_eq!(touches, 2);
    }
}
