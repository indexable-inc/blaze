//! Default JIT-on-call `blaze build` (`--jit`): resolves minimal `RunIds`, cached `NativeImage`,
//! and persisted `BPG1` PGO key, commits `JIT_BUILD_SHAPE` boot roots exactly once through the
//! linear [`JitRootBudget`] token, pins the cert's `.answer`/`.reach*` roots, renews the launch descriptor
//! without reading its held keys, and emits a directly-executable self-describing `blaze-launcher` binary.

use blaze_hash::{FixedState, Set, SetOpts};
use blaze_ladder::body_ids::{EntryBuffer, RowKind, Scratch, Stepped};
use blaze_ladder::front2::program::WorldImage;
use blaze_ladder::front2::program::lazy::SharedLazyFrontHandle;
use blaze_ladder::run::closure::SharedTyping;
use blaze_ladder::run::make_one::MOST_WALKED;
use blaze_ladder::run::special::run_roots;
use blaze_own::{Alloc, Erased, SharedAlloc, String, ThinStr, Vec};
use blaze_run::guarded::GuardedVec;
use bstd::Cx;
use bstd::fs::Fs;
use bstd::mem::Frame;
use bstd::out::Out;

use crate::body_types::{SyncPackDirs, TreesSeen};
use crate::code_pool::{CodePool, DepBodyIrPool, DepBodyIrWriteback, MAX_WORKERS};
use crate::code_store::HomeCodeStore;
use crate::compile_stats::CompileTopStats;
use crate::engine_check::{DeclaredCalls, Standing};
use crate::engine_records::EngineRecords;
use crate::engine_start::{RunProcs, StartError, body_ids_with_root, end_procs, start_facts};
use crate::phases::Phases;
use crate::{CliError, program, run_names, run_package};

use super::assemble::crate_of_item;
use super::error::{ExportCliError, Ignore, box_err, owned_fmt, owned_str};
use super::link::{ensure_output_parent_dir, write_executable};
use super::walk::{
    ExportWalkCounts, WalkInputs, WalkState, check_walk_live, publish_export_walk,
    report_unbuilt_stubs, seed_export_walk_roots, stage_export_walk,
};
use super::walk_cache::{
    EXPORT_VERIFIED_DOMAIN, JIT_BUILD_SHAPE, LazyVerifyMaker, WALK_ROW_SCRATCH_FRAME,
    WalkEdgeRecorder, checkpoint_export_roots,
    record_verified_made, step_row_serial_with_edges,
};
use super::{build_program_shape, report_build_activity};

/// A speculative make may only consume its producing check. In particular
/// it cannot start a second workspace check or wait for a sibling worker.
struct EntryColumns<'a> {
    front: &'a SharedLazyFrontHandle,
    current: (blaze_typeck::ItemKey, &'a [u8]),
    alloc: Alloc<'static>,
}

impl blaze_ladder::front2::program::lazy::typed::KeptBodies for EntryColumns<'_> {
    fn source(&mut self, key: blaze_typeck::ItemKey) -> Result<
        blaze_ladder::front2::program::lazy::typed::BodySource,
        blaze_ladder::front2::program::lazy::typed::TypedGap,
    > {
        use blaze_ladder::front2::program::lazy::typed::{BodySource, TypedGap};
        let other;
        let bytes = if key == self.current.0 {
            self.current.1
        } else {
            other = self.front.get_typed_bytes(key).ok_or(TypedGap::NoRecord { key })?;
            other.as_slice()
        };
        blaze_typeck::checked_record::decode(bytes, self.alloc)
            .map(BodySource::Read)
            .map_err(|why| TypedGap::Record { key, why })
    }
}

impl crate::engine_check::EarlyEntry {
    pub(crate) fn take(
        &mut self,
        item: blaze_typeck::ItemKey,
        symbol: [u8; 32],
        name: &[u8],
    ) -> Option<crate::engine_check::EarlyCode> {
        if item == self.item && self.symbol.is_none_or(|entry| entry == symbol) {
            return self.bytes.take();
        }
        let mut calls = self.calls.lock();
        let call = calls.orders.get_mut(&item)?;
        if call.name.as_slice() != name || blaze_ladder::symbols::fn_symbol_of_name(name).0 != symbol {
            return None;
        }
        call.code.take()
    }
}

type OrderRecords<'n> = (blaze_ladder::run::make_one::NamesRecords<'n>, &'n crate::front_load::StoreLoad<'n>);

impl crate::engine_check::EarlyCalls {
    fn append(
        &mut self,
        children: DeclaredCalls,
        probe: &mut blaze_own::cap::Vec<blaze_typeck::ItemKey>,
    ) using alloc: Alloc<'_> {
        for (item, name) in children {
            if self.orders.len() + 1 >= super::walk::WALK_LOOKAHEAD {
                break;
            }
            if !self.orders.contains_key(&item) {
                self.orders.insert(item, crate::engine_check::EarlyCall {
                    name, claimed: false, code: None, children: None,
                });
                probe.push(item);
            }
        }
    }
}

impl crate::engine_check::EarlyJit {
    fn declarations(
        entry: blaze_typeck::ItemKey,
        bytes: &[u8],
        frame: &Frame,
        heap: &'static blaze_own::Heap,
    ) -> Result<DeclaredCalls, ThinStr<SharedAlloc<'static>>> {
        let words = |args: core::fmt::Arguments<'_>| {
            ThinStr::from_str_in(bstd::mem::format_in!(frame, "{args}").as_str(), heap.shared())
        };
        let mut calls = Vec::new_in(heap.shared());
        let view = blaze_ladder::code_records::EntryView::read(bytes)
            .map_err(|why| words(format_args!("{why}")))?;
        view.each_declared(|decl| {
            if calls.len() + 1 < super::walk::WALK_LOOKAHEAD && decl.tabled != entry {
                let ground = blaze_ladder::symbols::fn_symbol(
                    decl.tabled, blaze_typeck::List::EMPTY, blaze_typeck::PTys::EMPTY, heap.alloc(),
                ).map_err(|why| words(format_args!("{why:?}")))?;
                if ground == blaze_ladder::symbols::fn_symbol_of_name(decl.name) {
                    calls.push((decl.tabled, Vec::from_slice_in(decl.name, heap.shared())));
                }
            }
            Ok(())
        }, |why| words(format_args!("{why}")))?;
        Ok(calls)
    }

    /// Each declaration and body probes once after publication. No front,
    /// loader, or maker is called with the order index locked.
    pub(crate) fn emit_call<'n>(
        &self,
        item: blaze_typeck::ItemKey,
        mut open: impl FnMut() -> Option<OrderRecords<'n>>,
        heap: &'static blaze_own::Heap,
    ) {
        let Some(entry) = self.emitted.get() else { return };
        if !entry.calls.lock().orders.contains_key(&item) {
            return;
        }
        let mut pending = with alloc = heap.alloc() {
            let mut pending = crate::guarded::Scratch::new();
            pending.push(item);
            pending
        };
        let mut at = 0;
        while let Some(&callee) = pending.get(at) {
            at += 1;
            if self.front.get_typed_bytes(callee).is_none() {
                continue;
            }
            let name = {
                let mut calls = entry.calls.lock();
                let call = calls.orders.get_mut(&callee).expect("published order");
                if call.claimed {
                    continue;
                }
                call.claimed = true;
                call.name.clone()
            };
            let Some((names, load)) = open() else { return };
            let mut children = Vec::new_in(heap.shared());
            let code = self.make_ready(callee, entry.item, &name, names, load, heap).map(|made| {
                made.and_then(|bytes| {
                    children = Self::declarations(entry.item, &bytes, names.frame, heap)?;
                    Ok(bytes)
                })
            });
            let mut calls = entry.calls.lock();
            let call = calls.orders.get_mut(&callee).expect("claimed order");
            call.code = code;
            call.children = Some(children);
            loop {
                let next = calls.next;
                let Some((_, row)) = calls.orders.get_index_mut(next) else { break };
                let Some(ready) = row.children.take() else { break };
                calls.next += 1;
                with alloc = heap.alloc() { calls.append(ready, &mut pending); }
            }
        }
    }

    /// Runs on the producer, before its stretch is reset. No store or walk
    /// capability crosses this boundary. Failure belongs to this attempt
    /// only and cannot replace a later frontend diagnostic.
    #[inline(never)]
    pub(crate) fn emit_entry<'n>(
        &self,
        item: blaze_typeck::ItemKey,
        lib: blaze_id::ItemKey,
        mut open: impl FnMut() -> Option<OrderRecords<'n>>,
        heap: &'static blaze_own::Heap,
    ) {
        use crate::engine_check::{EarlyCalls, EarlyEntry};
        use blaze_ladder::front2::source::NamesSource;

        let Some((names, load)) = open() else { return };
        let Some(root) = names.records.root_module(0) else { return };
        if names.records.home_of(lib) != Some(root) || names.records.member_owner(lib).is_some() {
            return;
        }
        let words = |args: core::fmt::Arguments<'_>| {
            ThinStr::from_str_in(bstd::mem::format_in!(names.frame, "{args}").as_str(), heap.shared())
        };
        let mut symbol = None;
        let mut calls = EarlyCalls { orders: blaze_hash::IndexMap::new_in(heap.shared()), next: 0 };
        let mut pending = with alloc = heap.alloc() { crate::guarded::Scratch::new() };
        let result = (|| {
            let roots = blaze_ladder::run::special::roots(names.records, names.frame, heap.alloc(), heap.alloc())
                .map_err(|why| words(format_args!("{why}")))?;
            let entry = crate::run_parent::Start::maker_entry(&roots);
            if entry != Some(item) {
                // A hosted program's exported entry can be distinct from main.
                return Ok(None);
            }
            let row = roots.shim().map_or_else(|| roots.root(0), |shim| shim.main);
            symbol = Some(row.symbol.0);
            let Some(code) = self.make_ready(item, item, row.name, names, load, heap) else {
                return Ok(None);
            };
            let bytes = code?;
            let children = Self::declarations(item, &bytes, names.frame, heap)?;
            with alloc = heap.alloc() { calls.append(children, &mut pending); }
            Ok(Some(bytes))
        })();
        let bytes = match result {
            Ok(None) => return,
            Ok(Some(bytes)) => Ok(bytes),
            Err(why) => Err(why),
        };
        self.emitted.get_or_init(|| blaze_own::Box::new_in(EarlyEntry {
            item, builder: self.builder, symbol, bytes: Some(bytes),
            calls: blaze_core::lock::Lock::new("engine.bodies.jit", calls),
        }, heap.shared()));
        for &callee in pending.as_slice() {
            self.emit_call(callee, &mut open, heap);
        }
    }

    #[inline(never)]
    fn make_ready(
        &self,
        item: blaze_typeck::ItemKey,
        entry: blaze_typeck::ItemKey,
        name: &[u8],
        names: blaze_ladder::run::make_one::NamesRecords<'_>,
        load: &crate::front_load::StoreLoad<'_>,
        heap: &'static blaze_own::Heap,
    ) -> Option<crate::engine_check::EarlyCode> {
        use blaze_ladder::front2::program::lazy::typed::TypedGap;
        let words = |args: core::fmt::Arguments<'_>| {
            ThinStr::from_str_in(bstd::mem::format_in!(names.frame, "{args}").as_str(), heap.shared())
        };
        let result = (|| {
            // A missing speculative body must still pass through the loader's
            // refusal and expansion checks below.
            let Some(body) = self.front.get_typed_bytes(item) else { return Ok(None) };
            let proof = crate::run_ids::Checked::Clean.runs(item).map_err(|why| words(format_args!("{why}")))?;
            let typing = blaze_ladder::run::make_one::ByKind::new(EntryColumns {
                front: &self.front, current: (item, body.as_slice()), alloc: heap.alloc(),
            });
            let mut maker = CodePool::serial_maker::<crate::run_ids::Runnable, _>(
                names, Some(entry), blaze_ladder::run::special::MakerStart::ByRule, typing, &self.builder,
                Some(blaze_ladder::run::make_one::MakeWatch::silent()), Some(&self.front), None, None, heap.alloc(),
            );
            // A ground entry never participates in generic poly-code reuse.
            let order = blaze_ladder::body_ids::Order { tabled: item, kind: RowKind::Instance, checked_body_digest: None };
            let mut bytes = EntryBuffer::new(blaze_own::cap::Vec::new(), heap.alloc());
            match maker.make_order(order, &proof, name, &mut bytes) {
                Ok(()) => {
                    let mut owned = Vec::with_capacity_in(bytes.len(), heap.shared());
                    owned.extend_from_slice(&bytes);
                    Ok(Some(crate::engine_check::EarlyProduct {
                        name: Vec::from_slice_in(name, heap.shared()),
                        body: body.clone(),
                        lower: None,
                        code: owned,
                    }))
                }
                Err(why @ blaze_ladder::body_ids::WalkError::Make {
                    why: blaze_ladder::run::RunError::Front2(
                        blaze_ladder::front2::program::Front2Refusal::Lazy(
                            blaze_ladder::front2::program::lazy::LazyRefusal::Typed {
                                gap: TypedGap::Record { .. }, ..
                            },
                        ),
                    ), ..
                }) => Err(words(format_args!("{why}"))),
                // Only the ordinary walk has the complete sources and the command's
                // failure policy. Reissue item refusals there, including local bodies.
                Err(why) if why.scope() == blaze_ladder::scope::Scope::One => Ok(None),
                Err(why) => Err(words(format_args!("{why}"))),
            }
        })();
        let bytes = match (result, load.refused()) {
            (Err(error), Some((at, why))) => Err(words(format_args!("{error} (crate {at}: {why})"))),
            (Ok(_), Some((at, why))) => Err(words(format_args!("cannot open crate {at}: {why}"))),
            (Ok(bytes), None) => Ok(bytes),
            (Err(why), None) => Err(why),
        };
        if let Some(expansion) = load.with_first_unserved_error_since(0, |why| words(format_args!("{why}"))) {
            return Some(Err(match bytes {
                Ok(_) => expansion,
                Err(why) => words(format_args!("{why} (expansion: {expansion})")),
            }));
        }
        bytes.transpose()
    }
}

/// Linear single-commit root budget for default JIT-on-call `blaze build` (Rules 73, 74, 96).
///
/// Intentionally neither `Copy` nor `Clone`: consuming `self` in [`JitRootBudget::commit_boot_only`]
/// or via a walk checkpoint makes double-writing `jit_today` impossible at compile time and returns
/// [`JitRootsCommitted`] as proof before launcher emission.
pub(super) struct JitRootBudget<'a> {
    today: crate::start_list::Today,
    extra_keys: crate::guarded::Scratch<'a, blaze_cas::Key>,
}

/// Proof token returned once [`JitRootBudget`] has rooted JIT boot tables.
pub(super) struct JitRootsCommitted(());

impl<'a> JitRootBudget<'a> {
    pub(super) fn new(today: crate::start_list::Today, extra_keys: crate::guarded::Scratch<'a, blaze_cas::Key>) -> Self {
        Self { today, extra_keys }
    }

    /// Only a successful bounded walk publishes this program root. The same
    /// frontier can stop at its step limit before reaching every hot symbol.
    /// Reusing its lease skips repeating those steps, never authorizes code.
    fn bind_prewarm(
        &mut self,
        producer: blaze_ids::ContentId,
        launcher: Option<&[u8; 32]>,
        merged_profile: Option<&[u8]>,
        mode: [bool; 3],
        candidates: &[blaze_run::pgo_warmup::WarmupCandidate],
    ) {
        let mut key = blaze_ids::Hasher::new("blaze build: bounded PGO frontier 2");
        key.id(&self.today.name.id()).part(self.today.certificate.bytes()).id(&producer);
        key.part(launcher.map_or(&[][..], |digest| &digest[..]));
        key.part(&mode.map(u8::from));
        // The CAS record below already authenticates the internal profile. An
        // external merge has no record key and can change without moving it.
        key.update(&[u8::from(merged_profile.is_some())]);
        if let Some(bytes) = merged_profile {
            key.part(bytes);
        }
        for table in self.today.tables {
            key.id(&table.0);
        }
        // The profile pointer can move without changing the launcher slot.
        // Keep both it and the verified record target in this generation.
        key.update(&(self.extra_keys.as_slice().len() as u64).to_le_bytes());
        for record in self.extra_keys.as_slice() {
            key.id(&record.0);
        }
        key.update(&(JIT_BUILD_PGO_WARMUP_BUDGET.max_frontier_steps as u64).to_le_bytes());
        for candidate in candidates {
            key.update(&candidate.symbol);
        }
        self.today.name = crate::start_list::ListName::of(&key.finish());
    }

    pub(super) fn commit_boot_only<D: blaze_core::Driver>(
        self,
        lent: &blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
        heap: &'static blaze_own::Heap,
    ) -> Result<JitRootsCommitted, CliError> {
        crate::store::roots::keep_program(lent, &self.today, None, self.extra_keys.as_slice())
            .map_err(|why| box_err(ExportCliError::KeepRoots { class: "jit program", why }, heap))?;
        Ok(JitRootsCommitted(()))
    }

    /// Consumes the budget once a walk (`publish_export_walk` or `checkpoint_export_roots`)
    /// has already persisted `self.today` and `self.extra_keys`.
    fn committed_via_checkpoint(self) -> JitRootsCommitted {
        JitRootsCommitted(())
    }
}

/// A lazily opened dependency can fail during lowering. Inspect the final
/// refusal after all consumers have finished, before spending any root budget.
fn publish_jit<T>(
    cx: &Cx,
    heap: &'static blaze_own::Heap,
    refused: Option<&'static str>,
    publish: impl FnOnce() -> Result<T, CliError>,
) -> Result<T, CliError> {
    if let Some(why) = refused {
        return Err(CliError::RunNames(run_names::RunNamesError::Trees { why }));
    }
    check_walk_live(cx, heap)?;
    publish()
}

#[cfg(test)]
#[test]
fn failed_or_cancelled_frontend_cannot_publish_a_jit_root() {
    use blaze_cas::plain::{Liveness, Namespace, Settings};
    use blaze_core::sim::{Faults, Sim};
    use blaze_ids::ContentId;
    use crate::store::plain_place::{Facts, config, open, test_cx};

    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    for (refused, cancelled) in [(Some("missing crate tree"), false), (None, true), (None, false)] {
        let mut cfg = config(
            blaze_core::FileName::new("store").expect("dir"),
            &Settings::default(),
            Facts { boot: Some(1), nonce: 1 },
            alloc,
        );
        cfg.liveness = Liveness::Reached;
        let lent = open(Sim::new(19, Faults::default()), cfg, alloc).expect("open store");
        let table = blaze_cas::Key(ContentId([1; 32]));
        lent.put(&table, Namespace::LOCAL, blaze_keyed::kind::ReservedTag::Drive.tag(), b"boot").expect("stage boot");
        let today = crate::start_list::Today {
            name: crate::start_list::ListName::of(&ContentId([2; 32])),
            certificate: crate::start_list::Certificate::for_tests([3; 32]),
            tables: [table; 2],
        };
        let name = crate::store::roots::RootName::program(&today.name);
        let budget = JitRootBudget::new(today, with alloc = alloc { crate::guarded::Scratch::new() });
        let stop = bstd::cx::CancelSource::new();
        let cx = test_cx().with_cancel_token(&stop.token());
        if cancelled {
            stop.cancel();
        }
        let result = publish_jit(&cx, heap, refused, || budget.commit_boot_only(&lent, heap));
        let success = refused.is_none() && !cancelled;
        match result {
            Ok(_) => assert!(success),
            Err(error) => {
                assert!(!success);
                if let Some(expected) = refused {
                    let CliError::RunNames(run_names::RunNamesError::Trees { why }) = &error else {
                        panic!("lost tree diagnostic");
                    };
                    assert_eq!(*why, expected);
                } else {
                    let message = bstd::mem::format_in!(cx.frame(), "{error}");
                    assert!(message.as_str().contains("cancelled"));
                }
                bstd::error::ignored(error, crate::Ignore::AssertedFailure);
            }
        }
        lent.commit().expect("even a later commit cannot publish rejected roots");
        assert_eq!(lent.has_root(name.as_str()), success);
    }
}

#[cfg(test)]
#[test]
fn prewarm_checkpoint_requires_the_same_live_generation() {
    use blaze_cas::plain::{Liveness, Namespace, ROOT_LIFE_NS, Settings};
    use blaze_core::sim::{Faults, Sim};
    use blaze_ids::ContentId;
    use crate::store::plain_place::{Facts, config, open};
    use crate::store::roots::RootName;

    let alloc = blaze_own::testing::heap().alloc();
    let process = |sim, nonce| {
        let mut cfg = config(
            blaze_core::FileName::new("store").expect("dir"),
            &Settings::default(),
            Facts { boot: Some(1), nonce },
            alloc,
        );
        cfg.liveness = Liveness::Reached;
        open(sim, cfg, alloc).expect("open store")
    };
    let key = |byte| blaze_cas::Key(ContentId([byte; 32]));
    let today = crate::start_list::Today {
        certificate: crate::start_list::Certificate::for_tests([1; 32]),
        name: crate::start_list::ListName::of(&key(2).0),
        tables: [key(3), key(4)],
    };
    let generation = |today, producer, profile, symbol, launcher, merged, deferred| {
        let extra = with alloc = alloc {
            let mut keys = crate::guarded::Scratch::with_capacity(2);
            keys.extend_from_slice(&[key(5), key(profile)]);
            keys
        };
        let mut budget = JitRootBudget::new(today, extra);
        budget.bind_prewarm(key(producer).0, Some(&[launcher; 32]), Some(&[merged]), [false, deferred, false], &[blaze_run::pgo_warmup::WarmupCandidate {
            symbol: [symbol; 32], weight: 100, want_opt: true,
        }]);
        budget.today
    };
    let warm = generation(today, 6, 7, 8, 9, 10, false);
    let root = RootName::program(&warm.name);
    let lent = process(Sim::new(106, Faults::default()), 1);
    assert!(!lent.rely_root(root.as_str(), ROOT_LIFE_NS).is_live());
    for byte in [3, 4, 5, 7, 9] {
        lent.put(&key(byte), Namespace::LOCAL, blaze_keyed::kind::ReservedTag::Drive.tag(), &[byte]).expect("put");
    }
    crate::store::roots::keep_program(&lent, &warm, None, &[key(5), key(7), key(9)]).expect("checkpoint");
    lent.commit().expect("commit");
    let lent = process(lent.into_store().into_driver(), 2);
    let changed = crate::start_list::Today { certificate: crate::start_list::Certificate::for_tests([11; 32]), ..today };
    let tables = crate::start_list::Today { tables: [key(12), key(4)], ..today };
    for other in [
        today, generation(changed, 6, 7, 8, 9, 10, false), generation(tables, 6, 7, 8, 9, 10, false),
        generation(today, 11, 7, 8, 9, 10, false), generation(today, 6, 11, 8, 9, 10, false),
        generation(today, 6, 7, 11, 9, 10, false), generation(today, 6, 7, 8, 11, 10, false),
        generation(today, 6, 7, 8, 9, 11, false), generation(today, 6, 7, 8, 9, 10, true),
    ] {
        assert!(!lent.rely_root(RootName::program(&other.name).as_str(), ROOT_LIFE_NS).is_live());
    }
    assert!(lent.rely_root(root.as_str(), ROOT_LIFE_NS).is_live());
    lent.commit().expect("renew");
    let mut sim = lent.into_store().into_driver();
    sim.advance(core::time::Duration::from_nanos(ROOT_LIFE_NS + 1));
    assert!(!process(sim, 3).rely_root(root.as_str(), ROOT_LIFE_NS).is_live());
}

/// Bounded PGO warm-up budget for default `blaze build` (`--jit`) when a prior JIT run persisted
/// a `BPG1` profile (Rule 18).
const JIT_BUILD_PGO_WARMUP_BUDGET: blaze_run::pgo_warmup::WarmupBudget = blaze_run::pgo_warmup::WarmupBudget {
    max_jobs: 64,
    max_frontier_steps: 256,
    min_weight: crate::pgo_store::PGO_OPT_PROMOTE_THRESHOLD,
    opt_threshold: crate::pgo_store::PGO_OPT_PROMOTE_THRESHOLD,
};

/// Decodes persisted `BPG1` bytes and plans the bounded, deterministic batch of hot symbols for
/// optional `blaze build` PGO pre-warm via [`blaze_run::pgo_warmup::plan_pgo_warmup`].
pub(super) fn plan_jit_build_pgo_warmup<'a>(
    pgo_bytes: &[u8],
    alloc: Alloc<'a>,
) -> Result<GuardedVec<'a, blaze_run::pgo_warmup::WarmupCandidate>, crate::pgo_store::PgoStoreError> {
    let hot_map = crate::pgo_store::hot_symbols_in(pgo_bytes, alloc)
        .map_err(crate::pgo_store::PgoStoreError::Decode)?;
    if hot_map.is_empty() {
        return Ok(GuardedVec::new_in(alloc));
    }
    let weights = with alloc = alloc {
        let mut weights = crate::guarded::Scratch::with_capacity(hot_map.len());
        weights.extend_from_iter(hot_map.iter().map(|(&sym, &weight)| (sym, weight)));
        weights
    };
    Ok(blaze_run::pgo_warmup::plan_pgo_warmup(
        weights.as_slice(),
        &|_| false,
        JIT_BUILD_PGO_WARMUP_BUDGET,
        alloc,
    ))
}

/// Telemetry produced by [`run_parallel_stub_check_walk`] when `blaze build --compile-all` runs
/// a parallel dev-profile reachability walk without ThinLTO or AOT Mach-O/ELF linking.
#[derive(Clone, Copy, Default)]
pub(super) struct StubCheckWalkSummary {
    walk_ns: u64,
    verify_ns: u64,
    compiled: usize,
    cached: usize,
    edge_hits: usize,
    unkeyed: usize,
    total_reachable: usize,
    hot_selected: usize,
    cold_skipped: usize,
    pgo_hot_hits: usize,
    fast_dev_bodies: usize,
    balanced_bodies: usize,
}

/// Telemetry produced by [`run_bounded_pgo_prewarm`] when `blaze build` pre-warms hot `BPG1`
/// PGO symbols into `HomeCodeStore` before emitting the JIT launcher executable.
#[derive(Clone, Copy, Default)]
pub(super) struct PgoPrewarmSummary {
    reused_frontier: bool,
    planned: usize,
    warmed: usize,
    compiled: usize,
    cached: usize,
    walk_ns: u64,
}

/// Runs a parallel dev-profile reachability and lowering walk (`EmitMode::Full`, ZERO ThinLTO,
/// ZERO assembly, ZERO Mach-O/ELF linking) for `blaze build --compile-all`.
///
/// Uses [`program::run_builder`] so compiled `CodeRecord`s share the exact dev-profile `CodeKey`s
/// with `blaze run` / `jit-exec` and stay flushed and rooted in `HomeCodeStore` for instant reuse
/// when `counts.stubs == 0`. Always refuses with [`ExportCliError::UnbuiltStubs`] before emitting any
/// launcher executable if any reached function lowers to an unbuilt stub.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "parallel dev-profile stub-check walk borrows command-scoped build tables directly without LTO or linking")]
fn run_parallel_stub_check_walk<'f, 'm, 'i>(
    cx: &Cx,
    standing: &mut Standing<'f, 'm>,
    picked: &run_package::Program<'f>,
    found: &run_names::Found<'m>,
    owner: run_names::Owner,
    list: &blaze_world::crate_list::CrateList<'static>,
    native_send: Option<crate::engine_native::NativeSend<'_>>,
    ids: crate::run_ids::ReadableRunIds<'i>,
    world: Option<WorldImage<'_>>,
    facts: &mut crate::work::Facts<'f, crate::sweep::FromMeta>,
    read: &mut EngineRecords<'m>,
    seen: &TreesSeen,
    jit_boot_shape: blaze_ids::ContentId,
    builder: blaze_ladder::code_records::Builder,
    budget: JitRootBudget<'_>,
    bundle: Option<(super::BundleScope, &mut Vec<u8, Alloc<'_>>)>,
    hot_filter: Option<&super::bundle_hot::HotBundlePolicy>,
    failure_policy: crate::code_pool::FailurePolicy,
    phases: &mut Phases,
    watch: &dyn blaze_screen::Watch,
) -> Result<(StubCheckWalkSummary, JitRootsCommitted), CliError> {
    let (root, frame, heap, lent) = (standing.checkout, standing.frame, standing.heap, standing.lent);

    let pack_dirs = SyncPackDirs::default();
    let typed = crate::engine_body_record::TypedFrom { cx, lent, records: standing.records(), alloc: heap.alloc() };
    let env = &facts.fetch_env;
    let sdk = standing.sdk_for_procs();
    let probes = standing.probes_for_procs();
    let inputs = RunProcs { cx, root, snapshot: found.snapshot(), graph: standing.graph, env, sdk, probes, scripts_producer: standing.producers.get::<blaze_ids::producer::Scripts>(), frame, names: standing.names, reflect_patches: standing.reflect_patches };
    let maker_procs = crate::job_texts::MadeOnce::new(|| inputs.make());
    let procs = crate::job_texts::Procs::ByNeed(&maker_procs);

    let scope_records =
        crate::front_load::ScopeRecords::new(found.snapshot(), blaze_world::crate_list::CrateGraph::len(list), heap);
    let impl_shelf: Option<&dyn blaze_ladder::front2::buckets::ShelfSource> = Some(standing.impl_shelf);
    let crates = run_names::crates_of_by_need(
        cx,
        found,
        owner,
        &mut *standing.store,
        &mut facts.bodies,
        read,
        &scope_records,
        env,
        &pack_dirs,
        frame,
        heap,
    )
    .map_err(CliError::RunNames)?;
    let (packs, _) = facts.bodies.lazy_trees(env, standing.graph.out, *list)
        .map_err(|why| CliError::RunNames(run_names::RunNamesError::Trees { why }))?;
    let names = run_names::names_in(cx, root, crates, procs, seen, impl_shelf, frame)
        .map_err(|why| CliError::RunNames(why.into()))?;
    super::completeness::audit_jit_runnability(names, found, ids, heap.alloc())?;

    watch.see(blaze_screen::Step::Began(blaze_screen::Stage::Roots));
    let native_export_items: &[blaze_id::ItemKey] = native_send.map_or(&[], |s| s.items);
    let roots = run_roots(
        names.records,
        names.lang_crates,
        builder.settings.panic,
        native_export_items,
        names.frame,
        heap.alloc(),
        heap.alloc(),
    )
    .map_err(|why| {
        box_err(
            ExportCliError::Roots { shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) },
            heap,
        )
    })?;

    let maker_entry = crate::run_parent::Start::maker_entry(&roots);
    let front = standing.take_walk_front(&ids)?;
    let early = standing.early_jit.take().filter(|row| {
        row.builder == builder && maker_entry == Some(row.item) && hot_filter.is_none()
    });
    let backing_heads = standing.frozen_heads_for(list)?;
    let backing_poly_code = crate::engine_seeds::StandingPolyCodeBacking::from_store(standing.store, heap.shared())?;
    let shared_front: SharedLazyFrontHandle = std::sync::Arc::new_in(
        front
            .with_backing_heads(backing_heads)
            .with_backing_poly_code(backing_poly_code),
        heap.shared(),
    );
    let export_workers = usize::try_from(standing.workers.get().min(cx.workers()).saturating_sub(1))
        .unwrap_or(0)
        .min(MAX_WORKERS);

    let maker = CodePool::serial_maker_of_roots_with_world::<crate::run_ids::Runnable, _>(
        names,
        maker_entry,
        &roots,
        SharedTyping::new(typed.over(ids), &shared_front, heap.alloc()),
        &builder,
        Some(blaze_ladder::run::make_one::MakeWatch::silent()),
        Some(&shared_front),
        None,
        None,
        heap.alloc(),
        world,
    );
    let codes = HomeCodeStore::new(lent).with_flight_home(cx, standing.place.home_root());

    let (walk, _rust_inits) = seed_export_walk_roots(&roots, &[], frame, heap)?;
    let scratch = Scratch::new_in(heap.alloc());
    let row_scratch = Frame::with_reserve(WALK_ROW_SCRATCH_FRAME, bstd::mem::Tag::Other)
        .map_err(|why| box_err(ExportCliError::Walk {
            symbol: [0; 32],
            shown: owned_fmt(format_args!("cannot reserve walk scratch frame: {why}"), cx.frame(), heap.alloc()),
        }, heap))?;
    let outcomes = with alloc = heap.alloc() { crate::guarded::Scratch::new() };
    let mut dep_typed_program = with alloc = heap.alloc() { crate::guarded::Scratch::new() };
    with alloc = heap.alloc() { dep_typed_program.extend_from_slice(budget.extra_keys.as_slice()); }
    let dep_typed_toolchain = with alloc = heap.alloc() { crate::guarded::Scratch::new() };

    let closed_crates_digest =
        crate::test_cache::closed_crates_digest_of_list(&builder, list, &ids, &standing.tools, heap.alloc());
    let export_verified_id = blaze_ids::ContentId::of(EXPORT_VERIFIED_DOMAIN, &budget.today.name.id().0);
    let mut verified = crate::test_cache::VerifiedCache::new(heap.alloc());
    verified
        .load_split(lent, export_verified_id, *budget.today.certificate.bytes(), closed_crates_digest)
        .map_err(|why| box_err(ExportCliError::VerifiedCache { at: "load", why }, heap))?;
    let counts = ExportWalkCounts::default();
    let root_count = walk.len();

    let dev_producer_digest = crate::producers::semantic_producer(&builder).0;
    let edge_recorder = WalkEdgeRecorder::load_in(
        lent,
        jit_boot_shape,
        *budget.today.certificate.bytes(),
        closed_crates_digest,
        dev_producer_digest,
        &verified,
        &mut dep_typed_program,
        frame,
        heap.alloc(),
        heap,
    )?;

    let sync_typed_export = crate::engine_body_record::SyncTypedFrom { records: standing.records(), ids: ids.lookup() };
    let dep_air_pool = DepBodyIrPool::new_in(heap.shared());
    let mut walk_state = WalkState {
        walk,
        next_row: 0,
        lent,
        codes,
        row_lir_keys: with alloc = heap.alloc() { crate::guarded::Scratch::new() },
        pending_typed_batches: Vec::new_in(heap.shared()),
        pending_body_ir_puts: Vec::new_in(heap.shared()),
        dep_typed_program,
        dep_typed_toolchain,
        maker,
        verified,
        edge_recorder,
        scratch,
        outcomes,
        counts,
        top_stats: Some(CompileTopStats::new_in(heap.shared())),
        row_scratch,
    };

    let walk_inputs = WalkInputs {
        cx,
        clock: &env.clock,
        root,
        crates,
        sync_typed_export,
        dep_air_pool: &dep_air_pool,
        shared_front: &shared_front,
        impl_shelf,
        maker_procs: &maker_procs,
        list,
        ids: &ids,
        builder: &builder,
        maker_entry,
        maker_start: roots.maker_start,
        export_workers,
        root_count,
        build_shape: jit_boot_shape,
        today: &budget.today,
        closed_crates_digest,
        export_verified_id,
        lto_producer_digest: dev_producer_digest,
        walk_lto_capture: None,
        hot_filter: hot_filter.map(|policy| {
            policy.for_walk(usize::from(roots.shim().is_some()) + super::bundle::TLS_SPECIALS.len())
        }),
        failure_policy,
        phases,
        err: standing.err,
        watch,
        bin_label: picked.bin,
        frame,
        heap,
    };
    let walk_ns = match stage_export_walk(&walk_inputs, &mut walk_state, early) {
        Ok(ns) => ns,
        Err(walk_err) => {
            if let Err(procs_err) = end_procs(cx, &maker_procs, standing.err, "build") {
                bstd::error::ignored(procs_err, Ignore::AfterFailure);
            }
            return Err(walk_err);
        }
    };
    if walk_state.counts.stubs > 0 {
        let report_res = report_unbuilt_stubs(
            cx,
            &walk_state.walk,
            walk_state.outcomes.as_slice(),
            0,
            walk_state.maker.as_maker(),
            names.records,
            list,
            standing.err,
            watch,
            heap,
        );
        watch.see(blaze_screen::Step::Says);
        let procs_res = end_procs(cx, &maker_procs, standing.err, "build");
        if let Err(report_err) = report_res {
            if let Err(procs_err) = procs_res {
                bstd::error::ignored(procs_err, Ignore::AfterFailure);
            }
            return Err(report_err);
        }
        procs_res?;
        return Err(box_err(ExportCliError::UnbuiltStubs { count: walk_state.counts.stubs }, heap));
    }

    end_procs(cx, &maker_procs, standing.err, "build")?;
    if let Some((scope, image)) = bundle {
        check_walk_live(cx, heap)?;
        super::bundle::boot_image(
            cx,
            &standing.native,
            standing.target,
            native_send,
            &walk_state,
            &roots,
            scope,
            &builder,
            names,
            frame,
            heap,
            image,
        )?;
    }
    publish_jit(cx, heap, seen.refused().or_else(|| packs.refused()), || {
        publish_export_walk(&walk_inputs, &mut walk_state)
    })?;
    phases.mark_cx(cx, "build_jit_stub_walk", frame);
    if let Some(top_stats) = walk_state.top_stats.filter(|stats| !stats.is_empty()) {
        phases.top_compile = Some(top_stats);
    }
    let edge_hits = walk_state.walk.edge_cache_hits();
    let total_reachable = walk_state.walk.len();
    let summary = StubCheckWalkSummary {
        walk_ns,
        verify_ns: walk_state.counts.verify_ns,
        compiled: walk_state.counts.compiled,
        cached: walk_state.counts.cached,
        edge_hits,
        unkeyed: walk_state.counts.unkeyed,
        total_reachable,
        hot_selected: walk_state.counts.hot_selected,
        cold_skipped: walk_state.counts.cold_skipped,
        pgo_hot_hits: walk_state.counts.pgo_hot_hits,
        fast_dev_bodies: walk_state.counts.fast_dev_bodies,
        balanced_bodies: walk_state.counts.balanced_bodies,
    };
    Ok((summary, budget.committed_via_checkpoint()))
}

/// Runs a bounded dev-profile PGO pre-warm walk (at most `JIT_BUILD_PGO_WARMUP_BUDGET.max_frontier_steps`
/// rows, stopping as soon as every planned `WarmupCandidate` is warmed into `HomeCodeStore`) for
/// default `blaze build` when a prior JIT run persisted hot `BPG1` weights (Rule 18).
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "bounded PGO pre-warm walk borrows command-scoped build tables directly without LTO or linking")]
fn run_bounded_pgo_prewarm<'f, 'm, 'i>(
    cx: &Cx,
    standing: &mut Standing<'f, 'm>,
    picked: &run_package::Program<'f>,
    found: &run_names::Found<'m>,
    owner: run_names::Owner,
    list: &blaze_world::crate_list::CrateList<'static>,
    native_export_items: &[blaze_id::ItemKey],
    ids: crate::run_ids::ReadableRunIds<'i>,
    world: Option<WorldImage<'_>>,
    facts: &mut crate::work::Facts<'f, crate::sweep::FromMeta>,
    read: &mut EngineRecords<'m>,
    seen: &TreesSeen,
    jit_boot_shape: blaze_ids::ContentId,
    builder: blaze_ladder::code_records::Builder,
    mut budget: JitRootBudget<'_>,
    launcher: Option<&[u8; 32]>,
    merged_profile: Option<&[u8]>,
    candidates: &[blaze_run::pgo_warmup::WarmupCandidate],
    phases: &mut Phases,
    watch: &dyn blaze_screen::Watch,
) -> Result<(PgoPrewarmSummary, JitRootsCommitted), CliError> {
    let (root, frame, heap, lent) = (standing.checkout, standing.frame, standing.heap, standing.lent);
    // Keep the verified entry cache shared across edits. Only the final GC
    // checkpoint, which owns the code and boot tables, is generation-specific.
    let export_verified_id = blaze_ids::ContentId::of(EXPORT_VERIFIED_DOMAIN, &budget.today.name.id().0);
    let producer = crate::producers::semantic_producer(&builder);
    let reflect = match standing.reflect_patches {
        blaze_proc_macro::hook::ComptimePatch::On => true,
        blaze_proc_macro::hook::ComptimePatch::Off => false,
    };
    budget.bind_prewarm(
        producer, launcher, merged_profile,
        [reflect, standing.defer_target_bodies, standing.lazy_dep_bodies], candidates,
    );
    let pack_dirs = SyncPackDirs::default();
    let typed = crate::engine_body_record::TypedFrom { cx, lent, records: standing.records(), alloc: heap.alloc() };
    let env = &facts.fetch_env;
    let sdk = standing.sdk_for_procs();
    let probes = standing.probes_for_procs();
    let inputs = RunProcs { cx, root, snapshot: found.snapshot(), graph: standing.graph, env, sdk, probes, scripts_producer: standing.producers.get::<blaze_ids::producer::Scripts>(), frame, names: standing.names, reflect_patches: standing.reflect_patches };
    let maker_procs = crate::job_texts::MadeOnce::new(|| inputs.make());
    let procs = crate::job_texts::Procs::ByNeed(&maker_procs);

    let scope_records =
        crate::front_load::ScopeRecords::new(found.snapshot(), blaze_world::crate_list::CrateGraph::len(list), heap);
    let impl_shelf: Option<&dyn blaze_ladder::front2::buckets::ShelfSource> = Some(standing.impl_shelf);
    let crates = run_names::crates_of_by_need(
        cx,
        found,
        owner,
        &mut *standing.store,
        &mut facts.bodies,
        read,
        &scope_records,
        env,
        &pack_dirs,
        frame,
        heap,
    )
    .map_err(CliError::RunNames)?;
    let (packs, _) = facts.bodies.lazy_trees(env, standing.graph.out, *list)
        .map_err(|why| CliError::RunNames(run_names::RunNamesError::Trees { why }))?;
    let names = run_names::names_in(cx, root, crates, procs, seen, impl_shelf, frame)
        .map_err(|why| CliError::RunNames(why.into()))?;
    super::completeness::audit_jit_runnability(names, found, ids, heap.alloc())?;

    let prior = crate::store::roots::RootName::program(&budget.today.name);
    if publish_jit(cx, heap, seen.refused(), || {
        Ok(lent.rely_root(prior.as_str(), blaze_cas::plain::ROOT_LIFE_NS).is_live())
    })? {
        phases.mark_cx(cx, "build_jit_pgo_frontier_reused", frame);
        let summary = PgoPrewarmSummary { reused_frontier: true, planned: candidates.len(), ..PgoPrewarmSummary::default() };
        return Ok((summary, budget.committed_via_checkpoint()));
    }
    let mut wanted: Set<[u8; 32], FixedState, Alloc<'static>> =
        Set::new(SetOpts { hasher: FixedState, alloc: heap.alloc(), capacity: Some(candidates.len()) });
    for cand in candidates {
        wanted.insert(cand.symbol);
    }

    let roots = run_roots(
        names.records,
        names.lang_crates,
        builder.settings.panic,
        native_export_items,
        names.frame,
        heap.alloc(),
        heap.alloc(),
    )
    .map_err(|why| {
        box_err(
            ExportCliError::Roots { shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) },
            heap,
        )
    })?;

    let maker_entry = crate::run_parent::Start::maker_entry(&roots);
    let front = standing.take_walk_front(&ids)?;
    let backing_heads = standing.frozen_heads_for(list)?;
    let backing_poly_code = crate::engine_seeds::StandingPolyCodeBacking::from_store(standing.store, heap.shared())?;
    let shared_front: SharedLazyFrontHandle = std::sync::Arc::new_in(
        front
            .with_backing_heads(backing_heads)
            .with_backing_poly_code(backing_poly_code),
        heap.shared(),
    );
    let mut maker = CodePool::serial_maker_of_roots_with_world::<crate::run_ids::Runnable, _>(
        names,
        maker_entry,
        &roots,
        SharedTyping::new(typed.over(ids), &shared_front, heap.alloc()),
        &builder,
        Some(blaze_ladder::run::make_one::MakeWatch::silent()),
        Some(&shared_front),
        None,
        None,
        heap.alloc(),
        world,
    );
    let mut codes = HomeCodeStore::new(lent).with_flight_home(cx, standing.place.home_root());

    let (mut walk, _rust_inits) = seed_export_walk_roots(&roots, &[], frame, heap)?;
    let mut scratch = Scratch::new_in(heap.alloc());
    let mut row_scratch = Frame::with_reserve(WALK_ROW_SCRATCH_FRAME, bstd::mem::Tag::Other)
        .map_err(|why| box_err(ExportCliError::Walk {
            symbol: [0; 32],
            shown: owned_fmt(format_args!("cannot reserve walk scratch frame: {why}"), cx.frame(), heap.alloc()),
        }, heap))?;
    let mut dep_typed_program = with alloc = heap.alloc() { crate::guarded::Scratch::new() };
    with alloc = heap.alloc() { dep_typed_program.extend_from_slice(budget.extra_keys.as_slice()); }
    let mut dep_typed_toolchain = with alloc = heap.alloc() { crate::guarded::Scratch::new() };

    let closed_crates_digest =
        crate::test_cache::closed_crates_digest_of_list(&builder, list, &ids, &standing.tools, heap.alloc());
    let mut verified = crate::test_cache::VerifiedCache::new(heap.alloc());
    verified
        .load_split(lent, export_verified_id, *budget.today.certificate.bytes(), closed_crates_digest)
        .map_err(|why| box_err(ExportCliError::VerifiedCache { at: "load", why }, heap))?;

    let dev_producer_digest = producer.0;
    let edge_recorder = WalkEdgeRecorder::load_in(
        lent,
        jit_boot_shape,
        *budget.today.certificate.bytes(),
        closed_crates_digest,
        dev_producer_digest,
        &verified,
        &mut dep_typed_program,
        frame,
        heap.alloc(),
        heap,
    )?;

    let dep_air_pool = DepBodyIrPool::new_in(heap.shared());
    let mut pending_body_ir_puts = Vec::new_in(heap.shared());

    let walk_began = phases.now();
    let mut serial_made_buf = EntryBuffer::new(blaze_own::cap::Vec::new(), heap.alloc());
    let mut row = 0usize;
    let mut steps = 0usize;
    let mut compiled = 0usize;
    let mut cached = 0usize;
    let mut warmed = 0usize;
    let max_steps = JIT_BUILD_PGO_WARMUP_BUDGET.max_frontier_steps;
    report_build_activity(watch, "warming", picked.bin, Some((0, candidates.len())), 1, "pgo", 0);

    let loop_res: Result<(), CliError> = (|| {
        let _span = cx.span("build: pgo pre-warm");
        while row < walk.len() && steps < max_steps && !wanted.is_empty() {
            check_walk_live(cx, heap)?;
            let cur = row;
            row += 1;
            steps += 1;
            let tabled = walk.tabled(cur);
            let symbol = walk.symbol(cur);
            let proof = ids.runnable(tabled).map_err(|why| {
                let krate = crate_of_item(list, tabled, heap.alloc());
                box_err(
                    ExportCliError::NotChecked {
                        krate,
                        function: tabled,
                        symbol: symbol.0,
                        row: cur,
                        reached: walk.len(),
                        compiled,
                        cached,
                        why,
                    },
                    heap,
                )
            })?;
            let enclosers = crate::test_drive::suite_cache::local_enclosers_of(&walk, cur, tabled);
            let mut verify_maker = LazyVerifyMaker {
                maker: &mut maker,
                shared: &shared_front,
                enclosers: &enclosers,
                ids: &ids,
                verified: &mut verified,
                clock: &env.clock,
                prepared: false,
                uncached_verifies: 0,
                verify_ns: 0,
                last_verified_closed: None,
            };
            let step = step_row_serial_with_edges(
                &mut walk,
                cur,
                &ids,
                &mut codes,
                false,
                None,
                &builder,
                &mut verify_maker,
                &proof,
                &edge_recorder.prev,
                MOST_WALKED,
                &mut scratch,
                &mut serial_made_buf,
                heap.shared(),
            );
            drop(verify_maker);
            match step {
                Ok((Stepped::Found(_), _, _, _, _)) => {
                    cached += 1;
                    if wanted.remove(&symbol.0) {
                        warmed += 1;
                    }
                }
                Ok((Stepped::Made(key), _, _, _, adopted_handoff)) => {
                    if adopted_handoff {
                        cached += 1;
                    } else {
                        compiled += 1;
                    }
                    if !adopted_handoff && walk.kind(cur) == RowKind::Instance {
                        match dep_air_pool.keep(ids.lookup(), crates.snapshot(), tabled, || {
                            maker.encode_air_in(tabled, heap.shared())
                        }) {
                            Some(DepBodyIrWriteback::Root(key)) => {
                                with alloc = heap.alloc() { dep_typed_program.push(key); }
                            }
                            Some(DepBodyIrWriteback::Put(record)) => pending_body_ir_puts.push(record),
                            None => {}
                        }
                    }
                    let made_bytes = serial_made_buf.as_slice();
                    let _closed = record_verified_made(
                        &mut verified,
                        symbol,
                        tabled,
                        walk.name(cur),
                        made_bytes,
                        key,
                        &ids,
                        &builder,
                        &mut row_scratch,
                    );
                    if wanted.remove(&symbol.0) {
                        warmed += 1;
                    }
                }
                Ok((Stepped::Unkeyed(_), _, _, _, _)) => {
                    if wanted.remove(&symbol.0) {
                        warmed += 1;
                    }
                }
                Err(why) => {
                    return Err(box_err(
                        ExportCliError::Walk {
                            symbol: symbol.0,
                            shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()),
                        },
                        heap,
                    ));
                }
            }
        }
        Ok(())
    })();

    if let Err(err) = loop_res {
        if let Err(procs_err) = end_procs(cx, &maker_procs, standing.err, "build") {
            bstd::error::ignored(procs_err, Ignore::AfterFailure);
        }
        return Err(err);
    }

    let walk_ns = phases.since(walk_began);
    end_procs(cx, &maker_procs, standing.err, "build")?;
    publish_jit(cx, heap, seen.refused().or_else(|| packs.refused()), || {
        super::walk_cache::flush_dep_body_ir_puts(
            lent,
            &mut pending_body_ir_puts,
            &mut dep_typed_program,
            &mut dep_typed_toolchain,
            frame,
            heap,
        )?;
        verified
            .save_split(lent, export_verified_id, *budget.today.certificate.bytes(), closed_crates_digest, heap.alloc())
            .map_err(|why| box_err(ExportCliError::VerifiedCache { at: "save", why }, heap))?;
        check_walk_live(cx, heap)?;
        // A hit relies on the program lease alone. Include fresh toolchain
        // writes too, since their shared root can be replaced independently.
        let mut toolchain = codes.toolchain_made();
        toolchain.extend_from_slice(maker.typing().kept.kept_toolchain());
        toolchain.extend_from_slice(dep_typed_toolchain.as_slice());
        checkpoint_export_roots(
            lent,
            &budget.today,
            builder.toolchain,
            &mut codes,
            &maker.typing().kept,
            dep_typed_program.as_slice(),
            dep_typed_toolchain.as_slice(),
            &toolchain,
            heap,
        )
    })?;
    phases.mark_cx(cx, "build_jit_pgo_prewarm", frame);

    let summary = PgoPrewarmSummary {
        reused_frontier: false,
        planned: candidates.len(),
        warmed,
        compiled,
        cached,
        walk_ns,
    };
    Ok((summary, budget.committed_via_checkpoint()))
}

const JIT_LAUNCHER_BINARY_DOMAIN: &str = "blaze-cli jit launcher binary 1";

/// The profile records the first differing field, never its value. Keep
/// byte equality as the sole hit test, even for an unknown manifest version.
fn launcher_miss(previous: Option<&[u8]>, expected: &[u8]) -> Option<&'static str> {
    let Some(previous) = previous else { return Some("build_jit_slot_invalid") };
    if previous == expected {
        return None;
    }
    let lines = |byte: &u8| *byte == b'\n';
    for (old, new) in previous.split(lines).zip(expected.split(lines)) {
        if old == new {
            continue;
        }
        const FIELDS: &[(&[u8], &str)] = &[
            (b"cert=", "build_jit_cert_changed"),
            (b"blaze_hex=", "build_jit_executable_changed"),
            (b"checkout_hex=", "build_jit_checkout_changed"),
            (b"store_home_hex=", "build_jit_home_changed"),
            (b"blaze_home_hex=", "build_jit_home_changed"),
            (b"cargo_home_hex=", "build_jit_home_changed"),
            (b"sdk_root_hex=", "build_jit_sdk_changed"),
            (b"toolchain=", "build_jit_toolchain_changed"),
            (b"pgo_key=", "build_jit_pgo_key_changed"),
            (b"launcher_digest=", "build_jit_template_changed"),
        ];
        for &(field, phase) in FIELDS {
            if old.starts_with(field) && new.starts_with(field) {
                return Some(phase);
            }
        }
        break;
    }
    Some("build_jit_manifest_changed")
}

#[cfg(test)]
#[test]
fn launcher_hit_requires_every_manifest_byte() {
    let expected = b"version=2\ncert=abc\n";
    assert_eq!(launcher_miss(Some(expected), expected), None);
    assert_eq!(launcher_miss(None, expected), Some("build_jit_slot_invalid"));
    assert_eq!(launcher_miss(Some(b"version=2\ncert=def\n"), expected), Some("build_jit_cert_changed"));
    assert_eq!(launcher_miss(Some(b"version=2\ncert=abc"), expected), Some("build_jit_manifest_changed"));
}

// The prefetch worker transfers the buffer with the allocator that owns it.
type LauncherBuffer = (blaze_own::cap::Vec<u8>, SharedAlloc<'static>);
type SharedLauncher = blaze_own::LinearGuard<LauncherBuffer, fn(LauncherBuffer)>;

/// Prefetched `blaze-launcher` binary path, cached/fresh 128-byte geometry (and optional ~25 MB
/// raw bytes when cold-scanned), resolved concurrently with crates/native/body_ids/walk/roots
/// (`Max`, never `Sum`, Rule 100).
struct PrefetchedJitLauncher {
    blaze_exe: String<SharedAlloc<'static>>,
    launcher_path: String<SharedAlloc<'static>>,
    geom: crate::launcher_stub::LauncherGeometry,
    cached_launcher_bytes: Option<SharedLauncher>,
    pid: u32,
}

/// `Send`-safe typed error returned by [`prepare_jit_launcher_geometry`] when overlapping
/// `blaze-launcher` discovery/geometry prefetch on a worker (Rule 3, Rule 20).
enum LauncherPrefetchError {
    JitLauncher(String<SharedAlloc<'static>>),
    /// `launcher_beside` returns `!Send` `OwnError`: recomputed on the coordinator to preserve
    /// the exact `ExportCliError::LauncherBeside(OwnError)` variant losslessly.
    RecomputeLauncherBeside(String<SharedAlloc<'static>>),
    OutputPath(bstd::path::PathError),
}

impl LauncherPrefetchError {
    fn jit(args: core::fmt::Arguments<'_>, frame: &Frame, shared: SharedAlloc<'static>) -> Self {
        let formatted = bstd::mem::format_in!(frame, "{args}");
        Self::JitLauncher(String::from_str_in(formatted.as_str(), shared))
    }

    fn into_cli_error(self, frame: &Frame, heap: &'static blaze_own::Heap) -> CliError {
        let err = match self {
            Self::JitLauncher(shown) => ExportCliError::JitLauncher {
                shown: owned_str(shown.as_str(), heap.alloc()),
            },
            Self::RecomputeLauncherBeside(blaze_exe) => match crate::own_process::launcher_beside(blaze_exe.as_str(), frame) {
                Err(why) => ExportCliError::LauncherBeside(why),
                Ok(_) => ExportCliError::JitLauncher {
                    shown: owned_str("launcher_beside failed on prefetch worker", heap.alloc()),
                },
            },
            Self::OutputPath(why) => ExportCliError::OutputPath(why),
        };
        box_err(err, heap)
    }
}

fn prepare_jit_launcher_geometry(
    cx: &Cx,
    fs: &Fs,
    host: &bstd::host::Host,
    home_root: crate::store::HomeRoot<'_>,
    heap: &'static blaze_own::Heap,
    frame: &Frame,
) -> Result<PrefetchedJitLauncher, LauncherPrefetchError> {
    let shared = heap.shared();
    let erased = Erased::new(frame);
    let alloc = erased.handle();
    let blaze_exe = host.exe().map_err(|why| {
        LauncherPrefetchError::jit(format_args!("current blaze executable path unavailable: {why}"), frame, shared)
    })?;
    let launcher_path = crate::own_process::launcher_beside(&blaze_exe, frame).map_err(|why| {
        bstd::error::ignored(why, Ignore::RecomputeOnCoordinator);
        LauncherPrefetchError::RecomputeLauncherBeside(String::from_str_in(&blaze_exe, shared))
    })?;
    let (mtime_ns, size) = crate::launcher_stub::stat_file(launcher_path.as_str()).map_err(|why| {
        LauncherPrefetchError::jit(format_args!("stat `{}` failed: {why}", launcher_path.as_str()), frame, shared)
    })?;
    // Ensure `<blaze_home>/run` exists and compute the deterministic geometry sidecar path.
    home_root.open_subpath(cx, fs, blaze_paths::home::RUN, frame).map_err(|why| {
        LauncherPrefetchError::jit(format_args!("opening launcher geometry directory: {why}"), frame, shared)
    })?;
    let path_hash = blaze_blake3::hash(launcher_path.as_str().as_bytes());
    let sidecar_rel = bstd::mem::format_in!(
        frame,
        "{}/launcher-geom-{}.bin",
        blaze_paths::home::RUN,
        blaze_hex::Hex(&path_hash[..8]),
    );
    let sidecar_path = home_root.format_subpath(sidecar_rel.as_str(), frame);
    #[cfg(unix)]
    let pid = u32::try_from(blaze_sys::posix::thread::getpid()).unwrap_or(0);
    #[cfg(windows)]
    let pid = blaze_sys::windows::threading::get_current_process_id();
    #[cfg(not(any(unix, windows)))]
    let pid = 0u32;
    // Load cached 128-byte geometry keyed by `(mtime_ns, size)` so repeat builds NEVER
    // re-read, re-hash, or re-scan the ~25 MB template `blaze-launcher` binary.
    let mut cached_launcher_bytes: Option<SharedLauncher> = None;
    let geom = if let Some(hit) = crate::launcher_stub::read_geometry_sidecar(sidecar_path.as_str())
        .filter(|g| g.matches(mtime_ns, size))
    {
        hit
    } else {
        let bytes = crate::launcher_stub::read_file_bytes(launcher_path.as_str(), shared.local()).map_err(|why| {
            LauncherPrefetchError::jit(format_args!("reading `{}` failed: {why}", launcher_path.as_str()), frame, shared)
        })?;
        let slot_offset = crate::launcher_stub::find_stub_slot(bytes.as_slice()).map_err(|why| {
            LauncherPrefetchError::jit(format_args!("locating EMBEDDED_STUB_SLOT in `{}`: {why}", launcher_path.as_str()), frame, shared)
        })?;
        let launcher_digest = blaze_ids::ContentId::of(JIT_LAUNCHER_BINARY_DOMAIN, bytes.as_slice()).0;
        let (codesig_off, page_hashes_off, page_size) = {
            #[cfg(target_os = "macos")]
            {
                match crate::launcher_stub::inspect_macho_fast_resign(
                    bytes.as_slice(),
                    slot_offset,
                    crate::launcher_stub::STUB_SLOT_SIZE,
                ) {
                    Ok(Some(info)) => (info.codesig_off, info.page_hashes_off, info.page_size),
                    Ok(None) => (0, 0, 0),
                    Err(why) => return Err(LauncherPrefetchError::jit(
                        format_args!("inspecting Mach-O signature in `{launcher_path}`: {why}"), frame, shared,
                    )),
                }
            }
            #[cfg(not(target_os = "macos"))]
            {
                (0u64, 0u64, 0u32)
            }
        };
        let fresh = crate::launcher_stub::LauncherGeometry {
            mtime_ns,
            size,
            slot_off: u64::try_from(slot_offset).unwrap_or(0),
            codesig_off,
            page_hashes_off,
            page_size,
            launcher_digest,
        };
        crate::launcher_stub::write_geometry_sidecar(sidecar_path.as_str(), &fresh, pid, alloc)
            .map_err(|why| LauncherPrefetchError::jit(
                format_args!("writing launcher geometry `{sidecar_path}`: {why}"), frame, shared,
            ))?;
        let (bytes, _) = bytes.into_inner().dismiss();
        cached_launcher_bytes = Some(blaze_own::LinearGuard::new((bytes, shared), |(bytes, owner)| {
            blaze_own::DropWith::drop_with(bytes, owner.local());
        }));
        fresh
    };
    Ok(PrefetchedJitLauncher {
        blaze_exe: String::from_str_in(&blaze_exe, shared),
        launcher_path: String::from_str_in(launcher_path.as_str(), shared),
        geom,
        cached_launcher_bytes,
        pid,
    })
}

/// Summary metrics collected during one default JIT-on-call `blaze build`.
pub(super) struct JitBuildSummary<'f> {
    pub(super) output: &'f str,
    bytes: u64,
    unchanged: bool,
    bundle_scope: Option<super::BundleScope>,
    hot_bundle: Option<super::bundle_hot::HotBundleSummary>,
    has_pgo: bool,
    body_ids_ns: u64,
    emit_ns: u64,
    bodies_checked: u32,
    bodies_skipped_unreachable: u32,
    stub_walk: Option<StubCheckWalkSummary>,
    pgo_prewarm: Option<PgoPrewarmSummary>,
    phase_telemetry: Option<crate::code_pool::PhaseSnapshot>,
}

/// Default `blaze build` (JIT-on-call + persisted PGO): checks the workspace, resolves minimal
/// `RunIds` + cached `NativeImage` + PGO key, optionally runs a parallel dev-profile compilation
/// walk (`--compile-all`, `--bundle=all`, or PGO-filtered `--bundle=hot`, ZERO ThinLTO / ZERO AOT
/// link) or bounded `BPG1` PGO pre-warm, and emits a directly-executable `blaze-launcher` binary.
#[expect(clippy::too_many_arguments, reason = "JIT build entry: each argument one capability or selected option")]
pub(super) fn build_jit_program<'f>(
    cx: &Cx,
    mut standing: Standing<'f, '_>,
    picked: &run_package::Program<'f>,
    fs: &Fs,
    host: &bstd::host::Host,
    output_flag: Option<&str>,
    compile_all: bool,
    bundle_scope: Option<super::BundleScope>,
    fast_dev: bool,
    failure_policy: crate::code_pool::FailurePolicy,
    pgo_profile: Option<&str>,
    phases: &mut Phases,
    watch: &dyn blaze_screen::Watch,
) -> Result<JitBuildSummary<'f>, CliError> {
    let (frame, heap) = (standing.frame, standing.heap);
    let bodies_checked = standing.bodies_checked;
    let bodies_skipped_unreachable = standing.bodies_skipped_unreachable;
    let erased = Erased::new(frame);
    let bump = erased.bump();
    let alloc = bump.alloc();
    let parallel_walk = compile_all || bundle_scope.is_some();
    let mut image = Vec::new_in(heap.alloc());
    let output_path: &'f str = match output_flag {
        Some(path) => frame.alloc_str(path),
        None => picked.bin,
    };

    let front_began = phases.now();
    watch.see(blaze_screen::Step::Began(blaze_screen::Stage::Crates));
    let mut read = EngineRecords::new(heap.alloc());
    let seen = TreesSeen::default();
    let root = standing.checkout;
    // The JIT build path does not run lints (`Standing::tools` already uses `Lints::NONE`);
    // skip reading and parsing the root `Cargo.toml` just to build unused lint rules.
    let mut facts = start_facts(&standing, fs, phases, crate::lints::Lints::NONE);
    let answered = run_names::FromEngine { graph: standing.graph, names: standing.names };
    let launcher_home = if bundle_scope.is_none() && !cx.is_simulated() {
        Some(standing.place.home_root().ok_or_else(|| box_err(ExportCliError::JitLauncher {
            shown: owned_str("HOME and BLAZE_HOME are unset; JIT executable requires a store home path", heap.alloc()),
        }, heap))?)
    } else {
        None
    };

    // Only native launchers need an SDK path. Simulated hosts intentionally
    // have no SDK, and non-Apple targets have no xcrun.
    let sdk_root = if bundle_scope.is_some() || cx.is_simulated() {
        None
    } else {
        match standing.place.sdk {
            Ok(sdk) => Some(sdk.folder()),
            Err(blaze_apple_sdk::SdkRefused::Neither { xcrun: blaze_apple_sdk::XcrunFailed::NotMacos }) => None,
            Err(why) => return Err(CliError::Sdk(String::from_str_in(
                bstd::mem::format_in!(frame, "{why}").as_str(), heap.shared(),
            ))),
        }
    };
    let mut run_front_and_roots = || -> Result<_, CliError> {
        let mut run_crates_and_native = || -> Result<_, CliError> {
            let at = run_names::program_row(cx, root, &answered, &mut *standing.store, &mut facts, picked.root, heap, frame)
                .map_err(CliError::RunNames)?;
            let owner = run_names::Owner::At(at);
            let found = run_names::found_answered(cx, &answered, owner, &mut *standing.store, &mut facts.bodies, &mut read, heap, frame)
                .map_err(CliError::RunNames)?;
            let (native, build_shape) = {
                let program_found = found.program().ok_or_else(|| CliError::Start(StartError::NoProgram))?;
                let list = found.list().ok_or_else(|| CliError::Start(StartError::NoProgram))?;
                let closure = program_found.closure_in(alloc);
                let native = crate::engine_start::native_image_for_cached(cx, &mut standing, list, &closure, true, watch, frame).map_err(|error| {
                    let shown = bstd::mem::format_in!(frame, "{error}").as_str().into();
                    bstd::error::ignored(error, Ignore::KeptAsWords);
                    CliError::Start(StartError::Native { shown })
                })?;
                let workspace_id = crate::engine_start::workspace_anchor_id(list, alloc);
                let build_shape = build_program_shape(picked, workspace_id, list.key(at));
                (native, build_shape)
            };
            Ok((owner, found, native, build_shape))
        };
        // Join both prefetch tasks before any JIT root is published, even if
        // opening the program or preparing its native image failed.
        let mut prepare = || -> Result<_, CliError> {
            let (early_res, ext_pgo_prefetched) = if let Some(ext_path) = pgo_profile.filter(|_| cx.workers() > 1) {
                let pgo_scope = cx.scope();
                let pgo_handle = pgo_scope.may_overlap(
                    "build: prefetch external blzpgo",
                    1 << 20,
                    move |wcx: &Cx| -> Result<Result<Vec<u8, SharedAlloc<'static>>, crate::engine_start::StartupPrefetchError>, core::convert::Infallible> {
                        Ok(crate::pgo_store::load_external_blzpgo(wcx, fs, ext_path, wcx.frame())
                            .map(|(bytes, _)| {
                                let mut copied = Vec::with_capacity_in(bytes.len(), heap.shared());
                                copied.extend_from_slice(bytes.as_slice());
                                copied
                            })
                            .map_err(crate::engine_start::StartupPrefetchError::from_cli))
                    },
                );
                let early_res = run_crates_and_native();
                let pgo_res = pgo_handle.join(cx);
                let joined = pgo_scope.join(cx);
                let early = early_res?;
                let profile = pgo_res.map_err(CliError::Pool)?;
                joined.map_err(CliError::Pool)?;
                (early, Some(profile))
            } else {
                (run_crates_and_native()?, None)
            };
            Ok((early_res, ext_pgo_prefetched))
        };
        let (prepared, prefetched_launcher) = if let Some(home_for_launcher) = launcher_home {
            if cx.workers() > 1 {
                let scope = cx.scope();
                let launcher_handle = scope.may_overlap(
                    "build: prefetch jit launcher geometry",
                    4 << 20,
                    move |wcx: &Cx| -> Result<Result<PrefetchedJitLauncher, LauncherPrefetchError>, core::convert::Infallible> {
                        Ok(prepare_jit_launcher_geometry(wcx, fs, host, home_for_launcher, heap, wcx.frame()))
                    },
                );
                let prepared = prepare();
                let launcher = launcher_handle.join(cx);
                let joined = scope.join(cx);
                let inputs = prepared?;
                let result = launcher.map_err(CliError::Pool)?;
                joined.map_err(CliError::Pool)?;
                (inputs, Some(result.map_err(|err| err.into_cli_error(frame, heap))?))
            } else {
                let inputs = prepare()?;
                let launcher = prepare_jit_launcher_geometry(cx, fs, host, home_for_launcher, heap, frame)
                    .map_err(|err| err.into_cli_error(frame, heap))?;
                (inputs, Some(launcher))
            }
        } else {
            (prepare()?, None)
        };
        let ((owner, found, native, build_shape), ext_pgo_prefetched) = prepared;
        phases.mark_cx(cx, "build_jit_crates", frame);

        // Match engine_start: bind the checked answer and base builder before witness specialization.
        let certificate = crate::start_list::Certificate::of_answer(&standing);
        let base_producer = standing.producers.get::<blaze_ids::producer::CodeBuilder>();
        let base_builder = program::run_builder(cx, root, picked.edition, base_producer, heap, frame)?;
        let base_run_list_name = crate::start_list::ListName::for_launch(picked.root, &certificate, &base_builder);
        let native_cas = blaze_cas::Key(native.key.0);
        let native_export_items: &[blaze_id::ItemKey] = native.send.map_or(&[], |s| s.items);
        // A list name owns a replaceable root independently of its certificate.
        let boot_domain = if matches!(standing.scope, crate::engine_check::CheckScope::Whole) {
            JIT_BUILD_SHAPE
        } else {
            "blaze build: reachable jit boot tables 1"
        };
        let jit_boot_shape = blaze_ids::ContentId::of(boot_domain, &build_shape.0);
        let pgo_key = crate::pgo_store::pgo_ptr_key(build_shape);

        let lent = standing.lent;
        let mut extra_keys = with alloc = alloc { crate::guarded::Scratch::new() };
        let pgo_record = match crate::pgo_store::load_pgo_record(lent, &pgo_key) {
            Ok(Some((pgo_rec_key, record))) => {
                with alloc = alloc { extra_keys.extend_from_slice(&[pgo_key, pgo_rec_key]); }
                Some(record)
            }
            Ok(None) => None,
            Err(why) => return Err(box_err(ExportCliError::Pgo(why), heap)),
        };
        let pgo_plan = crate::pgo_store::WitnessSpecializationPlanner::new(
            pgo_record.as_ref(),
            crate::pgo_store::PGO_OPT_PROMOTE_THRESHOLD,
            crate::pgo_store::WITNESS_SPECIALIZATION_BUDGET,
            alloc,
        );
        let pgo_keys = crate::pgo_store::PgoKeyBundle::derive(base_producer, base_run_list_name, &pgo_plan);
        let builder = blaze_ladder::code_records::Builder { producer: pgo_keys.producer(), ..base_builder };
        let pgo_bytes_cas = pgo_record.as_ref().map(crate::pgo_store::PgoRecord::flat_bytes);
        let merged_ext_pgo = match pgo_profile {
            Some(ext_path) => {
                let ext_bytes: Vec<u8, SharedAlloc<'static>> = match ext_pgo_prefetched {
                    Some(Ok(bytes)) => bytes,
                    Some(Err(err)) => err.into_cli_or(|| {
                        crate::pgo_store::load_external_blzpgo(cx, fs, ext_path, frame).map(|(bytes, _)| {
                            let mut copied = Vec::with_capacity_in(bytes.len(), heap.shared());
                            copied.extend_from_slice(bytes.as_slice());
                            copied
                        })
                    })?,
                    None => {
                        let (bytes, _) = crate::pgo_store::load_external_blzpgo(cx, fs, ext_path, frame)?;
                        let mut copied = Vec::with_capacity_in(bytes.len(), heap.shared());
                        copied.extend_from_slice(bytes.as_slice());
                        copied
                    }
                };
                Some(
                    crate::pgo_store::merge_bpg1_with_blzpgo(
                        pgo_bytes_cas,
                        ext_bytes.as_slice(),
                        blaze_lir::portable_pgo::SourceBucketWeights::DEFAULT,
                        alloc,
                    )
                    .map_err(|why| box_err(ExportCliError::Pgo(why), heap))?,
                )
            }
            None => None,
        };
        let pgo_bytes = merged_ext_pgo.as_deref().or(pgo_bytes_cas);
        let has_pgo = pgo_bytes.is_some();
        let hot_policy = match bundle_scope {
            Some(super::BundleScope::Hot) => {
                let policy = super::bundle_hot::HotBundlePolicy::from_pgo_bytes(
                    pgo_bytes,
                    super::bundle_hot::HotBundleConfig::DEFAULT.with_fast_dev(fast_dev),
                    heap.alloc(),
                )
                .map_err(|why| box_err(ExportCliError::Pgo(why), heap))?;
                if let Some(notice) = policy.fallback_notice() {
                    standing.err.line(cx, notice)?;
                }
                Some(policy)
            }
            Some(super::BundleScope::All) | None => None,
        };
        let pgo_candidates = if let Some(bytes) = pgo_bytes.filter(|_| !parallel_walk) {
            plan_jit_build_pgo_warmup(bytes, alloc).map_err(|why| box_err(ExportCliError::Pgo(why), heap))?
        } else {
            GuardedVec::new_in(alloc)
        };
        let list = found.list().ok_or_else(|| CliError::Start(StartError::NoProgram))?;
        let need_walk_ids = parallel_walk || !pgo_candidates.is_empty();

        watch.see(blaze_screen::Step::Began(blaze_screen::Stage::BodyIds));
        let asked = crate::run_ids::Asked::default();
        let ids_snap = standing.store.lazy_snapshot()?;
        let cert = crate::engine_start::body_ids_cert(standing.root, standing.scope);
        let whole_cert = blaze_drive::Key(standing.root);
        let is_scoped = !matches!(standing.scope, crate::engine_check::CheckScope::Whole);
        let refused_ids = |error: crate::run_ids::RunIdsError<'_>| {
            let shown = bstd::mem::format_in!(frame, "{error}").as_str().into();
            bstd::error::ignored(error, Ignore::KeptAsWords);
            CliError::Start(StartError::BodyIds { shown })
        };
        let began_ids = phases.now();
        let mut walk_ids: Option<crate::run_ids::ReadableRunIds<'_>> = None;
        let (ids_ns, ids_line, matched_ids_table) = if need_walk_ids {
            let (ids, _, matched) = body_ids_with_root(cx, &mut standing, list, &asked, ids_snap.as_deref(), bump)?;
            let ids_ns = phases.since(began_ids);
            let ids_line = ids.line(&asked, ids_ns);
            walk_ids = Some(ids);
            (ids_ns, ids_line, Some(matched))
        } else {
            // Phase 1A: probe an already-materialized `BZRM` manifest in ~0.4ms (whole-workspace first
            // when scoped, then exact scope); on miss, do NOT eagerly walk or materialize `RunIds` at
            // `blaze build --jit` time — `pin_jit_cert_roots` keeps the answer pages alive so the first
            // invocation builds `RunIds` lazily only if needed.
            let mut matched_ids: Option<(crate::run_ids::RunIds<'_>, blaze_drive::Key)> = None;
            if is_scoped && !standing.defer_target_bodies {
                let whole_existing = match ids_snap.as_deref() {
                    Some(snap) => crate::run_ids::RunIds::from_record_with_snapshot(
                        cx,
                        &mut *standing.store,
                        snap,
                        whole_cert,
                        standing.toolchain,
                        &standing.tools,
                        bump,
                    )
                    .map_err(refused_ids)?,
                    None => crate::run_ids::RunIds::from_record(
                        cx,
                        &mut *standing.store,
                        whole_cert,
                        standing.toolchain,
                        &standing.tools,
                        bump,
                    )
                    .map_err(refused_ids)?,
                };
                if let Some(ids) = whole_existing {
                    matched_ids = Some((ids, whole_cert));
                }
            }
            if matched_ids.is_none() {
                let existing = match ids_snap.as_deref() {
                    Some(snap) => crate::run_ids::RunIds::from_record_with_snapshot(
                        cx,
                        &mut *standing.store,
                        snap,
                        cert,
                        standing.toolchain,
                        &standing.tools,
                        bump,
                    )
                    .map_err(refused_ids)?,
                    None => crate::run_ids::RunIds::from_record(
                        cx,
                        &mut *standing.store,
                        cert,
                        standing.toolchain,
                        &standing.tools,
                        bump,
                    )
                    .map_err(refused_ids)?,
                };
                if let Some(ids) = existing {
                    matched_ids = Some((ids, cert));
                }
            }
            let ids_ns = phases.since(began_ids);
            if let Some((ref ids, _)) = matched_ids {
                let from = crate::run_ids::ReadsFrom::new(standing.rows(), &asked, crate::run_ids::Most::USUAL);
                let readable = ids.reading::<crate::run_ids::Production>(from)
                    .map_err(|why| refused_ids(crate::run_ids::RunIdsError::Unread(why)))?;
                let inputs = RunProcs {
                    cx,
                    root,
                    snapshot: found.snapshot(),
                    graph: standing.graph,
                    env: &facts.fetch_env,
                    sdk: standing.sdk_for_procs(),
                    probes: standing.probes_for_procs(),
                    scripts_producer: standing.producers.get::<blaze_ids::producer::Scripts>(),
                    frame,
                    names: standing.names,
                    reflect_patches: standing.reflect_patches,
                };
                let maker_procs = crate::job_texts::MadeOnce::new(|| inputs.make());
                let scope_records = crate::front_load::ScopeRecords::new(
                    found.snapshot(), blaze_world::crate_list::CrateGraph::len(list), heap,
                );
                let pack_dirs = SyncPackDirs::default();
                let names = run_names::names_of_by_need(
                    cx, root, &found, owner, &mut *standing.store, &mut facts.bodies, &mut read,
                    &scope_records, &facts.fetch_env, &pack_dirs, crate::job_texts::Procs::ByNeed(&maker_procs),
                    &seen, frame, heap,
                )
                .map_err(CliError::RunNames)?;
                super::completeness::audit_jit_runnability(names, &found, readable, heap.alloc())?;
            }
            let (ids_line, matched_ids_table) = match matched_ids {
                Some((ids, matched_cert)) => (
                    ids.line(&asked, ids_ns),
                    Some(blaze_cas::Key(crate::run_ids::table_key(matched_cert, standing.toolchain, &standing.tools).0)),
                ),
                None => (crate::run_ids::IdsLine { rows: 0, read: 0, folded: 0, bytes: 0, ns: ids_ns }, None),
            };
            (ids_ns, ids_line, matched_ids_table)
        };
        phases.mark_cx(cx, "build_jit_body_ids", frame);

        let jit_today = crate::start_list::Today {
            certificate,
            name: crate::start_list::ListName::of(&jit_boot_shape),
            // Root `native_cas` (plus `ids_table` only when already present; `keep_program` dedups).
            tables: [matched_ids_table.unwrap_or(native_cas), native_cas],
        };
        let root_budget = JitRootBudget::new(jit_today, extra_keys);

        let mut stub_walk: Option<StubCheckWalkSummary> = None;
        let mut hot_bundle: Option<super::bundle_hot::HotBundleSummary> = None;
        let mut pgo_prewarm: Option<PgoPrewarmSummary> = None;
        let _roots_committed: JitRootsCommitted = if parallel_walk {
            let Some(ids) = walk_ids else {
                return Err(CliError::Usage("parallel build walk requires body IDs"));
            };
            let (summary, committed) = run_parallel_stub_check_walk(
                cx,
                &mut standing,
                picked,
                &found,
                owner,
                list,
                native.send,
                ids,
                None,
                &mut facts,
                &mut read,
                &seen,
                jit_boot_shape,
                builder,
                root_budget,
                bundle_scope.map(|scope| (scope, &mut image)),
                hot_policy.as_ref(),
                failure_policy,
                phases,
                watch,
            )?;
            if let Some(policy) = &hot_policy {
                let hb = super::bundle_hot::HotBundleSummary {
                    total_reachable: summary.total_reachable,
                    hot_selected: summary.hot_selected,
                    hot_compiled: summary.compiled,
                    hot_cached: summary.cached,
                    cold_skipped: summary.cold_skipped,
                    pgo_hot_hits: summary.pgo_hot_hits,
                    fast_dev_bodies: summary.fast_dev_bodies,
                    balanced_bodies: summary.balanced_bodies,
                    used_pgo: policy.uses_pgo(),
                    fast_dev,
                    walk_ns: summary.walk_ns,
                    verify_ns: summary.verify_ns,
                };
                standing.err.line(
                    cx,
                    format_args!(
                        "bundle: scope=hot ({} hot functions, {} cold functions omitted, {} rows compiled, {} rows cached)",
                        hb.hot_selected, hb.cold_skipped, hb.hot_compiled, hb.hot_cached
                    ),
                )?;
                hot_bundle = Some(hb);
            }
            stub_walk = Some(summary);
            committed
        } else if !pgo_candidates.is_empty() {
            let Some(ids) = walk_ids else {
                return Err(CliError::Usage("PGO prewarm requires body IDs"));
            };
            let (summary, committed) = run_bounded_pgo_prewarm(
                cx,
                &mut standing,
                picked,
                &found,
                owner,
                list,
                native_export_items,
                ids,
                None,
                &mut facts,
                &mut read,
                &seen,
                jit_boot_shape,
                builder,
                root_budget,
                prefetched_launcher.as_ref().map(|launcher| &launcher.geom.launcher_digest),
                merged_ext_pgo.as_deref(),
                pgo_candidates.as_slice(),
                phases,
                watch,
            )?;
            pgo_prewarm = Some(summary);
            committed
        } else {
            // Root JIT boot tables (`ids_table`, `native.key`, `pgo`) under `JIT_BUILD_SHAPE` once via
            // the linear `JitRootBudget` token when neither `--compile-all` nor PGO pre-warm ran.
            publish_jit(cx, heap, seen.refused(), || root_budget.commit_boot_only(lent, heap))?
        };
        // Pin this cert's `.answer`/`.reach*` roots so GC can never sweep its `UnitGraph` page, and
        // renew the launch descriptor and `toolchain` without reading their held keys. This preserves `blaze run` /
        // `jit-exec`'s JIT code/start-list root or `--aot-experimental`'s code root.
        crate::engine_check::pin_jit_cert_roots(lent, standing.answer_root, standing.root, frame)?;
        crate::store::roots::renew_program(lent, &pgo_keys);
        crate::store::roots::keep_toolchain(lent, standing.toolchain, &[], &[])
            .map_err(|why| box_err(ExportCliError::KeepRoots { class: "toolchain", why }, heap))?;
        let front_ns = phases.since(front_began);
        phases.mark_cx(cx, "build_jit_roots", frame);
        let ids_line = crate::run_ids::IdsLine { read: asked.bodies(), folded: asked.reads(), ..ids_line };
        Ok((pgo_key, has_pgo, ids_ns, ids_line, front_ns, stub_walk, hot_bundle, pgo_prewarm, prefetched_launcher))
    };

    let (pgo_key, has_pgo, ids_ns, ids_line, front_ns, stub_walk, hot_bundle, pgo_prewarm, prefetched_launcher) =
        run_front_and_roots()?;

    check_walk_live(cx, heap)?;
    let emit_began = phases.now();
    report_build_activity(watch, "building", picked.bin, None, 1, "jit launcher", 0);
    let (bytes_written, unchanged) = match bundle_scope {
        Some(super::BundleScope::All | super::BundleScope::Hot) => {
            (super::bundle::publish(cx, fs, host, output_path, image.as_slice(), frame, heap)?, false)
        }
        None => {
            let scope_kind = match standing.scope {
                crate::engine_check::CheckScope::Whole => crate::launcher_stub::JitScopeKind::Whole,
                crate::engine_check::CheckScope::Bin { .. } => crate::launcher_stub::JitScopeKind::Bin,
                crate::engine_check::CheckScope::Test { .. } | crate::engine_check::CheckScope::Export { .. } => {
                    return Err(box_err(
                        ExportCliError::JitLauncher { shown: owned_str("unexpected check scope for a JIT executable", heap.alloc()) },
                        heap,
                    ));
                }
            };
            let checkout_abs = standing.place.served.root_text().ok_or_else(|| {
                box_err(
                    ExportCliError::JitLauncher { shown: owned_str("checkout absolute path is unavailable for JIT executable", heap.alloc()) },
                    heap,
                )
            })?;
            if let Some(prepared) = prefetched_launcher {
                let PrefetchedJitLauncher {
                    blaze_exe,
                    launcher_path,
                    geom,
                    cached_launcher_bytes,
                    pid,
                } = prepared;

                let manifest = crate::launcher_stub::JitBuildManifest {
                    blaze: blaze_exe.as_str(),
                    checkout: checkout_abs,
                    store_home: standing.place.home,
                    blaze_home: standing.place.blaze_home,
                    cargo_home: standing.place.cargo_home,
                    sdk_root,
                    cert: standing.root.0,
                    package: picked.package,
                    bin: picked.bin,
                    manifest: picked.manifest,
                    root: picked.root,
                    edition: picked.edition,
                    scope_kind,
                    reflect_patches: standing.reflect_patches,
                    toolchain: standing.toolchain.0,
                    pgo_key: pgo_key.0.0,
                    launcher_digest: geom.launcher_digest,
                };
                let encoded = with alloc = alloc { manifest.encode() };
                let manifest_text = &encoded.0;

                // Probe only the output slot. The template was verified during prefetch.
                let mut existing_slot = [0u8; crate::launcher_stub::STUB_SLOT_SIZE];
                let has_slot = crate::launcher_stub::read_slot_at(output_path, geom.slot_off, geom.size, &mut existing_slot)
                    .map_err(|why| box_err(ExportCliError::JitLauncher {
                        shown: owned_fmt(format_args!("reading launcher slot in `{output_path}`: {why}"), frame, heap.alloc()),
                    }, heap))?;
                let miss = if has_slot {
                    launcher_miss(crate::launcher_stub::decode_patched_slot(&existing_slot), manifest_text.as_bytes())
                } else {
                    Some("build_jit_output_missing_or_resized")
                };
                if let Some(reason) = miss {
                    phases.mark_cx(cx, reason, frame);
                    ensure_output_parent_dir(cx, fs, output_path, heap)?;
                    match crate::launcher_stub::clone_and_patch_launcher(
                        launcher_path.as_str(),
                        output_path,
                        &geom,
                        manifest_text.as_bytes(),
                        pid,
                        alloc,
                    ) {
                        Ok(crate::launcher_stub::ClonePatchOutcome::ClonedFast | crate::launcher_stub::ClonePatchOutcome::CopiedFast) => {
                            (geom.size, false)
                        }
                        Ok(crate::launcher_stub::ClonePatchOutcome::NeedsFullResign) => {
                            // Non-1-blob Mach-O signature: full read + patch + full ad-hoc resign.
                            let mut launcher = match cached_launcher_bytes {
                                Some(bytes) => {
                                    let (bytes, owner) = blaze_own::LinearGuard::dismiss(bytes);
                                    crate::guarded::guard(bytes, owner.local())
                                }
                                None => crate::launcher_stub::read_file_bytes(launcher_path.as_str(), alloc).map_err(|why| {
                                    box_err(
                                        ExportCliError::JitLauncher {
                                            shown: owned_fmt(format_args!("reading `{}` failed: {why}", launcher_path.as_str()), frame, heap.alloc()),
                                        },
                                        heap,
                                    )
                                })?.into_inner(),
                            };
                            #[cfg(target_os = "macos")]
                            let owner = launcher.1;
                            let launcher_bytes = &mut launcher.0;
                            let slot_offset = geom.slot_off as usize;
                            crate::launcher_stub::patch_stub_slot(launcher_bytes.as_mut_slice(), slot_offset, manifest_text.as_bytes()).map_err(|why| {
                                box_err(
                                    ExportCliError::JitLauncher { shown: owned_fmt(format_args!("patching EMBEDDED_STUB_SLOT: {why}"), frame, heap.alloc()) },
                                    heap,
                                )
                            })?;
                            #[cfg(target_os = "macos")]
                            with alloc = owner {
                                crate::launcher_stub::resign_macho_after_patch(launcher_bytes, slot_offset, crate::launcher_stub::STUB_SLOT_SIZE)
                            }.map_err(|why| {
                                box_err(
                                    ExportCliError::JitLauncher { shown: owned_fmt(format_args!("Mach-O ad-hoc re-sign failed: {why}"), frame, heap.alloc()) },
                                    heap,
                                )
                            })?;
                            write_executable(cx, fs, output_path, launcher_bytes.as_slice(), heap)?;
                            (launcher_bytes.len() as u64, false)
                        }
                        Err(why) => {
                            return Err(box_err(
                                ExportCliError::JitLauncher {
                                    shown: owned_fmt(format_args!("cloning/patching `{}` -> `{output_path}`: {why}", launcher_path.as_str()), frame, heap.alloc()),
                                },
                                heap,
                            ));
                        }
                    }
                } else {
                    (geom.size, true)
                }
            } else {
                let blaze_exe = host.exe().map_err(|why| {
                    box_err(
                        ExportCliError::JitLauncher { shown: owned_fmt(format_args!("current blaze executable path unavailable: {why}"), frame, heap.alloc()) },
                        heap,
                    )
                })?;
                let launcher_path =
                    crate::own_process::launcher_beside(&blaze_exe, frame).map_err(|why| box_err(ExportCliError::LauncherBeside(why), heap))?;
                let mut launcher_bytes = crate::launcher_stub::read_file_bytes(launcher_path.as_str(), alloc).map_err(|why| {
                    box_err(
                        ExportCliError::JitLauncher {
                            shown: owned_fmt(format_args!("reading `{}` failed: {why}", launcher_path.as_str()), frame, heap.alloc()),
                        },
                        heap,
                    )
                })?;
                let launcher_digest = blaze_ids::ContentId::of(JIT_LAUNCHER_BINARY_DOMAIN, launcher_bytes.as_slice()).0;
                let manifest = crate::launcher_stub::JitBuildManifest {
                    blaze: &blaze_exe,
                    checkout: checkout_abs,
                    store_home: standing.place.home,
                    blaze_home: standing.place.blaze_home,
                    cargo_home: standing.place.cargo_home,
                    sdk_root,
                    cert: standing.root.0,
                    package: picked.package,
                    bin: picked.bin,
                    manifest: picked.manifest,
                    root: picked.root,
                    edition: picked.edition,
                    scope_kind,
                    reflect_patches: standing.reflect_patches,
                    toolchain: standing.toolchain.0,
                    pgo_key: pgo_key.0.0,
                    launcher_digest,
                };
                let encoded = with alloc = alloc { manifest.encode() };
                let manifest_text = &encoded.0;
                let slot_offset = crate::launcher_stub::find_stub_slot(launcher_bytes.as_slice()).map_err(|why| {
                    box_err(
                        ExportCliError::JitLauncher {
                            shown: owned_fmt(format_args!("locating EMBEDDED_STUB_SLOT in `{}`: {why}", launcher_path.as_str()), frame, heap.alloc()),
                        },
                        heap,
                    )
                })?;
                crate::launcher_stub::patch_stub_slot(launcher_bytes.as_mut_slice(), slot_offset, manifest_text.as_bytes()).map_err(|why| {
                    box_err(
                        ExportCliError::JitLauncher { shown: owned_fmt(format_args!("patching EMBEDDED_STUB_SLOT: {why}"), frame, heap.alloc()) },
                        heap,
                    )
                })?;
                #[cfg(target_os = "macos")]
                with alloc = alloc {
                    crate::launcher_stub::resign_macho_after_patch(&mut launcher_bytes, slot_offset, crate::launcher_stub::STUB_SLOT_SIZE)
                }.map_err(|why| {
                    box_err(
                        ExportCliError::JitLauncher { shown: owned_fmt(format_args!("Mach-O ad-hoc re-sign failed: {why}"), frame, heap.alloc()) },
                        heap,
                    )
                })?;
                write_executable(cx, fs, output_path, launcher_bytes.as_slice(), heap)?;
                (launcher_bytes.len() as u64, false)
            }
        }
    };
    let emit_ns = phases.since(emit_began);
    phases.mark_cx(cx, "build_jit_launcher", frame);
    let (verify_ns, walk_ns, compiled, cached, edge_hits, unkeyed) = match (stub_walk, pgo_prewarm) {
        (Some(w), _) => (w.verify_ns, w.walk_ns, w.compiled, w.cached, w.edge_hits, w.unkeyed),
        (None, Some(w)) => (0, w.walk_ns, w.compiled, w.cached, 0, 0),
        (None, None) => (0, 0, 0, 0, 0, 0),
    };
    let phase_telemetry = crate::code_pool::active_telemetry_snapshot();
    phases.export = Some(crate::phases::ExportProfile {
        is_jit: true,
        front_ns,
        verify_ns,
        walk_ns,
        launcher_ns: emit_ns,
        compiled,
        cached,
        edge_hits,
        unkeyed,
        phase_telemetry,
        ..crate::phases::ExportProfile::default()
    });
    phases.run_names = Some(run_names::NamesRead::of(read.counts(), &seen).with_ids(ids_line));
    Ok(JitBuildSummary {
        output: output_path,
        bytes: bytes_written,
        unchanged,
        bundle_scope,
        hot_bundle,
        has_pgo,
        body_ids_ns: ids_ns,
        emit_ns,
        bodies_checked,
        bodies_skipped_unreachable,
        stub_walk,
        pgo_prewarm,
        phase_telemetry,
    })
}

/// Prints the concise one-line summary for a default JIT-on-call `blaze build`.
pub(super) fn print_jit_summary(
    cx: &Cx,
    summary: &JitBuildSummary<'_>,
    wall_ns: u64,
    stats: bool,
    out: &Out,
    err: &Out,
) -> Result<(), CliError> {
    let wall_ms = wall_ns / 1_000_000;
    let (label, mode) = match summary.bundle_scope {
        Some(super::BundleScope::All) => ("JIT bundle", "bundle-all"),
        Some(super::BundleScope::Hot) => ("hot JIT bundle", "bundle-hot"),
        None => ("jit-on-call", "jit-on-call"),
    };
    let unchanged = if summary.unchanged { ", unchanged" } else { "" };
    out.line(cx, format_args!("built {} ({label}{unchanged}, {} bytes, {} ms)", summary.output, summary.bytes, wall_ms))?;
    if stats {
        if let Some(hb) = summary.hot_bundle {
            err.line(
                cx,
                format_args!(
                    "build stats: mode={mode} pgo={} fast_dev={} total_reachable={} hot_selected={} compiled={} cached={} cold_skipped={} pgo_hot_hits={} fast_dev_bodies={} balanced_bodies={} bodies_checked={} bodies_skipped_unreachable={} bytes={} body_ids={}ms verify={}ms walk={}ms emit={}ms wall={}ms",
                    hb.used_pgo,
                    hb.fast_dev,
                    hb.total_reachable,
                    hb.hot_selected,
                    hb.hot_compiled,
                    hb.hot_cached,
                    hb.cold_skipped,
                    hb.pgo_hot_hits,
                    hb.fast_dev_bodies,
                    hb.balanced_bodies,
                    summary.bodies_checked,
                    summary.bodies_skipped_unreachable,
                    summary.bytes,
                    summary.body_ids_ns / 1_000_000,
                    hb.verify_ns / 1_000_000,
                    hb.walk_ns / 1_000_000,
                    summary.emit_ns / 1_000_000,
                    wall_ms,
                ),
            )?;
        } else if let Some(walk) = summary.stub_walk {
            err.line(
                cx,
                format_args!(
                    "build stats: mode={mode} unchanged={} pgo={} compiled={} cached={} edge_hits={} unkeyed={} stubs=0 bodies_checked={} bodies_skipped_unreachable={} bytes={} body_ids={}ms walk={}ms emit={}ms wall={}ms",
                    summary.unchanged,
                    summary.has_pgo,
                    walk.compiled,
                    walk.cached,
                    walk.edge_hits,
                    walk.unkeyed,
                    summary.bodies_checked,
                    summary.bodies_skipped_unreachable,
                    summary.bytes,
                    summary.body_ids_ns / 1_000_000,
                    walk.walk_ns / 1_000_000,
                    summary.emit_ns / 1_000_000,
                    wall_ms,
                ),
            )?;
        } else if let Some(warm) = summary.pgo_prewarm {
            err.line(
                cx,
                format_args!(
                    "build stats: mode={mode} unchanged={} pgo={} pgo_warmed={}/{} pgo_frontier_reused={} compiled={} cached={} bodies_checked={} bodies_skipped_unreachable={} bytes={} body_ids={}ms warm={}ms emit={}ms wall={}ms",
                    summary.unchanged,
                    summary.has_pgo,
                    warm.warmed,
                    warm.planned,
                    warm.reused_frontier,
                    warm.compiled,
                    warm.cached,
                    summary.bodies_checked,
                    summary.bodies_skipped_unreachable,
                    summary.bytes,
                    summary.body_ids_ns / 1_000_000,
                    warm.walk_ns / 1_000_000,
                    summary.emit_ns / 1_000_000,
                    wall_ms,
                ),
            )?;
        } else {
            err.line(
                cx,
                format_args!(
                    "build stats: mode={mode} unchanged={} pgo={} bodies_checked={} bodies_skipped_unreachable={} bytes={} body_ids={}ms emit={}ms wall={}ms",
                    summary.unchanged,
                    summary.has_pgo,
                    summary.bodies_checked,
                    summary.bodies_skipped_unreachable,
                    summary.bytes,
                    summary.body_ids_ns / 1_000_000,
                    summary.emit_ns / 1_000_000,
                    wall_ms,
                ),
            )?;
        }
        if let Some(snap) = summary.phase_telemetry.filter(|snap| snap.has_activity()) {
            let mut line = blaze_screen::LineBuf::<512>::new();
            crate::code_pool::format_profile_phase_line(&snap, "phase ticks: ", &mut line)
                .map_err(|_| CliError::Usage("JIT phase telemetry exceeded its line buffer"))?;
            err.line(cx, line.as_str())?;
        }
    }
    Ok(())
}
