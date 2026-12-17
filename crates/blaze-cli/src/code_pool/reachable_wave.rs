//! One coordinator owns the wave, Lazy and the scheduler. Workers only send
//! completions. Demand, completion and cancellation therefore serialize without
//! a queue lock or a second wakeup protocol.

use core::hash::BuildHasher;

use blaze_build::compiled_world::CompiledWorldView;
use blaze_hash::cap::Map;
use blaze_hash::FixedState;
use blaze_ladder::front2::program::{WorldImage, lazy::SharedLazyFrontHandle};
use blaze_own::cap::VecDeque;
use blaze_own::{Alloc, SharedAlloc, Vec};
use blaze_run::first_call::Symbol;
use blaze_run::jit_sched::{JitConfig, JitEffect, JitEvent, JitSchedError, JitScheduler, JitWorkerId, RunId};
use blaze_run::Nanos;
use blaze_typeck::ItemKey;

use crate::guarded::{Guarded, Scratch, guard};
use crate::run_parent::{COLD_SPEC_MAX_DEPTH, PgoWeights, PooledJob, Start, WaveTail};

type Key = [u8; 32];

// Source identity is a scheduling hint only. Instance symbols own deduplication.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
enum Module {
    World(u32),
    File(u32),
    Path(u64),
    Unknown,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) struct Locality {
    krate: u64,
    module: Module,
    source: Option<(u32, u32)>,
    item: u128,
}

/// Symbols are digests and instance names are binary. Shared row paths can
/// be bare identifiers, qualified members or full paths from the names table.
/// Relocations carry no source-block temperature.
fn cold_path(path: &str) -> bool {
    let path = path.trim_start_matches("::");
    let (module, leaf) = path.rsplit_once("::").unwrap_or(("", path));
    matches!(leaf, "drop" | "drop_in_place" | "drop_glue" | "panic" | "panic_fmt" | "abort")
        || path.starts_with("core::panicking::")
        || matches!(path, "blaze_panic" | "rust_begin_unwind" | "__rust_alloc_error_handler" | "__rdl_alloc_error_handler")
        || matches!((module, leaf),
            ("std::panicking" | "", "begin_panic" | "begin_panic_handler" | "rust_panic_with_hook" | "rust_panic")
            | ("core::fmt", "write")
            | ("alloc::raw_vec" | "", "capacity_overflow")
            | ("alloc::raw_vec", "handle_error")
            | ("alloc::alloc" | "", "handle_alloc_error")
            | ("core::option" | "core::result" | "", "unwrap_failed" | "expect_failed")
            | ("", "const_panic_fmt" | "panic_impl" | "panic_display"
                | "panic_str_2015" | "panic_nounwind" | "panic_nounwind_fmt" | "panic_explicit"
                | "panic_bounds_check" | "panic_misaligned_pointer_dereference" | "panic_cannot_unwind"
                | "panic_in_cleanup" | "panic_null_pointer_dereference" | "panic_invalid_enum_construction"
                | "assert_failed" | "assert_failed_inner"))
        || (path.starts_with("panic_const_") && blaze_build::PanicConst::ALL.iter().any(|check| check.lang() == path))
        || (matches!(module, "core::slice::index" | "") && leaf.starts_with("slice_") && leaf.ends_with("_fail"))
        || (matches!(module, "core::str" | "") && leaf.starts_with("slice_error_fail"))
}

impl Locality {
    pub(crate) fn cold(
        item: ItemKey,
        front: Option<&SharedLazyFrontHandle>,
        name: impl FnOnce() -> crate::run_fault::Named,
    ) -> bool {
        use crate::run_fault::Named;
        let mut bare = false;
        if let Some(row) = front.and_then(|f| f.get_fn_row_facts(item, false).or_else(|| f.get_fn_row_facts(item, true))) {
            if row.fn_attrs.0 & blaze_lir::func::FnAttrs::COLD != 0 || cold_path(row.symbol.as_str())
                || row.export.as_ref().map_or(false, |export| cold_path(export.as_str()))
            {
                return true;
            }
            // RowPath omits the module for free functions. Only ask the
            // instance printer to disambiguate possible runtime helpers.
            let path = row.path.as_str();
            if path.contains("::") {
                return cold_path(path);
            }
            bare = cold_path(path);
            if !bare && !matches!(path, "write" | "handle_error") && !path.starts_with("panic_") {
                return false;
            }
        }
        match name() {
            Named::Shown { item, .. } => item.path().map_or(bare, cold_path),
            Named::Path(path) => cold_path(&path),
            Named::Item(_) | Named::NoRow => bare,
        }
    }

    fn world<Image>(view: &CompiledWorldView<'_, Image>, item: ItemKey) -> Option<Self> {
        let id = view.lookup_item(item)?;
        let outline = view.outline(id)?;
        let name = view.name(id);
        let positioned = outline.span_len != 0 || outline.span_start != 0 || outline.file_id != 0;
        if !positioned && name.is_none() {
            return None;
        }
        Some(Self {
            krate: bstd::int::Cast::<u128, u64>::truncate(item.0 >> 64),
            module: name.map_or(Module::File(outline.file_id), |row| Module::World(row.module_id)),
            source: positioned.then_some((outline.file_id, outline.span_start)),
            item: item.0,
        })
    }

    fn source(item: ItemKey, path: &str, file: u32, place: u32) -> Self {
        Self {
            krate: bstd::int::Cast::<u128, u64>::truncate(item.0 >> 64),
            module: path.rsplit_once("::").map_or(Module::File(file), |(m, _)| Module::Path(FixedState.hash_one(m))),
            source: Some((file, place)),
            item: item.0,
        }
    }

    pub(crate) fn of(job: &PooledJob, world: Option<&WorldImage<'_>>, front: Option<&SharedLazyFrontHandle>) -> Self {
        let item = job.order.tabled;
        let lookup = |key| {
            let location = match world {
                Some(WorldImage::Framed(view)) => Self::world(view, key),
                Some(WorldImage::Live(view)) => Self::world(view, key),
                None => None,
            };
            if location.map_or(false, |row| row.source.is_some() && matches!(row.module, Module::World(_))) {
                return location;
            }
            let facts = front.and_then(|f| {
                let row = f.get_fn_row_facts(key, false).or_else(|| f.get_fn_row_facts(key, true))?;
                Some(Self::source(key, row.path.as_str(), row.at.file, row.at.place))
            });
            match (location, facts) {
                (Some(mut row), Some(shared)) => {
                    if matches!(row.module, Module::File(_)) {
                        row.module = shared.module;
                    }
                    row.source = row.source.or(shared.source);
                    Some(row)
                }
                (world_row, shared_row) => world_row.or(shared_row),
            }
        };
        if let Some(location) = lookup(item) {
            return location;
        }
        let krate = bstd::int::Cast::<u128, u64>::truncate(item.0 >> 64);
        if job.enclosers.locals().contains(&item) {
            for &parent in job.enclosers.enclosers().iter().rev() {
                if parent.0 >> 64 == item.0 >> 64 {
                    if let Some(location) = lookup(parent) {
                        return Self { item: item.0, ..location };
                    }
                }
            }
        }
        // Synthetic rows may have no source position. Keep their full key as
        // a deterministic order without pretending its digest is a byte offset.
        Self { krate, module: Module::Unknown, source: None, item: item.0 }
    }
}

/// The C shim's Rust entry is main. Exports, personality routines and old
/// profile hits are not evidence of execution in this run.
pub(crate) struct ReachableRoots(pub Option<Key>);

impl ReachableRoots {
    pub(crate) fn new(start: &impl Start) -> Self {
        let main = start.maker_entry();
        Self((0..start.root_count()).find_map(|i| {
            let (item, name) = start.root_row(i);
            (Some(item) == main).then(|| blaze_ladder::symbols::fn_symbol_of_name(name).0)
        }))
    }
}

impl PgoWeights for ReachableRoots {
    fn is_empty(&self) -> bool {
        self.0.is_none()
    }

    fn weight(&self, sym: &Key) -> u64 {
        if self.0 == Some(*sym) { u64::MAX } else { 0 }
    }

    fn for_each(&self, f: &mut dyn FnMut(Key, u64)) {
        if let Some(key) = self.0 {
            f(key, u64::MAX);
        }
    }
}

// Budget eight 12 KiB hot item slices, leaving 32 KiB of a 128 KiB L1D
// for shared tables. This is a scheduling estimate, not a bound on body size.
const CLUSTER_ITEMS: usize = 8;

#[derive(Default)]
struct Cluster {
    keys: [Key; CLUSTER_ITEMS],
    len: usize,
    cursor: usize,
}

struct Worker<'a> {
    local: Guarded<'a, VecDeque<Cluster>>,
    active: Cluster,
    busy: bool,
}

impl Worker<'_> {
    fn has_tail(&self) -> bool {
        self.active.cursor < self.active.len
    }
}

fn wave_capacity(workers: u32) -> usize {
    bstd::int::idx(workers).saturating_mul(128).max(1024)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Phase {
    Queued,
    Running,
    Demand,
    Ready,
}

#[derive(Clone, Copy)]
struct Item {
    phase: Phase,
    spec_depth: u8,
}

impl Item {
    fn speculative(self) -> bool {
        self.spec_depth != 0 && matches!(self.phase, Phase::Queued | Phase::Running)
    }
}

pub(crate) struct ReachableWave<'a, Tail = WaveTail<'a>> {
    items: Guarded<'a, Map<Key, Item>>,
    staged: Scratch<'a, (u8, Locality, Key)>,
    workers: Scratch<'a, Worker<'a>>,
    parents: Guarded<'a, VecDeque<(Key, u8)>>,
    // Resume the one partially expanded parent before popping another.
    tail: Option<(Key, u8, Tail)>,
    // Keep block evidence through promotion. A later trap can reopen an
    // already published parent at depth zero without compiling it again.
    calls: Guarded<'a, Map<Key, Vec<Key, SharedAlloc<'static>>>>,
    queued: usize,
    spec_inflight: usize,
    max_spec_inflight: usize,
    cancelled: bool,
}

impl<'a> ReachableWave<'a> {
    pub(crate) fn for_run(boot_image_hit: bool, alloc: Alloc<'a>) -> Option<Self> {
        (!boot_image_hit).then(|| Self::new(alloc, wave_capacity(0)))
    }
}

impl<'a, Tail> ReachableWave<'a, Tail> {
    pub(crate) fn new(alloc: Alloc<'a>, max_spec_inflight: usize) -> Self {
        Self {
            items: guard(Map::new(), alloc),
            staged: with alloc = alloc { Scratch::new() },
            workers: with alloc = alloc { Scratch::new() },
            parents: guard(VecDeque::new(), alloc),
            tail: None,
            calls: guard(Map::new(), alloc),
            queued: 0,
            spec_inflight: 0,
            max_spec_inflight,
            cancelled: false,
        }
    }

    pub(crate) fn record_calls(&mut self, parent: Key, calls: Vec<Key, SharedAlloc<'static>>) {
        if !self.cancelled {
            with alloc = self.calls.1 { self.calls.0.insert(parent, calls); }
        }
    }

    pub(crate) fn direct(&self, parent: Key, child: Key) -> bool {
        // Older cached entries have only declarations, with no block kinds.
        self.calls.0.get(&parent).map_or(true, |calls| calls.as_slice().binary_search(&child).is_ok())
    }

    // A trap can shorten a path through already stepped wrappers. Propagate
    // that improvement without republishing them or starting a second flight.
    pub(crate) fn shorten(&mut self, symbol: Key, depth: u8) {
        let Some(item) = self.items.0.get_mut(&symbol) else { return };
        if depth >= item.spec_depth {
            return;
        }
        if item.phase == Phase::Ready {
            self.ready(symbol, depth);
        } else {
            item.spec_depth = depth;
        }
    }

    // The scheduler queue holds dispatched tickets. The wave owns a separate
    // bounded backlog, sized from the actual pool after worker negotiation.
    pub(crate) fn limit(&self, config: JitConfig) -> usize {
        if config.max_speculative_queued == 0 { 0 } else { self.max_spec_inflight }
    }

    // Every transition pays for its new state and refunds the previous state
    // exactly once. Cluster slots are hints invalidated lazily by promotion.
    fn replace(&mut self, symbol: Key, next: Option<Item>) {
        let old = match next {
            Some(item) => with alloc = self.items.1 { self.items.0.insert(symbol, item) },
            None => self.items.0.remove(&symbol),
        };
        let queued = |item: Item| item.phase == Phase::Queued;
        self.queued -= usize::from(old.map_or(false, queued));
        self.queued += usize::from(next.map_or(false, queued));
        self.spec_inflight -= usize::from(old.map_or(false, Item::speculative));
        self.spec_inflight += usize::from(next.map_or(false, Item::speculative));
    }

    fn admits(&self, symbol: Key, spec_depth: u8) -> bool {
        !self.cancelled && spec_depth <= COLD_SPEC_MAX_DEPTH && !self.items.0.contains_key(&symbol)
            && (spec_depth == 0 || self.spec_inflight < self.max_spec_inflight)
    }

    /// The multi-suite relay already owns a dispatcher. Claim a free slot
    /// directly without staging a second job in the JIT worker deques.
    pub(crate) fn try_enqueue_speculative(&mut self, symbol: Key, depth: u8) -> bool {
        if !self.admits(symbol, depth) {
            self.shorten(symbol, depth);
            return false;
        }
        self.replace(symbol, Some(Item { phase: Phase::Running, spec_depth: depth }));
        true
    }

    pub(crate) fn enqueue(&mut self, symbol: Key, spec_depth: u8, locality: Locality) -> bool {
        if !self.admits(symbol, spec_depth) {
            return false;
        }
        with alloc = self.items.1 { self.staged.push((spec_depth, locality, symbol)); }
        self.replace(symbol, Some(Item { phase: Phase::Queued, spec_depth }));
        true
    }

    // A probe for an unknown symbol can wait on an unrelated flight. Give
    // that job the scheduler slot without making it an execution anchor.
    pub(crate) fn claim(&mut self, symbol: Key) -> bool {
        let Some(item) = self.items.0.get_mut(&symbol) else { return false };
        if item.phase != Phase::Queued {
            return false;
        }
        item.phase = Phase::Running;
        self.queued -= 1;
        true
    }

    pub(crate) fn promote(&mut self, symbol: Key) {
        if self.cancelled {
            return;
        }
        match self.items.0.get(&symbol).map(|item| item.phase) {
            Some(Phase::Ready) => self.ready(symbol, 0),
            Some(Phase::Demand) => {}
            None | Some(Phase::Queued | Phase::Running) => {
                self.replace(symbol, Some(Item { phase: Phase::Demand, spec_depth: 0 }));
            }
        }
    }

    pub(crate) fn abandon_queued(&mut self, symbol: Key) {
        // A late cancellation must not invalidate an already queued parent.
        if self.items.0.get(&symbol).map_or(false, |item| item.phase != Phase::Ready) {
            self.replace(symbol, None);
        }
    }

    pub(crate) fn started(&mut self, worker: JitWorkerId) {
        if !self.cancelled {
            let Some(slot) = self.workers.as_mut_slice().get_mut(bstd::int::idx(worker.0)) else {
                return self.cancel();
            };
            slot.busy = true;
        }
    }

    pub(crate) fn finished(&mut self, worker: JitWorkerId, symbol: Key, ok: bool) {
        if self.cancelled {
            return;
        }
        let Some(slot) = self.workers.as_mut_slice().get_mut(bstd::int::idx(worker.0)) else {
            return self.cancel();
        };
        slot.busy = false;
        self.finish_speculative(symbol, ok);
    }

    pub(crate) fn finish_speculative(&mut self, symbol: Key, ok: bool) {
        if ok {
            if let Some(&item) = self.items.0.get(&symbol) {
                self.ready(symbol, item.spec_depth);
            }
        } else {
            self.abandon_queued(symbol);
        }
    }

    // Lazy retains declarations for stepped rows. A promoted ready row can
    // therefore be walked once when execution is confirmed.
    pub(crate) fn ready(&mut self, symbol: Key, spec_depth: u8) {
        if self.cancelled || self.items.0.get(&symbol).map_or(false, |item| {
            item.phase == Phase::Ready && item.spec_depth <= spec_depth
        }) {
            return;
        }
        self.replace(symbol, Some(Item { phase: Phase::Ready, spec_depth }));
        if spec_depth < COLD_SPEC_MAX_DEPTH {
            with alloc = self.parents.1 { self.parents.0.push_back((symbol, spec_depth)); }
        }
    }

    pub(crate) fn can_refill(&self, config: JitConfig, sched: &JitScheduler<'_>, can_prefetch: bool) -> bool {
        // Every queued key is reachable, including the tail of a busy owner.
        (can_prefetch && self.can_expand(self.limit(config)))
            || (config.max_speculative_queued != 0 && self.queued != 0
                && sched.compile_idle_count() > super::sched::demand_reserve(config))
    }

    fn can_expand(&self, limit: usize) -> bool {
        !self.cancelled && (self.tail.is_some() || !self.parents.0.is_empty())
            && self.spec_inflight < limit.min(self.max_spec_inflight)
    }

    pub(crate) fn pause(&mut self, parent: Key, depth: u8, tail: Tail) {
        if self.tail.is_some() {
            return self.cancel();
        }
        self.tail = Some((parent, depth, tail));
    }

    pub(crate) fn take_tail(&mut self, parent: Key, depth: u8) -> Option<Tail> {
        let &(symbol, level, _) = self.tail.as_ref()?;
        if (symbol, level) != (parent, depth) {
            return None;
        }
        self.tail.take().map(|(_, _, tail)| tail)
    }

    pub(crate) fn next_parent(&mut self, limit: usize) -> Option<(Key, u8)> {
        if !self.can_expand(limit) {
            return None;
        }
        if let Some((symbol, depth, _)) = &self.tail {
            if self.items.0.get(symbol).is_some_and(|item| item.spec_depth == *depth) {
                return Some((*symbol, depth.checked_add(1)?));
            }
            // Promotion queued a shallower pass with a fresh fanout budget.
            self.tail = None;
        }
        while let Some((symbol, depth)) = self.parents.0.pop_front() {
            if self.items.0.get(&symbol).is_some_and(|item| item.spec_depth == depth) {
                return Some((symbol, depth.checked_add(1)?));
            }
        }
        None
    }

    fn home(&self, location: Locality, workers: u32) -> JitWorkerId {
        let hash = FixedState.hash_one((location.krate, location.module));
        // Remainder is strictly below the u32 worker count.
        JitWorkerId(bstd::int::Cast::<u64, u32>::truncate(hash % u64::from(workers.max(1))))
    }

    // One coordinator owns all deques. No worker waits on a peer or holds
    // a queue lock while compiling, sending a completion or asking for procs.
    fn partition(&mut self, workers: u32, available: usize) {
        let alloc = self.items.1;
        with alloc = alloc {
            while self.workers.len() < bstd::int::idx(workers) {
                self.workers.push(Worker {
                    local: guard(VecDeque::new(), alloc),
                    active: Cluster::default(),
                    busy: false,
                });
            }
        }
        self.staged.as_mut_slice().sort_unstable();
        let mut rows = self.staged.as_slice();
        // Small startup batches must fan out even when all callees share
        // a source module. Keep full L1-sized chunks once the queue fills.
        let width = (rows.len() / available.max(1)).clamp(1, CLUSTER_ITEMS);
        while let Some(&(depth, first, _)) = rows.first() {
            let owner = self.home(first, workers);
            let mut cluster = Cluster::default();
            for (slot, &(level, location, key)) in cluster.keys.iter_mut().zip(rows.iter().take(width)) {
                if (level, location.krate, location.module) != (depth, first.krate, first.module) {
                    break;
                }
                *slot = key;
                cluster.len += 1;
            }
            let Some(rest) = rows.get(cluster.len..) else { return self.cancel() };
            rows = rest;
            let Some(slot) = self.workers.as_mut_slice().get_mut(bstd::int::idx(owner.0)) else {
                return self.cancel();
            };
            with alloc = alloc { slot.local.0.push_back(cluster); }
        }
        self.staged.clear();
    }

    fn next(&mut self, worker: JitWorkerId) -> Option<Key> {
        let index = bstd::int::idx(worker.0);
        loop {
            let local = self.workers.as_mut_slice().get_mut(index)?;
            if !local.has_tail() {
                let Some(cluster) = local.local.0.pop_back().or_else(|| {
                    self.workers.iter_mut().find_map(|peer| peer.local.0.pop_front())
                }) else {
                    // No whole clusters left. A long compile can strand its
                    // siblings, so steal one from the far end and preserve
                    // the owner's next source neighbour. Demand may have
                    // already claimed a stale key at the back.
                    let peer = self.workers.iter_mut().find(|peer| peer.busy && peer.has_tail())?;
                    peer.active.len -= 1;
                    let key = *peer.active.keys.get(peer.active.len)?;
                    if self.claim(key) {
                        return Some(key);
                    }
                    continue;
                };
                self.workers.as_mut_slice().get_mut(index)?.active = cluster;
            }
            let active = &mut self.workers.as_mut_slice().get_mut(index)?.active;
            let key = *active.keys.get(active.cursor)?;
            active.cursor += 1;
            if self.claim(key) {
                return Some(key);
            }
        }
    }

    pub(crate) fn dispatch(
        &mut self,
        config: JitConfig,
        sched: &mut JitScheduler<'_>,
        run: RunId,
        now: Nanos,
        effects: &mut impl Extend<JitEffect>,
    ) -> Result<(), (Key, JitSchedError)> {
        if self.cancelled || config.compile_workers == 0 {
            return Ok(());
        }
        self.max_spec_inflight = wave_capacity(config.compile_workers);
        let reserve = super::sched::demand_reserve(config);
        self.partition(config.compile_workers, sched.compile_idle_count().saturating_sub(reserve));
        if config.max_speculative_queued == 0 {
            return Ok(());
        }
        // Resume active tails first, then local owners, then thieves. All
        // demand effects have been drained, so each affinity names an idle
        // scheduler slot and no speculative ticket enters its waiting queue.
        for pass in 0..3 {
            for id in 0..config.compile_workers {
                if self.queued == 0 || sched.compile_idle_count() <= reserve {
                    return Ok(());
                }
                let Some(slot) = self.workers.as_slice().get(bstd::int::idx(id)) else {
                    self.cancel();
                    return Ok(());
                };
                if slot.busy || (pass == 0 && !slot.has_tail()) || (pass == 1 && slot.local.0.is_empty()) {
                    continue;
                }
                let worker = JitWorkerId(id);
                let Some(key) = self.next(worker) else { continue };
                let symbol = Symbol(key);
                // Staging excludes blocked probes. A later demand must have
                // claimed the queued item before the scheduler can own it.
                if sched.is_compile_active(run, symbol) {
                    self.promote(key);
                    continue;
                }
                if let Err(why) = sched.step_with_affinity(
                    JitEvent::EnqueueSpeculative { run, symbol, weight: 0, now },
                    Some(u64::from(id)),
                    effects,
                ) {
                    self.abandon_queued(key);
                    return Err((key, why));
                }
                self.started(worker);
            }
        }
        Ok(())
    }

    pub(crate) fn cancel(&mut self) {
        self.cancelled = true;
        self.workers.clear();
        self.staged.clear();
        self.parents.0.clear();
        self.tail = None;
        self.calls.0.clear();
        self.items.0.clear();
        self.queued = 0;
        self.spec_inflight = 0;
    }
}

#[cfg(test)]
mod tests {
    use super::{
        CLUSTER_ITEMS, COLD_SPEC_MAX_DEPTH, ItemKey, JitConfig, JitEffect, JitEvent, JitScheduler,
        JitWorkerId, Locality, Module, Nanos, Phase, ReachableWave, RunId, Symbol, cold_path,
        wave_capacity,
    };
    use blaze_own::testing::heap;
    use blaze_run::ThreadId;
    use blaze_run::jit_sched::{JobClass, Waiter};

    #[derive(Default)]
    struct Dispatches {
        order: [u8; 4],
        workers: [u32; 4],
        count: usize,
        last: Option<JobClass>,
    }

    impl Extend<JitEffect> for Dispatches {
        fn extend<I: IntoIterator<Item = JitEffect>>(&mut self, effects: I) {
            for effect in effects {
                if let JitEffect::DispatchCompile { worker, symbol, class, .. } = effect {
                    self.workers[self.count] = worker.0;
                    self.order[self.count] = symbol.0[0];
                    self.count += 1;
                    self.last = Some(class);
                }
            }
        }
    }

    fn cold() -> ReachableWave<'static> {
        ReachableWave::for_run(false, heap().alloc()).expect("cold frontier")
    }

    #[test]
    fn warm_image_has_no_frontier_or_dispatch() {
        assert!(ReachableWave::for_run(true, heap().alloc()).is_none());
    }

    #[test]
    fn live_and_framed_world_supply_the_same_module_and_byte_position() {
        use blaze_build::compiled_world::{CompiledWorldBuilder, NameRow, OutlineRow};
        let alloc = heap().alloc();
        let mut world = CompiledWorldBuilder::new_in(alloc);
        let item = ItemKey((9u128 << 64) | 42);
        let id = world.push_outline(OutlineRow {
            item_key: item.0, file_id: 5, span_start: 4096, span_len: 27,
            parent_item: u32::MAX, ..OutlineRow::default()
        }).expect("outline");
        world.push_name(NameRow {
            item_id: id.0, module_id: 17, ..NameRow::default()
        }).expect("name");
        let expected = Locality {
            krate: 9, module: Module::World(17), source: Some((5, 4096)), item: item.0,
        };
        assert_eq!(Locality::world(&world.view().expect("live"), item), Some(expected));
        let framed = world.finish_in(alloc).expect("frame");
        assert_eq!(Locality::world(&framed.view(), item), Some(expected));
    }

    fn location(id: u8) -> Locality {
        Locality::source(ItemKey(u128::from(id)), "lib::f", 1, u32::from(id))
    }

    #[test]
    fn wave_capacity_tracks_actual_workers() {
        assert_eq!(wave_capacity(1), 1024);
        assert_eq!(wave_capacity(12), 1536);
        assert_eq!(wave_capacity(32), 4096);
    }

    #[test]
    fn four_hops_from_entry_then_demand_reopens_the_horizon() {
        let mut wave = cold();
        wave.partition(1, 1);
        wave.ready([0; 32], 0);
        for id in 1u8..=4 {
            let (parent, depth) = wave.next_parent(1).expect("live anchor");
            assert_eq!((parent, depth), ([id - 1; 32], id));
            let key = [id; 32];
            assert!(wave.enqueue(key, depth, location(id)));
            wave.partition(1, 1);
            assert_eq!(wave.next(JitWorkerId(0)), Some(key));
            wave.finished(JitWorkerId(0), key, true);
        }
        assert_eq!(wave.next_parent(1), None);
        assert!(!wave.enqueue([5; 32], 5, location(5)));
        wave.promote([4; 32]);
        wave.promote([4; 32]);
        assert_eq!(wave.next_parent(1), Some(([4; 32], 1)));
        assert_eq!(wave.next_parent(1), None);
    }

    #[test]
    fn permits_cover_queue_and_workers_and_survive_duplicate_events() {
        let mut wave = cold();
        wave.max_spec_inflight = 2;
        let worker = JitWorkerId(0);
        for id in [1, 2] {
            assert!(wave.enqueue([id; 32], 1, location(id)));
            assert!(!wave.enqueue([id; 32], 1, location(id)));
        }
        wave.partition(1, 1);
        assert_eq!(wave.next(worker), Some([1; 32]));
        wave.ready([9; 32], 0);
        assert_eq!(wave.next_parent(100), None);
        assert!(!wave.enqueue([3; 32], 1, location(3)));
        wave.promote([2; 32]);
        wave.promote([2; 32]);
        assert_eq!(wave.next_parent(100), Some(([9; 32], 1)));
        assert!(wave.enqueue([3; 32], 1, location(3)));
        assert_eq!(wave.next(worker), None);
        wave.promote([1; 32]);
        wave.promote([1; 32]);
        assert_eq!(wave.spec_inflight, 1);
        wave.finished(worker, [1; 32], true);
        wave.finished(worker, [2; 32], true);
        wave.abandon_queued([1; 32]);
        for id in [1, 2] {
            assert_eq!(wave.next_parent(100), Some(([id; 32], 1)));
        }
        wave.partition(1, 1);
        assert_eq!(wave.next(worker), Some([3; 32]));
        wave.finished(worker, [3; 32], false);
        wave.abandon_queued([3; 32]);
        assert_eq!(wave.spec_inflight, 0);
        assert!(wave.enqueue([4; 32], 1, location(4)));
        wave.cancel();
        wave.started(worker);
        wave.finished(worker, [4; 32], true);
        assert_eq!(wave.queued, 0);
        assert_eq!(wave.spec_inflight, 0);
    }

    #[test]
    fn waiting_on_an_unrelated_flight_does_not_reset_its_depth() {
        let mut wave = cold();
        wave.max_spec_inflight = 1;
        wave.partition(1, 1);
        assert!(wave.enqueue([1; 32], 1, location(1)));
        assert!(wave.claim([1; 32]));
        assert_eq!(wave.spec_inflight, 1);
        wave.finished(JitWorkerId(0), [1; 32], true);
        assert_eq!(wave.spec_inflight, 0);
        assert_eq!(wave.next_parent(1), Some(([1; 32], 2)));
        assert!(wave.enqueue([2; 32], 1, location(2)));
    }

    #[test]
    fn cold_names_are_speculation_only() {
        use blaze_ladder::front2::program::lazy::SharedLazyFront;
        use blaze_ladder::front_words::{At, FnKind};
        use blaze_lir::func::FnAttrs;

        for path in ["core::panicking::panic_fmt", "std::panicking::begin_panic", "core::fmt::write",
            "alloc::raw_vec::handle_error", "blaze_panic", "unwrap_failed", "expect_failed",
            "slice_index_order_fail", "capacity_overflow", "::core::str::slice_error_fail_rt",
            "panic_bounds_check", "const_panic_fmt", "panic_const_add_overflow", "__rust_alloc_error_handler",
            "core::result::unwrap_failed", "core::ptr::drop_in_place", "<impl Drop>::drop"]
        {
            assert!(Locality::cold(ItemKey(1), None, || crate::run_fault::Named::Path(path.into())));
        }
        for path in ["lib::decode", "app::handle_error", "app::panic_counter", "app::unwrap_failed",
            "blaze_panic_count", "app::blaze_panic", "fmt", "<impl Display for Widget>::fmt", "std::panicking::panicking",
            "alloc::raw_vec::grow_amortized", "core::fmt::<impl Arguments>::from_str"]
        {
            assert!(!cold_path(path));
        }
        let alloc = heap().shared();
        let shared = std::sync::Arc::new_in(SharedLazyFront::new_in(alloc), alloc);
        assert!(shared.put_fn_row_facts(
            ItemKey(1), false, FnKind::Free, blaze_build::Abi::Rust, false, false,
            FnAttrs(FnAttrs::COLD), At { file: 1, place: 1 }, "rare", "", None, None,
        ));
        assert!(shared.put_fn_row_facts(
            ItemKey(2), false, FnKind::Free, blaze_build::Abi::Rust, false, false,
            FnAttrs::default(), At { file: 1, place: 2 }, "write", "", None, None,
        ));
        assert!(Locality::cold(ItemKey(2), Some(&shared), || crate::run_fault::Named::Path("core::fmt::write".into())));
        assert!(!Locality::cold(ItemKey(2), Some(&shared), || crate::run_fault::Named::Path("app::write".into())));
        let mut wave = cold();
        if !Locality::cold(ItemKey(1), Some(&shared), || panic!("expected shared facts")) {
            wave.enqueue([1; 32], 1, location(1));
        }
        assert_eq!(wave.queued, 0);
        let config = JitConfig::new(1, 0, Nanos(100));
        let mut sched = JitScheduler::new(config, heap().alloc()).expect("scheduler");
        let mut effects = Dispatches::default();
        let run = RunId(0);
        let waiter = Waiter { run, thread: ThreadId(1), slot: None, asked_at: Nanos(1) };
        wave.partition(1, 1);
        wave.promote([1; 32]);
        sched.step(JitEvent::DemandTrap { run, symbol: Symbol([1; 32]), waiter }, &mut effects).expect("trap");
        assert_eq!(effects.last, Some(JobClass::Demand));
        wave.finished(JitWorkerId(0), [1; 32], true);
        assert_eq!(wave.next_parent(1), Some(([1; 32], 1)));
    }

    #[test]
    fn partition_separates_crates_and_inline_modules_and_orders_by_source() {
        let mut wave = cold();
        // Interleave modules in the same file, repeating the same path in a
        // different crate. Both the item IDs and insertion order oppose source order.
        for (id, krate, path, offset) in [
            (2u8, 1u128, "lib::parse::b", 20),
            (4, 1, "lib::emit::d", 40),
            (6, 2, "lib::parse::f", 60),
            (5, 2, "lib::parse::e", 50),
            (3, 1, "lib::emit::c", 30),
            (1, 1, "lib::parse::a", 10),
        ] {
            let item = ItemKey((krate << 64) | u128::from(7 - id));
            let locality = Locality::source(item, path, 7, offset);
            assert!(wave.enqueue([id; 32], 1, locality));
            assert!(!wave.enqueue([id; 32], 1, locality));
        }
        wave.partition(4, 3);
        let mut owners = [None; 3];
        for worker in [JitWorkerId(0), JitWorkerId(1), JitWorkerId(2)] {
            let first = wave.next(worker).expect("module head")[0];
            assert!(matches!(first, 1 | 3 | 5));
            owners[usize::from(first / 2)] = Some(worker);
        }
        assert_eq!(wave.next(JitWorkerId(3)), None);
        assert_eq!(wave.queued, 3);
        for (owner, tail) in owners.into_iter().zip([2, 4, 6]) {
            assert_eq!(wave.next(owner.expect("distinct module")), Some([tail; 32]));
        }
    }

    #[test]
    fn local_lifo_and_fifo_steals_preserve_idle_owners_tails() {
        let mut wave = cold();
        let width = u8::try_from(CLUSTER_ITEMS).expect("small cluster");
        let source = |id: u8| Locality::source(ItemKey(u128::from(id)), "lib::parse::fn", 7, u32::from(id));
        for id in (1..=3 * width).rev() {
            assert!(wave.enqueue([id; 32], 1, source(id)));
        }
        let owner = wave.home(source(1), 3);
        let thief = JitWorkerId((owner.0 + 1) % 3);
        let idle = JitWorkerId((owner.0 + 2) % 3);
        wave.partition(3, 3);
        for id in 1..=width {
            assert_eq!(wave.next(owner), Some([2 * width + id; 32]));
            assert_eq!(wave.next(thief), Some([id; 32]));
        }
        assert_eq!(wave.next(idle), Some([width + 1; 32]));
        assert_eq!(wave.next(owner), None);
        assert_eq!(wave.next(thief), None);
        for id in 2..=width {
            assert_eq!(wave.next(idle), Some([width + id; 32]));
        }
        assert_eq!(wave.queued, 0);
    }

    #[test]
    fn exhausted_prefetch_credit_keeps_the_parent_until_credit_returns() {
        let mut wave = cold();
        let config = JitConfig::new(3, 0, Nanos(100));
        let sched = JitScheduler::new(config, heap().alloc()).expect("scheduler");
        wave.ready([1; 32], 0);
        assert!(!wave.can_refill(config, &sched, false));
        assert!(wave.can_refill(config, &sched, true));
        let limit = wave.limit(config);
        assert_eq!(wave.next_parent(limit), Some(([1; 32], 1)));
        assert!(!wave.can_refill(config, &sched, true));
    }

    #[test]
    fn busy_owner_yields_its_tail_after_whole_clusters_run_out() {
        let mut wave = cold();
        let run = RunId(0);
        let config = JitConfig::new(3, 0, Nanos(100));
        let mut sched = JitScheduler::new(config, heap().alloc()).expect("scheduler");
        let mut effects = Dispatches::default();
        for id in 1u8..=5 {
            assert!(wave.enqueue([id; 32], COLD_SPEC_MAX_DEPTH, location(id)));
        }
        // One cluster formed while only one speculative slot was available.
        wave.partition(3, 1);
        wave.dispatch(config, &mut sched, run, Nanos(1), &mut effects).expect("dispatch");
        assert_eq!(effects.order, [1, 5, 0, 0]);
        assert_eq!(sched.compile_idle_count(), 1);
        assert!(!wave.can_refill(config, &sched, true));
        let thief = JitWorkerId(effects.workers[1]);
        wave.finished(thief, [5; 32], true);
        sched.step(JitEvent::CompileFinished {
            worker: thief, run, symbol: Symbol([5; 32]), ok: true, now: Nanos(2),
        }, &mut effects).expect("thief complete");
        wave.abandon_queued([4; 32]);
        assert!(wave.can_refill(config, &sched, false));
        wave.dispatch(config, &mut sched, run, Nanos(3), &mut effects).expect("refill");
        assert_eq!(effects.order, [1, 5, 3, 0]);
        assert_eq!(wave.queued, 1);
        let owner = JitWorkerId(effects.workers[0]);
        wave.finished(owner, [1; 32], true);
        sched.step(JitEvent::CompileFinished {
            worker: owner, run, symbol: Symbol([1; 32]), ok: true, now: Nanos(4),
        }, &mut effects).expect("owner complete");
        wave.dispatch(config, &mut sched, run, Nanos(5), &mut effects).expect("resume");
        assert_eq!(effects.order, [1, 5, 3, 2]);
        assert_eq!(effects.workers[3], owner.0);
        assert_eq!(wave.queued, 0);
    }

    #[test]
    fn short_startup_batch_shares_one_module_across_idle_workers() {
        let mut wave = cold();
        let config = JitConfig::new(4, 0, Nanos(100));
        let mut sched = JitScheduler::new(config, heap().alloc()).expect("scheduler");
        let mut effects = Dispatches::default();
        for id in 1u8..=2 {
            assert!(wave.enqueue([id; 32], 1, location(id)));
        }
        wave.dispatch(config, &mut sched, RunId(0), Nanos(1), &mut effects).expect("dispatch");
        assert_eq!(effects.count, 2);
        assert_ne!(effects.workers[0], effects.workers[1]);
        assert_eq!(sched.compile_idle_count(), 2);
        assert!(!wave.can_refill(config, &sched, true));
    }

    #[test]
    fn demand_overtakes_backlog_and_joins_running_compile() {
        let mut wave = cold();
        let run = RunId(0);
        let config = JitConfig::new(2, 0, Nanos(100));
        let mut sched = JitScheduler::new(config, heap().alloc()).expect("scheduler");
        let mut effects = Dispatches::default();
        for id in 1u8..=3 {
            let locality = Locality::source(ItemKey(u128::from(id)), "lib::a", 1, u32::from(id));
            assert!(wave.enqueue([id; 32], 1, locality));
        }
        wave.dispatch(config, &mut sched, run, Nanos(1), &mut effects).expect("first");
        assert_eq!(effects.count, 1);
        let owner = JitWorkerId(effects.workers[0]);
        for id in [3u8, 1] {
            let waiter = Waiter { run, thread: ThreadId(u64::from(id)), slot: None, asked_at: Nanos(2) };
            wave.promote([id; 32]);
            sched.step(JitEvent::DemandTrap { run, symbol: Symbol([id; 32]), waiter }, &mut effects).expect("trap");
        }
        assert_eq!(effects.order, [1, 3, 0, 0]);
        assert_eq!(effects.last, Some(JobClass::Demand));
        assert_eq!(sched.demand_busy(), 2);
        assert_eq!(wave.spec_inflight, 1);
        assert_eq!(wave.queued, 1);
        let demand = JitWorkerId(effects.workers[1]);
        assert_ne!(demand, owner);
        wave.started(demand);
        for (worker, id) in [(demand, 3), (owner, 1)] {
            wave.finished(worker, [id; 32], true);
            sched.step(JitEvent::CompileFinished {
                worker, run, symbol: Symbol([id; 32]), ok: true, now: Nanos(3),
            }, &mut effects).expect("complete");
        }
        assert_eq!(wave.next_parent(2), Some(([3; 32], 1)));
        assert_eq!(wave.next_parent(2), Some(([1; 32], 1)));
        wave.dispatch(config, &mut sched, run, Nanos(4), &mut effects).expect("resume");
        assert_eq!(effects.order, [1, 3, 2, 0]);
        assert_eq!(effects.workers[2], owner.0);
        assert_eq!(wave.queued, 0);
    }

    #[test]
    fn single_worker_hands_the_next_slot_to_queued_demand() {
        let mut wave = cold();
        let run = RunId(0);
        let config = JitConfig::new(1, 0, Nanos(100));
        let mut sched = JitScheduler::new(config, heap().alloc()).expect("scheduler");
        let mut effects = Dispatches::default();
        for id in 1u8..=3 {
            let location = Locality::source(ItemKey(u128::from(id)), "lib::f", 1, u32::from(id));
            assert!(wave.enqueue([id; 32], 1, location));
        }
        wave.dispatch(config, &mut sched, run, Nanos(1), &mut effects).expect("dispatch");
        let waiter = Waiter { run, thread: ThreadId(1), slot: None, asked_at: Nanos(2) };
        wave.promote([3; 32]);
        sched.step(JitEvent::DemandTrap { run, symbol: Symbol([3; 32]), waiter }, &mut effects).expect("trap");
        assert_eq!(effects.count, 1);
        assert_eq!(wave.items.0.get(&[3; 32]).expect("promoted").phase, Phase::Demand);
        let worker = JitWorkerId(0);
        wave.finished(worker, [1; 32], true);
        sched.step(JitEvent::CompileFinished {
            worker, run, symbol: Symbol([1; 32]), ok: true, now: Nanos(3),
        }, &mut effects).expect("complete");
        assert_eq!(effects.order, [1, 3, 0, 0]);
        assert_eq!(effects.last, Some(JobClass::Demand));
    }

    #[test]
    fn exit_discards_queued_and_active_chunks_across_concurrent_completions() {
        let mut wave = cold();
        let config = JitConfig::new(3, 0, Nanos(100));
        let mut sched = JitScheduler::new(config, heap().alloc()).expect("scheduler");
        let mut effects = Dispatches::default();
        for id in 1..=u8::try_from(3 * CLUSTER_ITEMS).expect("small fixture") {
            assert!(wave.enqueue([id; 32], 1, Locality::source(ItemKey(u128::from(id)), "lib::a", 7, u32::from(id))));
        }
        wave.dispatch(config, &mut sched, RunId(0), Nanos(1), &mut effects).expect("dispatch");
        assert_eq!(effects.count, 2);
        let fresh = Locality::source(ItemKey(100), "lib::b", 8, 100);
        assert!(wave.enqueue([100; 32], 1, fresh));
        // Coordinator receives one completion before stop and one afterwards.
        std::thread::scope(|scope| {
            let early = scope.spawn(|| (JitWorkerId(effects.workers[0]), [effects.order[0]; 32]));
            let late = scope.spawn(|| (JitWorkerId(effects.workers[1]), [effects.order[1]; 32]));
            let (worker, symbol) = early.join().expect("first completion");
            wave.finished(worker, symbol, true);
            wave.cancel();
            let (worker, symbol) = late.join().expect("second completion");
            wave.finished(worker, symbol, true);
        });
        assert!(wave.workers.is_empty());
        assert_eq!(wave.queued, 0);
        assert!(wave.next_parent(1).is_none());
        assert!(!wave.enqueue([101; 32], 1, fresh));
        assert!(!wave.can_refill(config, &sched, true));
    }
}
