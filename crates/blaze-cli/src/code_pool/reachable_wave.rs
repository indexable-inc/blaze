//! Cold Tier-0 frontier. Workers publish through the existing completion channel.
//! Only its consumer owns Walk, the pending jobs and the dispatch order. Never
//! hold a visited-set pin across a walk, a channel operation or a front lookup.

use core::hash::BuildHasher;

use blaze_build::compiled_world::CompiledWorldView;
use blaze_core::SharedSet;
use blaze_hash::cap::{Map, Set};
use blaze_hash::{FixedState, SharedSetOpts};
use blaze_ladder::front2::program::{WorldImage, lazy::SharedLazyFrontHandle};
use blaze_own::cap::{BTreeMap, VecDeque};
use blaze_own::{Alloc, SharedAlloc};
use blaze_run::first_call::Symbol;
use blaze_run::jit_sched::{JitConfig, JitEffect, JitEvent, JitSchedError, JitScheduler, JitWorkerId, RunId};
use blaze_run::Nanos;
use blaze_typeck::ItemKey;

use crate::guarded::{Guarded, Scratch, guard};
use crate::run_parent::{PgoWeights, PooledJob, Start};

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

impl Locality {
    fn world<Image>(view: &CompiledWorldView<'_, Image>, item: ItemKey) -> Option<Self> {
        let id = view.lookup_item(item)?;
        let outline = view.outline(id)?;
        let name = view.name(id);
        let positioned = outline.span_len != 0 || outline.span_start != 0 || outline.file_id != 0;
        if !positioned && name.is_none() {
            return None;
        }
        Some(Self {
            krate: (item.0 >> 64) as u64,
            module: name.map_or(Module::File(outline.file_id), |row| Module::World(row.module_id)),
            source: positioned.then_some((outline.file_id, outline.span_start)),
            item: item.0,
        })
    }

    fn source(item: ItemKey, path: &str, file: u32, place: u32) -> Self {
        Self {
            krate: (item.0 >> 64) as u64,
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
            if location.is_some_and(|row| row.source.is_some() && matches!(row.module, Module::World(_))) {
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
        let krate = (item.0 >> 64) as u64;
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


/// Feed the actual Rust entries through the same verified prewarm path as
/// profile hints. Never copy the profile or give a hint precedence over main.
pub(crate) struct ReachableRoots<'a> {
    entries: Guarded<'a, Set<Key>>,
    profile: Option<&'a dyn PgoWeights>,
}

impl<'a> ReachableRoots<'a> {
    pub(crate) fn new(start: &impl Start, profile: Option<&'a dyn PgoWeights>, alloc: Alloc<'a>) -> Self {
        let mut entries = guard(Set::new(), alloc);
        for i in 0..start.root_count() {
            let symbol = blaze_ladder::symbols::fn_symbol_of_name(start.root_row(i).1);
            with alloc = alloc { entries.0.insert(symbol.0); }
        }
        Self { entries, profile }
    }
}

impl PgoWeights for ReachableRoots<'_> {
    fn is_empty(&self) -> bool {
        self.entries.0.is_empty() && self.profile.is_none_or(PgoWeights::is_empty)
    }

    fn weight(&self, sym: &Key) -> u64 {
        if self.entries.0.contains(sym) {
            return u64::MAX;
        }
        self.profile.map_or(0, |p| p.weight(sym))
    }

    fn for_each(&self, f: &mut dyn FnMut(Key, u64)) {
        for &key in self.entries.0.iter() {
            f(key, u64::MAX);
        }
        if let Some(profile) = self.profile {
            profile.for_each(&mut |sym, weight| {
                if !self.entries.0.contains(&sym) {
                    f(sym, weight);
                }
            });
        }
    }
}

/// Walk's existing speculative admission interface uses a weight threshold
/// for deep, large or wide edges. Apply that floor only to reachability.
/// The actual profile and all opt decisions retain the measured weights.
pub(crate) struct ReachableEdges<'a>(pub &'a dyn PgoWeights);

impl PgoWeights for ReachableEdges<'_> {
    fn is_empty(&self) -> bool {
        false
    }

    fn weight(&self, sym: &Key) -> u64 {
        self.0.weight(sym).max(crate::pgo_store::PGO_OPT_PROMOTE_THRESHOLD)
    }

    fn for_each(&self, f: &mut dyn FnMut(Key, u64)) {
        self.0.for_each(&mut |sym, _| f(sym, self.weight(&sym)));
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

pub(crate) struct ReachableWave<'a> {
    visited: SharedSet<Key, SharedAlloc<'static>>,
    staged: Scratch<'a, (usize, Locality, Key)>,
    workers: Scratch<'a, Worker<'a>>,
    // Membership is the authority to dispatch. Promotion invalidates a
    // cluster slot in O(1), even in the middle of a private tail.
    tickets: Guarded<'a, Map<Key, usize>>,
    running: Guarded<'a, Map<Key, usize>>,
    parents: Guarded<'a, BTreeMap<(usize, Key), ()>>,
    expanded: Guarded<'a, Set<Key>>,
    cancelled: bool,
}

impl<'a> ReachableWave<'a> {
    pub(crate) fn for_run(boot_image_hit: bool, alloc: Alloc<'a>, shared: SharedAlloc<'static>) -> Option<Self> {
        (!boot_image_hit).then(|| Self {
            visited: SharedSet::new(SharedSetOpts {
                name: "code_pool reachable instances", hasher: FixedState, alloc: shared, capacity: None,
            }),
            staged: with alloc = alloc { Scratch::new() },
            workers: with alloc = alloc { Scratch::new() },
            tickets: guard(Map::new(), alloc),
            running: guard(Map::new(), alloc),
            parents: guard(BTreeMap::new(), alloc),
            expanded: guard(Set::new(), alloc),
            cancelled: false,
        })
    }

    pub(crate) fn enqueue(&mut self, symbol: Key, depth: usize, locality: Locality) -> bool {
        if self.cancelled || !self.visited.pin().insert(symbol) {
            return false;
        }
        with alloc = self.tickets.1 {
            self.staged.push((depth, locality, symbol));
            self.tickets.0.insert(symbol, depth);
        }
        true
    }

    pub(crate) fn promote(&mut self, symbol: Key) {
        self.tickets.0.remove(&symbol);
    }

    // A demand can expire before dispatch. Lazy returns the unstarted row
    // to Waiting, so a later discovery must be able to claim it again.
    pub(crate) fn abandon_queued(&mut self, symbol: Key) {
        self.promote(symbol);
        self.visited.pin().remove(&symbol);
    }

    pub(crate) fn started(&mut self, worker: JitWorkerId) {
        self.workers[worker.0 as usize].busy = true;
    }

    pub(crate) fn finished(&mut self, worker: JitWorkerId, symbol: Key, ok: bool) {
        if self.cancelled {
            return;
        }
        // JitScheduler validates the completion and reports invalid worker IDs.
        let Some(slot) = self.workers.as_mut_slice().get_mut(worker.0 as usize) else { return };
        slot.busy = false;
        let depth = self.running.0.remove(&symbol).unwrap_or(0);
        if ok {
            self.expand(symbol, depth);
        }
    }

    pub(crate) fn expand(&mut self, symbol: Key, depth: usize) {
        if self.cancelled {
            return;
        }
        with alloc = self.parents.1 {
            if self.expanded.0.insert(symbol) {
                self.parents.0.insert((depth, symbol), ());
            }
        }
    }

    pub(crate) fn can_refill(&self, config: JitConfig, sched: &JitScheduler<'_>) -> bool {
        self.can_expand(config.max_speculative_queued)
            || (config.max_speculative_queued != 0 && !self.tickets.0.is_empty()
                && sched.compile_idle_count() > super::sched::demand_reserve(config)
                && (!self.staged.is_empty() || self.workers.iter().any(|w| {
                    !w.local.0.is_empty() || (!w.busy && w.has_tail())
                })))
    }

    fn can_expand(&self, limit: usize) -> bool {
        !self.cancelled && !self.parents.0.is_empty() && self.tickets.0.len() < limit
    }

    pub(crate) fn next_parent(&mut self, limit: usize) -> Option<(Key, usize)> {
        if !self.can_expand(limit) {
            return None;
        }
        let ((depth, symbol), ()) = with alloc = self.parents.1 { self.parents.0.pop_first() }?;
        Some((symbol, depth.saturating_add(1)))
    }

    fn home(&self, location: Locality, workers: u32) -> JitWorkerId {
        let hash = FixedState.hash_one((location.krate, location.module));
        JitWorkerId((hash % u64::from(workers)) as u32)
    }

    // One coordinator owns all deques. No worker waits on a peer or holds
    // a queue lock while compiling, sending a completion or asking for procs.
    fn partition(&mut self, workers: u32) {
        let alloc = self.tickets.1;
        with alloc = alloc {
            while self.workers.len() < workers as usize {
                self.workers.push(Worker {
                    local: guard(VecDeque::new(), alloc),
                    active: Cluster::default(),
                    busy: false,
                });
            }
        }
        self.staged.as_mut_slice().sort_unstable();
        let mut rows = self.staged.as_slice();
        while let Some(&(depth, first, _)) = rows.first() {
            let owner = self.home(first, workers);
            let mut cluster = Cluster::default();
            for &(level, location, key) in rows.iter().take(CLUSTER_ITEMS) {
                if (level, location.krate, location.module) != (depth, first.krate, first.module) {
                    break;
                }
                cluster.keys[cluster.len] = key;
                cluster.len += 1;
            }
            rows = &rows[cluster.len..];
            with alloc = alloc { self.workers[owner.0 as usize].local.0.push_back(cluster); }
        }
        self.staged.clear();
    }

    fn next(&mut self, worker: JitWorkerId) -> Option<Key> {
        let index = worker.0 as usize;
        loop {
            let local = self.workers.as_mut_slice().get_mut(index)?;
            if !local.has_tail() {
                let cluster = local.local.0.pop_back().or_else(|| {
                    self.workers.iter_mut().find_map(|peer| peer.local.0.pop_front())
                })?;
                self.workers[index].active = cluster;
            }
            let active = &mut self.workers[index].active;
            let key = active.keys[active.cursor];
            active.cursor += 1;
            if let Some(depth) = self.tickets.0.remove(&key) {
                with alloc = self.running.1 { self.running.0.insert(key, depth); }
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
        self.partition(config.compile_workers);
        if config.max_speculative_queued == 0 {
            return Ok(());
        }
        let reserve = super::sched::demand_reserve(config);
        // Resume private tails first, then local owners, then thieves. All
        // demand effects have been drained, so each affinity names an idle
        // scheduler slot and no speculative ticket enters its waiting queue.
        for pass in 0..3 {
            for id in 0..config.compile_workers {
                if self.tickets.0.is_empty() || sched.compile_idle_count() <= reserve {
                    return Ok(());
                }
                let slot = &self.workers[id as usize];
                if slot.busy || (pass == 0 && !slot.has_tail()) || (pass == 1 && slot.local.0.is_empty()) {
                    continue;
                }
                let worker = JitWorkerId(id);
                let Some(key) = self.next(worker) else { continue };
                let symbol = Symbol(key);
                if sched.is_compile_active(run, symbol) {
                    self.running.0.remove(&key);
                    continue;
                }
                sched.step_with_affinity(
                    JitEvent::EnqueueSpeculative { run, symbol, weight: 0, now },
                    Some(u64::from(id)),
                    effects,
                ).map_err(|why| (key, why))?;
                self.started(worker);
            }
        }
        Ok(())
    }

    pub(crate) fn cancel(&mut self) {
        self.cancelled = true;
        self.workers.clear();
        self.staged.clear();
        with alloc = self.parents.1 { self.parents.0.clear(); }
        self.tickets.0.clear();
        self.running.0.clear();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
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
        ReachableWave::for_run(false, heap().alloc(), heap().shared()).expect("cold frontier")
    }

    #[test]
    fn warm_image_has_no_frontier_or_dispatch() {
        assert!(ReachableWave::for_run(true, heap().alloc(), heap().shared()).is_none());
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

    #[test]
    fn concurrent_fanout_claims_each_instance_once() {
        use core::sync::atomic::{AtomicUsize, Ordering};
        let wave = cold();
        let seen = &wave.visited;
        let claims = &[const { AtomicUsize::new(0) }; 32];
        std::thread::scope(|scope| {
            for offset in 0..8 {
                scope.spawn(move || {
                    for index in 0..claims.len() {
                        let i = (index + offset) % claims.len();
                        if seen.pin().insert([u8::try_from(i).expect("small index"); 32]) {
                            claims[i].fetch_add(1, Ordering::Relaxed);
                        }
                    }
                });
            }
        });
        assert!(claims.iter().all(|n| n.load(Ordering::Relaxed) == 1));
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
            assert!(!wave.enqueue([id; 32], 2, locality));
        }
        wave.partition(4);
        let mut owners = [None; 3];
        for worker in [JitWorkerId(0), JitWorkerId(1), JitWorkerId(2)] {
            let first = wave.next(worker).expect("module head")[0];
            assert!(matches!(first, 1 | 3 | 5));
            owners[usize::from(first / 2)] = Some(worker);
        }
        assert_eq!(wave.next(JitWorkerId(3)), None);
        assert_eq!(wave.tickets.0.len(), 3);
        for (owner, tail) in owners.into_iter().zip([2, 4, 6]) {
            assert_eq!(wave.next(owner.expect("distinct module")), Some([tail; 32]));
        }
    }

    #[test]
    fn local_lifo_and_fifo_steals_keep_contiguous_chunks_private() {
        let mut wave = cold();
        let width = u8::try_from(CLUSTER_ITEMS).expect("small cluster");
        let source = |id: u8| Locality::source(ItemKey(u128::from(id)), "lib::parse::fn", 7, u32::from(id));
        for id in (1..=3 * width).rev() {
            assert!(wave.enqueue([id; 32], 1, source(id)));
        }
        let owner = wave.home(source(1), 3);
        let thief = JitWorkerId((owner.0 + 1) % 3);
        let idle = JitWorkerId((owner.0 + 2) % 3);
        wave.partition(3);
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
        assert_eq!(wave.tickets.0.len(), 0);
    }

    #[test]
    fn busy_private_tail_waits_for_completion_even_with_idle_peers() {
        let mut wave = cold();
        let config = JitConfig::new(4, 0, Nanos(100));
        let run = RunId(0);
        let mut sched = JitScheduler::new(config, heap().alloc()).expect("scheduler");
        let mut effects = Dispatches::default();
        for id in 1u8..=2 {
            let location = Locality::source(ItemKey(u128::from(id)), "lib::parse::fn", 1, u32::from(id));
            assert!(wave.enqueue([id; 32], 0, location));
        }
        wave.dispatch(config, &mut sched, run, Nanos(1), &mut effects).expect("dispatch");
        assert_eq!(effects.count, 1);
        assert_eq!(sched.compile_idle_count(), 3);
        assert!(!wave.can_refill(config, &sched));
        let worker = JitWorkerId(effects.workers[0]);
        wave.finished(worker, [1; 32], true);
        sched.step(JitEvent::CompileFinished {
            worker, run, symbol: Symbol([1; 32]), ok: true, now: Nanos(2),
        }, &mut effects).expect("complete");
        assert_eq!(wave.next_parent(2), Some(([1; 32], 1)));
        assert!(wave.can_refill(config, &sched));
        wave.dispatch(config, &mut sched, run, Nanos(3), &mut effects).expect("resume");
        assert_eq!(effects.order, [1, 2, 0, 0]);
        assert_eq!(effects.workers[1], worker.0);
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
            assert!(wave.enqueue([id; 32], 0, locality));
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
        assert_eq!(wave.tickets.0.len(), 1);
        let demand = JitWorkerId(effects.workers[1]);
        assert_ne!(demand, owner);
        wave.started(demand);
        for (worker, id) in [(demand, 3), (owner, 1)] {
            wave.finished(worker, [id; 32], true);
            sched.step(JitEvent::CompileFinished {
                worker, run, symbol: Symbol([id; 32]), ok: true, now: Nanos(3),
            }, &mut effects).expect("complete");
        }
        wave.dispatch(config, &mut sched, run, Nanos(4), &mut effects).expect("resume");
        assert_eq!(effects.order, [1, 3, 2, 0]);
        assert_eq!(effects.workers[2], owner.0);
        assert_eq!(wave.tickets.0.len(), 0);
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
            assert!(wave.enqueue([id; 32], 0, location));
        }
        wave.dispatch(config, &mut sched, run, Nanos(1), &mut effects).expect("dispatch");
        let waiter = Waiter { run, thread: ThreadId(1), slot: None, asked_at: Nanos(2) };
        wave.promote([3; 32]);
        sched.step(JitEvent::DemandTrap { run, symbol: Symbol([3; 32]), waiter }, &mut effects).expect("trap");
        assert_eq!(effects.count, 1);
        assert!(!wave.tickets.0.contains_key(&[3; 32]));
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
        assert!(wave.enqueue([100; 32], 2, fresh));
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
        assert_eq!(wave.tickets.0.len(), 0);
        assert!(wave.next_parent(1).is_none());
        assert!(!wave.enqueue([101; 32], 1, fresh));
        assert!(!wave.can_refill(config, &sched));
    }
}
