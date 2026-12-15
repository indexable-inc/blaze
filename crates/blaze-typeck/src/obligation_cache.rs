//! Proofs at the portable boundary. A solver's incremental read delta can
//! omit warm fact rows or a shared solver response.
//! Selection checks a closed witness. Structural goals are captured only
//! for a single root with cold facts and no external solver response.
//! Analysis and post-analysis have separate tables. Selection admits no
//! aliases or nested predicates, so opaque revelation cannot affect it.

mod ground;
#[cfg(test)]
mod tests;

use blaze_hash::{FixedState, Map, MapOpts};
use blaze_own::{Alloc, SharedAlloc, SpinMutex, SpinMutexOpts, Vec, Yield};
use blaze_solve::fulfill::State;

use crate::ids::{ItemKey, List};
use crate::infer::InferCtxIn;
use crate::portable::{PTy, PTys};
use crate::world::{ImplHeader, ImplPolarity, Question, Reads, Shape, World};
use crate::{StableHasher, Stop};
use ground::Ground;

const SLOTS: u8 = 128;
const MAX_READS: usize = 12;

struct Spin;

impl Yield for Spin {
    fn yield_now(&self) {
        core::hint::spin_loop();
    }
}

/// One try per operation. Contention is a miss, and the guard never crosses
/// a world query (which could itself re-enter selection).
struct Table<'a, K, V> {
    slots: Vec<SpinMutex<Option<(K, V)>, Spin>, SharedAlloc<'a>>,
}

impl<'a, K: Copy + Eq, V: Copy> Table<'a, K, V> {
    fn new_in(alloc: SharedAlloc<'a>) -> Self {
        let mut slots = Vec::with_capacity_in(usize::from(SLOTS), alloc);
        for _ in 0..SLOTS {
            slots.push(SpinMutex::new(SpinMutexOpts {
                name: "typeck obligations", value: None, yielder: Spin, rounds: 0,
            }));
        }
        Self { slots }
    }

    fn get(&self, hash: u64, key: &K) -> Option<V> {
        let index = usize::try_from(hash % u64::from(SLOTS)).ok()?;
        let slot = self.slots.get(index)?.try_lock()?;
        let (stored, proof) = slot.as_ref()?;
        (stored == key).then_some(*proof)
    }

    fn put(&self, hash: u64, key: K, proof: V) {
        let Ok(index) = usize::try_from(hash % u64::from(SLOTS)) else { return };
        if let Some(mut slot) = self.slots.get(index).and_then(|s| s.try_lock()) {
            *slot = Some((key, proof));
        }
    }
}

/// Request-owned, bounded, pool-independent. Share by returning the same
/// reference from each participating World. See World::impl_scope_fingerprint.
pub struct SharedObligationCache<'a> {
    selections: Table<'a, Key, Selection>,
    structural: Table<'a, Key, Witness>,
    analysis: Table<'a, Key, (State, Witness)>,
    drops: Table<'a, (u128, ItemKey, ItemKey), ItemKey>,
}

impl<'a> SharedObligationCache<'a> {
    pub fn new_in(alloc: SharedAlloc<'a>) -> Self {
        Self {
            selections: Table::new_in(alloc),
            structural: Table::new_in(alloc),
            analysis: Table::new_in(alloc),
            drops: Table::new_in(alloc),
        }
    }
}

/// The only admitted param environment is empty. Unversioned keys stay local.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Key {
    scope: Option<u128>,
    trait_: ItemKey,
    args: Ground,
}

impl Key {
    fn hash(&self) -> u64 {
        let mut h = StableHasher::new("typeck empty env");
        if let Some(scope) = self.scope {
            h.u128(scope);
        }
        h.u128(self.trait_.0);
        self.args.hash_into(&mut h);
        h.finish()
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Selection {
    shape: Shape,
    // None proves the absence of *written* candidates in both buckets.
    // The caller still decides Builtin vs NotImpl using its own environment.
    imp: Option<ItemKey>,
}

impl Selection {
    pub(crate) fn result(self) -> Option<(ItemKey, List)> {
        self.imp.map(|imp| (imp, List::EMPTY))
    }
}

/// Lazily populated direct-mapped slots. The same table serves the body
/// and the single-worker stretch, which has no synchronization requirement.
pub(crate) struct ObligationCache<'a> {
    recent: Option<(u64, Key, Selection)>,
    slots: Map<u64, (Key, Selection), FixedState, Alloc<'a>>,
    #[cfg(test)]
    hits: usize,
    #[cfg(test)]
    local_hits: usize,
}

impl<'a> ObligationCache<'a> {
    pub(crate) fn new_in(alloc: Alloc<'a>) -> Self {
        Self {
            recent: None,
            slots: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            #[cfg(test)]
            hits: 0,
            #[cfg(test)]
            local_hits: 0,
        }
    }

    pub(crate) fn clear_for_next_body(&mut self) {
        self.recent = None;
        self.slots.clear();
        #[cfg(test)]
        {
            self.hits = 0;
            self.local_hits = 0;
        }
    }

    fn get(&self, hash: u64, key: &Key) -> Option<Selection> {
        if let Some((last, stored, proof)) = &self.recent {
            if *last == hash && stored == key {
                return Some(*proof);
            }
        }
        let (stored, proof) = self.slots.get(&(hash % u64::from(SLOTS)))?;
        (stored == key).then_some(*proof)
    }

    fn put(&mut self, hash: u64, key: Key, proof: Selection) {
        self.recent = Some((hash, key, proof));
        self.slots.insert(hash % u64::from(SLOTS), (key, proof));
    }
}

pub(crate) struct Probe {
    key: Key,
    hash: u64,
}

impl Probe {
    pub(crate) fn selection<W: World>(
        reads: &Reads<'_, '_, W>, trait_: ItemKey, types: PTys<'_>, args: &[PTy],
    ) -> Option<Self> {
        if reads.holed() {
            return None;
        }
        let key = Key { scope: reads.impl_scope_fingerprint(), trait_, args: Ground::new(types, args)? };
        Some(Self { key, hash: key.hash() })
    }

    pub(crate) fn shared_hit<W: World>(
        &self, cache: &SharedObligationCache<'_>, reads: &mut Reads<'_, '_, W>,
    ) -> Result<Option<Selection>, Stop> {
        if self.key.scope.is_none() {
            return Ok(None);
        }
        let Some(proof) = cache.selections.get(self.hash, &self.key) else { return Ok(None) };
        Ok(self.replay(proof, reads)?.then_some(proof))
    }

    pub(crate) fn matches(&self, header: &ImplHeader<'_>) -> bool {
        // impl_var_kinds walks associated values too. Require a small,
        // independently well-formed walk even on unversioned replay.
        header.trait_ == Some(self.key.trait_) && header.polarity == ImplPolarity::Positive
            && self.key.args.matches_header(header)
            && header.assoc_types.len() <= 8
            && header.assoc_types.iter().all(|&(_, t)| Ground::new(header.types, &[t]).is_some())
    }

    pub(crate) fn lookup<W: World>(
        &self, cx: &mut InferCtxIn<'_, '_>, reads: &mut Reads<'_, '_, W>,
    ) -> Result<Option<Selection>, Stop> {
        let local = cx.obligations.get(self.hash, &self.key);
        let found = local.or_else(|| {
            self.key.scope?;
            cx.facts.stretch_obligations().and_then(|c| c.get(self.hash, &self.key))
                .or_else(|| cx.shared_obligations.or_else(|| reads.obligation_cache())?.selections.get(self.hash, &self.key))
        });
        let Some(proof) = found else { return Ok(None) };
        if !self.replay(proof, reads)? {
            return Ok(None);
        }
        // Promotion never grows the local table on an L2 hit.
        cx.obligations.recent = Some((self.hash, self.key, proof));
        #[cfg(test)]
        {
            cx.obligations.hits += 1;
            cx.obligations.local_hits += usize::from(local.is_some());
        }
        Ok(Some(proof))
    }

    fn replay<W: World>(&self, proof: Selection, reads: &mut Reads<'_, '_, W>) -> Result<bool, Stop> {
        // Exactly the cold queries, including arity validation in impl_header.
        // Even an unversioned world may reuse this proof: no second candidate,
        // substitutions, specialization or recursive where-goals can intervene.
        let tr = self.key.trait_;
        let candidates = reads.impls_of(tr, proof.shape)?;
        let exact = match proof.imp {
            Some(imp) => candidates == [imp],
            None => candidates.is_empty(),
        };
        if !exact || !reads.impls_of(tr, Shape::Param)?.is_empty() || reads.holed() {
            return Ok(false);
        }
        let Some(imp) = proof.imp else { return Ok(true) };
        let Some(h) = reads.impl_header(imp)? else { return Ok(false) };
        if reads.holed() || !self.matches(&h) {
            return Ok(false);
        }
        let wc = reads.predicates(imp)?;
        Ok(wc.clauses.is_empty() && wc.regions.is_none() && !reads.holed())
    }

    pub(crate) fn publish<W: World>(
        self, cx: &mut InferCtxIn<'_, '_>, reads: &Reads<'_, '_, W>, shape: Shape, imp: Option<ItemKey>,
    ) {
        if reads.holed() || !cx.isolated_selection() {
            return;
        }
        let proof = Selection { shape, imp };
        cx.obligations.put(self.hash, self.key, proof);
        if self.key.scope.is_none() {
            return;
        }
        if let Some(stretch) = cx.facts.stretch_obligations() {
            stretch.put(self.hash, self.key, proof);
        }
        if let Some(cache) = cx.shared_obligations.or_else(|| reads.obligation_cache()) {
            cache.selections.put(self.hash, self.key, proof);
        }
    }
}

/// Only structural decomposition is eligible. Any header (even one
/// rejected by the prefilter), nominal field, projection or other query
/// disqualifies the solve. No recursive impl or coinductive ADT can enter.
#[derive(Clone, Copy)]
enum Read {
    Trait(ItemKey),
    Bucket(ItemKey, Shape),
    Lang(crate::LangItem),
}

#[derive(Clone, Copy)]
pub(crate) struct Witness {
    rows: [Read; MAX_READS],
    len: usize,
}

impl Witness {
    pub(crate) fn new() -> Self {
        Self { rows: [Read::Trait(ItemKey(0)); MAX_READS], len: 0 }
    }

    pub(crate) fn push(&mut self, q: Question) -> bool {
        let Some(slot) = self.rows.get_mut(self.len) else { return false };
        *slot = if let Question::TraitDef(k) = q {
            Read::Trait(k)
        } else if let Question::ImplsOf(k, shape) = q {
            Read::Bucket(k, shape)
        } else if let Question::Lang(item) = q {
            Read::Lang(item)
        } else {
            return false;
        };
        self.len += 1;
        true
    }

    fn covers(&self, trait_: ItemKey) -> bool {
        self.rows.iter().take(self.len).any(|r| matches!(r, Read::Trait(k) if *k == trait_))
    }

    fn replay<W: World>(&self, reads: &mut Reads<'_, '_, W>) -> Result<bool, Stop> {
        let Some(rows) = self.rows.get(..self.len) else { return Ok(false) };
        for &row in rows {
            match row {
                Read::Trait(k) => {
                    if reads.trait_def(k)?.is_none() {
                        return Ok(false);
                    }
                }
                Read::Bucket(k, shape) => {
                    if !reads.impls_of(k, shape)?.is_empty() {
                        return Ok(false);
                    }
                }
                Read::Lang(item) => {
                    let _ = reads.lang_item(item)?;
                }
            }
            if reads.holed() {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

impl SharedObligationCache<'_> {
    pub(crate) fn holds<'w, 'a, W: World>(
        &self, reads: &mut Reads<'w, 'a, W>, trait_: ItemKey, types: PTys<'_>, args: &[PTy], alloc: Alloc<'a>,
        solve: impl FnOnce(&mut Reads<'w, 'a, W>) -> Result<bool, crate::ResolveError>,
    ) -> Result<bool, crate::ResolveError> {
        let Some(scope) = reads.impl_scope_fingerprint() else { return solve(reads) };
        // Only the one-shot instance entry point starts with fresh facts.
        // An existing GoalShare can satisfy a root without visiting this recorder.
        if reads.holed() || reads.goal_share().is_some() || args.len() != 1 {
            return solve(reads);
        }
        let Some(args) = Ground::new(types, args) else { return solve(reads) };
        if !args.structural() {
            return solve(reads);
        }
        let key = Key { trait_, scope: Some(scope), args };
        let hash = key.hash();
        if let Some(witness) = self.structural.get(hash, &key) {
            if witness.replay(reads)? {
                return Ok(true);
            }
        }
        // Nested hits replay into the parent. On a nested miss let the
        // parent record the solve directly, including any disqualifying read.
        if reads.structural_reads.is_some() || reads.holed() {
            return solve(reads);
        }
        reads.structural_reads = Some(blaze_own::Box::new_in(Witness::new(), alloc));
        let result = solve(reads);
        if let Some(witness) = reads.structural_reads.take() {
            if matches!(result, Ok(true)) && !reads.holed() && witness.covers(trait_) {
                self.structural.put(hash, key, *witness);
            }
        }
        result
    }

    /// A positive Drop answer depends on one bucket, its sole header and
    /// that header's trait arity. The caller always reads the bucket first.
    pub(crate) fn drop_header<W: World>(
        &self, reads: &mut Reads<'_, '_, W>, scope: u128, tr: ItemKey, adt: ItemKey, imp: ItemKey,
    ) -> Result<Option<ItemKey>, crate::ResolveError> {
        let mut h = StableHasher::new("typeck Drop");
        h.u128(scope);
        h.u128(tr.0);
        h.u128(adt.0);
        let key = (scope, tr, adt);
        let header = crate::drop_impl::checked_header(reads, imp)?;
        if self.drops.get(h.finish(), &key) == Some(imp) && !reads.holed() {
            return Ok(Some(imp));
        }
        if crate::drop_impl::matches_drop(&header, tr, adt)? {
            if !reads.holed() {
                self.drops.put(h.finish(), key, imp);
            }
            return Ok(Some(imp));
        }
        Ok(None)
    }
}

/// The recorder owns this slot, so even an unversioned world can benefit.
/// The local list comparison is guarded by structural equality: a recorder
/// can be passed to more than one inference context.
pub(crate) struct LocalProof<'a> {
    list: crate::TyList,
    key: Key,
    state: State,
    witness: blaze_own::Box<Witness, Alloc<'a>>,
}

pub(crate) struct Structural {
    list: crate::TyList,
    key: Key,
}

impl Structural {
    pub(crate) fn new<W: World>(
        reads: &Reads<'_, '_, W>, trait_: ItemKey, list: crate::TyList, node: crate::PNode,
    ) -> Option<Self> {
        let nodes = [node];
        let args = Ground::new(PTys::flat(&nodes, &[]), &[PTy(0)])?;
        Some(Self { list, key: Key { trait_, scope: reads.impl_scope_fingerprint(), args } })
    }

    pub(crate) fn lookup<W: World>(
        &self, reads: &mut Reads<'_, '_, W>, cold: bool, shared: Option<&SharedObligationCache<'_>>,
    ) -> Result<Option<State>, Stop> {
        let local = reads.structural_hit.as_ref().filter(|p| p.list == self.list && p.key == self.key);
        let hit = if let Some(p) = local {
            Some((p.state, *p.witness))
        } else if cold && self.key.scope.is_some() {
            shared.and_then(|c| c.analysis.get(self.key.hash(), &self.key))
        } else {
            None
        };
        if let Some((state, witness)) = hit {
            if witness.replay(reads)? {
                return Ok(Some(state));
            }
        }
        Ok(None)
    }

    pub(crate) fn finish<W: World>(
        &self, reads: &mut Reads<'_, '_, W>, state: State, completed: bool, shared: Option<&SharedObligationCache<'_>>,
    ) {
        let Some(witness) = reads.structural_reads.take() else { return };
        if !completed || reads.holed() || state != State::Holds
            || !witness.covers(self.key.trait_)
        {
            return;
        }
        if let Some(cache) = shared.filter(|_| self.key.scope.is_some()) {
            cache.analysis.put(self.key.hash(), self.key, (state, *witness));
        }
        reads.structural_hit = Some(LocalProof { list: self.list, key: self.key, state, witness });
    }
}
