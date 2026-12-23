//! The search graph's tables (rustc_type_ir search_graph/mod.rs, global_cache.rs, and
//! rustc_next_trait_solver solve/search_graph.rs, the delegate): canonical inputs interned to
//! ids, the global cache per input, the provisional cache, and the path kinds and cycle heads
//! the stack entries carry. The stack itself is the engine's frames (eval.rs).

use blaze_hash::{FixedState, Map, MapOpts};
use blaze_own::cap::{CompactVec, Vec as CapVec};
use blaze_own::{Alloc, DropWith, replace_linear};

use crate::canon::RespId;
use crate::error::SolveError;

/// The kind of a path from a cycle head to a goal (`PathKind`), ordered so that `extend` is
/// the maximum: any coinductive step makes the path coinductive, any forced-ambiguity step
/// forces ambiguity (`PathKind::extend`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum PathKind {
    Inductive = 0,
    Unknown = 1,
    Coinductive = 2,
    ForcedAmbiguity = 3,
}

impl PathKind {
    /// `PathKind::extend`.
    pub fn extend(self, rest: PathKind) -> PathKind {
        if self >= rest { self } else { rest }
    }

    pub fn bit(self) -> u8 {
        match self {
            Self::Inductive => 1,
            Self::Unknown => 2,
            Self::Coinductive => 4,
            Self::ForcedAmbiguity => 8,
        }
    }

    pub const ALL: [PathKind; 4] = [PathKind::Inductive, PathKind::Unknown, PathKind::Coinductive, PathKind::ForcedAmbiguity];
}

/// How many times a cycle head is rerun before its result is overflow
/// (`FIXPOINT_STEP_LIMIT`).
pub const FIXPOINT_STEP_LIMIT: u32 = 8;

/// The deepest stack the solver keeps: the cycle heads are a bitset over stack indices (rule
/// 18). A recursion limit above it is clamped to it.
pub const MAX_DEPTH: u32 = 512;

/// A set of stack indices: the cycle heads an entry depends on (`CycleHeads`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Heads(pub [u64; crate::index(MAX_DEPTH / 64)]);

impl Heads {
    pub fn is_empty(&self) -> bool {
        self.0.iter().all(|&w| w == 0)
    }

    pub fn insert(&mut self, i: u32) {
        if let Some(word) = self.0.get_mut(crate::index(i / 64)) {
            *word |= 1 << (i % 64);
        }
    }

    pub fn remove(&mut self, i: u32) {
        if let Some(word) = self.0.get_mut(crate::index(i / 64)) {
            *word &= !(1 << (i % 64));
        }
    }

    pub fn union(&mut self, o: &Heads) {
        for (a, b) in self.0.iter_mut().zip(o.0.iter()) {
            *a |= *b;
        }
    }

    /// The highest index in the set.
    pub fn highest(&self) -> Option<u32> {
        for (w, &bits) in (0..MAX_DEPTH / 64).zip(self.0.iter()).rev() {
            if bits != 0 {
                return Some(w * 64 + 63 - bits.leading_zeros());
            }
        }
        None
    }

    /// The set without every index at or above `n` (heads deeper than a stack of `n`).
    pub fn below(&self, n: u32) -> Heads {
        let mut h = *self;
        for (i, word) in (0..MAX_DEPTH / 64).zip(h.0.iter_mut()) {
            let lo = i * 64;
            if lo >= n {
                *word = 0;
            } else if lo + 64 > n {
                *word &= (1u64 << (n - lo)) - 1;
            }
        }
        h
    }
}

/// An answer: a response, or no solution.
pub type Ans = Option<RespId>;

/// A global cache entry (`global_cache.rs` `Success`).
#[derive(Clone, Copy, Debug)]
pub struct Entry {
    pub ans: Ans,
    pub required_depth: u32,
    /// The nested goals (input ids) below this one whose answer may change if they are moved
    /// onto the stack: the entry does not apply while one of them is on the stack
    /// (`candidate_is_applicable`). As the reference's `NestedGoals`, only the goals that met a
    /// cycle (the heads met, and every goal between) or overflow are kept, never a cycle-free
    /// subtree's (eval.rs `finish`, "WHICH NESTED GOALS"). `u32::MAX` length: too many to keep,
    /// the entry applies only with an empty stack.
    pub nested: (u32, u32),
    pub reads: (u32, u32),
    /// Computed with overflow (an [`OverflowEntry`]'s): its parent keeps it as a nested goal.
    pub overflow: bool,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Entry>() == 32);

/// A global cache entry computed with overflow, valid only at the depth it was computed at
/// (`global_cache.rs` `WithOverflow`).
#[derive(Clone, Copy, Debug)]
pub struct OverflowEntry {
    pub input: u32,
    pub depth: u32,
    pub entry: Entry,
}

/// A provisional cache entry (`ProvisionalCacheEntry`): the result of a goal that depends on
/// cycle heads still on the stack, valid while they are and the path from the highest head
/// to the goal is the same kind.
#[derive(Clone, Copy, Debug)]
pub struct Prov {
    pub input: u32,
    pub heads: Heads,
    pub highest: u32,
    pub path: PathKind,
    pub ans: Ans,
    /// Whether its answer met overflow (rustc `ProvisionalCacheEntry::encountered_overflow`):
    /// a hit marks the goal that took it, as a global cache hit does.
    pub overflow: bool,
}

/// The most nested-goal ids a cache entry keeps (rule 18); past it, see `Entry::nested`.
pub const MAX_NESTED: usize = 4096;

/// The canonical inputs, interned, with their caches.
/// `intern` checks both the word end and the row id with `error::row`, so the
/// word pool and all eight columns that grow once per input fit u32 lengths.
pub struct Inputs<'a> {
    words: CompactVec<u32>,
    /// Exclusive word ends. Inputs are appended contiguously, including empty inputs.
    rows: CompactVec<u32>,
    /// Hash of the words to the first row with it; `next` chains rows of equal hash.
    map: Map<u64, u32, FixedState, Alloc<'a>>,
    next: CompactVec<u32>,
    /// Per input: its global cache entry.
    success: CompactVec<Option<Entry>>,
    answer_epoch: CompactVec<u64>,
    epoch: u64,
    overflow: CapVec<OverflowEntry>,
    overflow_index: Map<(u32, u32), u32, FixedState, Alloc<'a>>,
    /// Per input: its stack index, or `u32::MAX`.
    pub(crate) on_stack: CompactVec<u32>,
    nested_pool: CapVec<u32>,
    /// The entries' read lists, as the solver's read ids (`readlog::ReadLog`).
    reads_pool: CapVec<u32>,
    // Appended together with prov_depth/prov_next. Only the solver reads rows
    // directly, and push_at_depth validates the input before linking it.
    pub(crate) prov: CapVec<Prov>,
    /// (available frames, deepest descendant distance) at the original solve.
    prov_depth: CapVec<(u32, u32)>,
    /// Per input: `(head, tail)` indices into `prov` (or `(NONE, NONE)`), chained via `prov_next`
    /// in FIFO order so provisional lookup only inspects entries belonging to `input` and
    /// `push_provisional` appends in strict `O(1)`.
    prov_ends: CompactVec<(u32, u32)>,
    prov_next: CapVec<u32>,
    /// Maximum `p.highest` across all entries currently in `prov` (0 when `prov` is empty),
    /// enabling O(1) skip in `drop_provisional` when no entry depends on `>= head`.
    prov_max_highest: u32,
    /// Per input: next-iteration provisional seed for an inner cycle head belonging to an active
    /// outer SCC fixpoint (`None` when not seeded). Avoids nested 2^N fixpoint reruns when N
    /// mutually recursive goals form one SCC (#2964).
    seed_val: CompactVec<Option<Ans>>,
    /// Per input: lowest enclosing cycle-head stack index owning the seed, or `NONE`.
    seed_scope: CompactVec<u32>,
    /// Active seeded input ids, for O(|SCC|) cleanup when an SCC root finishes or unwinds.
    seeded: CapVec<u32>,
    /// Upper bound on seed owners. Unrelated deeper frames never scan the seed list.
    seed_max: u32,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Inputs<'static>>() == 424);

const NONE: u32 = u32::MAX;

/// FNV-1a over the words (one step each, [`blaze_hash::Fnv1a64::word`]), then [`finish_mix`]:
/// the canonical key's hash (deterministic: rule 25).
pub fn hash_words(w: &[u32]) -> u64 {
    finish_mix(w.iter().fold(blaze_hash::Fnv1a64::new(), |h, &x| h.word(u64::from(x))).get())
}

/// The final mix of an FNV-1a state, so its low bits hold its high ones (`hash_words`, and
/// `share::reads_digest`).
pub(crate) fn finish_mix(mut h: u64) -> u64 {
    h ^= h >> 31;
    h = h.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    h ^ (h >> 29)
}

impl Drop for Inputs<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        let alloc = *self.map.allocator();
        replace_linear(&mut self.words, CompactVec::new()).drop_with(alloc);
        replace_linear(&mut self.success, CompactVec::new()).drop_with(alloc);
        replace_linear(&mut self.overflow, CapVec::new()).drop_with(alloc);
        replace_linear(&mut self.on_stack, CompactVec::new()).drop_with(alloc);
        replace_linear(&mut self.nested_pool, CapVec::new()).drop_with(alloc);
        replace_linear(&mut self.reads_pool, CapVec::new()).drop_with(alloc);
        replace_linear(&mut self.rows, CompactVec::new()).drop_with(alloc);
        replace_linear(&mut self.next, CompactVec::new()).drop_with(alloc);
        replace_linear(&mut self.answer_epoch, CompactVec::new()).drop_with(alloc);
        replace_linear(&mut self.prov, CapVec::new()).drop_with(alloc);
        replace_linear(&mut self.prov_depth, CapVec::new()).drop_with(alloc);
        replace_linear(&mut self.prov_ends, CompactVec::new()).drop_with(alloc);
        replace_linear(&mut self.prov_next, CapVec::new()).drop_with(alloc);
        replace_linear(&mut self.seed_val, CompactVec::new()).drop_with(alloc);
        replace_linear(&mut self.seed_scope, CompactVec::new()).drop_with(alloc);
        replace_linear(&mut self.seeded, CapVec::new()).drop_with(alloc);
    }
}

impl<'a> Inputs<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Inputs<'a> {
        Inputs {
            words: CompactVec::new(),
            rows: CompactVec::new(),
            map: Map::new(MapOpts { hasher: FixedState, alloc: alloc, capacity: None }),
            next: CompactVec::new(),
            success: CompactVec::new(),
            answer_epoch: CompactVec::new(),
            epoch: 1,
            overflow: CapVec::new(),
            overflow_index: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            on_stack: CompactVec::new(),
            nested_pool: CapVec::new(),
            reads_pool: CapVec::new(),
            prov: CapVec::new(),
            prov_depth: CapVec::new(),
            prov_ends: CompactVec::new(),
            prov_next: CapVec::new(),
            prov_max_highest: 0,
            seed_val: CompactVec::new(),
            seed_scope: CompactVec::new(),
            seeded: CapVec::new(),
            seed_max: 0,
        }
    }

    pub fn len(&self) -> usize {
        self.rows.len()
    }

    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    pub fn words_of(&self, id: u32) -> &[u32] {
        let Some(rows) = self.rows.get(..=crate::index(id)) else { return &[] };
        let Some((&end, earlier)) = rows.split_last() else { return &[] };
        let start = earlier.last().copied().unwrap_or(0);
        self.words.get(crate::index(start)..crate::index(end)).unwrap_or(&[])
    }

    /// The id of the input `w`, interning it.
    pub fn intern(&mut self, w: &[u32]) -> Result<u32, SolveError> {
        let h = hash_words(w);
        let mut at = self.map.get(&h).copied().unwrap_or(NONE);
        while at != NONE {
            if self.words_of(at) == w {
                return Ok(at);
            }
            at = *self.next.get(crate::index(at))
                .ok_or(SolveError::Malformed(crate::error::Malformed::Canonical { at }))?;
        }
        let id = crate::error::row(self.rows.len())?;
        let end = crate::error::row(self.words.len().saturating_add(w.len()))?;
        // No column may acquire a new row until all of them can grow.
        self.map.try_reserve(1).map_err(SolveError::Allocation)?;
        with alloc = *self.map.allocator() {
            self.rows.try_reserve(1).map_err(SolveError::Allocation)?;
            self.next.try_reserve(1).map_err(SolveError::Allocation)?;
            self.success.try_reserve(1).map_err(SolveError::Allocation)?;
            self.answer_epoch.try_reserve(1).map_err(SolveError::Allocation)?;
            self.on_stack.try_reserve(1).map_err(SolveError::Allocation)?;
            self.prov_ends.try_reserve(1).map_err(SolveError::Allocation)?;
            self.seed_val.try_reserve(1).map_err(SolveError::Allocation)?;
            self.seed_scope.try_reserve(1).map_err(SolveError::Allocation)?;
            self.words.try_extend_from_slice(w).map_err(SolveError::Allocation)?;
            self.rows.push(end);
            let head = self.map.insert(h, id).unwrap_or(NONE);
            self.next.push(head);
            self.success.push(None);
            self.answer_epoch.push(0);
            self.on_stack.push(NONE);
            self.prov_ends.push((NONE, NONE));
            self.seed_val.push(None);
            self.seed_scope.push(NONE);
        }
        Ok(id)
    }

    /// The global cache's answer for `input` at `depth` available, if applicable
    /// (`GlobalCache::get` with `candidate_is_applicable`).
    pub fn lookup(&self, input: u32, depth: u32, stack_empty: bool) -> Option<Entry> {
        let applicable = |e: &Entry| -> bool {
            if self.reads_of(e).len() != crate::index(e.reads.1) {
                return false;
            }
            if e.nested.1 == u32::MAX {
                return stack_empty;
            }
            self.nested_of(e).is_some_and(|ids| ids.iter().all(|&n| self.on_stack.get(crate::index(n)) == Some(&NONE)))
        };
        // depth counts available frames including this one. required_depth counts
        // edges, so even a leaf (zero edges) needs one available frame.
        if *self.answer_epoch.get(crate::index(input))? == self.epoch {
            if let Some(&Some(e)) = self.success.get(crate::index(input)) {
                if depth > e.required_depth && applicable(&e) {
                    return Some(e);
                }
            }
        }
        let at = *self.overflow_index.get(&(input, depth))?;
        let row = self.overflow.get(crate::index(at))?;
        if (row.input, row.depth) != (input, depth) {
            return None;
        }
        applicable(&row.entry).then_some(row.entry)
    }

    /// Stores a finished goal's answer: `nested` its nested goals and `reads` its read ids,
    /// each a set in first-seen order (`readlog::SegLog`).
    pub fn insert(
        &mut self,
        input: u32,
        depth: u32,
        overflow: bool,
        ans: Ans,
        required_depth: u32,
        nested: &[u32],
        big: bool,
        reads: &[u32],
    ) -> Result<Entry, SolveError> {
        let (Some(epoch), Some(success)) =
            (self.answer_epoch.get_mut(crate::index(input)), self.success.get_mut(crate::index(input)))
        else {
            return Err(SolveError::Malformed(crate::error::Malformed::Canonical { at: input }));
        };
        // Validate the indexed slot before growing either pool.
        enum Target<'r> {
            Success,
            Replace(&'r mut OverflowEntry),
            Append(u32),
        }
        let target = if overflow {
            if let Some(&at) = self.overflow_index.get(&(input, depth)) {
                let slot = self.overflow.get_mut(crate::index(at))
                    .filter(|row| (row.input, row.depth) == (input, depth))
                    .ok_or(SolveError::Malformed(crate::error::Malformed::Canonical { at }))?;
                Target::Replace(slot)
            } else {
                let at = crate::error::row(self.overflow.len())?;
                self.overflow_index.try_reserve(1).map_err(SolveError::Allocation)?;
                with alloc = *self.map.allocator() {
                    self.overflow.try_reserve(1).map_err(SolveError::Allocation)?;
                }
                Target::Append(at)
            }
        } else {
            Target::Success
        };
        // Both ranges are addressed by u32 offsets. Validate their ends before
        // extending either pool, including when replacing an overflow entry.
        let rs = crate::error::row(self.reads_pool.len())?;
        let reads_end = crate::error::row(self.reads_pool.len().saturating_add(reads.len()))?;
        let nested_range = if big || nested.len() > MAX_NESTED {
            (0, u32::MAX)
        } else {
            let s = crate::error::row(self.nested_pool.len())?;
            let end = crate::error::row(self.nested_pool.len().saturating_add(nested.len()))?;
            (s, end - s)
        };
        with alloc = *self.map.allocator() {
            self.reads_pool.try_reserve(reads.len()).map_err(SolveError::Allocation)?;
            if nested_range.1 != u32::MAX {
                self.nested_pool.try_extend_from_slice(nested).map_err(SolveError::Allocation)?;
            }
            self.reads_pool.extend_from_slice(reads);
        }
        let entry = Entry { ans, required_depth, nested: nested_range, reads: (rs, reads_end - rs), overflow };
        match target {
            Target::Success => {
                *success = Some(entry);
                *epoch = self.epoch;
            }
            Target::Replace(slot) => slot.entry = entry,
            Target::Append(at) => {
                with alloc = *self.map.allocator() { self.overflow.push(OverflowEntry { input, depth, entry }); }
                self.overflow_index.insert((input, depth), at);
            }
        }
        Ok(entry)
    }

    pub fn reads_of(&self, e: &Entry) -> &[u32] {
        self.reads_pool.get(crate::index(e.reads.0)..)
            .and_then(|tail| tail.get(..crate::index(e.reads.1))).unwrap_or(&[])
    }

    /// The canonical input identities survive a change of fact snapshot. Their answers and
    /// the pools those answers point into belong to the snapshot that produced them.
    pub(crate) fn discard_answers(&mut self) {
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.answer_epoch.fill(0);
            self.epoch = 1;
        }
        self.overflow.clear();
        self.overflow_index.clear();
        self.nested_pool.clear();
        self.reads_pool.clear();
    }

    pub fn nested_of(&self, e: &Entry) -> Option<&[u32]> {
        if e.nested.1 == u32::MAX {
            return None;
        }
        self.nested_pool.get(crate::index(e.nested.0)..)?.get(..crate::index(e.nested.1))
    }

    /// First provisional entry index for `input`, or `u32::MAX` when none exist.
    #[inline]
    pub fn prov_head(&self, input: u32) -> u32 {
        self.prov_ends.get(crate::index(input)).map_or(NONE, |&(head, _)| head)
    }

    /// Next provisional entry index in the same input's chain, or `u32::MAX`.
    #[inline]
    pub fn prov_next(&self, idx: u32) -> u32 {
        self.prov_next.get(crate::index(idx)).copied().unwrap_or(NONE)
    }

    /// Appends a provisional entry and links it at the tail of `p.input`'s chain in `O(1)`
    /// (preserving exact FIFO lookup order).
    #[blaze::max_complexity(O(1))]
    pub fn push_provisional(&mut self, p: Prov) {
        self.push_at_depth(p, MAX_DEPTH, 0);
    }

    pub(crate) fn provisional_requirement(&self, idx: u32, available: u32) -> Option<u32> {
        let &(depth, required) = self.prov_depth.get(crate::index(idx))?;
        let overflow = self.prov.get(crate::index(idx))?.overflow;
        (available > required && (!overflow || available == depth)).then_some(required)
    }

    pub(crate) fn push_at_depth(&mut self, p: Prov, depth: u32, required: u32) {
        let Some((head, tail)) = self.prov_ends.get_mut(crate::index(p.input)) else { return };
        let Ok(idx) = u32::try_from(self.prov.len()) else { return };
        if p.highest >= MAX_DEPTH || idx == NONE {
            return;
        }
        if *head == NONE {
            *head = idx;
        } else {
            let Some(next) = self.prov_next.get_mut(crate::index(*tail)) else { return };
            *next = idx;
        }
        *tail = idx;
        if self.prov.is_empty() || p.highest > self.prov_max_highest {
            self.prov_max_highest = p.highest;
        }
        with alloc = *self.map.allocator() {
            self.prov.push(p);
            self.prov_depth.push((depth, required));
            self.prov_next.push(NONE);
        }
    }

    /// Clears all provisional entries and unlinks their per-input heads/tails.
    #[blaze::max_complexity(O(N))]
    pub fn clear_provisional(&mut self) {
        for p in self.prov.iter() {
            if let Some(ends) = self.prov_ends.get_mut(crate::index(p.input)) {
                *ends = (NONE, NONE);
            }
        }
        self.prov.clear();
        self.prov_depth.clear();
        self.prov_next.clear();
        self.prov_max_highest = 0;
    }

    /// Rebases provisional entries whose highest cycle head is `head` onto `head`'s remaining
    /// outer cycle heads (`parent_heads`, whose highest is `new_highest < head`), extending each
    /// rebased entry's path by `path_to_head` (`rustc_type_ir` `rebase_provisional_cache_entries`).
    ///
    /// Called only when `head` converged to its fixpoint under `parent_heads`: every entry with
    /// `p.highest == head` observed `head`'s converged answer, and every other head in `p.heads`
    /// was propagated into `parent_heads` when its frame popped, so the rebased highest head is
    /// strictly below `head`. Preserves the per-input FIFO chain without relinking.
    pub fn rebase_provisional(
        &mut self,
        head: u32,
        parent_heads: &Heads,
        new_highest: u32,
        path_to_head: PathKind,
        head_overflow: bool,
    ) {
        // Departed frames may own seeds even when there are no provisional rows.
        if self.seed_max > head {
            self.drop_seeds(head + 1);
        }
        // An inner SCC may pop before the enclosing fixpoint reruns. Its stack
        // index is immediately reusable, so move its seeds with its entries.
        if self.seed_max >= head && !self.seeded.is_empty() {
            let mut max = 0;
            for &input in self.seeded.iter() {
                let Some(scope) = self.seed_scope.get_mut(crate::index(input)) else { return };
                if *scope == head {
                    *scope = new_highest;
                }
                max = max.max(*scope);
            }
            self.seed_max = max;
        }
        if self.prov.is_empty() || self.prov_max_highest < head {
            return;
        }
        if self.prov_max_highest > head {
            // Entries depending on departed frames cannot be reused.
            self.drop_provisional(head + 1);
        }
        let mut max_h = 0u32;
        for p in self.prov.iter_mut() {
            if p.highest == head {
                p.heads.remove(head);
                p.heads.union(parent_heads);
                p.highest = p.heads.highest().unwrap_or(new_highest);
                p.path = path_to_head.extend(p.path);
                p.overflow |= head_overflow;
            }
            if p.highest > max_h {
                max_h = p.highest;
            }
        }
        self.prov_max_highest = max_h;
    }

    /// Drops the provisional entries that depend on the stack entry `head` (used on cycle head
    /// rerun, fixpoint overflow, or when an outermost cycle root finalizes into the global cache).
    pub fn drop_provisional(&mut self, head: u32) {
        if self.prov.is_empty() || self.prov_max_highest < head {
            return;
        }
        // Keep each depth paired with its original row during stable compaction.
        let mut rows = self.prov.iter();
        self.prov_depth.retain_mut(|_| rows.next().is_some_and(|p| p.highest < head));
        let ends = &mut self.prov_ends;
        self.prov.retain_mut(|p| {
            if let Some(pair) = ends.get_mut(crate::index(p.input)) {
                *pair = (NONE, NONE);
            }
            p.highest < head
        });
        self.prov_next.truncate(self.prov.len());
        self.prov_max_highest = 0;
        // Prepend in reverse order to restore each input's FIFO chain.
        let Ok(len) = u32::try_from(self.prov.len()) else { return };
        for ((idx, p), next) in (0..len).zip(self.prov.iter()).zip(self.prov_next.iter_mut()).rev() {
            let Some((first, last)) = ends.get_mut(crate::index(p.input)) else { return };
            *next = *first;
            if *last == NONE {
                *last = idx;
            }
            *first = idx;
            self.prov_max_highest = self.prov_max_highest.max(p.highest);
        }
    }

    /// Current SCC fixpoint seed for `input`, if an active outer SCC iteration recorded one.
    #[inline]
    pub fn seed_of(&self, input: u32) -> Option<Ans> {
        self.seed_val.get(crate::index(input)).copied().flatten()
    }

    pub(crate) fn seed_owner(&self, input: u32) -> Option<u32> {
        self.seed_of(input).and_then(|_| self.seed_scope.get(crate::index(input)).copied())
    }

    /// Records `ans` as the next-iteration provisional seed for inner cycle head `input`, scoped
    /// to enclosing cycle-head stack index `scope`.
    pub fn set_seed(&mut self, input: u32, scope: u32, ans: Ans) {
        let idx = crate::index(input);
        if scope >= MAX_DEPTH {
            return;
        }
        let (Some(value), Some(owner)) = (self.seed_val.get_mut(idx), self.seed_scope.get_mut(idx)) else { return };
        if value.is_none() {
            with alloc = *self.map.allocator() { self.seeded.push(input); }
            *owner = scope;
        } else if scope < *owner {
            *owner = scope;
        }
        *value = Some(ans);
        self.seed_max = self.seed_max.max(*owner);
    }

    /// Drops all SCC fixpoint seeds scoped at or above `head` (called when an SCC root at `head`
    /// finishes).
    pub fn drop_seeds(&mut self, head: u32) {
        if self.seeded.is_empty() || self.seed_max < head {
            return;
        }
        self.seed_max = 0;
        self.seeded.retain_mut(|&mut inp| {
            let idx = crate::index(inp);
            let (Some(scope), Some(value)) = (self.seed_scope.get_mut(idx), self.seed_val.get_mut(idx)) else { return false };
            if *scope >= head {
                *value = None;
                *scope = NONE;
                false
            } else {
                self.seed_max = self.seed_max.max(*scope);
                true
            }
        });
    }

    /// Clears all SCC fixpoint seeds (called on unwind).
    pub fn clear_seeds(&mut self) {
        self.drop_seeds(0);
    }
}

#[cfg(test)]
mod tests {
    use super::{Heads, Inputs, NONE, PathKind, Prov, SolveError};

    #[test]
    fn seed_scope_tracks_outer_head_after_inner_slot_is_reused() -> Result<(), SolveError> {
        let mut inputs = Inputs::new_in(blaze_own::testing::heap().alloc());
        let input = inputs.intern(&[1])?;
        let departed = inputs.intern(&[2])?;
        let mut outer = Heads::default();
        outer.insert(1);
        inputs.set_seed(input, 3, None);
        inputs.set_seed(departed, 4, None);
        inputs.rebase_provisional(3, &outer, 1, PathKind::Unknown, false);
        assert_eq!(inputs.seed_owner(departed), None);
        inputs.drop_seeds(3);
        assert_eq!(inputs.seed_owner(input), Some(1));
        inputs.drop_seeds(1);
        assert_eq!(inputs.seed_owner(input), None);
        Ok(())
    }

    #[test]
    fn cache_budgets_include_the_current_frame() -> Result<(), SolveError> {
        let mut inputs = Inputs::new_in(blaze_own::testing::heap().alloc());
        let leaf = inputs.intern(&[1])?;
        let parent = inputs.intern(&[2])?;
        inputs.insert(leaf, 1, false, None, 0, &[], false, &[])?;
        inputs.insert(parent, 2, false, None, 1, &[], false, &[])?;
        assert!(inputs.lookup(leaf, 0, false).is_none());
        assert!(inputs.lookup(leaf, 1, false).is_some());
        assert!(inputs.lookup(parent, 1, true).is_none());
        assert!(inputs.lookup(parent, 2, true).is_some());

        inputs.insert(parent, 1, true, None, 0, &[], false, &[1])?;
        inputs.insert(parent, 1, true, None, 0, &[], false, &[2])?;
        assert_eq!(inputs.overflow.len(), 1);
        let Some(hit) = inputs.lookup(parent, 1, true) else { panic!("missing overflow entry") };
        assert_eq!(inputs.reads_of(&hit), &[2]);
        assert_eq!(inputs.lookup(parent, 2, true).map(|hit| hit.overflow), Some(false));
        inputs.overflow[0].input = leaf;
        assert!(inputs.lookup(parent, 1, true).is_none());
        assert!(inputs.insert(parent, 1, true, None, 0, &[], false, &[3]).is_err());
        assert_eq!(inputs.overflow[0].input, leaf);
        inputs.overflow[0].input = parent;
        inputs.overflow[0].depth = 2;
        assert!(inputs.lookup(parent, 1, true).is_none());
        assert!(inputs.insert(parent, 1, true, None, 0, &[], false, &[3]).is_err());
        assert_eq!(inputs.overflow[0].depth, 2);
        inputs.discard_answers();
        assert!(inputs.lookup(parent, 1, true).is_none());
        assert!(inputs.lookup(parent, 2, true).is_none());
        Ok(())
    }

    #[test]
    fn provisional_depth_survives_compaction() -> Result<(), SolveError> {
        let mut inputs = Inputs::new_in(blaze_own::testing::heap().alloc());
        let input = inputs.intern(&[1])?;
        let p = Prov {
            input, heads: Heads::default(), highest: 2, path: PathKind::Unknown, ans: None, overflow: false,
        };
        inputs.push_at_depth(p, 5, 0);
        inputs.push_at_depth(Prov { highest: 1, ..p }, 4, 2);
        inputs.push_at_depth(Prov { highest: 1, overflow: true, ..p }, 3, 1);
        inputs.drop_provisional(2);
        let first = inputs.prov_head(input);
        assert_eq!(inputs.provisional_requirement(first, 2), None);
        assert_eq!(inputs.provisional_requirement(first, 3), Some(2));
        let next = inputs.prov_next(first);
        assert_eq!(inputs.provisional_requirement(next, 2), None);
        assert_eq!(inputs.provisional_requirement(next, 3), Some(1));
        assert_eq!(inputs.provisional_requirement(next, 4), None);
        Ok(())
    }

    #[test]
    fn provisional_chain_fifo_drop_and_clear() -> Result<(), SolveError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut inputs = Inputs::new_in(alloc);
        let a = inputs.intern(&[1])?;
        let b = inputs.intern(&[2])?;
        let c = inputs.intern(&[3])?;

        let mk = |input: u32, highest: u32, path: PathKind| Prov {
            input,
            heads: Heads::default(),
            highest,
            path,
            ans: None,
            overflow: false,
        };
        inputs.push_provisional(mk(a, 1, PathKind::Coinductive));
        inputs.push_provisional(mk(b, 3, PathKind::Unknown));
        inputs.push_provisional(mk(a, 2, PathKind::ForcedAmbiguity));
        inputs.push_provisional(mk(a, 3, PathKind::Inductive));

        // At most the four pushed above: a fixed-capacity scratch, no allocation.
        let chain = |inp: &Inputs<'_>, id: u32| -> blaze_own::FixedVec<(u32, PathKind), 4> {
            let mut out = blaze_own::FixedVec::new();
            let mut at = inp.prov_head(id);
            while at != NONE {
                let p = inp.prov[crate::index(at)];
                assert_eq!(p.input, id);
                assert!(out.push((p.highest, p.path)).is_ok(), "more than four provisional entries");
                at = inp.prov_next(at);
            }
            out
        };

        assert_eq!(chain(&inputs, a).as_slice(), [(1, PathKind::Coinductive), (2, PathKind::ForcedAmbiguity), (3, PathKind::Inductive)]);
        assert_eq!(chain(&inputs, b).as_slice(), [(3, PathKind::Unknown)]);
        assert_eq!(chain(&inputs, c).as_slice(), []);

        // No-op drop above max highest.
        inputs.drop_provisional(4);
        assert_eq!(inputs.prov.len(), 4);

        // Drop highest >= 3: b disappears, a keeps (1, 2) in FIFO order.
        inputs.drop_provisional(3);
        assert_eq!(chain(&inputs, a).as_slice(), [(1, PathKind::Coinductive), (2, PathKind::ForcedAmbiguity)]);
        assert_eq!(chain(&inputs, b).as_slice(), []);

        // Clear unlinks everything cleanly.
        inputs.clear_provisional();
        assert!(inputs.prov.is_empty());
        assert_eq!(inputs.prov_head(a), NONE);
        assert_eq!(inputs.prov_head(b), NONE);
        Ok(())
    }

    #[test]
    fn provisional_rebase_updates_heads_and_path() -> Result<(), SolveError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut inputs = Inputs::new_in(alloc);
        let a = inputs.intern(&[10])?;
        let b = inputs.intern(&[20])?;

        let mut heads_ab = Heads::default();
        heads_ab.insert(1);
        heads_ab.insert(3);
        let mut heads_outer = Heads::default();
        heads_outer.insert(1);

        inputs.push_provisional(Prov {
            input: a,
            heads: heads_ab,
            highest: 3,
            path: PathKind::Unknown,
            ans: None,
            overflow: false,
        });
        inputs.push_provisional(Prov {
            input: b,
            heads: heads_outer,
            highest: 1,
            path: PathKind::Coinductive,
            ans: None,
            overflow: false,
        });

        // Rebase head 3 onto outer head 1 via ForcedAmbiguity path with overflow=true.
        inputs.rebase_provisional(3, &heads_outer, 1, PathKind::ForcedAmbiguity, true);
        assert_eq!(inputs.prov.len(), 2);
        let pa = inputs.prov[crate::index(inputs.prov_head(a))];
        assert_eq!(pa.highest, 1);
        assert_eq!(pa.heads, heads_outer);
        assert_eq!(pa.path, PathKind::ForcedAmbiguity);
        assert!(pa.overflow);

        // Entry already at head 1 is untouched.
        let pb = inputs.prov[crate::index(inputs.prov_head(b))];
        assert_eq!(pb.highest, 1);
        assert_eq!(pb.path, PathKind::Coinductive);
        assert!(!pb.overflow);

        // Dropping outer head 1 drops both the original and rebased entries.
        inputs.drop_provisional(1);
        assert!(inputs.prov.is_empty());
        assert_eq!(inputs.prov_head(a), NONE);
        assert_eq!(inputs.prov_head(b), NONE);
        Ok(())
    }
}
