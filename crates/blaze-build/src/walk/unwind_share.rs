//! Suffix-DAG cleanup sharing cache for [`Walk`] (eliminating quadratic unwind blowup).
//!
//! Without sharing, `call_unwinding` emits `drop_from(0)` fresh at every call site ($O(C \times D)$
//! blocks), and `drops_with_ladder` re-emits steps `k + 1 .. D` plus `Frame { below }` for every
//! step `k` ($O(D^2)$ blocks). Large functions explode to tens of thousands of LIR blocks.
//!
//! This module shares cleanup tails as a suffix DAG keyed by canonical step state [`StepKey`]:
//! each active drop step `(HeldKey, next: Option<Block>)` maps to ONE `BlockKind::Cold` entry block
//! (taking `exception: Ty::PTR`, dropping that entry with `kill = false` in cleanup mode, then
//! jumping to `next` or executing `resume(exception)`), and lazily to ONE `BlockKind::Cleanup`
//! landing pad (`param(Ty::PTR)` -> `jump(entry, &[exception])`) when targeted directly by an
//! `invoke`.
//!
//! # Soundness invariants
//!
//! 1. **Landing vs. entry separation (`BlockKind::Cleanup` vs. `BlockKind::Cold`).**
//!    `blaze-emit`'s `pass/unwind.rs` and `opt/isel.rs` emit `restore_sp() + st(X0, param)` at
//!    the head of every `BlockKind::Cleanup` block, and `blaze-lir`'s verifier refuses any plain
//!    `jump` targeting a landing block. Therefore:
//!    - **Entry blocks** are `BlockKind::Cold` (taking one `Ty::PTR` parameter) and are ONLY
//!      entered via `jump(entry, &[exception])` from landing pads or upstream cleanup steps.
//!    - **Landing pads** are `BlockKind::Cleanup` (taking one `Ty::PTR` parameter) and are ONLY
//!      targeted by `invoke` unwind edges.
//!    Both `pass/unwind.rs` and `opt/isel.rs` propagate `is_cleanup_block` transitively across
//!    ordinary successors of `BlockKind::Cleanup`, so calls inside shared `BlockKind::Cold` entry
//!    blocks receive no unwind row (a panic in a destructor during unwinding aborts as required).
//! 2. **Exact key coverage.** [`HeldKey`] captures every static fact that changes the instructions
//!    emitted by `drop_held(h, false)` (local/home/type/drop-flag/init/definitely-uninit/layout/
//!    variant/moved-bits). Statically inactive entries are skipped; entries whose drop depends on
//!    mutable partial-move tables (`Owned::rest.is_some()` or `Held::Moved`) are emitted as fresh
//!    uncached `BlockKind::Cold` steps that still chain onto the shared suffix below them.
//! 3. **Coroutines gated off.** When `self.co.is_some() || self.do_co.is_some()`, sharing is
//!    disabled so `blaze-lir`'s coroutine pass (`coroutine_unwind.rs` / `crossing_values`) never
//!    merges unwind predecessors across suspension points.
//! 4. **Bounded memory.** Cache capacity is capped at [`MAX_SHARED_PADS`] (rule 18). At the cap,
//!    existing entries continue to hit in O(1); new entries emit fresh uncached blocks chaining
//!    onto the shared suffix without growing the table.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::ops::Range;

use blaze_lir::func::{BlockKind, SigId, SlotId};
use blaze_lir::{Block, Flags, Ty, Value};
use blaze_typeck::{PTy, PatId};

use super::unwind_ladder::DropStep;
use super::{Callee, Held, Home, LocalOwn, Owned, PAT_INIT, Walk, malformed};
use crate::BuildError;
use crate::coroutine_state::{REST_BITS, REST_WORDS};

/// Hard upper bound on cached suffix-DAG entries per function body (rule 18).
///
/// With a <= 50% load factor, the slot table uses at most `MAX_SHARED_PADS * 2 * 4` = 64 KiB
/// inside the task frame. Once full, existing entries still hit in O(1) while misses emit valid
/// uncached blocks chaining onto the shared suffix below them.
pub(super) const MAX_SHARED_PADS: usize = 8192;

/// Initial hash-slot capacity allocated on the first insert (zero allocation when unused).
const INITIAL_SLOTS: usize = 16;

/// Sentinel stored in [`CleanupShare::slots`] for an unoccupied hash bucket.
const EMPTY_SLOT: u32 = u32::MAX;

/// Canonical home of a local binding, matching [`Home`] with value equality.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum HomeKey {
    Slot(SlotId),
    At(Value, i32),
    Indirect(Value, i32),
}

/// Static drop state of an active `Held::Pat` entry (`kill = false`).
///
/// Inactive entries (`LocalOwn::None`, `flag == None && !PAT_INIT`, or `flag == Some(_) && is_du`)
/// emit zero instructions and are omitted from the suffix chain altogether.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum PatDropState {
    /// Statically initialized (`flag == None`, `PAT_INIT == true`): drops unconditionally.
    Live,
    /// Guarded by runtime drop flag `SlotId` (`flag == Some(slot)`, `!is_du`): tests and clears.
    Flag(SlotId),
}

/// Canonical, collision-free key capturing the exact drop semantics of one active [`Held`] entry.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum HeldKey {
    /// Active local binding without partial-move field flags (`Owned::rest == None`).
    Pat { pat: PatId, ty: PTy, home: HomeKey, state: PatDropState },
    /// Extended temporary without a runtime drop flag (`Held::Temp { flag: None, .. }`).
    TempLive { at: (Value, i32), layout: u32, ty: PTy },
    /// Branch-conditional extended temporary (`Held::Temp { flag: Some((flag, home)), .. }`).
    /// `drop_temp` ignores `at` and reloads from `home` under `flag`.
    TempFlag { layout: u32, ty: PTy, flag: SlotId, home: SlotId },
    /// Temporary scrutinee rest (`Held::Rest`): variant and moved-field bitset captured in full.
    Rest { at: (Value, i32), layout: u32, ty: PTy, variant: Option<u32>, moved: [u64; REST_WORDS] },
    /// Active owned projected closure environment field (`Held::EnvPlace`, `env_place_pending`).
    /// Its ground type, place, and flag slot are immutable after `settle_env_places` at body entry.
    EnvPlace { index: u32 },
}

/// Suffix-DAG node key: one active drop step stacked above shared suffix entry `next`.
///
/// `next == None` denotes the bottom-most active drop (ending directly in `resume(exception)`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct StepKey {
    pub(super) held: HeldKey,
    pub(super) next: Option<Block>,
}

/// Shared blocks for one suffix-DAG node.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct SharedPad {
    /// `BlockKind::Cold` block taking `exception: Ty::PTR`, running this step's drop and chaining
    /// to `next` (or `resume`). NEVER targeted by an `invoke` unwind edge.
    pub(super) entry: Block,
    /// Lazily allocated `BlockKind::Cleanup` landing pad taking `exception: Ty::PTR` and jumping
    /// directly to `entry`. ONLY targeted by `invoke` unwind edges.
    pub(super) landing: Option<Block>,
}

/// How a ladder landing pad terminates after performing any unshared inline steps above `consumed`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum LadderEnd {
    /// Sharing does not apply (coroutine body, waiting operands under `Frame`, or no bottom
    /// `Frame`/`Held` steps); caller runs all of `self.owed` inline and ends in `resume`.
    Inline,
    /// `self.owed[..consumed]` has zero active drops; caller runs `self.owed[consumed..]` inline
    /// and ends directly in `resume(exception)`.
    Resume,
    /// `self.owed[..consumed]` is materialized as this shared `BlockKind::Cold` cleanup entry
    /// block (taking `exception: Ty::PTR`, ending in `resume`); caller runs `self.owed[consumed..]`
    /// inline and ends in `jump(entry, &[exception])`.
    Jump(Block),
}

/// Plan for the shared suffix of [`Walk::owed`] in a drop unwind ladder.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct LadderTail {
    /// Count of bottom entries `self.owed[..consumed]` handled by `end`.
    pub(super) consumed: usize,
    /// How the ladder landing pad ends once `self.owed[consumed..]` has been emitted inline.
    pub(super) end: LadderEnd,
}

/// Result of a [`CleanupShare`] lookup hit: the entry's dense table index and its [`SharedPad`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct CacheHit {
    pub(super) index: usize,
    pub(super) pad: SharedPad,
}

/// Shareable bottom slice of [`Walk::owed`] discovered by [`Walk::scan_owed_suffix`].
#[derive(Clone, PartialEq, Eq, Debug)]
struct OwedSuffix {
    frame_below: usize,
    drop_waiting: bool,
    held: Range<usize>,
    consumed: usize,
}

#[derive(Clone, Copy)]
struct CacheEntry {
    hash: u64,
    key: StepKey,
    pad: SharedPad,
}

/// Deferred block created before the caller's terminator is written and materialized immediately
/// afterward by [`Walk::flush_shared_cleanups`].
#[derive(Clone, Copy)]
enum PendingBlock {
    /// `BlockKind::Cold` or `BlockKind::Cleanup`: `param(Ty::PTR)` -> `resume(exception)`.
    Resume { block: Block },
    /// `BlockKind::Cleanup`: `param(Ty::PTR)` -> `jump(target, &[exception])`.
    Landing { block: Block, target: Block },
    /// `BlockKind::Cold`: `param(Ty::PTR)` -> `drop_held(held, false)` -> `jump(next)` / `resume`.
    Step { block: Block, held: Held, next: Option<Block> },
    /// `BlockKind::Cold`: `param(Ty::PTR)` -> `drop_waiting()` -> `jump(next)` / `resume`.
    /// Lets `DropStep::Frame { below }` with waiting owned operands emit `drop_waiting()` once
    /// and still jump into the $O(D)$ shared cleanup suffix for `scope_pats[0..below]`.
    Waiting { block: Block, next: Option<Block> },
}

/// Classification of one `Held` entry for suffix-DAG lookup.
#[derive(Clone, Copy)]
enum HeldClass {
    /// Emits zero instructions in cleanup mode; omitted from the suffix chain.
    Inactive,
    /// Exact drop behavior captured by [`HeldKey`]; eligible for O(1) cache sharing.
    Shareable(HeldKey),
    /// Depends on growing partial-move tables (`Owned::rest` or `Held::Moved`); emitted as a
    /// fresh uncached `BlockKind::Cold` block that still chains onto the shared suffix below it.
    Unshareable,
}

/// Result of reserving a suffix chain of active drop steps (without opening any blocks yet).
#[derive(Clone, Copy)]
struct ReservedChain {
    /// Top-most `BlockKind::Cold` entry block of the active chain (`None` if zero active drops).
    entry: Option<Block>,
    /// Index in `CleanupShare::entries` if the top-most node is cached (for lazy landing reuse).
    cache_idx: Option<usize>,
}

/// Deterministic, bounded, allocator-explicit suffix-DAG cache for cleanup block sharing.
pub(super) struct CleanupShare<'x> {
    alloc: blaze_own::Alloc<'x>,
    /// Open-addressed hash table mapping `StepKey` -> index in `entries` (or `EMPTY_SLOT`).
    slots: crate::guarded::Guarded<'x, blaze_own::cap::Vec<u32>>,
    /// Stored cache entries, bounded by [`MAX_SHARED_PADS`].
    entries: crate::guarded::Guarded<'x, blaze_own::cap::Vec<CacheEntry>>,
    /// Shared `BlockKind::Cold` empty-suffix entry block (`param(Ty::PTR)` -> `resume`).
    resume_entry: Option<Block>,
    /// Shared `BlockKind::Cleanup` empty-suffix landing pad (`param(Ty::PTR)` -> `resume`).
    resume_landing: Option<Block>,
    /// Newly reserved blocks awaiting materialization once the current block is terminated.
    pending: crate::guarded::Guarded<'x, blaze_own::cap::Vec<PendingBlock>>,
    hits: u32,
    misses: u32,
    capped: u32,
}

impl<'x> CleanupShare<'x> {
    /// Creates an empty cleanup-sharing cache in `alloc` (zero upfront table allocation).
    pub(super) fn new_in(alloc: blaze_own::Alloc<'x>) -> Self {
        CleanupShare {
            alloc,
            slots: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            entries: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            resume_entry: None,
            resume_landing: None,
            pending: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            hits: 0,
            misses: 0,
            capped: 0,
        }
    }

    /// Number of cached suffix-DAG step nodes currently stored (at most [`MAX_SHARED_PADS`]).
    #[inline]
    pub(super) fn len(&self) -> usize {
        self.entries.0.len()
    }

    #[inline]
    pub(super) fn is_empty(&self) -> bool {
        self.entries.0.is_empty()
    }

    /// Whether the cache has reached [`MAX_SHARED_PADS`].
    #[inline]
    pub(super) fn is_full(&self) -> bool {
        self.entries.0.len() >= MAX_SHARED_PADS
    }

    #[inline]
    pub(super) fn hits(&self) -> u32 {
        self.hits
    }

    #[inline]
    pub(super) fn misses(&self) -> u32 {
        self.misses
    }

    /// Count of inserts skipped because [`MAX_SHARED_PADS`] was already reached.
    #[inline]
    pub(super) fn capped(&self) -> u32 {
        self.capped
    }

    /// Whether newly reserved blocks are still awaiting [`Walk::flush_shared_cleanups`].
    #[inline]
    pub(super) fn has_pending(&self) -> bool {
        !self.pending.0.is_empty()
    }

    /// Looks up `key` without updating hit/miss telemetry.
    pub(super) fn lookup_readonly(&self, key: StepKey) -> Option<CacheHit> {
        let len = self.slots.0.len();
        if len == 0 {
            return None;
        }
        let hash = step_key_hash(key);
        let mask = len - 1;
        let mut pos = (hash as usize) & mask;
        for _ in 0..len {
            let slot = self.slots.0[pos];
            if slot == EMPTY_SLOT {
                return None;
            }
            let index = slot as usize;
            let entry = &self.entries.0[index];
            if entry.hash == hash && entry.key == key {
                return Some(CacheHit { index, pad: entry.pad });
            }
            pos = (pos + 1) & mask;
        }
        None
    }

    /// Looks up `key` in O(1), updating hit/miss counters.
    pub(super) fn lookup(&mut self, key: StepKey) -> Option<CacheHit> {
        match self.lookup_readonly(key) {
            Some(found) => {
                self.hits = self.hits.saturating_add(1);
                Some(found)
            }
            None => {
                self.misses = self.misses.saturating_add(1);
                None
            }
        }
    }

    /// Returns the stored [`SharedPad`] at cache index `idx`.
    #[inline]
    pub(super) fn get(&self, idx: usize) -> Option<SharedPad> {
        self.entries.0.get(idx).map(|e| e.pad)
    }

    /// Attaches a lazily created `BlockKind::Cleanup` landing pad to cached node `idx`.
    #[inline]
    pub(super) fn set_landing(&mut self, idx: usize, landing: Block) -> bool {
        if let Some(entry) = self.entries.0.get_mut(idx) {
            entry.pad.landing = Some(landing);
            true
        } else {
            false
        }
    }

    /// Inserts `(key, pad)` into the bounded table.
    ///
    /// If `key` is already present, updates its pad in place and returns its existing index.
    /// If the cache is already at [`MAX_SHARED_PADS`], increments `capped` and returns `None`.
    pub(super) fn insert(&mut self, key: StepKey, pad: SharedPad) -> Option<usize> {
        if let Some(hit) = self.lookup_readonly(key) {
            self.entries.0[hit.index].pad = pad;
            return Some(hit.index);
        }
        if self.entries.0.len() >= MAX_SHARED_PADS {
            self.capped = self.capped.saturating_add(1);
            return None;
        }
        if self.slots.0.is_empty() {
            self.grow_slots(INITIAL_SLOTS);
        } else if (self.entries.0.len() + 1) * 2 > self.slots.0.len() {
            self.grow_slots(self.slots.0.len() * 2);
        }
        let hash = step_key_hash(key);
        let idx = self.entries.0.len();
        with alloc = self.alloc {
            self.entries.0.push(CacheEntry { hash, key, pad });
        }
        self.place_slot(hash, idx as u32);
        Some(idx)
    }

    fn grow_slots(&mut self, new_len: usize) {
        self.slots = with alloc = self.alloc {
            crate::guarded::guard(blaze_own::cap::Vec::from_elem(EMPTY_SLOT, new_len), self.alloc)
        };
        for i in 0..self.entries.0.len() {
            let hash = self.entries.0[i].hash;
            self.place_slot(hash, i as u32);
        }
    }

    fn place_slot(&mut self, hash: u64, entry_idx: u32) {
        let len = self.slots.0.len();
        debug_assert!(len.is_power_of_two());
        let mask = len - 1;
        let mut pos = (hash as usize) & mask;
        for _ in 0..len {
            if self.slots.0[pos] == EMPTY_SLOT {
                self.slots.0[pos] = entry_idx;
                return;
            }
            pos = (pos + 1) & mask;
        }
        debug_assert!(false, "CleanupShare slot table overflowed at <= 50% load");
    }
}

/// Fixed-seed deterministic 64-bit hash over every distinguishing field of [`StepKey`].
fn step_key_hash(key: StepKey) -> u64 {
    let mut h = DetHasher::new();
    match key.held {
        HeldKey::Pat { pat, ty, home, state } => {
            h.write_u32(1);
            h.write_u32(pat.0);
            h.write_u32(ty.0);
            match home {
                HomeKey::Slot(slot) => {
                    h.write_u32(1);
                    h.write_u32(slot.0);
                }
                HomeKey::At(val, off) => {
                    h.write_u32(2);
                    h.write_u32(val.0);
                    h.write_u32(off as u32);
                }
                HomeKey::Indirect(env, off) => {
                    h.write_u32(3);
                    h.write_u32(env.0);
                    h.write_u32(off as u32);
                }
            }
            match state {
                PatDropState::Live => h.write_u32(1),
                PatDropState::Flag(slot) => {
                    h.write_u32(2);
                    h.write_u32(slot.0);
                }
            }
        }
        HeldKey::TempLive { at, layout, ty } => {
            h.write_u32(2);
            h.write_u32(at.0.0);
            h.write_u32(at.1 as u32);
            h.write_u32(layout);
            h.write_u32(ty.0);
        }
        HeldKey::TempFlag { layout, ty, flag, home } => {
            h.write_u32(3);
            h.write_u32(layout);
            h.write_u32(ty.0);
            h.write_u32(flag.0);
            h.write_u32(home.0);
        }
        HeldKey::Rest { at, layout, ty, variant, moved } => {
            h.write_u32(4);
            h.write_u32(at.0.0);
            h.write_u32(at.1 as u32);
            h.write_u32(layout);
            h.write_u32(ty.0);
            match variant {
                None => h.write_u32(0),
                Some(v) => {
                    h.write_u32(1);
                    h.write_u32(v);
                }
            }
            for w in moved {
                h.write_u64(w);
            }
        }
        HeldKey::EnvPlace { index } => {
            h.write_u32(5);
            h.write_u32(index);
        }
    }
    match key.next {
        None => h.write_u32(0),
        Some(block) => {
            h.write_u32(1);
            h.write_u32(block.0);
        }
    }
    h.finish()
}

/// Deterministic FNV-1a + SplitMix64 word hasher (zero ambient state, no external crate deps).
struct DetHasher(u64);

impl DetHasher {
    const OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
    const PRIME: u64 = 0x0000_0100_0000_01b3;

    #[inline]
    fn new() -> Self {
        DetHasher(Self::OFFSET_BASIS)
    }

    #[inline]
    fn write_u32(&mut self, v: u32) {
        self.0 ^= u64::from(v);
        self.0 = self.0.wrapping_mul(Self::PRIME);
    }

    #[inline]
    fn write_u64(&mut self, v: u64) {
        self.0 ^= v;
        self.0 = self.0.wrapping_mul(Self::PRIME);
    }

    #[inline]
    fn finish(self) -> u64 {
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

/// Extracts the exact bitmask of a [`super::moves::FieldBits`] into hashable `u64` words.
fn field_bits_words(bits: super::moves::FieldBits) -> [u64; REST_WORDS] {
    let mut words = [0u64; REST_WORDS];
    if bits.is_empty() {
        return words;
    }
    for bit in 0..REST_BITS {
        if bits.contains(bit) {
            let w = (bit / 64) as usize;
            if let Some(word) = words.get_mut(w) {
                *word |= 1u64 << (bit % 64);
            }
        }
    }
    words
}

impl<A: Allocator + Copy> Walk<'_, '_, '_, '_, A> {
    /// Whether cleanup suffix sharing is permitted in the body currently being built.
    ///
    /// Disabled inside coroutine and `.do` machine bodies so `coroutine_unwind.rs` never merges
    /// unwind edges across suspension boundaries.
    #[inline]
    pub(super) fn can_share_cleanup(&self) -> bool {
        self.co.is_none() && self.do_co.is_none()
    }

    /// Allocates a `BlockKind::Cold` cleanup entry block, noted as not yet reached.
    fn create_cold_block(&mut self) -> Block {
        let block = self.b.create_block(BlockKind::Cold);
        with alloc = self.cap_alloc {
            self.reached.0.push(false);
        }
        block
    }

    /// Classifies one `Held` entry into inactive (skip), shareable (exact [`HeldKey`]), or
    /// unshareable (emit fresh step block chaining onto the shared suffix below it).
    fn classify_held(&self, h: Held) -> Result<HeldClass, BuildError> {
        match h {
            Held::Pat(p) => {
                let Some(Owned { ty, flag, rest }) = self.pat_state.owned().get(p.ix()).copied().and_then(LocalOwn::as_drop) else {
                    return Ok(HeldClass::Inactive);
                };
                let state = match flag {
                    None => {
                        if !self.pat_flag(p.ix(), PAT_INIT).unwrap_or(false) {
                            return Ok(HeldClass::Inactive);
                        }
                        PatDropState::Live
                    }
                    Some(slot) => {
                        if self.is_du(p.ix()) {
                            return Ok(HeldClass::Inactive);
                        }
                        PatDropState::Flag(slot)
                    }
                };
                if rest.is_some() {
                    // Partial-move `moves.parts` grows monotonically as later moves are walked;
                    // keep uncached so no two partial-move snapshots can collide.
                    return Ok(HeldClass::Unshareable);
                }
                let (home, _) = self
                    .pat_state
                    .slots()
                    .get(p.ix())
                    .copied()
                    .flatten()
                    .ok_or(malformed("an owned binding without a home"))?;
                let home = match home {
                    Home::Slot(s) => HomeKey::Slot(s),
                    Home::At(v, off) => HomeKey::At(v, off),
                    Home::Indirect(env, off) => HomeKey::Indirect(env, off),
                };
                Ok(HeldClass::Shareable(HeldKey::Pat { pat: p, ty, home, state }))
            }
            Held::Temp { at, l, flag } => {
                let ty = self
                    .layouts.0
                    .get(l as usize)
                    .ok_or(malformed("a temporary drop's layout past `layouts`"))?
                    .ty;
                Ok(HeldClass::Shareable(match flag {
                    Some((flag, home)) => HeldKey::TempFlag { layout: l, ty, flag, home },
                    None => HeldKey::TempLive { at, layout: l, ty },
                }))
            }
            Held::Rest { at, l, variant, moved } => {
                let ty = self
                    .layouts.0
                    .get(l as usize)
                    .ok_or(malformed("a rest drop's layout past `layouts`"))?
                    .ty;
                Ok(HeldClass::Shareable(HeldKey::Rest {
                    at,
                    layout: l,
                    ty,
                    variant,
                    moved: field_bits_words(moved),
                }))
            }
            Held::Moved { .. } => Ok(HeldClass::Unshareable),
            Held::EnvPlace(index) => {
                if !self.env_place_pending(index) {
                    return Ok(HeldClass::Inactive);
                }
                Ok(HeldClass::Shareable(HeldKey::EnvPlace { index }))
            }
        }
    }

    /// Reserves (or hits cache for) the shared `BlockKind::Cold` empty-suffix resume block.
    fn reserve_resume_entry(&mut self) -> Block {
        if self.can_share_cleanup()
            && let Some(block) = self.cleanup_share.resume_entry
        {
            return block;
        }
        let block = self.create_cold_block();
        with alloc = self.cap_alloc {
            self.cleanup_share.pending.0.push(PendingBlock::Resume { block });
        }
        if self.can_share_cleanup() {
            self.cleanup_share.resume_entry = Some(block);
        }
        block
    }

    /// Reserves (or hits cache for) the shared `BlockKind::Cleanup` empty-suffix landing pad.
    fn reserve_resume_landing(&mut self) -> Block {
        if self.can_share_cleanup()
            && let Some(block) = self.cleanup_share.resume_landing
        {
            return block;
        }
        let block = self.landing_block(BlockKind::Cleanup);
        with alloc = self.cap_alloc {
            self.cleanup_share.pending.0.push(PendingBlock::Resume { block });
        }
        if self.can_share_cleanup() {
            self.cleanup_share.resume_landing = Some(block);
        }
        block
    }

    /// Extends `chain` by one [`Held`] entry without calling `self.begin`.
    fn reserve_step(&mut self, chain: ReservedChain, h: Held, allow_cache: bool) -> Result<ReservedChain, BuildError> {
        let share = allow_cache && self.can_share_cleanup();
        match self.classify_held(h)? {
            HeldClass::Inactive => Ok(chain),
            HeldClass::Shareable(held_key) if share => {
                let step_key = StepKey { held: held_key, next: chain.entry };
                if let Some(hit) = self.cleanup_share.lookup(step_key) {
                    return Ok(ReservedChain { entry: Some(hit.pad.entry), cache_idx: Some(hit.index) });
                }
                let entry = self.create_cold_block();
                with alloc = self.cap_alloc {
                    self.cleanup_share.pending.0.push(PendingBlock::Step {
                        block: entry,
                        held: h,
                        next: chain.entry,
                    });
                }
                let cache_idx = self.cleanup_share.insert(step_key, SharedPad { entry, landing: None });
                Ok(ReservedChain { entry: Some(entry), cache_idx })
            }
            HeldClass::Shareable(_) | HeldClass::Unshareable => {
                let entry = self.create_cold_block();
                with alloc = self.cap_alloc {
                    self.cleanup_share.pending.0.push(PendingBlock::Step {
                        block: entry,
                        held: h,
                        next: chain.entry,
                    });
                }
                Ok(ReservedChain { entry: Some(entry), cache_idx: None })
            }
        }
    }

    /// Reserves the suffix chain for `self.scope_pats[0..below]`, an optional `drop_waiting()`
    /// bridge block when waiting owned operands exist on `self.vals`, and any `DropStep::Held`
    /// entries in `self.owed[owed_held]`, in bottom-to-top (outermost-to-innermost) order.
    fn reserve_chain(&mut self, below: usize, drop_waiting: bool, owed_held: Range<usize>) -> Result<ReservedChain, BuildError> {
        if below > self.scope_pats.0.len() {
            return Err(malformed("a shared cleanup chain past the open drop scopes"));
        }
        let mut chain = ReservedChain { entry: None, cache_idx: None };
        for i in 0..below {
            let h = self.scope_pats.0[i];
            chain = self.reserve_step(chain, h, true)?;
        }
        if drop_waiting {
            let waiting = self.create_cold_block();
            with alloc = self.cap_alloc {
                self.cleanup_share.pending.0.push(PendingBlock::Waiting {
                    block: waiting,
                    next: chain.entry,
                });
            }
            chain = ReservedChain { entry: Some(waiting), cache_idx: None };
        }
        let allow_held_cache = !drop_waiting;
        for i in owed_held {
            let DropStep::Held(h) = self.owed.0[i] else {
                return Err(malformed("a non-Held step passed to reserve_chain (a build bug)"));
            };
            chain = self.reserve_step(chain, h, allow_held_cache)?;
        }
        Ok(chain)
    }

    /// Reserves (or reuses) the `BlockKind::Cleanup` landing pad for `chain` without calling
    /// `self.begin`.
    fn reserve_landing_for(&mut self, chain: ReservedChain) -> Block {
        let Some(entry) = chain.entry else {
            return self.reserve_resume_landing();
        };
        if self.can_share_cleanup()
            && let Some(idx) = chain.cache_idx
        {
            if let Some(SharedPad { landing: Some(landing), .. }) = self.cleanup_share.get(idx) {
                return landing;
            }
            let landing = self.landing_block(BlockKind::Cleanup);
            self.cleanup_share.set_landing(idx, landing);
            with alloc = self.cap_alloc {
                self.cleanup_share.pending.0.push(PendingBlock::Landing { block: landing, target: entry });
            }
            return landing;
        }
        let landing = self.landing_block(BlockKind::Cleanup);
        with alloc = self.cap_alloc {
            self.cleanup_share.pending.0.push(PendingBlock::Landing { block: landing, target: entry });
        }
        landing
    }

    /// Reserves (or reuses) the `BlockKind::Cold` cleanup entry block for open scope entries
    /// `0..below` without beginning any block. Caller must terminate the current block and call
    /// [`Self::flush_shared_cleanups`].
    pub(super) fn reserve_frame_entry(&mut self, below: usize) -> Result<Block, BuildError> {
        let chain = self.reserve_chain(below, false, 0..0)?;
        Ok(match chain.entry {
            Some(entry) => entry,
            None => self.reserve_resume_entry(),
        })
    }

    /// Reserves (or reuses) the `BlockKind::Cleanup` landing pad for open scope entries `0..below`
    /// without beginning any block. Caller must emit the `invoke` terminator and then call
    /// [`Self::flush_shared_cleanups`].
    pub(super) fn reserve_frame_landing(&mut self, below: usize) -> Result<Block, BuildError> {
        let chain = self.reserve_chain(below, false, 0..0)?;
        Ok(self.reserve_landing_for(chain))
    }

    /// Materializes every block reserved since the last flush.
    ///
    /// Requires the builder's current block to have its terminator (or no block begun yet).
    /// Restores `self.cleanup` and `self.live` and clears the pending queue even on error.
    pub(super) fn flush_shared_cleanups(&mut self) -> Result<(), BuildError> {
        if self.cleanup_share.pending.0.is_empty() {
            return Ok(());
        }
        if self.b.current().is_some() && !self.b.is_ended() {
            self.cleanup_share.pending.0.clear();
            return Err(malformed(
                "flush_shared_cleanups called while the current block has no terminator (a build bug)",
            ));
        }
        let saved_cleanup = self.cleanup;
        let saved_live = self.live;
        self.cleanup = true;
        let total = self.cleanup_share.pending.0.len();
        let mut result = Ok(());
        for i in 0..total {
            let item = self.cleanup_share.pending.0[i];
            let block = match item {
                PendingBlock::Resume { block }
                | PendingBlock::Landing { block, .. }
                | PendingBlock::Step { block, .. }
                | PendingBlock::Waiting { block, .. } => block,
            };
            if let Some(slot) = self.reached.0.get_mut(block.index()) {
                *slot = true;
            }
            self.begin(block);
            let exception = self.b.param(Ty::PTR);
            match item {
                PendingBlock::Resume { .. } => {
                    self.b.resume(exception);
                }
                PendingBlock::Landing { target, .. } => {
                    self.jump(target, &[exception]);
                }
                PendingBlock::Step { held, next, .. } => {
                    if let Err(err) = self.drop_held(held, false) {
                        result = Err(err);
                        break;
                    }
                    match next {
                        Some(next_block) => self.jump(next_block, &[exception]),
                        None => self.b.resume(exception),
                    }
                }
                PendingBlock::Waiting { next, .. } => {
                    if let Err(err) = self.drop_waiting() {
                        result = Err(err);
                        break;
                    }
                    match next {
                        Some(next_block) => self.jump(next_block, &[exception]),
                        None => self.b.resume(exception),
                    }
                }
            }
        }
        self.cleanup_share.pending.0.clear();
        self.cleanup = saved_cleanup;
        self.live = saved_live;
        result
    }

    /// Builds or reuses the $O(1)$-per-new-entry suffix chain for open scope entries `0..below`,
    /// returning a materialized `BlockKind::Cold` cleanup entry block taking `exception: Ty::PTR`
    /// and ending in `resume(exception)`.
    ///
    /// Requires the builder's current block to already have its terminator (or no block begun);
    /// inside an open cleanup block, call [`Self::jump_shared_frame`] instead.
    pub(super) fn shared_frame_entry(&mut self, below: usize) -> Result<Block, BuildError> {
        if self.b.current().is_some() && !self.b.is_ended() {
            return Err(malformed(
                "shared_frame_entry called while the current block has no terminator; use jump_shared_frame or reserve_frame_entry + flush_shared_cleanups",
            ));
        }
        let entry = self.reserve_frame_entry(below)?;
        self.flush_shared_cleanups()?;
        Ok(entry)
    }

    /// Builds or reuses the single `BlockKind::Cleanup` landing pad for open scope entries
    /// `0..below` (jumping to `shared_frame_entry(below)`, or `resume` for an empty suffix).
    ///
    /// Requires the builder's current block to already have its terminator (or no block begun);
    /// before an `invoke`, call [`Self::invoke_shared_cleanup`] or [`Self::reserve_frame_landing`]
    /// followed by [`Self::flush_shared_cleanups`].
    pub(super) fn shared_frame_landing(&mut self, below: usize) -> Result<Block, BuildError> {
        if self.b.current().is_some() && !self.b.is_ended() {
            return Err(malformed(
                "shared_frame_landing called while the current block has no terminator; use invoke_shared_cleanup or reserve_frame_landing + flush_shared_cleanups",
            ));
        }
        let landing = self.reserve_frame_landing(below)?;
        self.flush_shared_cleanups()?;
        Ok(landing)
    }

    /// Terminates the current cleanup block by jumping to the shared suffix chain for open scope
    /// entries `0..below` with `exception`, then immediately materializes any newly reserved
    /// suffix blocks.
    pub(super) fn jump_shared_frame(&mut self, below: usize, exception: Value) -> Result<(), BuildError> {
        let entry = self.reserve_frame_entry(below)?;
        self.jump(entry, &[exception]);
        self.flush_shared_cleanups()
    }

    /// Emits an `invoke` / `invoke_indirect` landing on the shared `BlockKind::Cleanup` landing
    /// pad for open scope entries `0..below`, materializes any newly reserved suffix blocks, and
    /// switches the builder to the fresh normal continuation block.
    pub(super) fn invoke_shared_cleanup(
        &mut self,
        callee: Callee,
        sig: SigId,
        values: &[Value],
        below: usize,
    ) -> Result<Value, BuildError> {
        let pad = self.reserve_frame_landing(below)?;
        let normal = self.create();
        self.reach(normal);
        self.reach(pad);
        let r = match callee {
            Callee::Direct(reference) => self.b.invoke(Flags::NONE, reference, sig, values, normal, pad),
            Callee::Pointer(p) => self.b.invoke_indirect(Flags::NONE, p, sig, values, normal, pad),
        };
        self.flush_shared_cleanups()?;
        self.begin(normal);
        Ok(r)
    }

    /// Scans the bottom of [`Self::owed`] for a contiguous shareable suffix: an optional leading
    /// `DropStep::Frame { below }` (emitting a `drop_waiting()` bridge block into the shared
    /// `0..below` suffix whenever waiting owned operands exist on `self.vals`, avoiding $O(D^2)$
    /// inline drops) followed by zero or more `DropStep::Held` steps.
    fn scan_owed_suffix(&self) -> Result<Option<OwedSuffix>, BuildError> {
        if !self.can_share_cleanup() || self.owed.0.is_empty() {
            return Ok(None);
        }
        let (frame_below, drop_waiting, held_start) = match self.owed.0[0] {
            DropStep::Frame { below } => {
                if below > self.scope_pats.0.len() {
                    return Err(malformed("a frame's owed drops past the open drop scopes"));
                }
                (below, self.waiting_owned()?, 1usize)
            }
            DropStep::Held(_) => (0usize, false, 0usize),
            _ => return Ok(None),
        };
        let mut consumed = held_start;
        while consumed < self.owed.0.len() && matches!(self.owed.0[consumed], DropStep::Held(_)) {
            consumed += 1;
        }
        Ok(Some(OwedSuffix { frame_below, drop_waiting, held: held_start..consumed, consumed }))
    }

    /// Reserves the shared suffix for [`Self::owed`] without calling `self.begin`.
    ///
    /// Used when planning a ladder landing pad while the current block is still open; call
    /// [`Self::flush_shared_cleanups`] after terminating the current block.
    pub(super) fn reserve_ladder_tail(&mut self) -> Result<LadderTail, BuildError> {
        let Some(suffix) = self.scan_owed_suffix()? else {
            return Ok(LadderTail { consumed: 0, end: LadderEnd::Inline });
        };
        let chain = self.reserve_chain(suffix.frame_below, suffix.drop_waiting, suffix.held)?;
        let end = match chain.entry {
            Some(entry) => LadderEnd::Jump(entry),
            None => LadderEnd::Resume,
        };
        Ok(LadderTail { consumed: suffix.consumed, end })
    }

    /// Plans and materializes the shared cleanup tail for [`Self::owed`], letting
    /// `drops_with_ladder` / `fill_ladder_pad` chain step `k`'s landing pad to step `k + 1`'s
    /// shared `BlockKind::Cold` entry block instead of re-emitting all remaining steps ($O(D)$
    /// instead of $O(D^2)$).
    ///
    /// Requires the builder's current block to already have its terminator (e.g. right before
    /// `self.begin(pad)` in `fill_ladder_pad`).
    pub(super) fn shared_ladder_tail(&mut self) -> Result<LadderTail, BuildError> {
        if self.b.current().is_some() && !self.b.is_ended() {
            return Err(malformed(
                "shared_ladder_tail called while the current block has no terminator; call before begin(pad) or use reserve_ladder_tail",
            ));
        }
        let tail = self.reserve_ladder_tail()?;
        self.flush_shared_cleanups()?;
        Ok(tail)
    }

    /// When every step in [`Self::owed`] is covered by the shared suffix DAG (the common case for
    /// `drop_scope`), reserves and returns the single shared `BlockKind::Cleanup` landing pad so
    /// `drop_call` can target it directly without allocating or filling a per-step pad.
    ///
    /// Returns `Ok(None)` when `self.owed` has non-shareable steps above the suffix (or inside a
    /// coroutine body), in which case `drop_call` uses `fill_ladder_pad` + [`Self::shared_ladder_tail`].
    /// Caller must emit `invoke` and then call [`Self::flush_shared_cleanups`] when `Some(pad)` is
    /// returned.
    pub(super) fn reserve_ladder_landing(&mut self) -> Result<Option<Block>, BuildError> {
        let Some(suffix) = self.scan_owed_suffix()? else {
            return Ok(None);
        };
        if suffix.consumed != self.owed.0.len() {
            return Ok(None);
        }
        let chain = self.reserve_chain(suffix.frame_below, suffix.drop_waiting, suffix.held)?;
        Ok(Some(self.reserve_landing_for(chain)))
    }
}

#[cfg(test)]
mod tests {
    use blaze_lir::func::SlotId;
    use blaze_lir::{Block, Value};
    use blaze_typeck::{PTy, PatId};

    use super::{
        CacheHit, CleanupShare, HeldKey, HomeKey, MAX_SHARED_PADS, PatDropState, SharedPad, StepKey,
        step_key_hash,
    };
    use crate::coroutine_state::REST_WORDS;

    #[test]
    fn deduplicates_identical_suffix_keys_in_o1() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut share = CleanupShare::new_in(alloc);
        assert!(share.is_empty());

        let k0 = StepKey {
            held: HeldKey::Pat {
                pat: PatId(0),
                ty: PTy(10),
                home: HomeKey::Slot(SlotId(0)),
                state: PatDropState::Live,
            },
            next: None,
        };
        let k1 = StepKey {
            held: HeldKey::Pat {
                pat: PatId(1),
                ty: PTy(11),
                home: HomeKey::Slot(SlotId(1)),
                state: PatDropState::Flag(SlotId(2)),
            },
            next: Some(Block(100)),
        };
        let k2 = StepKey {
            held: HeldKey::EnvPlace { index: 3 },
            next: Some(Block(101)),
        };

        assert_eq!(share.lookup(k0), None);
        let i0 = share.insert(k0, SharedPad { entry: Block(100), landing: None }).expect("fits");
        assert_eq!(share.lookup(k1), None);
        let i1 = share.insert(k1, SharedPad { entry: Block(101), landing: None }).expect("fits");
        assert_eq!(share.lookup(k2), None);
        let i2 = share.insert(k2, SharedPad { entry: Block(102), landing: None }).expect("fits");
        assert_eq!(share.len(), 3);
        assert_eq!(share.misses(), 3);
        assert_eq!(share.hits(), 0);

        // Attach a lazy landing pad to k2 and verify repeated lookups hit in O(1).
        assert!(share.set_landing(i2, Block(202)));
        for _ in 0..32 {
            assert_eq!(share.lookup(k0), Some(CacheHit { index: i0, pad: SharedPad { entry: Block(100), landing: None } }));
            assert_eq!(share.lookup(k1), Some(CacheHit { index: i1, pad: SharedPad { entry: Block(101), landing: None } }));
            assert_eq!(
                share.lookup(k2),
                Some(CacheHit { index: i2, pad: SharedPad { entry: Block(102), landing: Some(Block(202)) } })
            );
        }
        assert_eq!(share.len(), 3);
        assert_eq!(share.hits(), 96);
        assert_eq!(share.misses(), 3);
    }

    #[test]
    fn distinct_held_keys_never_collide() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut share = CleanupShare::new_in(alloc);

        let moved_empty = [0u64; REST_WORDS];
        let mut moved_bit0 = [0u64; REST_WORDS];
        moved_bit0[0] = 1;
        let mut moved_bit65 = [0u64; REST_WORDS];
        moved_bit65[1] = 2;

        let keys = [
            // Same PatId, different drop state (Live vs Flag(1) vs Flag(2)).
            StepKey {
                held: HeldKey::Pat { pat: PatId(7), ty: PTy(3), home: HomeKey::Slot(SlotId(5)), state: PatDropState::Live },
                next: None,
            },
            StepKey {
                held: HeldKey::Pat { pat: PatId(7), ty: PTy(3), home: HomeKey::Slot(SlotId(5)), state: PatDropState::Flag(SlotId(1)) },
                next: None,
            },
            StepKey {
                held: HeldKey::Pat { pat: PatId(7), ty: PTy(3), home: HomeKey::Slot(SlotId(5)), state: PatDropState::Flag(SlotId(2)) },
                next: None,
            },
            // Same PatId, different ground type.
            StepKey {
                held: HeldKey::Pat { pat: PatId(7), ty: PTy(4), home: HomeKey::Slot(SlotId(5)), state: PatDropState::Live },
                next: None,
            },
            // Same PatId, different home kind / offset.
            StepKey {
                held: HeldKey::Pat { pat: PatId(7), ty: PTy(3), home: HomeKey::At(Value(5), 0), state: PatDropState::Live },
                next: None,
            },
            StepKey {
                held: HeldKey::Pat { pat: PatId(7), ty: PTy(3), home: HomeKey::At(Value(5), 8), state: PatDropState::Live },
                next: None,
            },
            StepKey {
                held: HeldKey::Pat { pat: PatId(7), ty: PTy(3), home: HomeKey::Indirect(Value(5), 0), state: PatDropState::Live },
                next: None,
            },
            // Same HeldKey, different suffix `next` block.
            StepKey {
                held: HeldKey::Pat { pat: PatId(7), ty: PTy(3), home: HomeKey::Slot(SlotId(5)), state: PatDropState::Live },
                next: Some(Block(10)),
            },
            StepKey {
                held: HeldKey::Pat { pat: PatId(7), ty: PTy(3), home: HomeKey::Slot(SlotId(5)), state: PatDropState::Live },
                next: Some(Block(11)),
            },
            // Temporaries: live vs flagged vs distinct flag/home.
            StepKey {
                held: HeldKey::TempLive { at: (Value(9), 0), layout: 2, ty: PTy(20) },
                next: None,
            },
            StepKey {
                held: HeldKey::TempFlag { layout: 2, ty: PTy(20), flag: SlotId(30), home: SlotId(31) },
                next: None,
            },
            StepKey {
                held: HeldKey::TempFlag { layout: 2, ty: PTy(20), flag: SlotId(30), home: SlotId(32) },
                next: None,
            },
            // Rest temporaries: variant and moved bits.
            StepKey {
                held: HeldKey::Rest { at: (Value(9), 0), layout: 2, ty: PTy(20), variant: None, moved: moved_empty },
                next: None,
            },
            StepKey {
                held: HeldKey::Rest { at: (Value(9), 0), layout: 2, ty: PTy(20), variant: Some(0), moved: moved_empty },
                next: None,
            },
            StepKey {
                held: HeldKey::Rest { at: (Value(9), 0), layout: 2, ty: PTy(20), variant: Some(0), moved: moved_bit0 },
                next: None,
            },
            StepKey {
                held: HeldKey::Rest { at: (Value(9), 0), layout: 2, ty: PTy(20), variant: Some(0), moved: moved_bit65 },
                next: None,
            },
            // EnvPlace indices.
            StepKey { held: HeldKey::EnvPlace { index: 0 }, next: None },
            StepKey { held: HeldKey::EnvPlace { index: 1 }, next: None },
        ];

        for (i, &key) in keys.iter().enumerate() {
            assert_eq!(share.lookup(key), None, "unexpected collision before insert at {i}");
            let entry = Block(1000 + i as u32);
            assert_eq!(share.insert(key, SharedPad { entry, landing: None }), Some(i));
        }
        assert_eq!(share.len(), keys.len());

        for (i, &key) in keys.iter().enumerate() {
            let expected = CacheHit { index: i, pad: SharedPad { entry: Block(1000 + i as u32), landing: None } };
            assert_eq!(share.lookup(key), Some(expected), "wrong entry retrieved for key {i}");
        }
    }

    #[test]
    fn respects_max_shared_pads_bound() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut share = CleanupShare::new_in(alloc);

        for i in 0..MAX_SHARED_PADS {
            let key = StepKey {
                held: HeldKey::Pat {
                    pat: PatId(i as u32),
                    ty: PTy(1),
                    home: HomeKey::Slot(SlotId(i as u32)),
                    state: PatDropState::Live,
                },
                next: i.checked_sub(1).map(|prev| Block(prev as u32)),
            };
            assert_eq!(
                share.insert(key, SharedPad { entry: Block(i as u32), landing: None }),
                Some(i)
            );
        }
        assert_eq!(share.len(), MAX_SHARED_PADS);
        assert!(share.is_full());
        assert_eq!(share.capped(), 0);

        // Entries past MAX_SHARED_PADS are rejected without growing the table.
        for extra in 0..64u32 {
            let id = MAX_SHARED_PADS as u32 + extra;
            let key = StepKey {
                held: HeldKey::Pat {
                    pat: PatId(id),
                    ty: PTy(1),
                    home: HomeKey::Slot(SlotId(id)),
                    state: PatDropState::Live,
                },
                next: None,
            };
            assert_eq!(share.insert(key, SharedPad { entry: Block(id), landing: None }), None);
            assert_eq!(share.lookup_readonly(key), None);
        }
        assert_eq!(share.len(), MAX_SHARED_PADS);
        assert_eq!(share.capped(), 64);

        // Existing cached entries still hit cleanly when the cache is full.
        for i in [0usize, 1, MAX_SHARED_PADS / 2, MAX_SHARED_PADS - 1] {
            let key = StepKey {
                held: HeldKey::Pat {
                    pat: PatId(i as u32),
                    ty: PTy(1),
                    home: HomeKey::Slot(SlotId(i as u32)),
                    state: PatDropState::Live,
                },
                next: i.checked_sub(1).map(|prev| Block(prev as u32)),
            };
            assert_eq!(
                share.lookup_readonly(key),
                Some(CacheHit { index: i, pad: SharedPad { entry: Block(i as u32), landing: None } })
            );
        }
    }

    #[test]
    fn step_key_hash_is_deterministic() {
        let key = StepKey {
            held: HeldKey::Pat {
                pat: PatId(42),
                ty: PTy(7),
                home: HomeKey::Slot(SlotId(9)),
                state: PatDropState::Flag(SlotId(10)),
            },
            next: Some(Block(123)),
        };
        assert_eq!(step_key_hash(key), step_key_hash(key));
    }
}
