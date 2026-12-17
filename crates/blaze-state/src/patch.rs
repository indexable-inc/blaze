//! `#![blaze::sans_io]` atomic slot-patch, ABI signature verification (`FnSigHash`), inlined
//! callee invalidation, and code-page generation epoch quiescence state machine.
//!
//! [`HotPatchSession`] (aliased [`SlotGuard`]) validates every changed function's [`FnSigHash`],
//! every transitive inlining caller, and every `#[hot_state]` layout diff **before** committing
//! any patch in the batch (all-or-nothing transactional reload). Retired JIT code pages are ONLY
//! freed after both zero live slots reference them and `active_callers == 0` for their epoch.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;

use blaze_format_core::{Part, schema_of};
use blaze_ids::{ContentId, Hasher};
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{Arc, DropWith, Erased, LinearGuard, TextHead, cap, replace_linear};

use crate::layout::{
    AlignmentPolicy, ConverterRegistry, HotReloadRefused, PodOnlyHooks, RawMigrationHooks,
    RawMigrationPlan, RawStructLayout, TypeLayoutId, diff_raw_layout_planted, migrate_raw_batch,
    usize_to_u64,
};
use crate::plant::HotPatchPlant;

/// BLAKE3 domain for content-addressing [`FnSigHash`] ABI signatures
/// (single source of truth in `blaze_format_core::FN_SIG_DOMAIN`).
pub use blaze_format_core::FN_SIG_DOMAIN;

/// Deterministic, content-addressed 128-bit ABI function signature hash (item-relative, zero host
/// paths or addresses — rule 21 `keys-cover-every-input`).
///
/// Covers calling convention/ABI, parameter [`TypeLayoutId`]s in order, return [`TypeLayoutId`],
/// and variadic/safety markers so any ABI break is refused loudly instead of segfaulting.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct FnSigHash(pub u128);

impl FnSigHash {
    /// Construct from a raw 128-bit hash value.
    #[inline]
    pub const fn from_raw(raw: u128) -> Self {
        Self(raw)
    }

    /// Derive a deterministic [`FnSigHash`] at compile time from canonical [`Part`]s.
    #[inline]
    pub const fn const_from_parts(parts: &[Part<'_>]) -> Self {
        Self(TypeLayoutId::from_schema_hash(schema_of(parts)).0)
    }

    /// Derive a deterministic [`FnSigHash`] from ABI name, parameter [`TypeLayoutId`]s, return
    /// [`TypeLayoutId`], and variadic flag.
    pub fn from_types(
        abi: &str,
        params: &[TypeLayoutId],
        ret: TypeLayoutId,
        is_variadic: bool,
    ) -> Self {
        let mut h = Hasher::new(FN_SIG_DOMAIN);
        h.part(b"fn_sig")
            .part(abi.as_bytes())
            .part(&usize_to_u64(params.len()).to_le_bytes());
        for p in params {
            h.part(&p.0.to_le_bytes());
        }
        h.part(&ret.0.to_le_bytes()).part(&[u8::from(is_variadic)]);
        Self(TypeLayoutId::from_content_id(h.finish()).0)
    }
}

impl fmt::Display for FnSigHash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "sig:{:032x}", self.0)
    }
}

/// Dense function-slot identifier (1-to-1 with `blaze_launch::Slot(u32)`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct SlotId(pub u32);

/// Monotonic JIT code-page allocation identifier.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct PageId(pub u64);

impl PageId {
    // The session appends one record per ID starting at one. Retirement keeps the record.
    fn index(self) -> Option<usize> {
        match usize::try_from(self.0.checked_sub(1)?) {
            Ok(index) => Some(index),
            Err(_) => None,
        }
    }
}

/// Dense live `#[hot_state]` registry identifier.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct StateId(pub u32);

/// Dense live `ShaderAsset` / `ComptimeBlob` identifier.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct AssetId(pub u32);

/// Monotonic hot-reload generation epoch (`0, 1, 2, ...`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct GenEpoch(pub u64);

impl GenEpoch {
    pub const ZERO: Self = Self(0);

    #[inline]
    pub const fn next(self) -> Self {
        Self(self.0.saturating_add(1))
    }
}

/// Linear token proving an in-flight call frame holds a pin on `page_id` at `gen_epoch`.
///
/// `#[blaze::handle]`, `#[blaze::linear]`, NO `Drop`, NO `Copy`, NO `Clone`: MUST be returned
/// to [`HotPatchSession::exit_frame`] when the call returns so code-page quiescence is exact.
#[blaze::handle]
#[blaze::linear]
pub struct CallerFrameToken<A: Allocator> {
    owner: Arc<(), A>,
    page_id: PageId,
    gen_epoch: GenEpoch,
}

impl<A: Allocator> fmt::Debug for CallerFrameToken<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CallerFrameToken")
            .field("page_id", &self.page_id)
            .field("gen_epoch", &self.gen_epoch)
            .finish_non_exhaustive()
    }
}

impl<A: Allocator> PartialEq for CallerFrameToken<A> {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.owner, &other.owner)
            && self.page_id == other.page_id
            && self.gen_epoch == other.gen_epoch
    }
}

impl<A: Allocator> Eq for CallerFrameToken<A> {}

impl<A: Allocator> CallerFrameToken<A> {
    #[inline]
    pub const fn page_id(&self) -> PageId {
        self.page_id
    }

    #[inline]
    pub const fn gen_epoch(&self) -> GenEpoch {
        self.gen_epoch
    }

    /// Consume this frame token upon returning from the pinned code page.
    #[blaze::consumes]
    #[inline]
    fn release(self, page: &mut CodePageMeta) {
        page.active_callers -= 1;
    }
}

/// Bounded table capacities for [`HotPatchSession`] (rule 18 `bounded-progress`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct HotPatchLimits {
    pub max_slots: usize,
    pub max_pages: usize,
    pub max_states: usize,
    pub max_assets: usize,
    pub max_inlined_callees_per_slot: usize,
}

impl HotPatchLimits {
    pub const SHIPPED: Self = Self {
        max_slots: 16_384,
        max_pages: 4_096,
        max_states: 1_024,
        max_assets: 4_096,
        max_inlined_callees_per_slot: 256,
    };
}

/// Lifecycle state of one mapped JIT code page in the session ring.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CodePageState {
    /// At least one live function slot currently targets this page.
    Active,
    /// Unlinked from every live slot; waiting for `active_callers == 0` before retiring.
    PendingRetire,
    /// Retired and safe to unmap/decommit (`slot_ref_count == 0 && active_callers == 0`).
    Retired,
}

/// Metadata tracked per mapped JIT code page.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CodePageMeta {
    pub page_id: PageId,
    pub gen_epoch: GenEpoch,
    pub code_bytes_len: usize,
    pub state: CodePageState,
    pub active_callers: u32,
    pub slot_ref_count: u32,
}

/// Live entry in [`HotPatchSession`]'s function slot table. Zero stored allocator bytes:
/// `name_start..name_end` indexes into `HotPatchSession::names` and `callees_start..callees_end`
/// indexes into `HotPatchSession::inlined_callees`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct SlotEntry {
    pub slot_id: SlotId,
    pub name_start: usize,
    pub name_end: usize,
    pub sig_hash: FnSigHash,
    pub code_hash: ContentId,
    pub gen_epoch: GenEpoch,
    pub page_id: PageId,
    /// Range in `HotPatchSession::inlined_callees` whose bodies were inlined into this slot.
    pub callees_start: usize,
    pub callees_end: usize,
}

/// Live `#[hot_state]` registry entry tracked by [`HotPatchSession`].
pub struct LiveStateEntry<A: Allocator> {
    pub state_id: StateId,
    pub layout: RawStructLayout<A>,
    pub gen_epoch: GenEpoch,
    pub active_borrows: u32,
}

/// Live `ShaderAsset` / `ComptimeBlob` registry entry tracked by [`HotPatchSession`]. Zero stored
/// allocator bytes: `name_start..name_end` indexes into `HotPatchSession::names`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct AssetEntry {
    pub asset_id: AssetId,
    pub name_start: usize,
    pub name_end: usize,
    pub content_hash: ContentId,
    pub gen_epoch: GenEpoch,
}

/// One edited function body submitted in a [`ReloadDelta`]. Zero stored allocator bytes:
/// `name_start..name_end` and `callees_start..callees_end` index into [`ReloadDelta`]'s flat pools.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct FnPatch {
    pub slot_id: SlotId,
    pub name_start: usize,
    pub name_end: usize,
    pub sig_hash: FnSigHash,
    pub code_hash: ContentId,
    pub code_bytes_len: usize,
    /// Callee slots inlined into the NEW machine code body of `slot_id`.
    pub callees_start: usize,
    pub callees_end: usize,
}

/// One edited `#[hot_state]` layout submitted in a [`ReloadDelta`].
pub struct StateLayoutUpdate<A: Allocator> {
    pub state_id: StateId,
    pub new_layout: RawStructLayout<A>,
}

/// One edited `ShaderAsset` or `ComptimeBlob` submitted in a [`ReloadDelta`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BlobUpdate {
    pub asset_id: AssetId,
    pub new_hash: ContentId,
}

/// Complete atomic hot-reload delta fed to [`HotPatchSession::plan_reload`].
pub struct ReloadDelta<A: Allocator> {
    fn_patches: cap::Vec<FnPatch>,
    names: cap::String,
    callees: cap::Vec<SlotId>,
    state_updates: cap::Vec<StateLayoutUpdate<A>>,
    blob_updates: cap::Vec<BlobUpdate>,
    alloc: A,
}

impl<A: Allocator> Drop for ReloadDelta<A> {
    fn drop(&mut self) {
        let erased = Erased::new(&self.alloc);
        let storage = erased.handle();
        replace_linear(&mut self.names, cap::String::new()).drop_with(storage);
        replace_linear(&mut self.callees, cap::Vec::new()).drop_with(storage);
        replace_linear(&mut self.fn_patches, cap::Vec::new()).drop_with(storage);
        replace_linear(&mut self.blob_updates, cap::Vec::new()).drop_with(storage);
        replace_linear(&mut self.state_updates, cap::Vec::new()).drop_with(storage);
    }
}

impl<A: Allocator + Copy> ReloadDelta<A> {
    /// Create an empty [`ReloadDelta`] in `alloc`.
    pub fn new_in(alloc: A) -> Self {
        Self {
            fn_patches: cap::Vec::new(),
            names: cap::String::new(),
            callees: cap::Vec::new(),
            state_updates: cap::Vec::new(),
            blob_updates: cap::Vec::new(),
            alloc,
        }
    }

    pub fn fn_patches(&self) -> &[FnPatch] {
        self.fn_patches.as_slice()
    }

    pub fn push_state_update(&mut self, update: StateLayoutUpdate<A>) -> Result<(), HotReloadRefused> {
        let erased = Erased::new(self.alloc);
        with alloc = erased.handle() { self.state_updates.try_push(update) }
            .map_err(|r| HotReloadRefused::Alloc(r.why))
    }

    pub fn push_blob_update(&mut self, update: BlobUpdate) -> Result<(), HotReloadRefused> {
        let erased = Erased::new(self.alloc);
        with alloc = erased.handle() { self.blob_updates.try_push(update) }
            .map_err(|r| HotReloadRefused::Alloc(r.why))
    }

    /// Append a function patch into this delta's flat name and callee pools (zero per-patch
    /// nested `String`/`Vec` allocations).
    pub fn push_fn_patch(
        &mut self,
        slot_id: SlotId,
        fn_name: &str,
        sig_hash: FnSigHash,
        code_hash: ContentId,
        code_bytes_len: usize,
        inlined_callees: &[SlotId],
    ) -> Result<(), HotReloadRefused> {
        // A refused patch must not leave unreachable names or callees in the pools.
        let erased = Erased::new(self.alloc);
        with alloc = erased.handle() {
            self.fn_patches.try_reserve(1)?;
            self.names.try_reserve(fn_name.len())?;
            let callees_start = self.callees.len();
            self.callees.try_extend_from_slice(inlined_callees)?;
            let name_start = self.names.len();
            self.names.push_str(fn_name);
            self.fn_patches.push(FnPatch {
                slot_id,
                name_start,
                name_end: self.names.len(),
                sig_hash,
                code_hash,
                code_bytes_len,
                callees_start,
                callees_end: self.callees.len(),
            });
        }
        Ok(())
    }

    /// Borrow the function name of `patch`.
    #[inline]
    pub fn fn_patch_name(&self, patch: &FnPatch) -> Result<&str, HotReloadRefused> {
        self.names.as_str().get(patch.name_start..patch.name_end)
            .ok_or_else(|| HotReloadRefused::bound_exceeded("invalid patch names range", self.names.len()))
    }

    /// Borrow the inlined callees of `patch`.
    #[inline]
    pub fn fn_patch_callees(&self, patch: &FnPatch) -> Result<&[SlotId], HotReloadRefused> {
        self.callees.as_slice().get(patch.callees_start..patch.callees_end)
            .ok_or_else(|| HotReloadRefused::bound_exceeded("invalid patch callees range", self.callees.len()))
    }
}

/// One ordered action in a committed [`HotPatchBatch`].
pub enum PatchAction<A: Allocator> {
    /// Allocate and populate a new executable JIT code page before any slot references it.
    MapCodePage {
        page_id: PageId,
        gen_epoch: GenEpoch,
        code_bytes_len: usize,
    },
    /// Records a completed migration. Drivers must not execute the plan again.
    MigrateState {
        state_id: StateId,
        plan: RawMigrationPlan<A>,
    },
    /// Atomically swap a function slot word from `old_page` to `new_page`.
    SwapSlotAtomic {
        slot_id: SlotId,
        old_page: PageId,
        new_page: PageId,
        code_hash: ContentId,
        sig_hash: FnSigHash,
        gen_epoch: GenEpoch,
    },
    /// Swap one live `ShaderAsset` or `ComptimeBlob` content hash.
    UpdateComptimeBlob {
        asset_id: AssetId,
        old_hash: ContentId,
        new_hash: ContentId,
        gen_epoch: GenEpoch,
    },
    /// Unmap/reclaim an unlinked code page proven quiescent (`active_callers == 0`).
    RetireCodePage {
        page_id: PageId,
        gen_epoch: GenEpoch,
    },
}

impl<A: Allocator> fmt::Debug for PatchAction<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PatchAction::MapCodePage { page_id, gen_epoch, code_bytes_len } => f
                .debug_struct("MapCodePage")
                .field("page_id", page_id)
                .field("gen_epoch", gen_epoch)
                .field("code_bytes_len", code_bytes_len)
                .finish(),
            PatchAction::MigrateState { state_id, plan } => f
                .debug_struct("MigrateState")
                .field("state_id", state_id)
                .field("plan", plan)
                .finish(),
            PatchAction::SwapSlotAtomic {
                slot_id,
                old_page,
                new_page,
                code_hash,
                sig_hash,
                gen_epoch,
            } => f
                .debug_struct("SwapSlotAtomic")
                .field("slot_id", slot_id)
                .field("old_page", old_page)
                .field("new_page", new_page)
                .field("code_hash", code_hash)
                .field("sig_hash", sig_hash)
                .field("gen_epoch", gen_epoch)
                .finish(),
            PatchAction::UpdateComptimeBlob { asset_id, old_hash, new_hash, gen_epoch } => f
                .debug_struct("UpdateComptimeBlob")
                .field("asset_id", asset_id)
                .field("old_hash", old_hash)
                .field("new_hash", new_hash)
                .field("gen_epoch", gen_epoch)
                .finish(),
            PatchAction::RetireCodePage { page_id, gen_epoch } => f
                .debug_struct("RetireCodePage")
                .field("page_id", page_id)
                .field("gen_epoch", gen_epoch)
                .finish(),
        }
    }
}

/// Telemetry counters recorded for each committed reload batch.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct ReloadTelemetry {
    pub generation: GenEpoch,
    pub fns_swapped: usize,
    pub states_migrated: usize,
    pub blobs_updated: usize,
    pub retired_pages: usize,
}

impl Default for GenEpoch {
    #[inline]
    fn default() -> Self {
        Self::ZERO
    }
}

/// Ordered atomic reload batch returned by [`HotPatchSession::plan_reload`].
pub struct HotPatchBatch<A: Allocator> {
    actions: cap::Vec<PatchAction<A>>,
    pub telemetry: ReloadTelemetry,
    alloc: A,
}

impl<A: Allocator> Drop for HotPatchBatch<A> {
    fn drop(&mut self) {
        replace_linear(&mut self.actions, cap::Vec::new()).drop_with_fn(&self.alloc, drop);
    }
}

impl<A: Allocator> HotPatchBatch<A> {
    fn try_new(capacity: usize, generation: GenEpoch, alloc: A) -> Result<Self, HotReloadRefused> {
        let actions = {
            let erased = Erased::new(&alloc);
            with alloc = erased.handle() { cap::Vec::try_with_capacity(capacity) }?
        };
        Ok(Self {
            actions,
            telemetry: ReloadTelemetry { generation, ..ReloadTelemetry::default() },
            alloc,
        })
    }

    /// Borrow the actions in publication order.
    pub fn actions(&self) -> &[PatchAction<A>] {
        self.actions.as_slice()
    }

    // Both publication paths reserve the complete upper bound before mutating the session.
    fn push_reserved(&mut self, action: PatchAction<A>) {
        let erased = Erased::new(&self.alloc);
        with alloc = erased.handle() { self.actions.push(action) }
    }
}

/// Alias for [`HotPatchBatch`].
pub type HotPatchPlan<A> = HotPatchBatch<A>;

/// Alias for [`HotPatchSession`].
pub type SlotGuard<A> = HotPatchSession<A>;

/// Validated, uncommitted reload staging object returned by [`HotPatchSession::prepare_reload`].
///
/// Migration plans remain private until [`HotPatchSession::commit_staged_with_migrations`]
/// revalidates the session and reserves publication storage under an exclusive borrow.
pub struct StagedReload<A: Allocator> {
    owner: Arc<(), A>,
    expected_epoch: GenEpoch,
    next_epoch: GenEpoch,
    storage: A,
    planned_migrations: cap::Vec<(StateId, RawMigrationPlan<A>, RawStructLayout<A>)>,
    planned_swaps: cap::Vec<StagedFnSwap>,
    swap_callees: cap::Vec<SlotId>,
    planned_blobs: cap::Vec<(AssetId, ContentId, ContentId)>,
    new_page_id: Option<PageId>,
    new_page_bytes: usize,
}

impl<A: Allocator> Drop for StagedReload<A> {
    fn drop(&mut self) {
        // Arm every buffer before teardown so an unwind still releases its siblings.
        let alloc = &self.storage;
        let _planned_blobs = LinearGuard::new(
            replace_linear(&mut self.planned_blobs, cap::Vec::new()),
            |v| v.drop_with_fn(alloc, drop),
        );
        let _swap_callees = LinearGuard::new(
            replace_linear(&mut self.swap_callees, cap::Vec::new()),
            |v| v.drop_with_fn(alloc, drop),
        );
        let _planned_swaps = LinearGuard::new(
            replace_linear(&mut self.planned_swaps, cap::Vec::new()),
            |v| v.drop_with_fn(alloc, drop),
        );
        let _planned_migrations = LinearGuard::new(
            replace_linear(&mut self.planned_migrations, cap::Vec::new()),
            |v| v.drop_with_fn(alloc, drop),
        );
    }
}

#[derive(Clone, Copy)]
struct StagedFnSwap {
    slot_idx: usize,
    slot_id: SlotId,
    old_page: PageId,
    new_page: PageId,
    code_hash: ContentId,
    sig_hash: FnSigHash,
    callees_start: usize,
    callees_end: usize,
}

impl<A: Allocator> StagedReload<A> {
    /// Epoch this reload will advance the session to on commit.
    #[inline]
    pub const fn next_epoch(&self) -> GenEpoch {
        self.next_epoch
    }
}

/// `#![blaze::sans_io]` atomic slot-patch, ABI signature guard, and code-page generation epoch
/// state machine.
pub struct HotPatchSession<A: Allocator + Copy> {
    // Keep the identity allocation alive in outstanding stages and frame pins. Neither
    // moving a session nor recycling a dropped session's storage can transfer ownership.
    owner: Option<Arc<(), A>>,
    limits: HotPatchLimits,
    current_epoch: GenEpoch,
    next_page_id: u64,
    slot_indices: cap::BTreeMap<SlotId, usize>,
    slots: cap::Vec<SlotEntry>,
    pages: cap::Vec<CodePageMeta>,
    state_indices: cap::BTreeMap<StateId, usize>,
    states: cap::Vec<LiveStateEntry<A>>,
    asset_indices: cap::BTreeMap<AssetId, usize>,
    assets: cap::Vec<AssetEntry>,
    names: cap::String,
    inlined_callees: cap::Vec<SlotId>,
    alloc: A,
}

impl<A: Allocator + Copy> Drop for HotPatchSession<A> {
    fn drop(&mut self) {
        // Arm every buffer before teardown so an unwind still releases its siblings.
        let alloc = &self.alloc;
        let erased = Erased::new(alloc);
        let storage = erased.handle();
        replace_linear(&mut self.names, cap::String::new()).drop_with(storage);
        replace_linear(&mut self.slot_indices, cap::BTreeMap::new()).drop_with(storage);
        replace_linear(&mut self.state_indices, cap::BTreeMap::new()).drop_with(storage);
        replace_linear(&mut self.asset_indices, cap::BTreeMap::new()).drop_with(storage);
        let _inlined_callees = LinearGuard::new(
            replace_linear(&mut self.inlined_callees, cap::Vec::new()),
            |v| v.drop_with_fn(alloc, drop),
        );
        let _assets = LinearGuard::new(
            replace_linear(&mut self.assets, cap::Vec::new()),
            |v| v.drop_with_fn(alloc, drop),
        );
        let _states = LinearGuard::new(
            replace_linear(&mut self.states, cap::Vec::new()),
            |v| v.drop_with_fn(alloc, drop),
        );
        let _pages = LinearGuard::new(
            replace_linear(&mut self.pages, cap::Vec::new()),
            |v| v.drop_with_fn(alloc, drop),
        );
        let _slots = LinearGuard::new(
            replace_linear(&mut self.slots, cap::Vec::new()),
            |v| v.drop_with_fn(alloc, drop),
        );
    }
}

impl<A: Allocator + Copy> HotPatchSession<A> {
    /// Initialize an empty [`HotPatchSession`] at [`GenEpoch::ZERO`].
    pub fn new(limits: HotPatchLimits, alloc: A) -> Self {
        Self {
            owner: None,
            limits,
            current_epoch: GenEpoch::ZERO,
            next_page_id: 1,
            slot_indices: cap::BTreeMap::new(),
            slots: cap::Vec::new(),
            pages: cap::Vec::new(),
            state_indices: cap::BTreeMap::new(),
            states: cap::Vec::new(),
            asset_indices: cap::BTreeMap::new(),
            assets: cap::Vec::new(),
            names: cap::String::new(),
            inlined_callees: cap::Vec::new(),
            alloc,
        }
    }

    fn ensure_owner(&mut self) -> Result<(), HotReloadRefused> {
        if self.owner.is_none() {
            self.owner = Some(Arc::try_new_in((), self.alloc)
                .map_err(|r| HotReloadRefused::Alloc(r.why))?);
        }
        Ok(())
    }

    #[inline]
    pub const fn current_epoch(&self) -> GenEpoch {
        self.current_epoch
    }

    #[inline]
    pub const fn limits(&self) -> HotPatchLimits {
        self.limits
    }

    #[inline]
    pub fn slots(&self) -> &[SlotEntry] {
        self.slots.as_slice()
    }

    #[inline]
    pub fn pages(&self) -> &[CodePageMeta] {
        self.pages.as_slice()
    }

    #[inline]
    pub fn states(&self) -> &[LiveStateEntry<A>] {
        self.states.as_slice()
    }

    #[inline]
    pub fn assets(&self) -> &[AssetEntry] {
        self.assets.as_slice()
    }

    /// Look up a registered function slot by [`SlotId`].
    pub fn slot(&self, slot_id: SlotId) -> Option<&SlotEntry> {
        self.slots.get(*self.slot_indices.get(&slot_id)?)
    }

    /// Borrow the registered function name of `slot`.
    #[inline]
    pub fn slot_name(&self, slot: &SlotEntry) -> Result<&str, HotReloadRefused> {
        self.names.as_str().get(slot.name_start..slot.name_end)
            .ok_or_else(|| HotReloadRefused::bound_exceeded("invalid slot names range", self.names.len()))
    }

    /// Borrow the inlined callees of `slot`.
    #[inline]
    pub fn slot_inlined_callees(&self, slot: &SlotEntry) -> Result<&[SlotId], HotReloadRefused> {
        self.inlined_callees.as_slice().get(slot.callees_start..slot.callees_end)
            .ok_or_else(|| HotReloadRefused::bound_exceeded("invalid slot inlined callees range", self.inlined_callees.len()))
    }

    /// Look up a code page's metadata by [`PageId`].
    pub fn page(&self, page_id: PageId) -> Option<&CodePageMeta> {
        self.pages.get(page_id.index()?)
    }

    /// Look up a registered live state by [`StateId`].
    pub fn state(&self, state_id: StateId) -> Option<&LiveStateEntry<A>> {
        self.states.get(*self.state_indices.get(&state_id)?)
    }

    /// Look up a registered asset/blob by [`AssetId`].
    pub fn asset(&self, asset_id: AssetId) -> Option<&AssetEntry> {
        self.assets.get(*self.asset_indices.get(&asset_id)?)
    }

    /// Borrow the registered name of `asset`.
    #[inline]
    pub fn asset_name(&self, asset: &AssetEntry) -> Result<&str, HotReloadRefused> {
        self.names.as_str().get(asset.name_start..asset.name_end)
            .ok_or_else(|| HotReloadRefused::bound_exceeded("invalid asset names range", self.names.len()))
    }

    /// Register an initial live function slot, allocating a dedicated initial code page for it.
    pub fn register_slot(
        &mut self,
        slot_id: SlotId,
        fn_name: &str,
        sig_hash: FnSigHash,
        code_hash: ContentId,
        code_bytes_len: usize,
        inlined_callees: &[SlotId],
    ) -> Result<PageId, HotReloadRefused> {
        if self.slots.len() >= self.limits.max_slots {
            return Err(HotReloadRefused::bound_exceeded("slots", self.limits.max_slots));
        }
        if self.pages.len() >= self.limits.max_pages {
            return Err(HotReloadRefused::bound_exceeded("code pages", self.limits.max_pages));
        }
        if inlined_callees.len() > self.limits.max_inlined_callees_per_slot {
            return Err(HotReloadRefused::bound_exceeded(
                "inlined callees",
                self.limits.max_inlined_callees_per_slot,
            ));
        }
        if self.slot(slot_id).is_some() {
            return Err(HotReloadRefused::bound_exceeded("duplicate slot_id", 1));
        }

        let page_id = PageId(self.next_page_id);
        let next_page_id = self.next_page_id.checked_add(1)
            .ok_or_else(|| HotReloadRefused::bound_exceeded("page id", usize::MAX))?;
        let erased = Erased::new(self.alloc);
        with alloc = erased.handle() {
            self.pages.try_reserve(1)?;
            self.slots.try_reserve(1)?;
            self.names.try_reserve(fn_name.len())?;
            self.inlined_callees.try_reserve(inlined_callees.len())?;
        }
        self.ensure_owner()?;
        // Publish the index only after reserving every append below.
        let _ = with alloc = erased.handle() { self.slot_indices.try_insert(slot_id, self.slots.len()) }
            .map_err(|r| HotReloadRefused::Alloc(r.why))?;
        self.next_page_id = next_page_id;

        with alloc = erased.handle() {
            let name_start = self.names.len();
            self.names.push_str(fn_name);
            let name_end = self.names.len();
            let callees_start = self.inlined_callees.len();
            self.inlined_callees.extend_from_slice(inlined_callees);
            let callees_end = self.inlined_callees.len();

            self.pages.push(CodePageMeta {
                page_id,
                gen_epoch: self.current_epoch,
                code_bytes_len,
                state: CodePageState::Active,
                active_callers: 0,
                slot_ref_count: 1,
            });

            self.slots.push(SlotEntry {
                slot_id,
                name_start,
                name_end,
                sig_hash,
                code_hash,
                gen_epoch: self.current_epoch,
                page_id,
                callees_start,
                callees_end,
            });
        }

        Ok(page_id)
    }

    /// Register a live `#[hot_state]` struct layout in this session.
    pub fn register_state(
        &mut self,
        state_id: StateId,
        layout: RawStructLayout<A>,
    ) -> Result<(), HotReloadRefused> {
        if self.states.len() >= self.limits.max_states {
            return Err(HotReloadRefused::bound_exceeded("states", self.limits.max_states));
        }
        if self.state(state_id).is_some() {
            return Err(HotReloadRefused::bound_exceeded("duplicate state_id", 1));
        }
        self.ensure_owner()?;
        let erased = Erased::new(self.alloc);
        with alloc = erased.handle() { self.states.try_reserve(1) }?;
        let _ = with alloc = erased.handle() { self.state_indices.try_insert(state_id, self.states.len()) }
            .map_err(|r| HotReloadRefused::Alloc(r.why))?;
        with alloc = erased.handle() {
            self.states.push(LiveStateEntry {
                state_id,
                layout,
                gen_epoch: self.current_epoch,
                active_borrows: 0,
            });
        }
        Ok(())
    }

    /// Register a live `ShaderAsset` or `ComptimeBlob` in this session.
    pub fn register_asset(
        &mut self,
        asset_id: AssetId,
        name: &str,
        content_hash: ContentId,
    ) -> Result<(), HotReloadRefused> {
        if self.assets.len() >= self.limits.max_assets {
            return Err(HotReloadRefused::bound_exceeded("assets", self.limits.max_assets));
        }
        if self.asset(asset_id).is_some() {
            return Err(HotReloadRefused::bound_exceeded("duplicate asset_id", 1));
        }
        self.ensure_owner()?;
        let erased = Erased::new(self.alloc);
        with alloc = erased.handle() {
            self.assets.try_reserve(1)?;
            self.names.try_reserve(name.len())?;
        }
        let _ = with alloc = erased.handle() { self.asset_indices.try_insert(asset_id, self.assets.len()) }
            .map_err(|r| HotReloadRefused::Alloc(r.why))?;

        with alloc = erased.handle() {
            let name_start = self.names.len();
            self.names.push_str(name);
            let name_end = self.names.len();
            self.assets.push(AssetEntry {
                asset_id,
                name_start,
                name_end,
                content_hash,
                gen_epoch: self.current_epoch,
            });
        }
        Ok(())
    }

    /// Increment the active borrow count of a registered `#[hot_state]`.
    pub fn acquire_state_borrow(&mut self, state_id: StateId) -> Result<(), HotReloadRefused> {
        let Some(entry) = self.state_indices.get(&state_id).and_then(|&i| self.states.get_mut(i))
        else {
            return Err(HotReloadRefused::StateNotRegistered { state_id });
        };
        entry.active_borrows = entry.active_borrows.checked_add(1)
            .ok_or_else(|| HotReloadRefused::ActiveBorrowConflict {
                type_name: TextHead::of(entry.layout.name()),
                active_borrows: entry.active_borrows,
            })?;
        Ok(())
    }

    /// Decrement the active borrow count of a registered `#[hot_state]`.
    pub fn release_state_borrow(&mut self, state_id: StateId) -> Result<(), HotReloadRefused> {
        let Some(entry) = self.state_indices.get(&state_id).and_then(|&i| self.states.get_mut(i))
        else {
            return Err(HotReloadRefused::StateNotRegistered { state_id });
        };
        entry.active_borrows = entry.active_borrows.checked_sub(1)
            .ok_or_else(|| HotReloadRefused::bound_exceeded("unmatched state release", 0))?;
        Ok(())
    }

    /// Pin the currently active code page of `slot_id` for an in-flight call frame, returning a
    /// linear [`CallerFrameToken`] that MUST be returned via [`Self::exit_frame`].
    pub fn enter_slot_frame(
        &mut self,
        slot_id: SlotId,
    ) -> Result<CallerFrameToken<A>, HotReloadRefused>
    where
        Arc<(), A>: Clone,
    {
        let Some(slot) = self.slot(slot_id) else {
            return Err(HotReloadRefused::SlotNotRegistered { slot_id });
        };
        let page_id = slot.page_id;
        let Some(page) = page_id.index().and_then(|i| self.pages.get_mut(i))
        else {
            return Err(HotReloadRefused::PageStillActive { page_id, active_callers: 0 });
        };
        let owner = self.owner.as_ref().ok_or(HotReloadRefused::SlotNotRegistered { slot_id })?;
        page.active_callers = page.active_callers.checked_add(1)
            .ok_or(HotReloadRefused::PageStillActive { page_id, active_callers: page.active_callers })?;
        Ok(CallerFrameToken { owner: Arc::clone(owner), page_id, gen_epoch: page.gen_epoch })
    }

    /// Release an in-flight call frame's linear [`CallerFrameToken`], allowing its code page to
    /// retire once quiescent (`slot_ref_count == 0 && active_callers == 0`).
    /// A refusal returns the pin intact so it can be submitted to the issuing session.
    pub fn exit_frame(
        &mut self,
        #[blaze::consumes] token: CallerFrameToken<A>,
    ) -> Result<(), (HotReloadRefused, CallerFrameToken<A>)> {
        if !self.owner.as_ref().is_some_and(|owner| Arc::ptr_eq(owner, &token.owner)) {
            return Err((HotReloadRefused::bound_exceeded("foreign frame token", 0), token));
        }
        let page_id = token.page_id;
        let Some(page) = page_id.index().and_then(|i| self.pages.get_mut(i))
        else {
            return Err((HotReloadRefused::PageStillActive { page_id, active_callers: 0 }, token));
        };
        if page.gen_epoch != token.gen_epoch || page.active_callers == 0 {
            return Err((HotReloadRefused::bound_exceeded("stale frame token", 0), token));
        }
        token.release(page);
        Ok(())
    }

    /// Reclaim all unlinked code pages that have reached quiescence (`active_callers == 0`).
    pub fn reclaim_quiescent_pages(
        &mut self,
        alloc: A,
    ) -> Result<HotPatchBatch<A>, HotReloadRefused> {
        self.reclaim_quiescent_pages_planted(alloc, NoPlant)
    }

    /// [`Self::reclaim_quiescent_pages`] with a planted-bug control seam (rule 43).
    pub fn reclaim_quiescent_pages_planted(
        &mut self,
        alloc: A,
        plant: impl Planted<HotPatchPlant>,
    ) -> Result<HotPatchBatch<A>, HotReloadRefused> {
        let mut batch = HotPatchBatch::try_new(self.pending_pages(), self.current_epoch, alloc)?;
        self.append_retirements(&mut batch, plant.has(HotPatchPlant::RetireActiveCodePage));
        Ok(batch)
    }

    fn pending_pages(&self) -> usize {
        self.pages.as_slice().iter().filter(|p| p.state == CodePageState::PendingRetire).count()
    }

    // Callers reserve space for all potentially pending pages before publishing any changes.
    fn append_retirements(
        &mut self,
        batch: &mut HotPatchBatch<A>,
        retire_active_bug: bool,
    ) {
        for page in self.pages.as_mut_slice() {
            let unreferenced =
                page.state == CodePageState::PendingRetire && page.slot_ref_count == 0;
            if unreferenced && (page.active_callers == 0 || retire_active_bug) {
                page.state = CodePageState::Retired;
                batch.telemetry.retired_pages += 1;
                batch.push_reserved(PatchAction::RetireCodePage {
                    page_id: page.page_id,
                    gen_epoch: page.gen_epoch,
                });
            }
        }
    }

    /// Phase 1 (pure `&self` validation): verify EVERY function signature, transitive inlined
    /// caller, state layout diff, active borrow, and asset registration in `delta`, returning a
    /// [`StagedReload`] with ZERO mutation to `self`.
    pub fn prepare_reload(
        &self,
        delta: &ReloadDelta<A>,
        converters: &impl ConverterRegistry,
        alloc: A,
    ) -> Result<StagedReload<A>, HotReloadRefused>
    where
        Arc<(), A>: Clone,
    {
        self.prepare_reload_planted(delta, converters, alloc, NoPlant)
    }

    /// [`Self::prepare_reload`] with a planted-bug control seam (rule 43).
    pub fn prepare_reload_planted(
        &self,
        delta: &ReloadDelta<A>,
        converters: &impl ConverterRegistry,
        alloc: A,
        plant: impl Planted<HotPatchPlant>,
    ) -> Result<StagedReload<A>, HotReloadRefused>
    where
        Arc<(), A>: Clone,
    {
        let next_epoch = self.current_epoch.next();
        if next_epoch == self.current_epoch {
            return Err(HotReloadRefused::bound_exceeded("generation", usize::MAX));
        }
        let mut new_page_bytes = 0usize;
        let has_fn_patches = !delta.fn_patches.is_empty();

        if has_fn_patches && self.pages.len() >= self.limits.max_pages {
            return Err(HotReloadRefused::bound_exceeded("code pages", self.limits.max_pages));
        }

        let new_page_id = if has_fn_patches { Some(PageId(self.next_page_id)) } else { None };
        let erased = Erased::new(alloc);
        let storage = erased.handle();
        let mut planned_swaps = crate::scratch(storage);
        let mut swap_callees = crate::scratch(storage);
        with alloc = storage { planned_swaps.try_reserve_exact(delta.fn_patches.len().min(64)) }?;

        // 1. Validate EVERY edited function's slot & `FnSigHash` ABI match.
        let mut edited_slots = LinearGuard::new(cap::BTreeSet::new(), |set| set.drop_with(storage));
        for patch in delta.fn_patches() {
            let inserted = with alloc = storage { edited_slots.try_insert(patch.slot_id) }
                .map_err(|r| HotReloadRefused::Alloc(r.why))?;
            if !inserted {
                return Err(HotReloadRefused::bound_exceeded("duplicate slot update", 1));
            }
            let patch_callees = delta.fn_patch_callees(patch)?;
            if patch_callees.len() > self.limits.max_inlined_callees_per_slot {
                return Err(HotReloadRefused::bound_exceeded(
                    "inlined callees",
                    self.limits.max_inlined_callees_per_slot,
                ));
            }
            let Some(&slot_idx) = self.slot_indices.get(&patch.slot_id) else {
                return Err(HotReloadRefused::SlotNotRegistered { slot_id: patch.slot_id });
            };
            let Some(live) = self.slots.get(slot_idx) else {
                return Err(HotReloadRefused::SlotNotRegistered { slot_id: patch.slot_id });
            };

            let live_name = self.slot_name(live)?;
            if live.sig_hash != patch.sig_hash && !plant.has(HotPatchPlant::SkipFnSigCheck) {
                return Err(HotReloadRefused::signature_changed(
                    live_name,
                    live.sig_hash,
                    patch.sig_hash,
                ));
            }

            new_page_bytes = new_page_bytes.checked_add(patch.code_bytes_len).ok_or_else(|| {
                HotReloadRefused::LayoutSizeOverflow {
                    type_name: TextHead::of(live_name),
                }
            })?;

            let callees_start = swap_callees.len();
            with alloc = storage { swap_callees.try_extend_from_slice(patch_callees) }?;
            let callees_end = swap_callees.len();

            let dst_page = new_page_id
                .ok_or_else(|| HotReloadRefused::bound_exceeded("missing patch page", 0))?;
            with alloc = storage {
                planned_swaps
                    .try_push(StagedFnSwap {
                        slot_idx,
                        slot_id: patch.slot_id,
                        old_page: live.page_id,
                        new_page: dst_page,
                        code_hash: patch.code_hash,
                        sig_hash: patch.sig_hash,
                        callees_start,
                        callees_end,
                    })
                    .map_err(|r| HotReloadRefused::Alloc(r.why))?;
            }
        }

        // 2. Verify transitive inlined-callee invalidation: if any edited slot `C` was inlined
        // into another live slot `Caller`, `Caller` MUST also be updated in this atomic batch!
        if has_fn_patches && !plant.has(HotPatchPlant::SkipInlinedCallerCheck) {
            for live in self.slots.as_slice() {
                if edited_slots.contains(&live.slot_id) {
                    continue;
                }
                for &inlined in self.slot_inlined_callees(live)? {
                    if edited_slots.contains(&inlined) {
                        return Err(HotReloadRefused::StaleInlinedCaller {
                            caller_fn: TextHead::of(self.slot_name(live)?),
                            callee_slot: inlined,
                        });
                    }
                }
            }
        }

        // 3. Validate EVERY `#[hot_state]` layout update via `diff_raw_layout` before mutating.
        let mut planned_migrations = crate::scratch(storage);
        with alloc = storage {
            planned_migrations.try_reserve_exact(delta.state_updates.len().min(64))
        }?;
        let mut edited_states = LinearGuard::new(cap::BTreeSet::new(), |set| set.drop_with(storage));
        for upd in delta.state_updates.as_slice() {
            let inserted = with alloc = storage { edited_states.try_insert(upd.state_id) }
                .map_err(|r| HotReloadRefused::Alloc(r.why))?;
            if !inserted {
                return Err(HotReloadRefused::bound_exceeded("duplicate state update", 1));
            }
            let Some(live_state) = self.state(upd.state_id) else {
                return Err(HotReloadRefused::StateNotRegistered { state_id: upd.state_id });
            };
            if live_state.active_borrows > 0 {
                return Err(HotReloadRefused::ActiveBorrowConflict {
                    type_name: TextHead::of(live_state.layout.name()),
                    active_borrows: live_state.active_borrows,
                });
            }
            let plan = diff_raw_layout_planted(
                &live_state.layout,
                &upd.new_layout,
                converters,
                alloc,
                plant,
            )?;
            let new_layout = upd.new_layout.try_clone_in(alloc)?;
            with alloc = storage {
                planned_migrations
                    .try_push((upd.state_id, plan, new_layout))
                    .map_err(|r| HotReloadRefused::Alloc(r.why))?;
            }
        }

        // 4. Validate EVERY `ShaderAsset` / `ComptimeBlob` update.
        let mut planned_blobs = crate::scratch(storage);
        with alloc = storage { planned_blobs.try_reserve_exact(delta.blob_updates.len().min(64)) }?;
        let mut edited_assets = LinearGuard::new(cap::BTreeSet::new(), |set| set.drop_with(storage));
        for upd in delta.blob_updates.as_slice() {
            let inserted = with alloc = storage { edited_assets.try_insert(upd.asset_id) }
                .map_err(|r| HotReloadRefused::Alloc(r.why))?;
            if !inserted {
                return Err(HotReloadRefused::bound_exceeded("duplicate asset update", 1));
            }
            let Some(live_asset) = self.asset(upd.asset_id) else {
                return Err(HotReloadRefused::AssetNotRegistered { asset_id: upd.asset_id });
            };
            with alloc = storage {
                planned_blobs
                    .try_push((upd.asset_id, live_asset.content_hash, upd.new_hash))
                    .map_err(|r| HotReloadRefused::Alloc(r.why))?;
            }
        }

        let owner = self.owner.as_ref()
            .ok_or_else(|| HotReloadRefused::bound_exceeded("ownerless staged reload", 0))?;
        Ok(StagedReload {
            owner: Arc::clone(owner),
            expected_epoch: self.current_epoch,
            next_epoch,
            storage: alloc,
            planned_migrations: LinearGuard::dismiss(planned_migrations),
            planned_swaps: LinearGuard::dismiss(planned_swaps),
            swap_callees: LinearGuard::dismiss(swap_callees),
            planned_blobs: LinearGuard::dismiss(planned_blobs),
            new_page_id,
            new_page_bytes,
        })
    }

    /// Commit a stage without state updates. For state updates, supply buffers to
    /// [`Self::commit_staged_with_migrations`].
    pub fn commit_staged(
        &mut self,
        staged: StagedReload<A>,
        alloc: A,
    ) -> Result<HotPatchBatch<A>, HotReloadRefused> {
        self.commit_staged_planted(staged, alloc, NoPlant)
    }

    /// [`Self::commit_staged`] with a planted-bug control seam (rule 43).
    pub fn commit_staged_planted(
        &mut self,
        staged: StagedReload<A>,
        alloc: A,
        plant: impl Planted<HotPatchPlant>,
    ) -> Result<HotPatchBatch<A>, HotReloadRefused> {
        self.commit_batch(staged, &mut [], AlignmentPolicy::Strict, &mut PodOnlyHooks, alloc, plant)
    }

    /// Supply one (state ID, old bytes, fresh destination) per state update in delta order.
    /// Exclusive slices prevent two migrations from dropping the same source fields.
    /// Failure leaves old values live and rolls back constructed destination fields.
    /// On success only the new values are live, and the batch records the completed migrations.
    pub fn commit_staged_with_migrations(
        &mut self,
        staged: StagedReload<A>,
        buffers: &mut [(StateId, &mut [u8], &mut [u8])],
        policy: AlignmentPolicy,
        hooks: &mut impl RawMigrationHooks,
        alloc: A,
    ) -> Result<HotPatchBatch<A>, HotReloadRefused> {
        self.commit_batch(staged, buffers, policy, hooks, alloc, NoPlant)
    }

    fn commit_batch(
        &mut self,
        mut staged: StagedReload<A>,
        buffers: &mut [(StateId, &mut [u8], &mut [u8])],
        policy: AlignmentPolicy,
        hooks: &mut impl RawMigrationHooks,
        alloc: A,
        plant: impl Planted<HotPatchPlant>,
    ) -> Result<HotPatchBatch<A>, HotReloadRefused> {
        if !self.owner.as_ref().is_some_and(|live| Arc::ptr_eq(live, &staged.owner)) {
            return Err(HotReloadRefused::bound_exceeded("foreign staged reload", 0));
        }
        if staged.expected_epoch != self.current_epoch {
            return Err(HotReloadRefused::bound_exceeded("stale staged epoch", 0));
        }

        // Registration and borrowing do not advance the epoch. A new slot may inline a
        // patched function, and a state may have become borrowed since preparation.
        let erased = Erased::new(self.alloc);
        let new_page = if let Some(page_id) = staged.new_page_id {
            if page_id != PageId(self.next_page_id) {
                return Err(HotReloadRefused::bound_exceeded("stale staged slot table", 0));
            }
            with alloc = erased.handle() { self.pages.try_reserve(1) }?;
            let Ok(slot_refs) = u32::try_from(staged.planned_swaps.len()) else {
                return Err(HotReloadRefused::bound_exceeded("page slot references", usize::MAX));
            };
            let successor = self.next_page_id.checked_add(1)
                .ok_or_else(|| HotReloadRefused::bound_exceeded("page id", usize::MAX))?;
            Some((page_id, slot_refs, successor))
        } else {
            None
        };
        for (state_id, _, _) in staged.planned_migrations.as_slice() {
            let live = self.state(*state_id)
                .ok_or(HotReloadRefused::StateNotRegistered { state_id: *state_id })?;
            if live.active_borrows != 0 {
                return Err(HotReloadRefused::ActiveBorrowConflict {
                    type_name: TextHead::of(live.layout.name()),
                    active_borrows: live.active_borrows,
                });
            }
        }

        // Each swap can unlink at most one old page. Reserve the entire batch before
        // changing a page, slot, layout or asset, including any prior pending retirements.
        let next_epoch = staged.next_epoch;
        let capacity = staged.planned_swaps.len().checked_mul(2)
            .and_then(|n| n.checked_add(usize::from(staged.new_page_id.is_some())))
            .and_then(|n| n.checked_add(staged.planned_migrations.len()))
            .and_then(|n| n.checked_add(staged.planned_blobs.len()))
            .and_then(|n| n.checked_add(self.pending_pages()))
            .ok_or_else(|| HotReloadRefused::bound_exceeded("patch actions", usize::MAX))?;
        let mut batch = HotPatchBatch::try_new(capacity, next_epoch, alloc)?;
        let callee_base = self.inlined_callees.len();
        with alloc = erased.handle() { self.inlined_callees.try_reserve(staged.swap_callees.len()) }?;
        let retire_active_bug = plant.has(HotPatchPlant::RetireActiveCodePage);

        // The exclusive session borrow spans verification, hook execution and publication.
        // Once the batch starts dropping old fields, only reserved, infallible writes remain.
        migrate_raw_batch(staged.planned_migrations.as_slice(), buffers, policy, hooks)?;

        // 1. Emit `MapCodePage` FIRST before any slot points at it.
        if let Some((page_id, slot_refs, successor)) = new_page {
            self.next_page_id = successor;
            with alloc = erased.handle() {
                self.pages.push(CodePageMeta {
                    page_id,
                    gen_epoch: next_epoch,
                    code_bytes_len: staged.new_page_bytes,
                    state: CodePageState::Active,
                    active_callers: 0,
                    slot_ref_count: slot_refs,
                });
            }
            batch.push_reserved(PatchAction::MapCodePage {
                page_id,
                gen_epoch: next_epoch,
                code_bytes_len: staged.new_page_bytes,
            });
        }

        // 2. Emit `MigrateState` BEFORE swapping slots that expect the new struct layout.
        let mut states_migrated = 0usize;
        // Pop owned plans in delta order without shifting the remaining records on every step.
        staged.planned_migrations.as_mut_slice().reverse();
        while let Some((state_id, plan, new_layout)) = staged.planned_migrations.pop() {
            if let Some(live_state) =
                self.state_indices.get(&state_id).and_then(|&i| self.states.get_mut(i))
            {
                live_state.layout = new_layout;
                live_state.gen_epoch = next_epoch;
            }
            states_migrated += 1;
            batch.push_reserved(PatchAction::MigrateState { state_id, plan });
        }

        // 3. Emit `SwapSlotAtomic` and decrement old page reference counts.
        let mut fns_swapped = 0usize;
        with alloc = erased.handle() {
            self.inlined_callees.extend_from_slice(staged.swap_callees.as_slice());
        }
        for swap in staged.planned_swaps.as_slice() {
            if let Some(live_slot) = self.slots.get_mut(swap.slot_idx) {
                live_slot.page_id = swap.new_page;
                live_slot.code_hash = swap.code_hash;
                live_slot.sig_hash = swap.sig_hash;
                live_slot.gen_epoch = next_epoch;
                live_slot.callees_start = callee_base + swap.callees_start;
                live_slot.callees_end = callee_base + swap.callees_end;
            }
            if let Some(old_meta) =
                swap.old_page.index().and_then(|i| self.pages.get_mut(i))
            {
                old_meta.slot_ref_count -= 1;
                if old_meta.slot_ref_count == 0 && old_meta.state == CodePageState::Active {
                    old_meta.state = CodePageState::PendingRetire;
                }
            }
            fns_swapped += 1;
            batch.push_reserved(PatchAction::SwapSlotAtomic {
                slot_id: swap.slot_id,
                old_page: swap.old_page,
                new_page: swap.new_page,
                code_hash: swap.code_hash,
                sig_hash: swap.sig_hash,
                gen_epoch: next_epoch,
            });
        }

        // 4. Emit `UpdateComptimeBlob`.
        let mut blobs_updated = 0usize;
        for &(asset_id, old_hash, new_hash) in staged.planned_blobs.as_slice() {
            if let Some(live_asset) =
                self.asset_indices.get(&asset_id).and_then(|&i| self.assets.get_mut(i))
            {
                live_asset.content_hash = new_hash;
                live_asset.gen_epoch = next_epoch;
            }
            blobs_updated += 1;
            batch.push_reserved(PatchAction::UpdateComptimeBlob {
                asset_id,
                old_hash,
                new_hash,
                gen_epoch: next_epoch,
            });
        }

        // 5. Reclaim any quiescent unlinked code pages (`slot_ref_count == 0 && active_callers == 0`).
        self.append_retirements(&mut batch, retire_active_bug);
        self.current_epoch = next_epoch;
        batch.telemetry.fns_swapped = fns_swapped;
        batch.telemetry.states_migrated = states_migrated;
        batch.telemetry.blobs_updated = blobs_updated;
        Ok(batch)
    }

    /// Single-step transactional reload for functions and assets. Deltas with state updates
    /// require [`Self::prepare_reload`] and [`Self::commit_staged_with_migrations`].
    pub fn plan_reload(
        &mut self,
        delta: &ReloadDelta<A>,
        converters: &impl ConverterRegistry,
        alloc: A,
    ) -> Result<HotPatchBatch<A>, HotReloadRefused>
    where
        Arc<(), A>: Clone,
    {
        self.plan_reload_planted(delta, converters, alloc, NoPlant)
    }

    /// [`Self::plan_reload`] with a planted-bug control seam (rule 43 `dst-not-review`).
    pub fn plan_reload_planted(
        &mut self,
        delta: &ReloadDelta<A>,
        converters: &impl ConverterRegistry,
        alloc: A,
        plant: impl Planted<HotPatchPlant>,
    ) -> Result<HotPatchBatch<A>, HotReloadRefused>
    where
        Arc<(), A>: Clone,
    {
        // Planted bug: prematurely mutate live slot hashes BEFORE validating state layouts!
        if plant.has(HotPatchPlant::MutateSlotsOnFailedReload) {
            for patch in delta.fn_patches() {
                if let Some(live) =
                    self.slot_indices.get(&patch.slot_id).and_then(|&i| self.slots.get_mut(i))
                {
                    live.code_hash = patch.code_hash;
                }
            }
        }
        let staged = self.prepare_reload_planted(delta, converters, alloc, plant)?;
        self.commit_staged_planted(staged, alloc, plant)
    }
}
