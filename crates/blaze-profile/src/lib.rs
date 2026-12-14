//! `blaze-profile`: Post-Nix Universal Content-Addressed Tool Profile, Atomic Generation
//! Manager, Per-Directory Pinning, Reachability GC & Cross-App Function-Level `CodeRecord`
//! Deduplication Engine.
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, zero external dependencies,
//! explicit allocation, zero symlink forests, identical across Linux, macOS, and Windows:
//!
//! 1. **[`dedup`] (`SharedCodeRegistry`, `AppManifest`, `CodeRecordRef`, `DedupStats`)**:
//!    Content-addressed function-level `CodeRecord` store keyed by
//!    the full [`CodeRecordIdentity`]. Verifies every payload digest once on install
//!    (never re-hashed on launch) and deduplicates identical compiled pages across all installed
//!    apps into shared read-only [`SharedPageId`] handles.
//! 2. **[`generation`] (`GenerationLog`, `Generation`, `GenerationId`, `DirectoryPin`)**:
//!    Persistent authenticated radix tree sharing unchanged branches across generations.
//!    Rollback and switching select an existing root. Command resolution checks canonical
//!    ancestor directories for pins before consulting the active generation.
//! 3. **[`gc`] (`compute_reclaim_plan`, `apply_reclaim_plan`, `ReclaimPlan`, `ReclaimReport`)**:
//!    Reachability GC marking all `CodeRecord`s reachable from the active generation, pinned
//!    generations, and active directory pins, reclaiming dead generations/apps/pages cleanly while
//!    never deleting any `CodeRecord` still referenced by any surviving app.
//! 4. **[`wire`] (`encode_profile`, `decode_profile`, `BZEX01`)**:
//!    The authenticated profile contract binds generation deltas, application roots and
//!    page identities to the shared extent table.
//! 5. **[`heat`]** selects the shortest ranked prefix meeting a coverage target,
//!    stopping early if the symbol budget runs out.
//!    The scratch tree stores no allocator. The compact hot set owns its allocation for
//!    use after the scratch brand expires.

#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(
    blaze::sans_io_core,
    blaze::std_use,
    blaze::implicit_allocator,
    blaze::process_static,
    blaze::as_cast
)]

pub mod dedup;
pub mod gc;
pub mod generation;
pub mod heat;
pub mod wire;

#[cfg(test)]
mod tests;

use core::alloc::Allocator;

use blaze_own::{BrandedAlloc, DropWith};

pub use dedup::{
    AUXILIARY_CHIP, SEGMENT_CHIP, AppHash, AppManifest, AppManifestView, CodeRecordContext, CodeRecordHash,
    CodeRecordIdentity, CodeRecordInput, CodeRecordRef,
    DedupStats, DefHash, GenerationHash, MAX_CODE_RECORD_BYTES, MAX_MONO_ARGS_LEN, MAX_NAME_LEN,
    PageColumns, PageMeta, ProfileDigest, ProfileError, SharedCodeRegistry,
    SharedPageId, SlabSpan, VerifiedCodePage, compute_app_hash, compute_code_record_hash,
    compute_def_hash, record_payload_digest,
};
pub use gc::{GcPolicy, ReclaimPlan, ReclaimReport, apply_reclaim_plan, compute_reclaim_plan};
pub use generation::{
    CommandBinding, DirectoryPin, Generation, GenerationId, GenerationLog, MAX_PATH_LEN,
    ResolutionSource, ResolvedCommand, canonicalize_dir_path, empty_generation_hash,
};
pub use heat::{
    HeatError, PARETO_DEFAULT_COVERAGE_DEN, PARETO_DEFAULT_COVERAGE_NUM, ParetoConfig, ParetoHotSet,
    ParetoStats, SymbolKey, WeightedPatriciaTree, WeightedSymbol,
};
pub use wire::{
    DecodedProfile, EncodedProfile, MAX_WIRE_APPS, MAX_WIRE_BINDINGS_PER_GEN, MAX_WIRE_DIR_PINS,
    MAX_WIRE_GENERATIONS, MAX_WIRE_PAGES, MAX_WIRE_PAYLOAD_BYTES, MAX_WIRE_REFS_PER_APP,
    decode_profile, encode_profile,
};

/// Unified Post-Nix profile store binding [`SharedCodeRegistry`] and [`GenerationLog`] under
/// referential integrity invariants (no generation binding or directory pin may ever reference an
/// uninstalled [`AppHash`]).
#[blaze::linear]
pub struct ProfileStore<'id> {
    registry: SharedCodeRegistry<'id>,
    generations: GenerationLog<'id>,
}

impl Default for ProfileStore<'_> {
    fn default() -> Self {
        Self::new()
    }
}

impl<'id> ProfileStore<'id> {
    /// Creates an empty profile store with zero allocations.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self { registry: SharedCodeRegistry::new(), generations: GenerationLog::new() }
    }

    #[inline]
    pub(crate) const fn from_parts(
        registry: SharedCodeRegistry<'id>,
        generations: GenerationLog<'id>,
    ) -> Self {
        Self { registry, generations }
    }

    #[inline]
    #[must_use]
    pub const fn registry(&self) -> &SharedCodeRegistry<'id> {
        &self.registry
    }

    #[inline]
    #[must_use]
    pub const fn generations(&self) -> &GenerationLog<'id> {
        &self.generations
    }

    /// Installs an app manifest and deduplicates its verified `CodeRecord`s.
    pub fn install_app<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        app_name: &str,
        target_triple: &str,
        records: &[CodeRecordInput<'_>],
    ) -> Result<AppHash, ProfileError> {
        self.registry
            .install_app(alloc, app_name, target_triple, records)
    }

    /// Atomically promotes `command_name -> app_hash` into `gen N+1` and flips `active_gen`.
    ///
    /// Fails loudly with [`ProfileError::AppNotFound`] if `app_hash` is not installed.
    pub fn promote<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        command_name: &str,
        app_hash: AppHash,
    ) -> Result<GenerationId, ProfileError> {
        if !self.registry.contains_app(&app_hash) {
            return Err(ProfileError::AppNotFound { app_hash });
        }
        self.generations.promote(alloc, command_name, app_hash)
    }

    /// Atomically promotes multiple `(command_name, app_hash)` updates into `gen N+1`.
    pub fn promote_batch<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        updates: &[(&str, AppHash)],
    ) -> Result<GenerationId, ProfileError> {
        for &(_, app_hash) in updates {
            if !self.registry.contains_app(&app_hash) {
                return Err(ProfileError::AppNotFound { app_hash });
            }
        }
        self.generations.promote_batch(alloc, updates)
    }

    /// Atomically creates `gen N+1` with `command_name` removed and flips `active_gen`.
    pub fn remove_command<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        command_name: &str,
    ) -> Result<GenerationId, ProfileError> {
        self.generations.remove_command(alloc, command_name)
    }

    /// Atomically selects the parent generation.
    pub fn rollback(&mut self) -> Result<GenerationId, ProfileError> {
        self.generations.rollback()
    }

    /// Atomically selects a surviving generation.
    pub fn switch_generation(&mut self, id: GenerationId) -> Result<(), ProfileError> {
        self.generations.switch_to(id)
    }

    /// Pins generation `id` so GC retains it and all its reachable apps and `CodeRecord`s.
    pub fn pin_generation(&mut self, id: GenerationId) -> Result<(), ProfileError> {
        self.generations.pin_generation(id)
    }

    /// Unpins generation `id`.
    pub fn unpin_generation(&mut self, id: GenerationId) -> Result<(), ProfileError> {
        self.generations.unpin_generation(id)
    }

    /// Pins `command_name -> app_hash` for directory `dir` (and its descendants).
    ///
    /// Rejects uninstalled apps and rejects path traversal (`..`, `.`, NUL, relative paths).
    pub fn pin_directory<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        dir: &str,
        command_name: &str,
        app_hash: AppHash,
    ) -> Result<(), ProfileError> {
        if !self.registry.contains_app(&app_hash) {
            return Err(ProfileError::AppNotFound { app_hash });
        }
        self.generations
            .pin_directory(alloc, dir, command_name, app_hash)
    }

    /// Removes a per-directory override for `(dir, command_name)`.
    pub fn unpin_directory<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        dir: &str,
        command_name: &str,
    ) -> Result<bool, ProfileError> {
        self.generations.unpin_directory(alloc, dir, command_name)
    }

    /// Resolves `command_name` from `cwd`, walking ancestor directory pins before falling back to
    /// `active_gen`. Rejects path traversal.
    pub fn resolve_command<A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
        cwd: &str,
        command_name: &str,
    ) -> Result<Option<ResolvedCommand>, ProfileError> {
        self.generations.resolve_command(alloc, cwd, command_name)
    }

    /// Zero-allocation fast path resolving `command_name` from an already-canonical path.
    pub fn resolve_command_canonical(
        &self,
        canonical_cwd: &str,
        command_name: &str,
    ) -> Result<Option<ResolvedCommand>, ProfileError> {
        self.generations
            .resolve_command_canonical(canonical_cwd, command_name)
    }

    /// Exact cross-app deduplication statistics.
    #[inline]
    #[must_use]
    pub fn dedup_stats(&self) -> DedupStats {
        self.registry.dedup_stats()
    }

    /// Pure reachability mark phase computing the exact [`ReclaimPlan`].
    pub fn plan_gc<A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
        policy: GcPolicy,
    ) -> Result<ReclaimPlan<'id>, ProfileError> {
        compute_reclaim_plan(alloc, &self.registry, &self.generations, policy)
    }

    /// Applies a verified [`ReclaimPlan`], reclaiming dead generations, dead apps, and
    /// unreferenced `CodeRecord` pages while compacting the physical payload slab.
    pub fn apply_gc<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        plan: &ReclaimPlan<'id>,
    ) -> Result<ReclaimReport, ProfileError> {
        apply_reclaim_plan(alloc, &mut self.registry, &mut self.generations, plan)
    }

    /// Encodes the full profile store into a canonical `BZEX01` binary image.
    pub fn encode_wire<A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<EncodedProfile<'id>, ProfileError> {
        encode_profile(alloc, &self.registry, &self.generations)
    }

    /// Decodes and verifies a `BZEX01` wire image into a [`DecodedProfile`].
    pub fn decode_wire<A: Allocator>(
        alloc: &BrandedAlloc<'id, A>,
        wire: &[u8],
    ) -> Result<DecodedProfile<'id>, ProfileError> {
        decode_profile(alloc, wire)
    }

    /// Frees both the code registry and generation log back to `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.generations.free(alloc);
        self.registry.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for ProfileStore<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}
