//! Reachability garbage collector for profile generations, apps, and deduplicated `CodeRecord`s.
//!
//! Marks every `CodeRecord` reachable from:
//! - the active generation (`active_gen`),
//! - any explicitly pinned generations (`g.pinned == true`),
//! - up to `policy.keep_recent_ancestors` parent links from `active_gen`, and
//! - every active per-directory pin (`dir_pins`),
//!
//! then computes an immutable, deterministically sorted [`ReclaimPlan`] and executes reclamation
//! while strictly refusing to delete any `CodeRecord`, `AppManifest`, or `Generation` still
//! protected by any surviving root or retention policy.

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_hash::{BuildKeyHasher, UnmanagedMap};
use blaze_own::{Brand, BrandedAlloc, DropWith, Erased, LinearGuard, cap::Vec};

use crate::dedup::{AppHash, CodeRecordHash, ProfileError, SharedCodeRegistry};
use crate::generation::{GenerationId, GenerationLog};

/// Retention policy for reachability GC.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct GcPolicy {
    /// Additional ancestor generations along `active_gen`'s parent chain to retain beyond
    /// `active_gen` itself and explicitly pinned generations.
    pub keep_recent_ancestors: u32,
}

impl GcPolicy {
    /// Strict policy retaining ONLY `active_gen`, explicitly pinned generations, and all active
    /// directory pins.
    #[inline]
    #[must_use]
    pub const fn strict() -> Self {
        Self { keep_recent_ancestors: 0 }
    }
}

/// Deterministic, read-only reachability GC plan listing exact dead generations, dead apps, and
/// dead `CodeRecord`s to reclaim under `policy`.
#[blaze::linear]
pub struct ReclaimPlan<'id> {
    pub policy: GcPolicy,
    pub(crate) _brand: Brand<'id>,
    pub(crate) entries: ReclaimEntries,
    pub live_generations_count: u64,
    pub live_apps_count: u64,
    pub live_records_count: u64,
    pub reclaimable_bytes: u64,
}

/// Read-only access keeps a plan's buffers together under their allocator brand.
#[blaze::linear]
pub struct ReclaimEntries {
    pub dead_generations: Vec<GenerationId>,
    pub dead_apps: Vec<AppHash>,
    pub dead_records: Vec<CodeRecordHash>,
}

impl core::ops::Deref for ReclaimPlan<'_> {
    type Target = ReclaimEntries;

    fn deref(&self) -> &ReclaimEntries {
        &self.entries
    }
}

impl<'id> ReclaimPlan<'id> {
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.dead_generations.is_empty()
            && self.dead_apps.is_empty()
            && self.dead_records.is_empty()
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let erased = Erased::new(alloc.alloc());
        self.entries.dead_records.drop_with(erased.handle());
        self.entries.dead_apps.drop_with(erased.handle());
        self.entries.dead_generations.drop_with(erased.handle());
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for ReclaimPlan<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

/// Outcome of applying a [`ReclaimPlan`] to `(SharedCodeRegistry, GenerationLog)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct ReclaimReport {
    pub reclaimed_generations: u64,
    pub reclaimed_apps: u64,
    pub reclaimed_records: u64,
    pub reclaimed_bytes: u64,
}

fn mark_protected_generations<'id, A: Allocator>(
    alloc: &BrandedAlloc<'id, A>,
    log: &GenerationLog<'id>,
    policy: GcPolicy,
    live_gens: &mut UnmanagedMap<'id, GenerationId, (), BuildKeyHasher>,
) -> Result<(), ProfileError> {
    if let Some(mut cur_id) = log.active_generation_id() {
        let mut remaining = policy.keep_recent_ancestors;
        loop {
            if log.get_generation(cur_id).is_none() {
                break;
            }
            live_gens
                .try_insert(alloc, cur_id, ())
                .map_err(|_| ProfileError::AllocFailed)?;
            if remaining == 0 {
                break;
            }
            remaining -= 1;
            match log.get_generation(cur_id).and_then(|g| g.parent) {
                Some(pid) if !live_gens.contains_key(&pid) => cur_id = pid,
                _ => break,
            }
        }
    }

    for g in log.generations() {
        if g.pinned {
            live_gens
                .try_insert(alloc, g.id, ())
                .map_err(|_| ProfileError::AllocFailed)?;
        }
    }
    Ok(())
}

/// Pure read-only reachability mark phase computing the exact [`ReclaimPlan`].
pub fn compute_reclaim_plan<'id, A: Allocator>(
    alloc: &BrandedAlloc<'id, A>,
    registry: &SharedCodeRegistry<'id>,
    log: &GenerationLog<'id>,
    policy: GcPolicy,
) -> Result<ReclaimPlan<'id>, ProfileError> {
    let mut live_gens = LinearGuard::new(
        UnmanagedMap::try_with_capacity_and_hasher_in(
            alloc,
            log.generation_count(),
            BuildKeyHasher::new(),
        )?,
        |m| m.free(alloc),
    );
    mark_protected_generations(alloc, log, policy, &mut live_gens)?;

    let mut live_apps = LinearGuard::new(
        UnmanagedMap::try_with_capacity_and_hasher_in(
            alloc,
            registry.app_count(),
            BuildKeyHasher::new(),
        )?,
        |m| m.free(alloc),
    );
    for g in log.generations() {
        if live_gens.contains_key(&g.id) {
            for binding in g.bindings.as_slice() {
                live_apps
                    .try_insert(alloc, binding.app_hash, ())
                    .map_err(|_| ProfileError::AllocFailed)?;
            }
        }
    }
    for pin in log.directory_pins() {
        live_apps
            .try_insert(alloc, pin.app_hash, ())
            .map_err(|_| ProfileError::AllocFailed)?;
    }

    let mut live_records = LinearGuard::new(
        UnmanagedMap::try_with_capacity_and_hasher_in(
            alloc,
            registry.live_page_count(),
            BuildKeyHasher::new(),
        )?,
        |m| m.free(alloc),
    );
    for manifest in registry.installed_apps() {
        if live_apps.contains_key(&manifest.root_hash) {
            for rec in manifest.view().code_records {
                live_records
                    .try_insert(alloc, rec.record_hash, ())
                    .map_err(|_| ProfileError::AllocFailed)?;
            }
        }
    }

    let erased = Erased::new(alloc.alloc());
    let handle = erased.handle();
    let mut dead_generations = LinearGuard::new(Vec::new(), |v| v.drop_with(handle));
    let mut live_generations_count = 0u64;
    for g in log.generations() {
        if live_gens.contains_key(&g.id) {
            live_generations_count = live_generations_count.saturating_add(1);
        } else {
            with alloc = handle { dead_generations.try_push(g.id)?; }
        }
    }

    let mut dead_apps = LinearGuard::new(Vec::new(), |v| v.drop_with(handle));
    let mut live_apps_count = 0u64;
    for manifest in registry.installed_apps() {
        let app_hash = manifest.root_hash;
        if live_apps.contains_key(&app_hash) {
            live_apps_count = live_apps_count.saturating_add(1);
        } else {
            with alloc = handle { dead_apps.try_push(app_hash)?; }
        }
    }
    dead_apps.as_mut_slice().sort_unstable();

    let mut dead_records = LinearGuard::new(Vec::new(), |v| v.drop_with(handle));
    let mut live_records_count = 0u64;
    let mut reclaimable_bytes = 0u64;
    for (_, rec_hash, byte_len) in registry.live_pages_iter() {
        if live_records.contains_key(&rec_hash) {
            live_records_count = live_records_count.saturating_add(1);
        } else {
            with alloc = handle { dead_records.try_push(rec_hash)?; }
            reclaimable_bytes = reclaimable_bytes.saturating_add(u64::from(byte_len));
        }
    }
    dead_records.as_mut_slice().sort_unstable();

    Ok(ReclaimPlan {
        policy,
        _brand: alloc.brand(),
        entries: ReclaimEntries {
            dead_generations: LinearGuard::dismiss(dead_generations),
            dead_apps: LinearGuard::dismiss(dead_apps),
            dead_records: LinearGuard::dismiss(dead_records),
        },
        live_generations_count,
        live_apps_count,
        live_records_count,
        reclaimable_bytes,
    })
}

/// Applies `plan` to `(registry, log)` after re-verifying against the live state that no entry in
/// `plan` is protected by `active_gen`, `plan.policy.keep_recent_ancestors`, explicitly pinned
/// generations, active directory pins, or any surviving app.
///
/// Atomic on compaction OOM: payload/key slab compaction is pre-allocated before dead pages are
/// unlinked, so an allocation failure leaves no stranded payload bytes.
pub fn apply_reclaim_plan<'id, A: Allocator>(
    alloc: &BrandedAlloc<'id, A>,
    registry: &mut SharedCodeRegistry<'id>,
    log: &mut GenerationLog<'id>,
    plan: &ReclaimPlan<'id>,
) -> Result<ReclaimReport, ProfileError> {
    // 1. Re-compute protected generations under `plan.policy` and refuse deleting any protected gen.
    let mut protected_gens = LinearGuard::new(
        UnmanagedMap::try_with_capacity_and_hasher_in(
            alloc,
            log.generation_count(),
            BuildKeyHasher::new(),
        )?,
        |m| m.free(alloc),
    );
    mark_protected_generations(alloc, log, plan.policy, &mut protected_gens)?;

    let mut dead_gen_set = LinearGuard::new(
        UnmanagedMap::try_with_capacity_and_hasher_in(
            alloc,
            plan.dead_generations.len(),
            BuildKeyHasher::new(),
        )?,
        |m| m.free(alloc),
    );
    for &gid in plan.dead_generations.as_slice() {
        if protected_gens.contains_key(&gid) {
            return Err(ProfileError::CannotReclaimLiveGeneration { id: gid });
        }
        dead_gen_set
            .try_insert(alloc, gid, ())
            .map_err(|_| ProfileError::AllocFailed)?;
    }

    // 2. Validate dead_apps does not touch any app referenced by surviving generations or dir pins.
    let mut dead_app_set = LinearGuard::new(
        UnmanagedMap::try_with_capacity_and_hasher_in(
            alloc,
            plan.dead_apps.len(),
            BuildKeyHasher::new(),
        )?,
        |m| m.free(alloc),
    );
    for &ah in plan.dead_apps.as_slice() {
        dead_app_set
            .try_insert(alloc, ah, ())
            .map_err(|_| ProfileError::AllocFailed)?;
    }

    for g in log.generations() {
        if !dead_gen_set.contains_key(&g.id) {
            for b in g.bindings.as_slice() {
                if dead_app_set.contains_key(&b.app_hash) {
                    return Err(ProfileError::CannotReclaimLiveApp { app_hash: b.app_hash });
                }
            }
        }
    }
    for pin in log.directory_pins() {
        if dead_app_set.contains_key(&pin.app_hash) {
            return Err(ProfileError::CannotReclaimLiveApp { app_hash: pin.app_hash });
        }
    }

    // 3. Validate dead_records does not touch any CodeRecord used by any surviving app.
    let mut dead_rec_set = LinearGuard::new(
        UnmanagedMap::try_with_capacity_and_hasher_in(
            alloc,
            plan.dead_records.len(),
            BuildKeyHasher::new(),
        )?,
        |m| m.free(alloc),
    );
    for &rh in plan.dead_records.as_slice() {
        dead_rec_set
            .try_insert(alloc, rh, ())
            .map_err(|_| ProfileError::AllocFailed)?;
    }
    for manifest in registry.installed_apps() {
        if !dead_app_set.contains_key(&manifest.root_hash) {
            for rec in manifest.view().code_records {
                if dead_rec_set.contains_key(&rec.record_hash) {
                    return Err(ProfileError::CannotReclaimLiveRecord {
                        record_hash: rec.record_hash,
                    });
                }
            }
        }
    }

    // 4. Stage page compaction & free-slot reservation BEFORE mutating log or registry so OOM
    //    cannot leave generations/apps deleted with stranded or orphaned pages.
    let erased = Erased::new(alloc.alloc());
    let handle = erased.handle();
    let brand = alloc;
    let prepared = LinearGuard::new(
        with alloc = handle {
            registry.prepare_page_reclaim(
                brand,
                plan.dead_apps.as_slice(),
                plan.dead_records.as_slice(),
            )?
        },
        |p| p.drop_with(handle),
    );

    // 5. Remove dead generations (fails with zero mutation on OOM; `prepared` drops cleanly).
    let reclaimed_generations = with alloc = handle {
        log.remove_dead_generations(brand, plan.dead_generations.as_slice())?
    };

    // 6. Infallible commit of dead app removal + pre-built compacted page slabs.
    let reclaimed_apps = registry.remove_dead_apps(brand, plan.dead_apps.as_slice());
    let (reclaimed_records, reclaimed_bytes) = with alloc = handle {
        registry.commit_page_reclaim(LinearGuard::dismiss(prepared))
    };

    Ok(ReclaimReport {
        reclaimed_generations,
        reclaimed_apps,
        reclaimed_records,
        reclaimed_bytes,
    })
}
