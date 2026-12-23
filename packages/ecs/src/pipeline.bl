//! Phased Flecs 4.2 system pipeline and deterministic conflict-free parallel batch scheduler
//! (zero `<A: Allocator>`, 100% `using alloc: Alloc<'_>` + `#[blaze::linear]`).

use blaze_own::cap::{self, BTreeMap};
use blaze_own::{Alloc, DropWith};

use super::error::EcsError;
use super::fetch::QueryFetch;
use super::guarded::{dismiss, guard, push_linear};
use super::id::Id;
use super::world::World;

/// Canonical Flecs 4.2 execution phases in deterministic tick order.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Phase {
    OnLoad,
    PostLoad,
    PreUpdate,
    OnUpdate,
    OnValidate,
    PostUpdate,
    PreStore,
    OnStore,
}

impl Phase {
    /// All eight canonical phases in exact execution order.
    pub const ALL: [Self; 8] = [
        Self::OnLoad,
        Self::PostLoad,
        Self::PreUpdate,
        Self::OnUpdate,
        Self::OnValidate,
        Self::PostUpdate,
        Self::PreStore,
        Self::OnStore,
    ];

    /// Human-readable phase name.
    #[inline]
    pub const fn name(self) -> &'static str {
        match self {
            Self::OnLoad => "OnLoad",
            Self::PostLoad => "PostLoad",
            Self::PreUpdate => "PreUpdate",
            Self::OnUpdate => "OnUpdate",
            Self::OnValidate => "OnValidate",
            Self::PostUpdate => "PostUpdate",
            Self::PreStore => "PreStore",
            Self::OnStore => "OnStore",
        }
    }
}

/// System execution function operating on a [`World`] with an explicit [`Alloc`].
pub type SystemFn = for<'w> fn(&mut World<'w>, Alloc<'w>) -> Result<(), EcsError>;

/// System descriptor declaring its phase, read/write [`Id`] sets, and step function.
/// Zero stored allocator bytes.
#[blaze::linear]
pub struct SystemDesc {
    pub name: &'static str,
    pub phase: Phase,
    pub reads: cap::Vec<Id>,
    pub writes: cap::Vec<Id>,
    pub step: SystemFn,
}

impl SystemDesc {
    /// Construct a new system descriptor with zero allocations.
    #[inline]
    pub const fn new(name: &'static str, phase: Phase, step: SystemFn) -> Self {
        Self { name, phase, reads: cap::Vec::new(), writes: cap::Vec::new(), step }
    }

    /// Declare that this system reads `id`.
    pub fn read(#[blaze::consumes] mut self, id: Id) -> Result<Self, EcsError>
    using alloc: Alloc<'_> {
        if let Err(r) = self.reads.try_push(id) {
            self.free();
            return Err(EcsError::Alloc(r.why));
        }
        Ok(self)
    }

    /// Declare that this system writes `id`.
    pub fn write(#[blaze::consumes] mut self, id: Id) -> Result<Self, EcsError>
    using alloc: Alloc<'_> {
        if let Err(r) = self.writes.try_push(id) {
            self.free();
            return Err(EcsError::Alloc(r.why));
        }
        Ok(self)
    }

    /// Validate that this system does not declare self-conflicting access.
    pub fn validate(&self) -> Result<(), EcsError> {
        let mut writes = self.writes.as_slice();
        while let Some((&w, rest)) = writes.split_first() {
            if rest.contains(&w) || self.reads.as_slice().contains(&w) {
                return Err(EcsError::SystemAccessConflict { system: self.name, id: w });
            }
            writes = rest;
        }
        Ok(())
    }

    /// Return `true` iff `self` and `other` have zero read/write or write/write conflicts.
    pub fn access_disjoint(&self, other: &Self) -> bool {
        let self_w = self.writes.as_slice();
        let self_r = self.reads.as_slice();
        let other_w = other.writes.as_slice();
        let other_r = other.reads.as_slice();
        !self_w.iter().any(|w| other_w.contains(w) || other_r.contains(w))
            && !other_w.iter().any(|w| self_r.contains(w))
    }

    /// Free all backing buffers via `using alloc: Alloc<'_>`.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }
}

impl<C: crate::guarded::Release> DropWith<C> for SystemDesc {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: C) {
        let Self { reads, writes, .. } = self;
        cx.buffer(reads);
        cx.buffer(writes);
    }
}

/// One conflict-free batch of system indices (slice range into [`Batches::systems`]).
#[cfg_attr(not(blaze), derive(Clone, Copy, PartialEq, Eq))]
pub struct Batch {
    pub start: usize,
    pub end: usize,
}

impl Batch {
    /// Number of systems in this batch.
    #[inline]
    pub const fn len(&self) -> usize {
        self.end.saturating_sub(self.start)
    }

    /// Whether this batch is empty.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.start >= self.end
    }
}

/// Scheduled batches for a single [`Phase`] (slice range into [`Batches::batches`]).
#[cfg_attr(not(blaze), derive(Clone, Copy, PartialEq, Eq))]
pub struct PhaseSchedule {
    pub phase: Phase,
    pub batch_start: usize,
    pub batch_end: usize,
}

impl PhaseSchedule {
    /// Number of batches in this phase.
    #[inline]
    pub const fn batch_count(&self) -> usize {
        self.batch_end.saturating_sub(self.batch_start)
    }
}

/// Complete phased schedule returned by [`Pipeline::batches`]: three flat CSR `using alloc`
/// buffers (`phases`, `batches`, `systems`) with zero stored allocator bytes.
#[blaze::linear]
pub struct Batches {
    pub phases: cap::Vec<PhaseSchedule>,
    pub batches: cap::Vec<Batch>,
    pub systems: cap::Vec<usize>,
}

impl Batches {
    /// Borrow the conflict-free batches belonging to `phase`.
    #[inline]
    pub fn phase_batches(&self, phase: &PhaseSchedule) -> &[Batch] {
        self.batches.as_slice().get(phase.batch_start..phase.batch_end).unwrap_or(&[])
    }

    /// Borrow the system indices belonging to `batch`.
    #[inline]
    pub fn batch_systems(&self, batch: &Batch) -> &[usize] {
        self.systems.as_slice().get(batch.start..batch.end).unwrap_or(&[])
    }

    /// Free all backing buffers via the active `using alloc: Alloc<'_>` capability.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }

    /// Consume without deallocating (for O(1) bulk-reclaimed bump arenas).
    #[inline]
    #[blaze::consumes]
    pub fn drop_in_bump(self) {
        let Self { phases, batches, systems } = self;
        phases.drop_in_bump();
        batches.drop_in_bump();
        systems.drop_in_bump();
    }
}

impl<C: crate::guarded::Release> DropWith<C> for Batches {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: C) {
        let Self { phases, batches, systems, .. } = self;
        cx.buffer(phases);
        cx.buffer(batches);
        cx.buffer(systems);
    }
}

/// Phased Flecs 4.2 system pipeline with deterministic conflict-free batch partitioning.
/// Zero stored allocator bytes.
#[blaze::linear]
pub struct Pipeline {
    systems: cap::Vec<SystemDesc>,
}

impl Pipeline {
    /// Create an empty pipeline with zero allocations.
    #[inline]
    pub const fn new() -> Self {
        Self { systems: cap::Vec::new() }
    }

    /// Number of registered systems.
    #[inline]
    pub fn len(&self) -> usize {
        self.systems.len()
    }

    /// Whether the pipeline has zero registered systems.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.systems.is_empty()
    }

    /// Access all registered systems.
    #[inline]
    pub fn systems(&self) -> &[SystemDesc] {
        self.systems.as_slice()
    }

    /// Validate and register a system in the pipeline, returning its index.
    pub fn add_system(&mut self, #[blaze::consumes] desc: SystemDesc) -> Result<usize, EcsError>
    using alloc: Alloc<'_> {
        let desc = guard(desc, alloc);
        desc.0.validate()?;
        let idx = self.systems.len();
        push_linear(&mut self.systems, dismiss(desc))?;
        Ok(idx)
    }

    /// Register a typed query system in `phase`, automatically extracting its `reads` and `writes`
    /// sets via [`QueryFetch::register_access`].
    pub fn add_query<'a, Q: QueryFetch>(
        &mut self,
        world: &mut World<'a>,
        phase: Phase,
        name: &'static str,
        step: SystemFn,
    ) -> Result<usize, EcsError>
    using alloc: Alloc<'a> {
        let mut desc = guard(SystemDesc::new(name, phase, step), alloc);
        {
            let d = &mut desc.0;
            Q::register_access(world, &mut d.reads, &mut d.writes)?;
        }
        self.add_system(dismiss(desc))
    }

    /// Partition every [`Phase`] into deterministic, order-preserving, pairwise conflict-free
    /// parallel batches via `using alloc: Alloc<'_>`.
    pub fn batches(&self) -> Result<Batches, EcsError> using alloc: Alloc<'_> {
        let mut phases = guard(cap::Vec::<PhaseSchedule>::new(), alloc);
        let mut batches = guard(cap::Vec::<Batch>::new(), alloc);
        let mut systems = guard(cap::Vec::<usize>::new(), alloc);
        let mut assigned = guard(cap::Vec::<(usize, usize)>::new(), alloc);

        self.build_batches_into(&mut phases.0, &mut batches.0, &mut systems.0, &mut assigned.0)?;
        Ok(Batches {
            phases: dismiss(phases),
            batches: dismiss(batches),
            systems: dismiss(systems),
        })
    }

    fn build_batches_into(
        &self,
        phases: &mut cap::Vec<PhaseSchedule>,
        batches: &mut cap::Vec<Batch>,
        systems: &mut cap::Vec<usize>,
        assigned: &mut cap::Vec<(usize, usize)>,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'_> {
        for phase in Phase::ALL {
            assigned.clear();
            // Each ID tracks the first batch after its latest writer and
            // after any access. Readers only wait for writers.
            let mut barriers = guard(BTreeMap::<Id, (usize, usize)>::new(), alloc);
            for (sys_idx, sys) in self.systems.as_slice().iter().enumerate() {
                if sys.phase != phase {
                    continue;
                }
                let mut batch = 0usize;
                for id in sys.reads.as_slice() {
                    if let Some(&(after_write, _)) = barriers.0.get(id) {
                        batch = batch.max(after_write);
                    }
                }
                for id in sys.writes.as_slice() {
                    if let Some(&(_, after_access)) = barriers.0.get(id) {
                        batch = batch.max(after_access);
                    }
                }
                // At most one new batch per registered system.
                let limit = self.systems.len();
                if batch >= limit {
                    return Err(EcsError::TraversalBoundExceeded { limit });
                }
                let next = batch + 1;
                for &id in sys.reads.as_slice() {
                    if let Some((_, after_access)) = barriers.0.get_mut(&id) {
                        *after_access = (*after_access).max(next);
                    } else {
                        barriers.0.try_insert(id, (0, next)).map_err(|r| EcsError::Alloc(r.why))?;
                    }
                }
                for &id in sys.writes.as_slice() {
                    barriers.0.try_insert(id, (next, next)).map_err(|r| EcsError::Alloc(r.why))?;
                }
                assigned.try_push((batch, sys_idx)).map_err(|r| EcsError::Alloc(r.why))?;
            }
            if !assigned.is_empty() {
                assigned.as_mut_slice().sort_unstable();
                let batch_start = batches.len();
                let mut current = 0;
                let mut start = systems.len();
                for &(batch, sys_idx) in assigned.as_slice() {
                    if batch != current {
                        batches.try_push(Batch { start, end: systems.len() })
                            .map_err(|r| EcsError::Alloc(r.why))?;
                        current = batch;
                        start = systems.len();
                    }
                    systems.try_push(sys_idx).map_err(|r| EcsError::Alloc(r.why))?;
                }
                batches.try_push(Batch { start, end: systems.len() })
                    .map_err(|r| EcsError::Alloc(r.why))?;
                phases
                    .try_push(PhaseSchedule { phase, batch_start, batch_end: batches.len() })
                    .map_err(|r| EcsError::Alloc(r.why))?;
            }
        }
        Ok(())
    }

    /// Execute one full tick across all canonical phases and batches in deterministic order.
    pub fn run_tick<'a>(&self, world: &mut World<'a>) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let schedule = guard(self.batches()?, alloc);
        for phase_sched in schedule.0.phases.as_slice() {
            for batch in schedule.0.phase_batches(phase_sched) {
                for &sys_idx in schedule.0.batch_systems(batch) {
                    if let Some(sys) = self.systems.as_slice().get(sys_idx) {
                        (sys.step)(world, alloc)?;
                    }
                }
            }
        }
        Ok(())
    }

    /// Free all registered system descriptors via `using alloc: Alloc<'_>`.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }
}

impl<C: crate::guarded::Release> DropWith<C> for Pipeline {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: C) {
        let Self { systems, .. } = self;
        cx.elements(systems);
    }
}

#[cfg(test)]
#[test]
fn repeated_writes_report_the_first_conflicting_id() -> Result<(), EcsError> {
    blaze_own::testing::with_arena(|arena| {
        with alloc = arena.alloc() {
            let a = Id::Component(crate::id::ComponentId(1));
            let b = Id::Component(crate::id::ComponentId(2));
            let system = SystemDesc::new("duplicate", Phase::OnUpdate, |_, _| Ok(()))
                .write(a)?.write(b)?.write(b)?.write(a)?;
            let desc = guard(system, alloc);
            assert_eq!(
                desc.0.validate(),
                Err(EcsError::SystemAccessConflict { system: "duplicate", id: a })
            );
        }
        Ok(())
    })
}
