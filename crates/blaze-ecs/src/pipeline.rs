//! Phased Flecs 4.2 system pipeline and deterministic conflict-free parallel batch scheduler.

use core::alloc::Allocator;

use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, Arena, Bump, DropWith, Erased, Provide, Vec as OwnVec};

use super::error::EcsError;
use super::fetch::QueryFetch;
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

/// System execution function operating on a `World`.
pub type SystemFn<A> = fn(&mut World<A>) -> Result<(), EcsError>;

/// System descriptor declaring its phase, read/write [`Id`] sets, and step function.
pub struct SystemDesc<A: Allocator + Copy + 'static> {
    pub name: &'static str,
    pub phase: Phase,
    pub reads: OwnVec<Id, A>,
    pub writes: OwnVec<Id, A>,
    pub step: SystemFn<A>,
}

impl<A: Allocator + Copy + 'static> SystemDesc<A> {
    /// Construct a new system descriptor in `alloc`.
    #[inline]
    pub fn new_in(name: &'static str, phase: Phase, step: SystemFn<A>, alloc: A) -> Self {
        Self {
            name,
            phase,
            reads: OwnVec::new_in(alloc),
            writes: OwnVec::new_in(alloc),
            step,
        }
    }

    /// Declare that this system reads `id`.
    pub fn read(mut self, id: Id) -> Result<Self, EcsError> {
        self.reads.try_push(id).map_err(|r| EcsError::Alloc(r.why))?;
        Ok(self)
    }

    /// Declare that this system writes `id`.
    pub fn write(mut self, id: Id) -> Result<Self, EcsError> {
        self.writes.try_push(id).map_err(|r| EcsError::Alloc(r.why))?;
        Ok(self)
    }

    /// Validate that this system does not declare self-conflicting access (duplicate write of the
    /// same ID or reading and writing the same ID separately).
    pub fn validate(&self) -> Result<(), EcsError> {
        let writes = self.writes.as_slice();
        for (i, &w) in writes.iter().enumerate() {
            if let Some(rest) = writes.get(i + 1..) {
                if rest.contains(&w) {
                    return Err(EcsError::SystemAccessConflict { system: self.name, id: w });
                }
            }
            if self.reads.as_slice().contains(&w) {
                return Err(EcsError::SystemAccessConflict { system: self.name, id: w });
            }
        }
        Ok(())
    }

    /// Return `true` iff `self` and `other` have zero read/write or write/write conflicts and may
    /// safely execute in parallel within the same batch.
    pub fn access_disjoint(&self, other: &Self) -> bool {
        let self_w = self.writes.as_slice();
        let self_r = self.reads.as_slice();
        let other_w = other.writes.as_slice();
        let other_r = other.reads.as_slice();
        for &w in self_w {
            if other_w.contains(&w) || other_r.contains(&w) {
                return false;
            }
        }
        for &w in other_w {
            if self_r.contains(&w) {
                return false;
            }
        }
        true
    }
}

/// One conflict-free batch of system indices (slice range into [`Batches::systems`]) that can run
/// in parallel. Zero stored allocator bytes.
#[derive(Clone, Copy, PartialEq, Eq)]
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

/// Scheduled batches for a single [`Phase`] (slice range into [`Batches::batches`]). Zero stored
/// allocator bytes.
#[derive(Clone, Copy, PartialEq, Eq)]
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
/// buffers (`phases`, `batches`, `systems`) with zero stored allocator bytes and zero nested
/// `Vec<Vec<T>>`.
#[blaze::linear]
pub struct Batches {
    pub phases: CapVec<PhaseSchedule>,
    pub batches: CapVec<Batch>,
    pub systems: CapVec<usize>,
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
        let Self { phases, batches, systems } = self;
        phases.free();
        batches.free();
        systems.free();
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

impl<'a> DropWith<Alloc<'a>> for Batches {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { phases, batches, systems } = self;
        phases.drop_with(cx);
        batches.drop_with(cx);
        systems.drop_with(cx);
    }
}

impl<'a> DropWith<Bump<'a>> for Batches {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Bump<'a>) {
        let Self { phases, batches, systems } = self;
        phases.drop_with(cx);
        batches.drop_with(cx);
        systems.drop_with(cx);
    }
}

impl<'a> DropWith<Arena<'a>> for Batches {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Arena<'a>) {
        let Self { phases, batches, systems } = self;
        phases.drop_with(cx);
        batches.drop_with(cx);
        systems.drop_with(cx);
    }
}

/// Phased Flecs 4.2 system pipeline with deterministic conflict-free batch partitioning.
pub struct Pipeline<A: Allocator + Copy + 'static> {
    systems: OwnVec<SystemDesc<A>, A>,
    alloc: A,
}

impl<A: Allocator + Copy + 'static> Pipeline<A> {
    /// Create an empty pipeline using `alloc`.
    #[inline]
    pub fn new_in(alloc: A) -> Self {
        Self { systems: OwnVec::new_in(alloc), alloc }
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
    pub fn systems(&self) -> &[SystemDesc<A>] {
        self.systems.as_slice()
    }

    /// Validate and register a system in the pipeline, returning its index.
    pub fn add_system(&mut self, desc: SystemDesc<A>) -> Result<usize, EcsError> {
        desc.validate()?;
        let idx = self.systems.len();
        self.systems.try_push(desc).map_err(|r| EcsError::Alloc(r.why))?;
        Ok(idx)
    }

    /// Register a typed query system in `phase`, automatically extracting its `reads` and `writes`
    /// sets via [`QueryFetch::register_access`] so disjoint batching requires zero manual access
    /// declarations.
    pub fn add_query<Q: QueryFetch>(
        &mut self,
        world: &mut World<A>,
        phase: Phase,
        name: &'static str,
        step: SystemFn<A>,
    ) -> Result<usize, EcsError> {
        let mut desc = SystemDesc::new_in(name, phase, step, self.alloc);
        Q::register_access(world, &mut desc.reads, &mut desc.writes)?;
        self.add_system(desc)
    }

    /// Partition every [`Phase`] into deterministic, order-preserving, pairwise conflict-free
    /// parallel batches via `using alloc: Alloc<'_>`.
    ///
    /// Within each phase, a system is placed into the earliest batch `b` such that:
    /// 1. `b` is strictly after every batch containing an earlier conflicting system (preserving
    ///    write/read dependency order), and
    /// 2. every system already in `b` satisfies [`SystemDesc::access_disjoint`].
    pub fn batches(&self) -> Result<Batches, EcsError> using alloc: Alloc<'_> {
        let mut phases: CapVec<PhaseSchedule> = CapVec::new();
        let mut batches: CapVec<Batch> = CapVec::new();
        let mut systems: CapVec<usize> = CapVec::new();
        let mut assigned: CapVec<(usize, usize)> = CapVec::new();

        let res = self.build_batches_into(&mut phases, &mut batches, &mut systems, &mut assigned);
        assigned.free();
        match res {
            Ok(()) => Ok(Batches { phases, batches, systems }),
            Err(err) => {
                phases.free();
                batches.free();
                systems.free();
                Err(err)
            }
        }
    }

    fn build_batches_into(
        &self,
        phases: &mut CapVec<PhaseSchedule>,
        batches: &mut CapVec<Batch>,
        systems: &mut CapVec<usize>,
        assigned: &mut CapVec<(usize, usize)>,
    ) -> Result<(), EcsError> using alloc: Alloc<'_> {
        for phase in Phase::ALL {
            assigned.clear();
            let mut batch_count = 0usize;
            for (sys_idx, sys) in self.systems.as_slice().iter().enumerate() {
                if sys.phase != phase {
                    continue;
                }
                let mut earliest_allowed = 0usize;
                for &(other_idx, other_batch) in assigned.as_slice() {
                    if let Some(other) = self.systems.get(other_idx)
                        && !sys.access_disjoint(other)
                        && other_batch + 1 > earliest_allowed
                    {
                        earliest_allowed = other_batch + 1;
                    }
                }
                if earliest_allowed >= batch_count {
                    batch_count = earliest_allowed + 1;
                }
                assigned.try_push((sys_idx, earliest_allowed)).map_err(|r| EcsError::Alloc(r.why))?;
            }
            if batch_count > 0 {
                let batch_start = batches.len();
                for b_idx in 0..batch_count {
                    let sys_start = systems.len();
                    for &(sys_idx, assigned_batch) in assigned.as_slice() {
                        if assigned_batch == b_idx {
                            systems.try_push(sys_idx).map_err(|r| EcsError::Alloc(r.why))?;
                        }
                    }
                    batches
                        .try_push(Batch { start: sys_start, end: systems.len() })
                        .map_err(|r| EcsError::Alloc(r.why))?;
                }
                phases
                    .try_push(PhaseSchedule { phase, batch_start, batch_end: batches.len() })
                    .map_err(|r| EcsError::Alloc(r.why))?;
            }
        }
        Ok(())
    }

    /// Execute one full tick across all canonical phases and batches in deterministic order.
    pub fn run_tick(&self, world: &mut World<A>) -> Result<(), EcsError> {
        let erased = Erased::new(&self.alloc);
        with alloc = erased.provide() {
            let schedule = self.batches()?;
            let mut res = Ok(());
            'outer: for phase_sched in schedule.phases.as_slice() {
                for batch in schedule.phase_batches(phase_sched) {
                    for &sys_idx in schedule.batch_systems(batch) {
                        if let Some(sys) = self.systems.get(sys_idx) {
                            if let Err(err) = (sys.step)(world) {
                                res = Err(err);
                                break 'outer;
                            }
                        }
                    }
                }
            }
            schedule.free();
            res
        }
    }
}
